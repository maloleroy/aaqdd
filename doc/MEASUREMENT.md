# Measuring an additive quantum decision diagram

A measurement of qubits 0 and 2 returning bits 1 and 0 in a three-qubit register is the event `1?0`. Its probability is $|\psi_{100}|^2+|\psi_{110}|^2$. If both amplitudes are nonzero, they remain coherent in the selected state. They can interfere in a subsequent gate on qubit 1.

The [C++ library](../include/measurement.h) works on the same `diagram::Diagram` as the simulator. Link the `measurement` target. The queries are deterministic, leave the input untouched and require no state vector. They neither sample an outcome nor change the OpenQASM interpreter.

```cpp
#include <measurement.h>

int main()
{
    // Rows represent the normalized state (|000> + |010> + |101> + |111>)/2.
    diagram::Diagram d(3);
    auto *a = new diagram::Diagram(2);
    auto *b = new diagram::Diagram(2);
    auto *zero = diagram::Diagram::eig0(1);
    auto *one = new diagram::Diagram(1);
    one->righto(diagram::Diagram::eig0(0));
    a->lefto(zero);
    a->righto(zero);
    b->lefto(one);
    b->righto(one);
    d.lefto(a, .5);
    d.righto(b, .5);

    auto p = measurement::probability(d, "1??"); // [1/2, 1/2]
    auto q = measurement::mass(d, "101");        // [1/4, 1/4]
    auto branch = measurement::project(d, "1??");
    auto chosen = measurement::postselect(d, "1??", measurement::Input::Normalized);
    // chosen.state encloses (|101> + |111>)/sqrt(2). It owns its own graph.
}
```

Patterns have exactly one `0`, `1` or `?` per level, most significant bit first. The terminal takes the empty pattern. Queries assume a layered diagram with each edge pointing to a child exactly one level lower. Returned intervals use `.lower` and `.upper`.

| Query | Meaning |
| --- | --- |
| `mass(d, pattern)` | Squared projected norm, without a unit-norm assumption |
| `probability(d, pattern, r = 0)` | Probability for a normalized physical state at Euclidean distance at most $r$ from some vector in the evaluated rectangles. Returns `nullopt` on inconsistent bounds |
| `project(d, pattern)` | Unnormalized projection, retaining every qubit |
| `postselect(d, pattern, input)` | Mass bounds and a conditional graph when the lower bound is positive. Default `Input::Arbitrary` uses raw mass. `Input::Normalized` uses the complementary outcome too and throws `domain_error` on inconsistent bounds |
| `l2_distance(a, b)` | Euclidean distance bounds for independently chosen vectors of the same register width. The upper endpoint can bound error introduced in a compression step |

## Exact measurement

For a node $u$ at height $h>0$, write $E_b(u)$ for its list of outgoing edges on side $b$. Each occurrence $e$ has weight $w_e$ and child $t_e$ at height $h-1$. Let $v_u$ be its amplitude function on $h$-bit words. A terminal has $v_u(\epsilon)=1$, and

$$
v_u(bx)=\sum_{e\in E_b(u)}w_e\,v_{t_e}(x).
$$

For the event $S$ of words matching a pattern, let $(P_Sv)(x)=\mathbf{1}_S(x)v(x)$ and $M_S(v)=\|P_Sv\|_2^2$. When $\|v\|_2=1$, Born's rule gives $\Pr(S)=M_S(v)$. For an arbitrary nonzero vector the normalized probability is $M_S(v)/\|v\|_2^2$. The raw mass can exceed one. It is an error to silently clip it or assume a unit norm after an approximation.

**Projection.** Copy each reachable node once, omitting every disallowed side at its level. A matched word uses the same lists as before. On a mismatched word the first disallowed side gives an empty sum, and all its ancestor contributions vanish. This proves the projection formula by induction. It works for exact weights and for interval arithmetic with annihilating zero. Sharing is preserved because all paths to the same node consume the same number of pattern bits.

**Pairwise contraction.** A fully specified word needs just the defining recurrence, memoized by node. For a partial pattern $m$, compute the restricted Gram entry

$$
G_m(u,v)=\sum_{x\ \mathrm{matches}\ m}\overline{v_u(x)}\,v_v(x).
$$

The terminal pair contributes one. For a leading pattern symbol $a$ and suffix $m$, the update is

$$
G_{am}(u,v)=
\sum_{b\ \mathrm{allowed\ by}\ a}
\ \sum_{e\in E_b(u)}\ \sum_{f\in E_b(v)}
\overline{w_e}\, w_f\, G_m(t_e,t_f).
$$

Split the defining sum by the common first bit, substitute both amplitude sums, and distribute the finite products. This gives the update, proving it by induction. The desired mass is the real diagonal at the root. Distinct basis words contribute orthogonally. Distinct edges on the same side contribute coherently. Two parallel edges of weights $1$ and $-1$ to the same unit child have mass zero, while summing the edge masses would give two. Replacing the minus sign by a plus sign gives mass four.

The implementation memoizes **ordered pairs of node identities**. Raw mass queries skip disallowed sides, so a large weight on an excluded side cannot overflow the contraction. Normalized queries compute the accepted and rejected suffix sums together. Each pair of edges contributes to one parent class for each child class. The parent accepts exactly when both the current bit and the child class match. This partitions the words disjointly and avoids forming a rare event by subtracting nearly equal masses.

**Conditioning.** If $M_S(v)>0$, multiply every retained root edge by the same real scalar $1/\sqrt{M_S(v)}$. Every path sees that factor exactly once, so the state is $P_Sv/\sqrt{M_S(v)}$, has norm one and is supported on $S$. At height zero the single outcome already has norm one. A zero mass is equivalent to every accepted amplitude vanishing, since each summand is nonnegative. There is then no normalized conditional state. Conditioning is selective. Ignoring the outcome of an actual measurement generally produces a mixed state, outside this pure-state API.

## What survives widening

A fixed assignment chooses one coefficient per edge occurrence and uses that value on every visit to the edge. For such an assignment the Gram proof applies directly. The Cartesian abstract graph also defines a larger set. Let $B_u(x)$ be the rectangle obtained by evaluating its sums and products, and put

$$
\mathcal B_u=\{v:\ \forall x,\ v(x)\in B_u(x)\}.
$$

After redirecting edges to a shared enclosing node, inclusion in this product can be the only known invariant. The C++ bounds cover this larger set in the arithmetic model described below.

For example, take one child with vector $([-\tfrac12,\tfrac12],0)$ and root edges $(+1,-1)$ to it on the left and $(+1,+1)$ on the right. Every fixed assignment has a zero left amplitude. The evaluated vector is $([-1,1],0,[-1,1],0)$, admitting both $|00\rangle$ and $|10\rangle$. Even with normalization the left probability ranges from zero to one. Coalescing parallel weights before propagating uncertainty would incorrectly exclude $|00\rangle$.

### Dense reference bounds

For a rectangle $[a,b]+i[c,d]$, each real axis $[l,h]$ contributes

$$
[\max(0,l,-h)^2,\ \max(-l,h)^2]
$$

to squared modulus. Add the two ranges. Continuity on a connected box gives every intermediate value. Independence across words then gives the exact raw range $[L_S,U_S]$ by summing these ranges over $S$. This rule is practical for one word. It is also a dense oracle for small tests.

Under normalization, if the complementary range is $[L_C,U_C]$, intersect to obtain

$$
[\max(L_S,1-U_C),\ \min(U_S,1-L_C)].
$$

This is exact for the independent product with exact raw ranges. Every surviving $p$ can be realized by choosing the two disjoint subvectors with masses $p$ and $1-p$. For outer bounds it remains an enclosure. An empty intersection proves inconsistency, while a nonempty one alone need not exhibit a physical vector.

### A graph bound for arbitrary masks

The following recurrence avoids enumerating the wildcard coordinates. Its purpose is to cover **all points of every evaluated rectangle**, including the extra corners introduced by Cartesian multiplication.

To see why those corners matter, rotate and scale the unit square $[-1,1]+i[-1,1]$ by $(1+i)/2$. The largest squared modulus of an actual product is one. Its Cartesian hull is again the unit square and admits $1+i$, of squared modulus two. Simply multiplying the child's mass bound by the squared weight modulus can therefore underestimate the abstract range.

Choose a point $a+ib$ in each weight box and half-width bounds $u,v\ge0$ around that point on the two axes. The implementation uses rounded midpoints and the larger distance to each pair of endpoints. Write $c_j$ for the amplitude function of the resulting point graph at child $j$. For any suffix class $T$ keep

* the nominal norm $N_j(T)=\sqrt{G_T(j,j)}$ from the point graph,
* a bound $R_j(T)$ on the Euclidean norm of all **axis deviations** in that class.

For each suffix $x$, the two axis deviations are the maximum absolute distances from $\Re c_j(x)$ and $\Im c_j(x)$ to their respective interval endpoints. Stack both components for every word of $T$ before taking the Euclidean norm. At terminals $R=0$.

For an edge to $j$ define

$$
D_e(T)=(|a|+|b|+u+v)\,R_j(T)+(u+v)\,N_j(T).
$$

For one side and one child class, add the $D_e(T)$ over **occurrences** on that side. For the resulting parent class, take the square root of the sum of squares of these totals over all side/class combinations routed there.

**Proof.** Write $q=(|\Re c_j(x)|,|\Im c_j(x)|)$ and let $d$ be the child vector of axis deviations. Expanding the real and imaginary products by the triangle inequality bounds the edge's two axis deviations componentwise by

$$
\begin{pmatrix}|a|+u & |b|+v\\ |b|+v & |a|+u\end{pmatrix}d
+
\begin{pmatrix}u&v\\v&u\end{pmatrix}q.
$$

The same bound holds at the interval endpoints, since it bounds each scalar product independently before addition. A matrix with diagonal $\alpha\ge0$ and off-diagonal $\beta\ge0$ has the form $A=\alpha I+\beta J$, where $J$ swaps coordinates. Its norm is at most $\alpha+\beta$ by the triangle inequality. The bound also holds when applying it independently to each suffix. Thus the stacked edge deviations have norm at most $D_e(T)$. Addition on one side uses the triangle inequality, and disjoint word sets combine in quadrature. Induction now gives $R$ at the root. Any choice from the evaluated rectangles differs from its nominal vector by at most this norm in the class.

The accepted and rejected nominal norms and radii separately give

$$
M_T\in[(\max(0,N(T)-R(T)))^2,\ (N(T)+R(T))^2]
$$

by the reverse triangle inequality. Apply the normalized intersection above if warranted. The bound becomes exact in exact arithmetic on point graphs. For nonpoint data the triangle inequalities can lose cancellation or alignment, and repeated rotations can widen Cartesian boxes. A unit-square enclosure on every coordinate usually gives $[0,1]$ for any nontrivial event.

### Conditional boxes

`postselect` uses the following three cases for mass bounds $[L,U]$.

| Condition | Result |
| --- | --- |
| $U=0$ | The outcome is impossible for every covered input. The state pointer is empty |
| $L=0<U$ | The bounds cannot establish positivity. The state pointer is empty |
| $0<L$ | Return the projection with each surviving root weight multiplied by $[1/\sqrt U,1/\sqrt L]$ |

For the last case, fix a covered input with mass $p$. Positive real scaling by $1/\sqrt p$ commutes with the endpoint extrema, sums and scalar products used in Cartesian evaluation. Hence the graph with that fixed scale encloses the conditional state, even in the componentwise interpretation. The interval scale includes the fixed scale, so monotonicity of the box arithmetic proves the returned enclosure. Distributing the interval scale forgets its correlation with both the numerator and other weights. The output boxes can therefore admit unnormalized vectors. Subsequent interval gates must respect the same [post-widening precautions](FORMALIZATION.md) as other componentwise enclosures.

## What compression error means for measurement

Let a physical vector $\psi$ be within $r$ in Euclidean norm of an approximation $v$. Coordinate projection contracts this distance. If $b=\sqrt{M_S(v)}$ then

$$
\max(0,b-r)^2\ \le\ \Pr_\psi(S)\ \le\ (b+r)^2,
\qquad
|\Pr_\psi(S)-M_S(v)|\le 2br+r^2 .
$$

Indeed $|\|P_S\psi\|_2-b|\le r$ and the sum of the two norms is at most $2b+r$. `probability` expands both norm ranges by the supplied error before squaring and intersecting. The rejected class of an all-wildcard pattern is empty even with error. An external error bound can cover an ideal state outside the graph's rectangles. For that reason `postselect` only conditions states in the rectangles themselves.

* A per-word amplitude error $\varepsilon_x$ gives $r_S=(\sum_{x\in S}\varepsilon_x^2)^{1/2}$. For a uniform bound $\varepsilon$ and $k$ wildcards this is $2^{k/2}\varepsilon$. Two normalized uniform vectors on opposite halves of the basis have maximum per-word difference $2^{-(n-1)/2}$ and first-bit probabilities differing by one. Small final coordinate errors alone can therefore be misleading.
* For **two normalized vectors** every event probability differs by at most their Euclidean distance. Half the sum of absolute differences of squared moduli bounds any event by conservation of total probability. Factor each difference and use Cauchy–Schwarz. The vector of modulus differences has norm at most $r$, and the vector of modulus sums has norm at most two.
* To charge a compression $a\mapsto b$, contract the two graphs against each other as well as against themselves. For point inputs the squared distance is $G(a,a)+G(b,b)-2\Re G(a,b)$ on all words. Expand the resulting norm by the sum of the two independent graph radii for interval inputs. This is `l2_distance`. Under exact unitary evolution between compressions, the sum of stepwise upper endpoints bounds the final error by isometry and the triangle inequality. A tighter analysis may track correlations. This charge is phase sensitive, and cancellation between large Gram entries can cost precision.
* For a positive branch of probability $p$ and a nonzero approximate projection, the distance between conditional vectors is at most $2r/\sqrt p$. Divide both projections by $\sqrt p$ first, then correct the approximate norm using the reverse triangle inequality. If $r\ge\sqrt p$, deleting that entire branch is already within budget. A small global error can leave rare-outcome conditioning uncontrolled.

## Cost and scope

Let $W_h$ count reachable nodes and $E_{h,b}$ count edge occurrences on side $b$ at height $h$. Under expected constant-time hash lookup and unit-cost scalar operations, a pair traversal takes

$$
O\!\left(n+\sum_h W_h^2+\sum_{h,b}E_{h,b}^2\right)
$$

time and $O(n+\sum_h W_h^2)$ auxiliary space. Only encountered pairs are memoized. For distance use the union of both graphs. Bounded width $W$ and side degree $d$ give $O(n W^2(1+d^2))$ time. The bound can be large on a dense additive layer. Reporting all $2^k$ outcomes on $k$ measured qubits still requires at least that much output.

`mass` on a full word visits only the selected edges and takes $O(n+V+E)$ time and $O(n+V)$ memo and stack space for $V$ nodes and $E$ occurrences. Normalized queries also compute the complementary class with the pair traversal. Projection copies at most $V$ nodes and $E$ edges. In addition to linear traversal, the native parent index can scan the incoming parent list on each attachment. With maximum distinct parent count $D$, construction therefore costs $O(n+V+E(1+D))$ expected time. Recursion depth scales with graph height. No query calls `Diagram::evaluate()`, `size()` or the path-expanding `clone()`.

[GraphMeasurement.lean](../Aaqdd/GraphMeasurement.lean) checks exact projection, projection in either abstract domain, pair contraction, the distance identity for two roots, the marginal and zero criterion, conditional amplitudes and unit mass, and the conversion of a final Euclidean error into probability bounds. It uses the layered graph of [Graph.lean](../Aaqdd/Graph.lean). The [optional product-chain artifact](../Aaqdd/Marginal.lean) uses a related projection argument on a different representation. The Cartesian deviation recurrence, interval rescaling argument, native memoization and cost analysis here are paper proofs.

[measurement.cpp](../src/measurement.cpp) uses binary64 endpoints with local upward rounding and sign reversal for lower endpoints. For a lower square root it uses the upward result when its upward square is at most the input, and otherwise its predecessor. These calculations assume IEEE basic operations and square root honoring the dynamic mode, gradual underflow and strict compilation as configured by CMake. The mode is restored on return or exception. Unsupported rounding modes, invalid arguments and nonfinite arithmetic can raise exceptions. A positive mass near underflow can acquire a zero lower bound. Near cancellation even a point input can have a wide numerical enclosure.

These safeguards concern queries on the stored coefficients. Prior gate calculations, graph reductions and later native evaluation have their own binary64 rounding. No theorem turns a nominal simulator run into a certified enclosure of the ideal circuit. A graph may even miss exact normalization because of rounding in stored gates. Use raw mass to inspect it and supply a justified error before inferring ideal probabilities. [Tests](../test/measurement_test.cpp) include all 27 masks on a shared three-level graph, dense Cartesian extrema, destructive interference, normalization and conditioning, a 128-qubit shared chain and rounding edge cases.

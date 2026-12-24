# Choosing equal-height merges by their effect at the root

An incoming coefficient can amplify a small local change arbitrarily.
On the normalized two-qubit example below, the C++ minimum-imprecision
choice gives worst amplitude error $1000$. The best uniform merge gives
$3/2$. Both results use the same replacement rule.

The [C++ scorer](../include/root_error.h) uses the simulator's diagrams,
Cartesian intervals and double precision. Link the `selection` target for
scoring, or `reduction` to apply the merges.

The mathematical guarantees below assume exact arithmetic. In C++ the
bounds are estimates. Rounding can affect the search, particularly when
two scores are close or a small change is added to a large amplitude.

| Goal | Method | Result |
| --- | --- | --- |
| Score a wide cut cheaply | `selection::MIN_ROOT_BOUND` | Smallest estimated upper bound, in linear graph work plus constant work per pair |
| Spend a fixed budget on refinement | `root_error::rank(root, h, {.max_splits = k})` | Estimated lower and upper bounds per pair, with a basis word for each lower bound |
| Search without a split limit | `root_error::rank(root, h, {.max_splits = std::nullopt})` | Ranked pairs with worst words found by branch and bound, with exponential worst-case time |

By default the objective is the increase in the root rectangles, measured
by directed Hausdorff distance. It equals the worst amplitude error $E$
when the pre-merge amplitudes are points. Give `rank` a separate concrete
`reference` to optimize $E$ after earlier widenings. The ranking applies
to a single stage. A later gate can change the best choice. The native
QASM certificate has a separate meaning, discussed at the end.

## The graph and the error being minimized

Fix a layered additive DAG of height $n$. An edge occurrence $(W,j)$ has
a nonempty Cartesian box $W$ and a child of height one less. Let $A_i(x)$
be the old box at node $i$ and suffix $x$. A leaf evaluates to $\{1\}$.
For first bit $b$ and remaining suffix $s$,

$$
A_i(bs)=\sum_{(W,j)\in L_{i,b}} W\odot A_j(s).
$$

The empty sum is $\{0\}$. Addition is Minkowski addition, $\odot$ takes
the Cartesian hull of a pairwise complex product, and $\vee$ is the
Cartesian hull of a union. Each occurrence contributes separately, even
when the same node is visited twice. Branches in one sum use the same
suffix. We score these evaluated boxes. They may admit values impossible
under one consistent assignment to the graph's shared coefficients.

Write $A_x$ and $B_x$ for the old and new **root** boxes and assume
$\psi_x\in A_x\subseteq B_x$. Define

$$
E(B,\psi)=\max_x\max_{z\in B_x}|z-\psi_x|,\qquad
D(B,A)=\max_x\max_{z\in B_x}\min_{y\in A_x}|z-y|.
$$

Then

$$
D(B,A)\le E(B,\psi),\qquad
E(A,\psi)\le E(B,\psi)\le E(A,\psi)+D(B,A).
$$

The first inequality chooses $\psi_x$ in place of a nearest point.
The last follows by the triangle inequality through a nearest point.
When $A_x=\{\psi_x\}$ throughout, $D=E(B,\psi)$. For pre-existing
rectangles, $D$ measures widening. It can vanish with large $E$. A second
option, used by `root_error::rank(root, h, {.reference = &P})`, is

$$
F(B,P)=\max_x\max_{z\in B_x,\ y\in P_x}|z-y|.
$$

This equals $E$ for a point reference $\psi$ and upper-bounds $E$ whenever
$\psi_x\in P_x$. The maximizations allow independent choices in the two
boxes. For $P=A=B$, $F$ is the largest box diameter. None of these scores
measures fidelity, distance of a chosen midpoint, or size saved.

### An exact test with four face movements

Represent $X=[l,r]+i[d,u]$ by its supports
$f(X)=(r,-l,u,-d)$, in directions $+1,-1,+i,-i$. Inclusion becomes
componentwise order, addition becomes vector addition and hull becomes
componentwise maximum. Put

$$
R(v)^2=\max(v_1,v_2)^2+\max(v_3,v_4)^2.
$$

For nested rectangles let $\Delta(X,Y)=f(Y)-f(X)$. These four numbers are
nonnegative. They describe the unique rectangle $C$ containing zero for
which $Y=X+C$. This is endpoint subtraction, different from adding $-X$,
which reflects and swaps opposite faces. Then

$$
D(B,A)^2=\max_x R(\Delta(A_x,B_x))^2,\qquad
F(B,P)^2=\max_x R(f(B_x)+f(-P_x))^2.
$$

Indeed the nearest point of $X$ clamps each coordinate separately.
Choose the endpoint with the larger outward displacement on each axis
of $Y$. The resulting corner attains the first formula. The farthest
point of a rectangle from zero similarly gives the second. In particular
a threshold test on $D$ is exact. The Lean proof is
[`Box.movement_criterion`](../Aaqdd/GraphMerge.lean).
The scorer compares squared errors to avoid taking square roots.

## What is merged

The [native implementation](../src/reduction.cpp) computes $\rho_i$ by
the recursion for $A_i$, substituting each child's $\rho_j$ for its value
at $s$, and taking the hull of the two sides. Write $\rho_i^b$ for the
sum on side $b$ before that hull. Monotonicity gives
$A_i(bs)\subseteq\rho_i^b\subseteq\rho_i$ by induction.

For a group $G$ of at least two distinct nodes at positive height $h<n$,
keep all incoming occurrences and weights, redirecting each to the same
new node. Its coefficient on side $b$ leads to an all-ones tail. Consider

* **Uniform**, as in `force_merge`, with $H_b=\bigvee_{j\in G}\rho_j$ on both sides.
* **Per side**, selected by `.by_side = true`, with $H_b=\bigvee_{j\in G}\rho_j^b$.

The latter uses at most the same number of edges and tail nodes.
On every suffix its box contains each original and is contained in the
uniform box. Multiplication and addition are monotone, so the same sandwich
holds at every ancestor. This proves weak improvement for $D$, $E$ and
$F$, also after subsequent monotone box maps with fixed coefficients.
[`sideMerge_bounds`](../Aaqdd/GraphMerge.lean) checks the two-node result.
Two distinct copies of the row $(1,0)$ show strict improvement. The
per-side replacement is exact while the uniform one is $[0,1]$ on each
side.

There is also a sharp local optimum if more work is affordable. Among all
**locally enclosing** substitutes constant on each cell of a partition
of suffix words, use the hull of $A_j(s)$ over all $j\in G$ and all $s$
in that cell. Any feasible substitute must contain it, so monotonicity
proves root optimality within this class. One cell gives the least
uniform rectangle, two first-bit cells give the least per-side rectangles,
and singleton cells give the pointwise hull, realizable by a coefficient
trie of potentially exponential size. The fast $\rho$ recursion can
overshoot even the least uniform rectangle. Two edges $+1,-1$ to the same
point row $(0,1)$ always sum to zero but yield $\rho=[-1,1]$ on that side.
An empty row has the same evaluation and smaller $\rho$. Thus $\rho$ is
an enclosure and cannot in general order diagrams by semantic precision.

### Why the local heuristic can fail

[`MIN_IMPRECISION`](../src/selection.cpp) aggregates outgoing weights per
side and child identity, pads missing children with zero and sums
$2\,\mathrm{diam}(X\vee Y)-\mathrm{diam}(X)-\mathrm{diam}(Y)$ over the
matched entries. This ignores incoming weights and the all-ones
replacement. The actual [redirection](../src/diagram.cpp) keeps every
occurrence. For example $+1,-1$ visiting $[-1,1]$ contribute $[-2,2]$.
Combining them into weight zero would lose that interval.

Take three constant height-one nodes $a,b,c$ with values $0,1,4$ on
both sides. Implement $a$ by $+1,-1$ to the leaf. The root has rows
$M a+c/8$ and $b/2$, for $M\ge2$. Every amplitude equals $1/2$, giving a
unit vector. Direct substitution yields

| Pair | Local cost | Replaced value | Root $E$ |
| --- | ---: | --- | ---: |
| $a,b$ | 4 | $[0,1]$ | $M$ |
| $a,c$ | 16 | $[0,4]$ | $4M$ |
| $b,c$ | 12 | $[1,4]$ | $3/2$ |

The approximation ratio is unbounded in exact arithmetic.
[The C++ test](../test/root_error_test.cpp) compares single merges at
$M=1000$, independently of the small-register repacker. All numbers used
there are exactly representable.

Run the example with `ctest --test-dir build -R LocalHeuristicHasUnboundedRatio`.
For the same graph, the cut order from `get_node_pointers_at_height(1)`
is $a,c,b$. Each inner vector groups indices to be merged. Unlisted
nodes keep their original rows.

```cpp
#include <reduction.h>
#include <root_error.h>
#include <cassert>

void example(const diagram::Diagram &root)
{
    const root_error::Options unlimited{.max_splits = std::nullopt};
    const auto best = root_error::rank(root, 1, unlimited).front();
    assert((best.groups == selection::Groups{{1, 2}}));
    assert(best.upper_sq == 2.25);
    auto result = reduction::apply_groups(root, 1, best.groups);
}
```

For fast selection use
`selection::get_mergees_at_height(1, &root, selection::MIN_ROOT_BOUND)`.
The same policy can be passed to `reduction::max_nodes_per_level`.
The default remains `selection::MIN_IMPRECISION`.

## Propagating a local change to the root

For a fixed rectangle $W$ let $T_W f(X)=f(W\odot X)$. This map has a
useful extension to arbitrary vectors of four numbers, including lower
bounds that would describe crossed endpoints. For a real multiplier
interval $I=[a,b]$ put

$$
P_I(p,q)=\max_{t\in\{a,b\}}
\begin{cases}
t p & t\ge 0,\\
(-t) q & t<0 .
\end{cases}
$$

For $W=I+iJ$ and $v=(r,l,u,d)$ the map is

$$
T_W(v)=\begin{pmatrix}
P_I(r,l)+P_J(d,u)\\
P_I(l,r)+P_J(u,d)\\
P_I(u,d)+P_J(r,l)\\
P_I(d,u)+P_J(l,r)
\end{pmatrix}.
$$

This follows by maximizing each real and imaginary product component
over the corners. The two products within each component use disjoint
real variables. Each output is a maximum of linear forms with
nonnegative coefficients, hence monotone, positively homogeneous and
subadditive. For a point $W$ it is linear. Therefore, for a fixed word,
the parent movement satisfies

$$
\Delta_i(bs)
=\sum_{(W,j)\in L_{i,b}}\left[T_W(f(A_j(s))+\Delta_j(s))-T_W(f(A_j(s)))\right]
\le\sum_{(W,j)\in L_{i,b}} T_W(\Delta_j(s)).
$$

Here $\Delta_j$ compares the old node against its redirected counterpart.
This is equality for point weights, as checked by
[`total_movement`](../Aaqdd/GraphMerge.lean). Interval weights can hide
a change completely, for example $[0,1]\odot\{2\}=[0,1]\odot[1,2]$.
Even for points, use a composition of the face maps along a path. Replacing
it by the complex product of the edge weights can miss the rounding of
each rotated set to an axis-aligned rectangle.

A first computable bound assigns each replaced node $j$ the ordinary
difference box $H+(-\rho_j)$ for the uniform merge, where $H=H_0=H_1$. Assign
zero to all other nodes at that cut.
It covers every local movement because each old box is nonempty and
contained in $\rho_j$. Sum the weighted budgets on each parent side,
then take their hull. The inequality above proves the bound through any
number of layers. [`redirect_error`, `forceMerge_error` and
`forceMerge_distance`](../Aaqdd/GraphMerge.lean) check this calculation
and the resulting distance guarantee. In particular a shared **node**
can be processed once per layer, but each incoming **edge** contributes.

### Two linear graph passes and constant work per pair

Here is a faster way to score all pairs. Compute lower and upper vectors $l_j,u_j$
for the four supports of $A_j(s)$ over all suffixes. At a leaf both are
$f(\{1\})$. Write $M_{i,b}(v)=\sum_{(W,j)\in L_{i,b}}T_W(v_j)$.
For each side set $l_i^b=M_{i,b}(l)$ and $u_i^b=M_{i,b}(u)$, then take
componentwise minimum over the two lowers and maximum over the two
uppers. Monotonicity proves the bounds and $u_i=f(\rho_i)$.

For the downward pass use a nonnegative $4\times4$ matrix $P_W$ whose
$k$-th column is $T_W(e_k)$ for the $k$-th coordinate vector $e_k$.
Subadditivity gives $T_W(d)\le P_Wd$ for any $d\ge0$. This is the least
linear majorant on that cone, since every column is necessary on its
own axis. Initialize $S_{\rm root}=I_4$. Descend layer by layer to the
cut, setting

$$
S_j=\max_{b\in\{0,1\}}\sum_i\sum_{(W,j)\in L_{i,b}} S_i P_W
$$

with the inner sum restricted to edges to $j$ and maximum taken entrywise.
For any full word, the root movement is bounded by the sum of
$S_i\Delta_i$ over nodes at the current layer. This starts as equality.
Substitute the parent inequality above, collect all occurrences pointing
to each child, and take the maximum over the bit shared by that layer.
This proves the invariant by induction.

For each pair $G$ bound $D^2$ by

$$
\max_{b\in\{0,1\}} R\left(
\sum_{j\in G} S_j\left(f(H_b)-l_j^b\right)
\right)^2.
$$

Indeed $f(H_b)-l_j^b$ dominates every local movement on that side.
[`root_error::pair_bounds`](../src/root_error.cpp) uses these two graph passes and
streams the scores. With $w$ cut nodes and $N$ the number of nodes plus
edge occurrences plus height, this costs $O(N+w^2)$ arithmetic operations
and $O(N)$ storage. In exact arithmetic it minimizes the bound above. Independent maxima
at earlier levels can combine conflicting prefixes.

### Refining a candidate by splitting prefixes

[`root_error::score` and `root_error::rank`](../src/root_error.cpp) use a different bound for
a specified pair or partition. Restrict the lower and upper computation
above to a prefix $p$ of the full word. At depths fixed by $p$ use only
the specified side. Keep the replacement boxes $H_b$ computed from the
**unrestricted** graph throughout. At the cut use their supports as the
new upper bounds and $f(H_b)-l_j^b$ for movement, taking maxima over
allowed bits. Untouched nodes have zero movement and retain their old
upper bounds.

Above the cut, if $v$ bounds new supports and $d$ bounds movements, use

$$
v_i^b=M_{i,b}(v),\qquad
d_i^b=\min\left(M_{i,b}(d),\,v_i^b-M_{i,b}(l)\right).
$$

Both arguments of the minimum are upper bounds, by subadditivity and
by direct subtraction respectively. Again maximize over allowed bits.
Bound $D^2$ by $R(d_{\rm root})^2$. For $F^2$, take the squared radius
of the sum of the new upper box and the reflected reference upper box. Fixing more bits
can only decrease the upper bound. At a full word $l,u,v$ are exact,
so direct subtraction makes every movement exact too.

Start with the all-zero word as a lower witness. Split a prefix having
largest upper bound, evaluating the right child's zero completion.
The left child's zero completion is already known. Discard prefixes
whose upper bound cannot improve on the witnessed maximum. The remaining
prefixes cover all possible improvements, so at any point the maximum of
their bounds and the witness score is a valid upper bound. At exhaustion
the witness is optimal. A candidate is certified optimal even before
exhaustion if its upper bound is at most every rival's lower bound.
More generally, the minimum lower and minimum upper bounds bracket the
optimal value.

For $k$ splits this uses $O((k+1)N)$ graph arithmetic per candidate,
including any reference graph in $N$. A priority queue stores up to
$k+1$ prefixes of length at most $n$, with logarithmic heap operations.
The search may visit the full binary tree. The arithmetic counts
exclude the cost of comparing or copying prefixes. `rank` also stores and sorts all candidate scores.

## Limits of exact selection

### Even choosing among three nodes can solve Max-Cut

Let a simple graph with $m\ge2$ vertices and at least one edge have
maximum cut size $K$. Use words $qxs$ with a selector bit $q$, $m$
assignment bits $x$, and one suffix bit $s$. A path testing prescribed
bits uses one unit edge on each allowed side, no edge on a forbidden
side, and the same child on both sides of a free bit.

Use height-one nodes $a,b,c$ constant at $0,1,2$ respectively. For
$q=0$, sum unit paths to $a$ testing $x_i\ne x_j$ for each graph edge
$\{i,j\}$, using two paths for the two orientations. Each edge crossing
the cut defined by $x$ activates one path. This row initially evaluates to
zero. For an integer threshold $k$ between one and the number of edges,
put $t=(2k-1)/3$. For $q=1$ use

* on $x=0^m$, two paths giving $t b-(t/2)c$,
* on either of the first two unit vectors $x$, one path giving $b/2$,
* zero elsewhere.

The original vector has exactly four entries of $1/2$, so it is normalized.
At $q=0$, merging $a,b$ permits up to the cut size, merging $a,c$ twice
that, and merging $b,c$ has no effect. At $q=1,x=0^m$, the three worst
errors are $t,t,3t/2$. For the last pair both occurrences of $[1,2]$
contribute independently. On the two unit vectors the errors are at most
$1/2$. Thus the exact scores, before squaring, are

$$
E_{ab}=\max(K,t),\qquad E_{ac}=\max(2K,t),\qquad
E_{bc}=3t/2=k-1/2.
$$

The pair $b,c$ is the unique optimum when $K\ge k$ and is never optimal
otherwise. The reduction has size $O(m(1+\#\text{edges}))$ and uses only
rational point coefficients. It works for either replacement rule.
It also shows that scoring just $a,b$ decides the threshold by testing
$E_{ab}\ge k$. Thus both problems are at least as hard as Max-Cut,
even with a specified cut, three nodes and a normalized input.

### A sequence at one cut is a partition

For repeated uniform merges confined to one cut, each current node is
a block of original nodes. Singletons are unchanged. For a nonsingleton
block its constant value is the hull of its members' original $\rho$'s.
This holds inductively since the $\rho$ of a constant replacement is
exactly that constant. The same proof works side by side for per-side
merges. Every partition is reachable by merging within its blocks. The
resulting root boxes therefore depend only on the partition. Refining a
partition can only shrink them, so an upper width cap $1\le w'<w$ admits an
optimum with exactly $w'$ blocks.

`root_error::rank(root, h, {.max_splits = std::nullopt}, w_prime)` tests these partitions
once each, omitting singleton blocks from the returned groups. The count
is the Stirling number of the second kind $S(w,w')$. This gives a global
optimum for the fixed cut and policy. It assumes no intervening gate,
repacking, or change at other cuts. Fresh tails can increase width lower
down, and a width decrease need not save edges. To optimize a complete
top-down reduction with a specified cap one can recursively enumerate the
partitions at the next lower level **of the resulting graph** and compare
terminal scores against the original reference. The search stops at
one cut.

For a counterexample to greedy merging take four constant height-one
rows $(-24,-7,7,24)$ selected by two prefix bits with coefficient $1/50$.
Each entry occurs twice, giving norm one. The unique best pair merges
the two inner rows at cost $14/50$. With one merge left the best final
$E$ is $31/50$. Grouping the first two and last two instead gives $17/50$.
This is optimal since each block incurs its range divided by $50$.
With range below $17$, neither outer point can have a partner, so two
blocks cannot cover all four rows.

## What later gates can guarantee

The successful inclusion $A_x\subseteq B_x$ is a statement per word.
For example two different prefixes can initially select $1$ and $-1$
at the same suffix. After sharing one replacement the two connector
weights can both be one, yet a single choice of its shared coefficient
cannot realize both original amplitudes. Requiring that choice after
the merge would incorrectly force their difference to zero.
[`gate_after_widening`](../Aaqdd/GraphTable.lean) addresses this by giving
each word an independent input coefficient before applying a gate.

Suppose we propagate the product of boxes by an exact point matrix $U$
and take the Cartesian hull per output coordinate. Let
$B'_i=\sum_j U_{ij}\odot B_j$. This is precisely that hull since each
input coordinate can be chosen independently to maximize one output
face. For nested $A,B$, linearity of the **face map** gives

$$
\Delta(A'_i,B'_i)=\sum_j T_{U_{ij}}\Delta(A_j,B_j).
$$

For a point reference take $A_j=\{\psi_j\}$. Then
$A'_i=\{(U\psi)_i\}$ and the largest $R$ of the displayed vectors is
exactly $E(B',U\psi)$. This optimizes actual output **box** error, including
corners that the true matrix image may never attain.
`root_error::final_error_sq(reference, result, matrix)` computes the squared result
for a dense complex matrix of type `PowMatrix<ampl::Amplitude>`. With interval references it computes
$F^2$, or $D^2$ with a final argument of `true` for nested inputs.
The two calls to `Diagram::evaluate` cost at most $O(2^n N)$
arithmetic operations and the dense matrix product costs $O(4^n)$. Iterating face maps gives
the error of successive interval matrix products. Fusing gates into one
matrix first can tighten the result by preserving intermediate correlations.

For a scalar bound put $\lambda(u)=|\Re u|+|\Im u|$ and
$L(U)=\max_i\sum_j\lambda(U_{ij})$. Write $m(X)$ for the vector of the two
maximum absolute coordinates of a box. By the real and imaginary product
formulas,

$$
m(u\odot X)\le
\begin{pmatrix}|\Re u|&|\Im u|\\|\Im u|&|\Re u|\end{pmatrix} m(X).
$$

The symmetric matrix has Euclidean operator norm $\lambda(u)$.
Triangle inequalities give

$$
D(B',A')\le L(U)D(B,A),\qquad
E(B',U\psi)\le L(U)E(B,\psi).
$$

For unitary rows with at most $r$ nonzeros, Cauchy–Schwarz gives
$L(U)\le\sqrt{2r}$, or $\sqrt r$ for real entries. For a specified output,
use just its row. With a subsequent merge of directed cost $D_t$, a
valid recurrence is $E_t\le L(U_t)E_{t-1}+D_t$. A per-word version uses
the nonnegative matrix $(\lambda(U_{ij}))$ instead of its maximum row
sum. These bounds require the stated matrix box propagation. A sound but
wider re-encoding or an unrelated fallback needs its own error analysis.

A normalized example shows why to include future gates when the final
error matters. Use four constant rows $(-13,-7,6,14)/30$ as before.
The first pair is uniquely best now at $6/30$. Mix only the first two
prefixes by the real orthogonal block
$\left(\begin{smallmatrix}3/5&4/5\\4/5&-3/5\end{smallmatrix}\right)$.
The errors of those rows lie in $[0,6]/30$ and $[-6,0]/30$.
The second output reaches $42/150$. Merging the last two rows instead
costs $8/30$ after the gate. Every cross pair changes an untouched
output by at least $13/30$, making the last pair uniquely optimal.

### Carrying one point through a long unitary circuit

Another option is to choose a point $a$ of the widened state, for example
by fixing one admissible value per graph weight. Suppose
$|a_x-\psi_x|^2\le b_x$ for all words. One may use the per-word squared
box errors above, or a common upper bound on $E^2$. For any exact
unitary circuit $V$ and any final word $y$,

$$
|(Va)_y-(V\psi)_y|^2\le\|V(a-\psi)\|_2^2
=\|a-\psi\|_2^2\le\sum_x b_x.
$$

[`unitaryCircuit_distance`](../Aaqdd/GraphNorm.lean) checks this argument.
It requires no normalization of $a$. With $\eta=\sqrt{\sum_x b_x}$, a
square of half-side $\eta$ around each output of $Va$ encloses the
corresponding true amplitude. Its farthest-corner error is at most
$(1+\sqrt2)\eta$ by the triangle inequality. Replacing the point again
later costs at most the Euclidean norm of that new displacement, added
to $\eta$. This alternative avoids a factor per gate, at the expense of
accumulating initial error across words. It requires exact evolution of
the chosen point or separate control of numerical error.

## Relation to the native simulator

The [reducer](../src/reduction.cpp) processes heights from top to bottom.
For at most eight qubits, if the cap permits $2^{\lfloor n/2\rfloor}$
nodes per level, it can repack an over-budget diagram exactly at the
evaluated-coefficient level and report zero merges.

After a positive merge count, [`QasmContext`](../src/qasm/context.cpp)
marks the diagram abstract. For up to eight qubits it continues nominal
graph operations. At output it centers fresh rectangles on the nominal
midpoint vector $m$, using an outward-rounded bound based on
$\|\psi-m\|_2\le 1+\|m\|_2$ for a normalized state. This bounds the
midpoint error. The farthest corners of the reported rectangles have
a different error. For larger registers the context immediately switches
to the uniform unit square and skips subsequent gate evolution after
operand checks. In exact arithmetic its box error is
$\max_x\sqrt{(1+|\Re\psi_x|)^2+(1+|\Im\psi_x|)^2}\le\sqrt2+1$.
Once that fallback is triggered, improving the pair cannot tighten that
square. The machine-readable interval output is limited to 16 qubits.

The QASM policies remain unchanged. The scorer, `force_merge` and
`apply_groups` all use binary64. For example, adding $2^{-80}$ to $1$
rounds back to $1$ in the evaluator and in the scorer.

The Lean results linked above cover the structural bounds, sharp box
criterion, equality for point weights, per-side sandwich and unitary point
estimate. The search, matrix estimates and reductions here have mathematical
proofs and [C++ checks](../test/root_error_test.cpp). These compare the
scores with direct evaluation of the reduced diagrams over all 256
two-bit label choices in a fixed additive graph. They also cover all
two-merge sequences on a four-node cut and a 127-bit example that needs
no splits. Run `ctest --test-dir build -R RootError`.
The C++ implementation, including pointer operations and machine rounding,
is outside the Lean guarantees.

# Global compression of additive amplitude diagrams

A shape budget specifies *where* nodes may be spent. An error budget specifies *how much* the final amplitude enclosures may differ from a target. Both queries can be answered from the same collection of achievable shapes, edge counts and errors. The search below may change every suffix, every coefficient and the sharing pattern simultaneously.

| Model in a fixed bit order | Result |
| --- | --- |
| Complex point weights, exact target | One graph attains all minimum layer widths at once. Reduced row echelon bases give a deterministic representative. Its edge count can be suboptimal. |
| Cartesian rectangles with arbitrary real endpoints | A lossless fanout bound reduces the search to finitely many graph structures. For algebraic input, real quantifier elimination decides both budgets and whether an error infimum is attained. This is a theoretical algorithm. |
| Cartesian rectangles from a finite rational palette with bounded fanout | [Executable exhaustive search](../analysis/compression.py) with witnesses for both queries. It preserves the joint cost of shared suffixes. |
| Any sound Cartesian graph | A point approximation on the same graph has error at most $(1-2^{-n})E$. This gives computable cut obstructions even with unlimited parallel edges. |

The algorithms operate on a supplied amplitude table. They leave the simulator and its reduction defaults unchanged.

## Model and objectives

Fix $n\ge1$ and read the bits from left to right. At depth $d<n$ each node has two lists of edge occurrences into depth $d+1$. The root is unique, the terminal at depth $n$ evaluates to $1$, and the empty list evaluates to $0$. For a bit $b$ followed by a suffix $x$, a node $i$ has value

$$
B_i(bx)=\sum_{(W,j)\in L_{i,b}} W\,B_j(x).
$$

The same child can occur several times in either list and under several parents. Each visit uses its entire evaluated table. We use closed, bounded, nonempty Cartesian rectangles. Real intervals add by adding corresponding endpoints and multiply by taking the smallest and largest of the four endpoint products. Complex multiplication uses $(XU-YV)+i(XV+YU)$ for $(X+iY)(U+iV)$. A point is a singleton rectangle. These operations are monotone under containment. The graph computes one enclosure per word, forgetting correlations between visits and between words.

Write $B_x$ for the root output. For a concrete vector $\psi$, require $\psi_x\in B_x$ for **every** $x$, and measure

$$
E=\max_x\ \max_{z\in B_x}|z-\psi_x|.
$$

The maximizer can be taken at a corner. A narrow box that misses the target is inadmissible. A close point approximation alone fails containment unless it is exact. This criterion applies at the stage whose target is given. It makes no prediction about how later gates will propagate the error.

When only input boxes $A_x$ are known, the prototype can instead require $A_x\subseteq B_x$ and maximize over both $y\in A_x$ and $z\in B_x$ the distance $|z-y|$. In either case let $a^-,a^+$ and $b^-,b^+$ denote the input and output endpoints along one axis. Squaring the larger of $a^+-b^-$ and $b^+-a^-$ on each axis, then adding, gives the squared error at that word. This robust convention charges the diameter even for unchanged input boxes. It suffices to preserve a previously evaluated abstract state. Optimizing for one known point within that state can discard other compatible amplitudes.

Count the reachable nodes once each, including the root and excluding the fixed terminal. Write $w=(1,w_1,\ldots,w_{n-1})$ for this shape, $N=\sum_d w_d$ and $M$ for the total length of all stored edge lists. The zero vector may use an empty root and empty lower layers. Every nonzero target requires every layer to be nonempty. The default cost is $M$, matching the count of stored interval occurrences. A weighted cost $C=c_N N+c_M M$ also permits a node-only objective or fixed per-node and per-edge charges. Costs are nonnegative, with at least one positive. This model ignores coefficient bit lengths, allocator overhead and execution time.

For a fixed admissible coefficient class, consider the set of all achievable triples $(w,M,E^2)$. Compare shapes componentwise. A triple dominates another if it is weakly smaller in every coordinate and strictly smaller in at least one. Keep one witness per distinct nondominated triple when the set is finite.

1. For a tolerance $\varepsilon\ge0$, filter by $E^2\le\varepsilon^2$ and minimize $C$.
2. For layer caps $u$, filter by $w\le u$ and minimize $E^2$. Break ties by cost.

Discarding a dominated triple preserves both optima. In general with continuous coefficients, one must also track whether the lower endpoint of each achievable error range belongs to that range. The two queries are threshold tests of the same feasibility relation. Their value functions are monotone and can have plateaus. Total node count alone loses information even when edge count is retained, as the three-bit example below demonstrates.

## Exact amplitudes and a canonical choice of bases

Let $P_d(\psi)$ have rows indexed by prefixes $p$ of length $d$, columns by suffixes $x$ and entries $\psi_{px}$. Write $r_d$ for its complex rank for $1\le d<n$.

**Exact width theorem.** With arbitrary complex point weights, the least possible shape is $(1,r_1,\ldots,r_{n-1})$. The same minimum holds for sound zero-error Cartesian graphs when the required point coefficients are available. For Gaussian rational input they can all be Gaussian rational.

*Lower bound.* Accumulate the total point weight of all prefix paths reaching each node at a cut. Multiplying this prefix matrix by the matrix of node suffix tables gives $P_d$. Its rank is at most the number of nodes there. For a box graph at zero error, every root box is the target singleton. Choose a point on every edge, consistently across all visits. Induction on the recurrence puts the resulting point evaluation in the singleton. The same cut argument applies.

*Construction.* Start with the target as the only parent row. Split every current row into its two halves. Choose a basis of the span of all halves jointly and make those basis vectors the next layer. Each half is a linear combination of this common basis, giving exactly the outgoing coefficients on that side. The halves span the next prefix row space because taking either half is linear and the parents span the preceding row space. Continue down to scalar entries, which multiply the terminal $1$. A zero space needs no nodes. This realizes every cut minimum in one graph.

This is the unfolding-rank construction for a [tensor train](https://epubs.siam.org/doi/10.1137/090752286) expressed in additive rows. The [Lean proof](../Aaqdd/GraphCompression.lean) treats the internal widths only. `ranks_le_widths` and `realize_ranks` also work for collections of root vectors. `zero_error_ranks` covers the box lower bound. `exact_widths` uses the unique reduced row echelon basis in lexicographic column order. The coefficients of a half are its entries in the pivot columns. Emit them in pivot order, omitting zeros. Elimination uses polynomially many field operations in the **explicit table length** $2^n$.

At minimum width the evaluated nodes at each internal cut form a basis of the prefix row space, by the factorization and equality of dimensions. Thus any two such point representations are related by invertible changes of basis at the internal cuts, after summing parallel point edges. Rescaling one node and inversely rescaling its incoming edges is the simplest freedom. Reduced row echelon form fixes the bases for a given bit order. It does not generally minimize sparsity costs. Variable order also matters. For instance, the indicator of $x_1=x_3$ and $x_2=x_4$ has middle rank four in order $1,2,3,4$ and one in order $1,3,2,4$. A search allowed to change order may take the union of the frontiers for all permitted permutations, charging any routing cost separately.

### Eight edges versus nine

For $\psi=(0,0,1,1,0,1,1,0)$ both internal ranks are two. Use the two halves as depth-one nodes. Use $(1,0)$ and $(0,1)$ as the final nodes. The root needs two edges, the halves need $0+2+1+1$ edges and the final rows need two. The sum of both last nodes on one side realizes $(1,1)$ without allocating a third node. A graph restricted to one edge per side would require three distinct nonproportional final rows for $(1,1),(0,1),(1,0)$. The reduced row echelon construction instead uses nine edges at shape $(1,2,2)$.

Eight is globally optimal at zero error. There must be at least two root and two terminal edges, since both first bits and both last bits occur in the support. Holding the middle bit at zero and at one gives two matrices over the first and last bits of ranks one and two. Each middle edge contributes a matrix of rank at most one to the corresponding slice, so there are at least three middle edges. Equality at seven would force a single root edge per side. These must reach different children by the first cut rank. Each of the three nonzero suffixes of length two would then have just one middle edge. This needs three distinct nonzero final rows, impossible with just two terminal edges. Point selection transfers the lower bound to boxes. At $E=1$, six edges suffice by using $[0,1]$ on both root sides followed by a chain of ones. Both bits occur in the support at every position, so six is optimal at that tolerance.

More generally, summing the ranks of the two bit slices at each position bounds $M$ from below at zero error. For a fixed position and bit, the prefix path weights into an edge's source times its weight and its child's suffix table give exactly the rank-one term used above.

## Positive error and simultaneous rank constraints

Let $\Delta(u)$ denote the least $\max_x |v_x-\psi_x|$ over point vectors $v$ with all internal cut ranks at most $u_d$. Assume the root cap is at least one. The rank conditions are closed by vanishing of the larger minors. A minimizer exists since the zero vector qualifies and the search can be restricted to a closed bounded sublevel set in finite dimensions. Write $E_*(u)$ for the infimum over sound real-endpoint Cartesian graphs with those caps, with infinity for infeasibility.

**Bounds with one extra node per cut.** If $u^+$ increases each internal cap by one, then

$$
\frac{\Delta(u)}{1-2^{-n}}\ \le\ E_*(u),
\qquad
E_*(u^+)\ \le\ (1+\sqrt 2)\Delta(u).
$$

The distinction between the two caps matters. An approximate vector selected under a rank budget need not itself contain the target.

*Midpoint lower bound.* Evaluate the graph with every edge replaced by its Cartesian midpoint, obtaining $v$. At height $h$, each coordinate of this evaluation lies at least a fraction $2^{-h}$ of its output interval's length from **both** endpoints. A terminal interval has zero length. At a multiplication of a real edge interval by a child interval, the edge midpoint has endpoint weights $1/2,1/2$. By induction the child coordinate can be written as a convex combination of endpoints with both weights at least $2^{-(h-1)}$ for $h\ge2$. The product is a convex combination of the four corner products, each with weight at least $2^{-h}$. This includes the smallest and largest. At $h=1$ the child is a singleton so the conclusion follows directly. Addition and subtraction preserve the same fractional margins, covering both complex coordinates and arbitrary lists. The margin can be tight, for example along a path of $n$ edges all labelled $[0,1]$.

With $q=2^n$ and $\psi_x\in B_x$, the point $(qv_x-\psi_x)/(q-1)$ therefore belongs to $B_x$. Its distance to $\psi_x$ is $q/(q-1)$ times that of $v_x$. All cut bounds hold simultaneously for $v$ by the point factorization. [`midpoint_ranks`](../Aaqdd/GraphMidpoint.lean) checks this argument for rational Cartesian endpoints in Lean. The elementary argument also works over real endpoints.

*A computable obstruction.* If a cut cap is $k-1$, choose a nonsingular $k\times k$ minor $A$ of the target unfolding. The corresponding minor $A+D$ of any qualifying point approximation is singular. Take a nonzero null vector $z$. From $z=-A^{-1}Dz$ we obtain

$$
1\le \|A^{-1}\|_\infty\,k\,\max_{ij}|D_{ij}|,
\qquad
E\ge \frac{1}{(1-2^{-n})\,k\,\|A^{-1}\|_\infty},
$$

where the matrix norm is the largest absolute row sum. `cut_lower_bound` chooses one pivot minor at each violated cut, upper bounds the inverse norm by summing $|\Re|+|\Im|$ and returns the largest resulting rational lower bound. For $(1,0,0,1)$ at shape $(1,1)$ this proves $E\ge2/3$. The best rank-one point error alone is $1/2$, witnessed by the constant half and certified by the same minor. An all-ones suffix with both root coefficients $[0,1]$ attains $E=1$. The cut bound alone leaves a gap.

*Resource bounds at a tolerance.* The same argument applies to each cut and each fixed-bit slice of the midpoint vector. A minor of size $k$ forces rank at least $k$ whenever $(1-2^{-n})\varepsilon < 1/(k\|A^{-1}\|_\infty)$. `resource_lower_bounds` checks pivot minors, obtaining necessary widths from the cuts and a lower bound on $M$ by summing the slice bounds. Independently of tolerance, a nonzero target entry requires a path through its slices.

In the eight-edge example this proves more than an exact lower bound. If $E<2/7$, the midpoint vector has entry errors below $1/4$. Every nonsingular binary two-by-two matrix has inverse row-sum norm at most two. The first cut and the middle-bit-one slice therefore retain rank two, and the three nonzero length-two suffixes stay pairwise linearly independent. The middle-bit-zero slice still has a nonzero entry. The argument excluding seven edges applies unchanged, so eight is optimal throughout $0\le\varepsilon<2/7$ even with arbitrary real-endpoint boxes.

*Residual upper bound.* Represent a qualifying $v$ by the exact width construction. Add one shared all-ones chain below the root. On side $b$ add a single edge to that chain weighted by the rectangular hull of the residuals $\psi_{bx}-v_{bx}$ over all $x$. A zero hull can be skipped. This adds at most $2n$ edges and one node per internal cut. Each output contains its target. If every residual has modulus at most $\delta$, each hull lies in $[-\delta,\delta]+i[-\delta,\delta]$. Its farthest point is within $(1+\sqrt 2)\delta$ of any such residual by the triangle inequality. Taking a minimizer proves the upper bound. `residual_enclosure` accepts a proposed Gaussian rational approximation and returns the actual measured error. Taking $v=0$ always gives a finite bound at all-positive caps.

## Lossless compression with arbitrary rectangle coefficients

Delete unreachable nodes, zero contributions and duplicate suffix tables. For duplicate tables redirect every occurrence to one representative, keeping the multiplicity. For point arithmetic one may also sum all parallel coefficients. For boxes this can lose the desired enclosure. Two edges $1,-1$ visiting a child coordinate $[-1,1]$ give $[-2,2]$, while adding their coefficients first gives zero. General changes of basis through boxes are unsafe for the same reason. Scaling by a positive real and compensating with the reciprocal on incoming weights is lossless when those weights are allowed.

**Fanout theorem.** A side with $m$ suffix words needs at most $4m$ edge occurrences to preserve its entire box table. This holds for arbitrary real endpoints, or for arbitrary rational endpoints if the input graph is rational. No layer or edge count increases. A side into the terminal needs at most one edge.

*Proof.* Flatten the contribution of occurrence $e=(W,j)$ into $t_e\in\mathbb R^{4m}$ by listing all four endpoints of $W B_j(x)$ at every suffix. Addition sums these vectors. Replacing $W$ by $\lambda W$ for $\lambda\ge0$ scales its whole vector by $\lambda$, including through negative real endpoints. If the columns are dependent choose a nonzero relation $\sum_e d_e t_e=0$ and choose its sign so $D=\max_e d_e>0$. Scale each edge by $1-d_e/D$, deleting zeros. The total is unchanged and at least one occurrence disappears. Repeat until independent. Gaussian elimination yields rational relations on rational data. A terminal side simply sums its weights. Repeating for all lists preserves every retained node table and permits deletion of any newly unreachable rows. This is implemented by `sparsify`. The rescaling can violate a finite coefficient palette.

### An exact decision procedure over the reals

At depth $d<n$ let $F_d=4\cdot 2^{n-d-1}$, improved to one at the last layer. The theorem permits $F_d$ occurrences per side. After unreachable rows are dropped, $w_{d+1}\le 2F_dw_d$ at every internal step. Starting from one root this gives finite structural bounds even with no supplied shape or edge caps.

For real endpoints and algebraic target data, the following algorithm handles arbitrary additive sharing.

1. Enumerate the finite labelled graph structures under those bounds and any supplied caps. Include empty lists and repeated destinations. The exact point trie supplies a feasible upper bound on structural cost for a concrete target.
2. Introduce four ordered real endpoints per edge and per evaluated node coordinate. Constrain them by the recurrence. Each minimum or maximum of four products can be encoded by four weak inequalities and equality to at least one candidate. Add target containment. For a variable $t\ge0$, constrain the squared distances from the target to all four output corners by $t$. For a box input use all input-output corner pairs.
3. Eliminate all variables except $t$ by [quantifier elimination over real closed fields](https://link.springer.com/book/10.1007/978-3-7091-9459-1). The feasible set per structure is upward closed, hence empty or a ray with a computable algebraic lower endpoint and a computable open or closed boundary. A decomposition with sample points can recover witnesses for feasible algebraic thresholds.
4. For a given algebraic error budget select the cheapest structure whose ray contains $\varepsilon^2$. For a shape budget take the union of the qualifying rays. Its lower endpoint is the optimal squared error if included. Otherwise report an infimum, with witnesses at arbitrarily close larger algebraic thresholds. Compare costs only among structures attaining the requested bound.

This proves decidability for real endpoints, with potentially enormous runtime. The procedure can also impose algebraic coefficient bounds directly if a separate finite fanout bound is supplied. Under a closed bounded coefficient domain and finite structural bounds, compactness and continuity guarantee attainment whenever feasible.

Unbounded coefficients deserve care. Even at fixed shape, output tables can fail to form a closed set. For two bits at width one, use the child table $(1,[-s,s])$ with $s>0$. The left root list has weight $1$, the right weights $1/(2s),-1/(2s)$. The outputs tend to $(1,0,0,[-1,1])$. No width-one graph has this limiting table. Its left output at the second suffix must be a singleton zero. A nonzero left weight is necessary for the first output. If the second child coordinate were nonsingleton, this weight alone would produce a nonsingleton sum there. If it were a nonzero singleton, every left weight would have to be a point, and their sum would be zero. Their products with any common point in the first child coordinate would then sum to zero, contradicting the singleton one. Thus the second child coordinate is zero, contradicting the last output. This example rules out a general closed-image argument. It does not by itself exhibit an unattained optimum for a concrete target.

A real feasibility test cannot certify existence of **rational** coefficients at an exact boundary. Nevertheless, for a rational target the rational and real error infima agree at fixed shape and edge caps. Round all edge boxes of a feasible real graph outwards to rational boxes approaching them. Monotonicity preserves containment, and continuity of every finite min, max, sum and product gives convergence of the error. Consequently, increasing finite palettes exhausting all rational boxes converge in infimum to the real value if the fanout bound covers the theorem above. This supplies upper bounds without a guaranteed rate or a stopping test at equality.

### What can be called a normal form?

At zero error the ordered reduced bases specify a canonical width-minimal point diagram. Edge count, positive tolerance and palette constraints require further conventions. For example even a one-node graph for $(1,0)$ at tolerance one has distinct edge-minimal answers with left coefficients $1$ and $[0,1]$. A finite search can fix a total tie order on error, cost, shape, node numbering, and sorted edge tuples. With algebraic data a real-algorithm implementation can fix an order of labelled structures and a deterministic sample selection. Such choices give a representative relative to the target, order and budget. The bare optimization objective does not force uniqueness, and being within an error tolerance is generally nontransitive.

## Executable search over a finite palette

Fix a finite set $P$ of rational rectangles and a maximum $f$ of edge **occurrences per side**, counting repeats. Weights outside $P$ are unavailable. Empty lists are always allowed. Optional input caps restrict the entire search. A result returned under such caps certifies optimality only inside that search, including for the error-bound query. For a finite palette a fanout cap is substantive. For example $P=\{1\}$ needs $k$ repetitions to make the one-bit vector $(k,0)$, however large $k$ is.

`frontier` works bottom-up. Its state is a sorted dictionary of distinct nonzero suffix **tables**, together with the Pareto set of lower shapes and edge counts needed to realize the entire dictionary simultaneously. It stores a graph for each retained choice. Charging the cheapest separate realization of each table would lose shared descendants.

1. Begin with the singleton terminal table $(1)$ at zero cost. For a fixed child dictionary, form the contribution table for each pair of a palette weight and a child.
2. Starting at the all-zero side, extend by one contribution at a time up to length $f$. Retain a shortest list for each distinct side table. Pair two attainable sides to obtain a node. Exclude the zero node below the root.
3. Enumerate subsets of these nodes up to the current layer width bound, sorted by table. In addition to any explicit caps, use $w_{d+1}\le 2f w_d$ from reachability. Prepend the chosen layer to each lower witness. Merge states only when the dictionaries agree exactly, then keep the joint resource frontier.
4. At the root test both target halves for containment and retain each side's error versus length frontier. Combine them using maximum squared error and sum of lengths. Insert along with the full tail shape and cost into the global frontier. A zero target has the empty-root optimum if the root is permitted.

*Completeness.* Every nondominated graph can be taken reachable, without zero or duplicate nonroot tables. Replacing a side list by a shortest equivalent keeps every ancestor's table and weakly decreases costs. The breadth-first construction is complete because any future contributions can be appended just as well to the shorter list. Sorting a dictionary only relabels incoming references. Two tails with the same dictionary admit exactly the same upper rows, so a resource-dominated tail is dispensable even when an upper row shares children. A substitution may leave some descendants unused. Deleting these only improves the resource tuple. Induction therefore retains a realization no more expensive than each nondominated candidate. Conversely every stored choice is an explicit graph with the claimed evaluation. At the root, separate dominance by length and half-error suffices because the halves combine monotonically.

Two prunings use reachability. When $f=1$, every depth-one row of a nondominated graph must cover some target half under a single permitted weight. For arbitrary $f$, a nondominated completion uses at least one root edge per depth-one row and one per nonzero target half. If a known zero-error solution already covers the resulting lower bounds in both shape and cost for every tail in the state, that state can be skipped.

*Scale.* With $s$ children there are at most $\binom{f+|P|s}{f}$ edge multisets per side. If $R$ different nonzero nodes remain after pairing the side tables, there can still be $\sum_{j=1}^{\min(R,u_d)}\binom{R}{j}$ next dictionaries per state, each with its own frontier. Each stored table also has exponentially many entries in the remaining bit count. The implementation is intended for small instances.

Even one-bit feasibility is NP-hard when the palette and fanout are inputs. Given positive integers $a_1,\ldots,a_m$ and target $T$ in [Subset Sum](https://www.cs.cornell.edu/courses/cs4820/2018fa/lectures/subset_sum.pdf), choose $B>m\max_i a_i+T+m$. Permit the two point weights $B^i$ and $B^i+a_i$ for each $i$, and at most $m$ occurrences. Use the one-bit target $(T+\sum_i B^i,0)$ at zero error. There can be no carries. The high digits force one choice for each item despite repetitions being permitted, and the low digit tests the desired subset. Bit lengths are polynomial in the input. Division of all weights and the first target entry by the same positive target entry even gives a normalized instance. This reduction concerns variable palettes, leaving unrestricted real-endpoint hardness open.

### The shape coordinate that a scalar cost loses

Use the following three-bit table, with a single weight $[1,2]$, fanout two and caps $(1,2,2)$. The entries are unnormalized to make all endpoints integral.

$$
\psi=(5,3,13,24,18,19,18,19).
$$

With this palette, $k$ paths for a word give precisely $[k,8k]$, by induction on height. The complete frontier is shown below. Path counts allow the errors to be checked directly.

| Shape | Edges | $E$ | Paths in word order |
| --- | ---: | ---: | --- |
| $(1,1,1)$ | 10 | 46 | 2, 2, 4, 4, 4, 4, 8, 8 |
| $(1,1,2)$ | 11 | 29 | 2, 2, 2, 3, 4, 4, 4, 6 |
| $(1,1,2)$ | 12 | 21 | 3, 3, 3, 3, 3, 3, 3, 3 |
| $(1,2,1)$ | 11 | 20 | 2, 2, 4, 4, 4, 4, 4, 4 |
| $(1,2,2)$ | 13 | 19 | 2, 2, 4, 5, 4, 4, 4, 4 |

For the last row use final tables $a=(0,1)$ and $b=(2,2)$ in path counts. The preceding two nodes have lists $(\varnothing,[a,b])$ and $([b],[b])$, respectively. Call these nodes $c,d$. The root lists are $[c,d]$ and $[d,d]$. The input $24$ alone requires error at least $19$ since $\max(24-k,8k-24)$ is minimized at the integer $k=5$.

At tolerance 21 the cheapest solution uses 11 edges. At tolerance 19 it needs 13 edges. For caps $(1,1,2)$ the best error is 21. For caps $(1,2,1)$ it is 20. Both caps allow four nodes. Projecting to total nodes, edges and error would delete **both** rows of shape $(1,1,2)$, because the 11-edge solution at $(1,2,1)$ dominates them after projection. This would give the wrong answer for the first cap.

### Reproduce the queries

From `analysis/` after the standard `uv` setup, run the following. All comparisons use exact squared distances. `minimum_size` takes an unsquared tolerance, allowing an integer or `Fraction`. Both selection functions return `None` if the supplied frontier has no qualifying solution.

```sh
uv run python - <<'PY'
from compression import Box, error_squared, evaluate, frontier, minimum_error, minimum_size, point

target = tuple(map(point, (5, 3, 13, 24, 18, 19, 18, 19)))
front = frontier(target, (Box(1, 2),), fanout=2, caps=(1, 2, 2))
for solution in front:
    boxes = evaluate(solution.diagram)
    assert error_squared(target, boxes) == solution.error_squared
    print(solution.shape, solution.edges, solution.error_squared, tuple(b.lo for b in boxes))
assert minimum_size(front, 21).edges == 11
assert minimum_size(front, 19).edges == 13
assert minimum_error(front, (1, 1, 2)).error_squared == 21**2
assert minimum_error(front, (1, 2, 1)).error_squared == 20**2
PY
uv run python -m unittest discover -s tests -p test_compression.py
```

A normalized example uses $a=(1+i)/2$ and $\psi=(a,0,0,a)$ with $P=\{1,a,[0,1/2]+i[0,1/2]\}$ and $f=1$. The frontier consists of shape $(1,1)$ at $E^2=1/2$ and shape $(1,2)$ at $E^2=0$, both using four edges. A node-only objective at tolerance $3/4$ prefers the former. At tolerance $1/2$ only the exact representation qualifies.

The [tests](../analysis/tests/test_compression.py) compare the two-bit frontier against labelled graphs including duplicate nodes and repeated edges. For the three-bit example they separately contract integer path counts over 3,832,353 labelled graphs with positive layer widths, up to permutations of edges within lists. This check bypasses both the dictionary search and the interval evaluator. The Lean results concern mathematical widths and the midpoint bound. Python search correctness rests on the arguments and tests above. Floating-point rounding, polar-sector arithmetic and the native memory model are outside these claims.

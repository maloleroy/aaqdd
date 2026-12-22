"""Root error of uniform AAQDD merges in exact Cartesian arithmetic.

See ../doc/MERGING.md. Nodes have identity, and edge tuples keep multiplicity.
All scores are squared so even the comparisons are rational.
"""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
from typing import Iterator, Sequence


type Q = int | Fraction


@dataclass(frozen=True, slots=True)
class Faces:
    """Supports in directions +real, -real, +imag, -imag.

    Lower bounds on supports can cross and need not describe a valid box.
    """

    right: Q
    left: Q
    top: Q
    bottom: Q

    def __add__(self, other: "Faces") -> "Faces":
        return Faces(
            self.right + other.right,
            self.left + other.left,
            self.top + other.top,
            self.bottom + other.bottom,
        )

    def __sub__(self, other: "Faces") -> "Faces":
        """Face movements, not interval subtraction."""
        return Faces(
            self.right - other.right,
            self.left - other.left,
            self.top - other.top,
            self.bottom - other.bottom,
        )

    def __neg__(self) -> "Faces":
        """Supports of the reflected rectangle."""
        return Faces(self.left, self.right, self.bottom, self.top)

    def hull(self, other: "Faces") -> "Faces":
        return Faces(
            max(self.right, other.right),
            max(self.left, other.left),
            max(self.top, other.top),
            max(self.bottom, other.bottom),
        )

    def meet(self, other: "Faces") -> "Faces":
        return Faces(
            min(self.right, other.right),
            min(self.left, other.left),
            min(self.top, other.top),
            min(self.bottom, other.bottom),
        )

    def radius_sq(self) -> Q:
        return max(self.right, self.left) ** 2 + max(self.top, self.bottom) ** 2


def box(lo: Q, hi: Q, bottom: Q = 0, top: Q = 0) -> Faces:
    if lo > hi or bottom > top:
        raise ValueError("reversed endpoints")
    if not all(isinstance(q, (int, Fraction)) for q in (lo, hi, bottom, top)):
        raise TypeError("use int or Fraction endpoints")
    return Faces(hi, -lo, top, -bottom)


def point(real: Q, imag: Q = 0) -> Faces:
    return box(real, real, imag, imag)


ZERO = point(0)
ONE = point(1)


def _scale(lo: Q, hi: Q, pos: Q, neg: Q) -> Q:
    # Monotone even for lower bounds where pos < -neg.
    return max(lo * pos if lo >= 0 else -lo * neg, hi * pos if hi >= 0 else -hi * neg)


def multiply(w: Faces, x: Faces) -> Faces:
    """The multiplier must be a rectangle. The operand may be a support bound."""
    a, b = -w.left, w.right
    c, d = -w.bottom, w.top
    r, left, t, u = x.right, x.left, x.top, x.bottom
    return Faces(
        _scale(a, b, r, left) + _scale(c, d, u, t),
        _scale(a, b, left, r) + _scale(c, d, t, u),
        _scale(a, b, t, u) + _scale(c, d, r, left),
        _scale(a, b, u, t) + _scale(c, d, left, r),
    )


type Edges = tuple[tuple[Faces, Node], ...]


@dataclass(frozen=True, eq=False, slots=True)
class Node:
    height: int
    left: Edges = ()
    right: Edges = ()

    def __post_init__(self) -> None:
        if self.height < 0:
            raise ValueError("negative height")
        for w, child in self.left + self.right:
            if self.height != child.height + 1:
                raise ValueError("edge must descend exactly one level")
            box(-w.left, w.right, -w.bottom, w.top)


LEAF = Node(0)
type Layers = tuple[tuple[Node, ...], ...]
type Prefix = tuple[int, ...]
type Groups = tuple[tuple[int, ...], ...]
type Targets = dict[Node, tuple[Faces, Faces]]


def layers(root: Node) -> Layers:
    """Reachable nodes in first-visit order, indexed by height."""
    result = [(root,)]
    for _ in range(root.height):
        children = dict.fromkeys(
            child for node in result[-1] for _, child in node.left + node.right
        )
        result.append(tuple(children))
    return tuple(reversed(result))


def _sides(node: Node, prefix: Prefix, n: int) -> tuple[Edges, ...]:
    depth = n - node.height
    if depth < len(prefix):
        return (node.right if prefix[depth] else node.left,)
    return node.left, node.right


def _sum(edges: Edges, values: dict[Node, Faces]) -> Faces:
    result = ZERO
    for weight, child in edges:
        result += multiply(weight, values[child])
    return result


def _profile(graph: Layers, prefix: Prefix) -> tuple[dict[Node, Faces], dict[Node, Faces]]:
    """Lower and upper bounds on all four faces over words with this prefix."""
    lo = dict.fromkeys(graph[0], ONE)
    hi = lo.copy()
    for layer in graph[1:]:
        for node in layer:
            sides = _sides(node, prefix, len(graph) - 1)
            lo[node], hi[node] = _sum(sides[0], lo), _sum(sides[0], hi)
            if len(sides) == 2:
                lo[node] = lo[node].meet(_sum(sides[1], lo))
                hi[node] = hi[node].hull(_sum(sides[1], hi))
    return lo, hi


type Columns = tuple[Faces, ...]
_IDENTITY = (Faces(1, 0, 0, 0), Faces(0, 1, 0, 0), Faces(0, 0, 1, 0), Faces(0, 0, 0, 1))


def _apply(columns: Columns, movement: Faces) -> Faces:
    """Apply a nonnegative 4×4 matrix to four outward movements."""
    result = ZERO
    amounts = (movement.right, movement.left, movement.top, movement.bottom)
    for k, col in zip(amounts, columns, strict=True):
        if k:
            result += Faces(k * col.right, k * col.left, k * col.top, k * col.bottom)
    return result


def _influences(graph: Layers, height: int) -> dict[Node, Columns]:
    """Bound each cut node's influence on the root, in a single downward pass."""
    current = {graph[-1][0]: _IDENTITY}
    for h in range(len(graph) - 1, height, -1):
        left = dict.fromkeys(graph[h - 1], (ZERO,) * 4)
        right = left.copy()
        for parent, matrix in current.items():
            for dest, edges in ((left, parent.left), (right, parent.right)):
                for weight, child in edges:
                    dest[child] = tuple(
                        col + _apply(matrix, multiply(weight, direction))
                        for col, direction in zip(dest[child], _IDENTITY, strict=True)
                    )
        current = {
            v: tuple(x.hull(y) for x, y in zip(left[v], right[v], strict=True)) for v in left
        }
    return current


def pair_bounds(root: Node, height: int, *, by_side: bool = False) -> Iterator[tuple[Q, Groups]]:
    """Yield (squared upper bound on root widening, pair) in cut order.

    Two graph passes followed by constant arithmetic per pair. Use min on
    the iterator for a streaming selection without storing all candidates.
    """
    if not 0 < height < root.height:
        raise ValueError("choose a positive height below the root")
    graph = layers(root)
    cut = graph[height]
    lo, hi = _profile(graph, ())
    influence = _influences(graph, height)
    lower = {v: (_sum(v.left, lo), _sum(v.right, lo)) for v in cut}
    upper = {v: (_sum(v.left, hi), _sum(v.right, hi)) if by_side else (hi[v], hi[v]) for v in cut}
    for i, j in combinations(range(len(cut)), 2):
        a, b = cut[i], cut[j]
        worst: Q = 0
        for side in (0, 1):
            target = upper[a][side].hull(upper[b][side])
            da = _apply(influence[a], target - lower[a][side])
            db = _apply(influence[b], target - lower[b][side])
            worst = max(worst, (da + db).radius_sq())
        yield worst, ((i, j),)


def _replacements(graph: Layers, height: int, groups: Groups, by_side: bool) -> Targets:
    if height <= 0 or height >= len(graph) - 1:
        raise ValueError("choose a positive height below the root")
    _, rho = _profile(graph, ())
    cut = graph[height]
    replacements: Targets = {}
    for group in groups:
        if len(group) < 2 or any(i < 0 or i >= len(cut) for i in group):
            raise ValueError("each group needs at least two valid indices")
        first = cut[group[0]]
        left, right = _sum(first.left, rho), _sum(first.right, rho)
        for i in group[1:]:
            left = left.hull(_sum(cut[i].left, rho))
            right = right.hull(_sum(cut[i].right, rho))
        if not by_side:
            left = right = left.hull(right)
        for i in group:
            if cut[i] in replacements:
                raise ValueError("groups must be disjoint")
            replacements[cut[i]] = left, right
    return replacements


def apply_groups(root: Node, height: int, groups: Groups, *, by_side: bool = False) -> Node:
    """Return a new DAG, redirecting every incoming edge of every group member."""
    graph = layers(root)
    targets = _replacements(graph, height, groups, by_side)
    cut = graph[height]
    new = {v: v for v in cut}
    for group in groups:
        left, right = targets[cut[group[0]]]
        shared = Node(height)
        if left != ZERO or right != ZERO:
            tail = LEAF
            for h in range(1, height):
                tail = Node(h, ((ONE, tail),), ((ONE, tail),))
            shared = Node(
                height,
                ((left, tail),) if left != ZERO else (),
                ((right, tail),) if right != ZERO else (),
            )
        for i in group:
            new[cut[i]] = shared

    def redirect(edges: Edges) -> Edges:
        return tuple((w, new[v]) for w, v in edges)

    for layer in graph[height + 1 :]:
        for node in layer:
            new[node] = Node(node.height, redirect(node.left), redirect(node.right))
    return new[root]


def _upper(
    graph: Layers, height: int, targets: Targets, prefix: Prefix, reference: Layers | None
) -> Q:
    """Upper bound over a prefix cylinder. Exact for a full word."""
    n = len(graph) - 1
    lo, hi = _profile(graph, prefix)
    delta: dict[Node, Faces] = {}
    for v in graph[height]:
        if v not in targets:
            delta[v] = ZERO
            continue
        depth = n - height
        bits = (prefix[depth],) if depth < len(prefix) else (0, 1)
        hi[v] = targets[v][bits[0]]
        delta[v] = ZERO
        for b in bits:
            new = targets[v][b]
            hi[v] = hi[v].hull(new)
            delta[v] = delta[v].hull(new - _sum(v.right if b else v.left, lo))
    for layer in graph[height + 1 :]:
        for v in layer:
            # Keep each bit synchronized across both operands. Intersect
            # propagated bounds with independent new-upper minus old-lower.
            for k, edges in enumerate(_sides(v, prefix, n)):
                high = _sum(edges, hi)
                change = _sum(edges, delta).meet(high - _sum(edges, lo))
                hi[v] = high if k == 0 else hi[v].hull(high)
                delta[v] = change if k == 0 else delta[v].hull(change)
    root = graph[-1][0]
    if reference is None:
        return delta[root].radius_sq()
    _, ref = _profile(reference, prefix)
    return (hi[root] + -ref[reference[-1][0]]).radius_sq()


@dataclass(frozen=True, slots=True)
class Score:
    """Bounds on squared error. The witness attains the lower bound."""

    groups: Groups
    lower_sq: Q
    upper_sq: Q
    witness: Prefix
    splits: int


def _score(
    graph: Layers,
    height: int,
    groups: Groups,
    max_splits: int | None,
    reference: Layers | None,
    by_side: bool,
) -> Score:
    targets = _replacements(graph, height, groups, by_side)

    def upper(prefix: Prefix) -> Q:
        return _upper(graph, height, targets, prefix, reference)

    # Each new right child introduces one witness. Its sibling inherits
    # the parent's all-zero completion, so it needs no new evaluation.
    n = len(graph) - 1
    witness = (0,) * n
    lower = upper(witness)
    frontier: list[tuple[Q, Prefix]] = [(-upper(()), ())]
    splits = 0
    while frontier and -frontier[0][0] > lower and (max_splits is None or splits < max_splits):
        _, prefix = heappop(frontier)
        splits += 1
        word = prefix + (1,) + (0,) * (n - len(prefix) - 1)
        value = upper(word)
        if value > lower:
            lower, witness = value, word
        if len(prefix) + 1 < n:
            for child in (prefix + (0,), prefix + (1,)):
                bound = upper(child)
                if bound > lower:
                    heappush(frontier, (-bound, child))
    best = max(lower, -frontier[0][0]) if frontier else lower
    return Score(groups, lower, best, witness, splits)


def _partitions(count: int, width: int) -> Iterator[Groups]:
    """Unlabelled partitions, omitting singleton blocks from each result."""
    if width == count - 1:
        for pair in combinations(range(count), 2):
            yield (pair,)
        return
    blocks: list[list[int]] = []

    def extend(i: int) -> Iterator[Groups]:
        if i == count:
            yield tuple(tuple(group) for group in blocks if len(group) > 1)
            return
        if len(blocks) + count - i > width:
            for group in blocks:
                group.append(i)
                yield from extend(i + 1)
                group.pop()
        if len(blocks) < width:
            blocks.append([i])
            yield from extend(i + 1)
            blocks.pop()

    yield from extend(0)


def _inputs(
    root: Node, height: int, max_splits: int | None, reference: Node | None
) -> tuple[Layers, Layers | None]:
    if not 0 < height < root.height:
        raise ValueError("choose a positive height below the root")
    if max_splits is not None and max_splits < 0:
        raise ValueError("negative split budget")
    if reference is not None and reference.height != root.height:
        raise ValueError("reference height must match")
    return layers(root), None if reference is None else layers(reference)


def score(
    root: Node,
    height: int,
    groups: Groups,
    *,
    max_splits: int | None = 0,
    reference: Node | None = None,
    by_side: bool = False,
) -> Score:
    """Score only the supplied groups, using the same options as rank."""
    graph, ref = _inputs(root, height, max_splits, reference)
    return _score(graph, height, groups, max_splits, ref, by_side)


def rank(
    root: Node,
    height: int,
    *,
    width: int | None = None,
    max_splits: int | None = 0,
    reference: Node | None = None,
    by_side: bool = False,
) -> list[Score]:
    """Rank all pairs, or partitions to a specified width at a single cut.

    By default bound directed Hausdorff change. With a reference DAG, bound
    the farthest distance to any reference value at the same word. A point
    reference gives E. Set max_splits=None for exact, potentially exponential
    search. Set by_side for a distinct replacement box on each side.
    Indices in groups refer to layers(root)[height].
    """
    graph, ref = _inputs(root, height, max_splits, reference)
    count = len(graph[height])
    width = count - 1 if width is None else width
    if not 1 <= width < count:
        raise ValueError("width must be positive and smaller than the current width")
    return sorted(
        (
            _score(graph, height, groups, max_splits, ref, by_side)
            for groups in _partitions(count, width)
        ),
        key=lambda s: (s.upper_sq, s.groups),
    )


def final_error_sq(
    reference: Node, result: Node, matrix: Sequence[Sequence[Faces]], *, widening: bool = False
) -> Q:
    """Exact farthest distance after one dense point matrix (possibly fused).

    Uses the Cartesian hull of the image of the product of amplitude boxes.
    Rows are output coordinates, columns are input words in binary order.
    A singleton reference DAG gives E². With widening=True, require nested
    inputs and return the squared directed Hausdorff change of the output
    boxes instead. Intended only for small states.
    """
    n = result.height
    if reference.height != n or len(matrix) != 2**n or any(len(row) != 2**n for row in matrix):
        raise ValueError("matrix and graphs must have matching dimensions")
    old, new = layers(reference), layers(result)
    errors: list[Faces] = []
    for x in product((0, 1), repeat=n):
        a = _profile(old, x)[1][reference]
        b = _profile(new, x)[1][result]
        if widening and a.hull(b) != b:
            raise ValueError("widening requires nested boxes")
        errors.append(b - a if widening else b + -a)
    worst: Q = 0
    for row in matrix:
        image = ZERO
        for weight, error in zip(row, errors, strict=True):
            coefficient = point(weight.right, weight.top)
            if weight != coefficient:
                raise ValueError("matrix entries must be points")
            image += multiply(coefficient, error)
        worst = max(worst, image.radius_sq())
    return worst

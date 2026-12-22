"""Exact small-instance oracles for global AAQDD compression.

See doc/COMPRESSION.md. The zero-error width construction and cut lower bound
allow unrestricted coefficients. The Pareto search is exact for a specified
finite palette of edge boxes and per-side occurrence bound.
"""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

type Rational = int | Fraction
type Shape = tuple[int, ...]


@dataclass(frozen=True, order=True, slots=True)
class Box:
    """Closed Cartesian rectangle, represented by rational endpoints."""

    lo: Rational
    hi: Rational
    imag_lo: Rational = 0
    imag_hi: Rational = 0

    def __post_init__(self) -> None:
        for x in (self.lo, self.hi, self.imag_lo, self.imag_hi):
            if not isinstance(x, int | Fraction):
                raise TypeError("use integers or Fraction for exact arithmetic")
        if self.lo > self.hi or self.imag_lo > self.imag_hi:
            raise ValueError("reversed endpoints")

    def __add__(self, b: "Box") -> "Box":
        return Box(
            self.lo + b.lo, self.hi + b.hi, self.imag_lo + b.imag_lo, self.imag_hi + b.imag_hi
        )

    def __mul__(self, b: "Box") -> "Box":
        """Natural interval extension of Cartesian complex multiplication."""
        x, y = (self.lo, self.hi), (self.imag_lo, self.imag_hi)
        u, v = (b.lo, b.hi), (b.imag_lo, b.imag_hi)
        xu, yv, xv, yu = (
            [a * c for a in s for c in t] for s, t in ((x, u), (y, v), (x, v), (y, u))
        )
        return Box(min(xu) - max(yv), max(xu) - min(yv), min(xv) + min(yu), max(xv) + max(yu))


def point(real: Rational, imag: Rational = 0) -> Box:
    return Box(real, real, imag, imag)


ZERO, ONE = point(0), point(1)

type Table = tuple[Box, ...]
type Dictionary = tuple[Table, ...]
type Side = tuple[tuple[Box, int], ...]
type Row = tuple[Side, Side]
type Layer = tuple[Row, ...]
type Diagram = tuple[Layer, ...]


def _qubits(target: Table) -> int:
    n = len(target).bit_length() - 1
    if n < 1 or len(target) != 1 << n:
        raise ValueError("the target length must be a power of two, at least two")
    return n


def _check_caps(caps: Shape, n: int) -> None:
    if len(caps) != n or any(not isinstance(c, int) or c < 0 for c in caps):
        raise ValueError("give one nonnegative integer cap per layer, including the root")


def _tables(diagram: Diagram) -> list[Dictionary]:
    if not diagram or len(diagram[0]) != 1:
        raise ValueError("a diagram must have a single root")
    tables: list[Dictionary] = [((ONE,),)]
    for height, layer in enumerate(reversed(diagram)):
        children = tables[-1]
        rows: list[Table] = []
        for left, right in layer:
            values: list[Box] = []
            for side in (left, right):
                if any(j < 0 or j >= len(children) for _, j in side):
                    raise ValueError("missing child")
                for x in range(1 << height):
                    values.append(sum((w * children[j][x] for w, j in side), start=ZERO))
            rows.append(tuple(values))
        tables.append(tuple(rows))
    tables.reverse()
    return tables


def evaluate(diagram: Diagram) -> Table:
    """Replay an explicit graph independently of the optimizer's suffix cache."""
    return _tables(diagram)[0][0]


def error_squared(target: Table, result: Table) -> Rational | None:
    """Worst squared distance, or None on failed containment.

    For a non-singleton target, protect every point of the input enclosure.
    """
    worst: Rational = 0
    for a, b in zip(target, result, strict=True):
        if not (
            b.lo <= a.lo and a.hi <= b.hi and b.imag_lo <= a.imag_lo and a.imag_hi <= b.imag_hi
        ):
            return None
        dx = max(a.hi - b.lo, b.hi - a.lo)
        dy = max(a.imag_hi - b.imag_lo, b.imag_hi - a.imag_lo)
        worst = max(worst, dx * dx + dy * dy)
    return worst


@dataclass(frozen=True, slots=True)
class Solution:
    diagram: Diagram
    error_squared: Rational

    @property
    def shape(self) -> Shape:
        return tuple(map(len, self.diagram))

    @property
    def edges(self) -> int:
        return sum(len(side) for layer in self.diagram for row in layer for side in row)


def _require_points(target: Table) -> None:
    if any(x.lo != x.hi or x.imag_lo != x.imag_hi for x in target):
        raise ValueError("cut rank computations require point amplitudes")


def _inverse(z: Box) -> Box:
    scale = Fraction(1, z.lo**2 + z.imag_lo**2)
    return point(z.lo * scale, -z.imag_lo * scale)


def _rref(rows: Dictionary) -> tuple[Dictionary, tuple[int, ...]]:
    """Reduced row echelon basis and pivot columns over the Gaussian rationals."""
    matrix = list(rows)
    pivots: list[int] = []
    for col in range(len(rows[0]) if rows else 0):
        i = len(pivots)
        pivot = next((k for k in range(i, len(matrix)) if matrix[k][col] != ZERO), None)
        if pivot is None:
            continue
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        scale = _inverse(matrix[i][col])
        matrix[i] = tuple(scale * x for x in matrix[i])
        for k, row in enumerate(matrix):
            if k != i and row[col] != ZERO:
                factor = point(-row[col].lo, -row[col].imag_lo)
                matrix[k] = tuple(a + factor * b for a, b in zip(row, matrix[i], strict=True))
        pivots.append(col)
        if len(pivots) == len(matrix):
            break
    return tuple(matrix[: len(pivots)]), tuple(pivots)


def _thin_side(side: Side, children: Dictionary) -> Side:
    """Eliminate dependent columns of endpoint contributions by positive scaling."""
    if not side:
        return ()
    if children == ((ONE,),):
        total = sum((w for w, _ in side), start=ZERO)
        return () if total == ZERO else ((total, 0),)

    def endpoints(w: Box, j: int) -> Table:
        terms = (w * value for value in children[j])
        return tuple(point(x) for t in terms for x in (t.lo, t.hi, t.imag_lo, t.imag_hi))

    while side:
        columns = [endpoints(w, j) for w, j in side]
        basis, pivots = _rref(tuple(zip(*columns, strict=True)))
        if len(pivots) == len(side):
            break
        # Set the first free variable to one in a homogeneous linear system.
        free = next(i for i in range(len(side)) if i not in pivots)
        dependency: list[Rational] = [0] * len(side)
        dependency[free] = 1
        for row, i in zip(basis, pivots, strict=True):
            dependency[i] = -row[free].lo
        largest = max(dependency)
        side = tuple(
            (point(1 - Fraction(d, largest)) * w, j)
            for d, (w, j) in zip(dependency, side, strict=True)
            if d != largest
        )
    return side


def sparsify(diagram: Diagram) -> Diagram:
    """Preserve the complete box table with at most 4m edges per side of length m.

    Rescaled coefficients may leave the original palette. This is a lossless
    bound on the search space, with no claim of optimal edge count.
    """
    tables = _tables(diagram)
    live = [0]
    result: list[Layer] = []
    for layer, children in zip(diagram, tables[1:], strict=True):
        rows = [
            (_thin_side(layer[i][0], children), _thin_side(layer[i][1], children)) for i in live
        ]
        live = sorted({j for row in rows for side in row for _, j in side})
        remap = {j: k for k, j in enumerate(live)}

        def compact(side: Side) -> Side:
            return tuple((w, remap[j]) for w, j in side)

        result.append(tuple((compact(a), compact(b)) for a, b in rows))
    return tuple(result)


def exact_widths(target: Table) -> Solution:
    """Simultaneously attain all minimum widths at zero error, without a palette."""
    n = _qubits(target)
    _require_points(target)
    parents = (target,)
    diagram: list[Layer] = []
    for depth in range(n):
        half = 1 << (n - depth - 1)
        rows = tuple(side for v in parents for side in (v[:half], v[half:]))
        parents, pivots = _rref(rows)
        sides = [tuple((row[p], j) for j, p in enumerate(pivots) if row[p] != ZERO) for row in rows]
        diagram.append(tuple(zip(sides[::2], sides[1::2], strict=True)))
    return Solution(tuple(diagram), 0)


def residual_enclosure(target: Table, nominal: Table) -> Solution:
    """Correct a point approximation with at most one extra node per internal cut."""
    n = _qubits(target)
    if len(nominal) != len(target):
        raise ValueError("the approximation and target lengths differ")
    base = exact_widths(nominal)
    if nominal == target:
        return base

    residual = tuple(x + point(-v.lo, -v.imag_lo) for x, v in zip(target, nominal, strict=True))
    layers = list(base.diagram)
    child = 0  # terminal
    for depth in reversed(range(1, n)):
        edge = ((ONE, child),)
        child = len(layers[depth])
        layers[depth] += ((edge, edge),)

    def correct(side: Side, values: Table) -> Side:
        hull = Box(
            min(z.lo for z in values),
            max(z.hi for z in values),
            min(z.imag_lo for z in values),
            max(z.imag_hi for z in values),
        )
        return side if hull == ZERO else side + ((hull, child),)

    half = len(target) // 2
    left, right = layers[0][0]
    layers[0] = ((correct(left, residual[:half]), correct(right, residual[half:])),)
    graph = tuple(layers)
    error = error_squared(target, evaluate(graph))
    assert error is not None
    return Solution(graph, error)


def _minor_bound(rows: Dictionary, cols: tuple[int, ...]) -> Fraction:
    """Lower bound on distance to column dependence in the max-entry norm."""
    size = len(cols)
    _, indices = _rref(tuple(tuple(row[j] for row in rows) for j in cols))
    augmented = tuple(
        tuple(rows[i][j] for j in cols) + tuple(ONE if k == j else ZERO for j in range(size))
        for k, i in enumerate(indices)
    )
    reduced, _ = _rref(augmented)
    norm = max(sum(abs(z.lo) + abs(z.imag_lo) for z in row[size:]) for row in reduced)
    return Fraction(1, size * norm)


def cut_lower_bound(target: Table, caps: Shape) -> Fraction:
    """A rational lower bound on E via one nonsingular minor at each violated cut."""
    n = _qubits(target)
    _require_points(target)
    _check_caps(caps, n)
    bound = Fraction(0)
    for depth in range(1, n):
        size = caps[depth] + 1
        length = 1 << (n - depth)
        if size > min(length, 1 << depth):
            continue
        rows = tuple(target[i : i + length] for i in range(0, len(target), length))
        _, cols = _rref(rows)
        if size > len(cols):
            continue
        bound = max(bound, _minor_bound(rows, cols[:size]))
    # Edge midpoints stay 2^-n of each output span away from either endpoint.
    return bound * Fraction(1 << n, (1 << n) - 1)


def _check_epsilon(epsilon: Rational) -> None:
    if not isinstance(epsilon, int | Fraction) or epsilon < 0:
        raise ValueError("epsilon must be a nonnegative integer or Fraction")


def resource_lower_bounds(target: Table, epsilon: Rational) -> tuple[Shape, int]:
    """Necessary widths and total edges for any sound graph with E <= epsilon."""
    n = _qubits(target)
    _require_points(target)
    _check_epsilon(epsilon)
    distance = epsilon * Fraction((1 << n) - 1, 1 << n)

    def required(rows: Dictionary) -> int:
        _, cols = _rref(rows)
        if distance == 0:
            return len(cols)
        for k in range(len(cols), 1, -1):
            if distance < _minor_bound(rows, cols[:k]):
                return k
        # A nonzero amplitude needs a path even at arbitrarily high tolerance.
        return int(bool(cols))

    shape = [1]
    edges = 0
    for depth in range(n):
        length = 1 << (n - depth)
        rows = tuple(target[i : i + length] for i in range(0, len(target), length))
        if depth:
            shape.append(required(rows))
        half = length // 2
        edges += required(tuple(row[:half] for row in rows))
        edges += required(tuple(row[half:] for row in rows))
    return tuple(shape), edges


def _fits(shape: Shape, caps: Shape) -> bool:
    if len(shape) != len(caps):
        raise ValueError("the cap vector must match the number of layers")
    return all(a <= b for a, b in zip(shape, caps, strict=True))


def _dominates(a: Solution, b: Solution) -> bool:
    return a.error_squared <= b.error_squared and _fits(a.shape, b.shape) and a.edges <= b.edges


def _insert(front: list[Solution], new: Solution) -> None:
    """One deterministic witness per nondominated resource/error tuple."""
    if any(_dominates(old, new) for old in front):
        return
    front[:] = [old for old in front if not _dominates(new, old)]
    front.append(new)


def _sides(children: Dictionary, palette: Table, fanout: int) -> dict[Table, Side]:
    """Shortest additive edge list for each attainable side, allowing repeats."""
    terms = [
        (tuple(w * x for x in child), (w, j)) for j, child in enumerate(children) for w in palette
    ]
    zero = (ZERO,) * len(children[0])
    seen: dict[Table, Side] = {zero: ()}
    current = [zero]
    for _ in range(fanout):
        following: list[Table] = []
        for v in current:
            for term, edge in terms:
                total = tuple(x + y for x, y in zip(v, term, strict=True))
                if total not in seen:
                    seen[total] = seen[v] + (edge,)
                    following.append(total)
        if not following:
            break
        current = following
    return seen


def _matching(target: Table, sides: dict[Table, Side]) -> list[tuple[Rational, Side]]:
    """Every extra occurrence at the root must strictly improve this side."""
    choices: list[tuple[Rational, Side]] = []
    # _sides inserts in order of increasing length.
    for values, side in sides.items():
        error = error_squared(target, values)
        if error is None or (choices and choices[-1][0] <= error):
            continue
        if choices and len(choices[-1][1]) == len(side):
            choices.pop()
        choices.append((error, side))
        if error == 0:
            break
    return choices


def frontier(
    target: Table, palette: Iterable[Box], fanout: int, caps: Shape | None = None
) -> list[Solution]:
    """Enumerate the complete nondominated (shape, edge count, E²) frontier.

    The single root counts, the terminal does not. Fanout counts occurrences
    separately on each side. Optional caps prune the search before enumeration.
    This is exhaustive and intended for tiny instances.
    """
    n = _qubits(target)
    if not isinstance(fanout, int) or fanout < 0:
        raise ValueError("fanout must be a nonnegative integer")
    if caps is not None:
        _check_caps(caps, n)
    widths: list[int] = []
    for depth in range(n):
        reachable = 2 * fanout * widths[-1] if depth else 1
        widths.append(reachable if caps is None else min(reachable, caps[depth]))
    if widths[0] == 0:
        return []
    if all(x == ZERO for x in target):
        return [Solution(((((), ()),),) + ((),) * (n - 1), 0)]
    if 0 in widths:
        return []

    weights = tuple(sorted(set(palette) - {ZERO}))
    # Keys are ordered dictionaries of distinct nonzero suffix tables. Each
    # value preserves the entire resource frontier for producing them jointly.
    states: dict[Dictionary, list[Solution]] = {((ONE,),): [Solution((), 0)]}
    half = len(target) // 2
    for depth in reversed(range(1, n)):
        width = widths[depth]
        following: dict[Dictionary, list[Solution]] = {}
        for children, tails in states.items():
            sides = _sides(children, weights, fanout)
            rows = {a + b: (s, t) for a, s in sides.items() for b, t in sides.items() if s or t}
            if depth == 1 and fanout == 1:
                # With just one term, each live child must cover a full half
                # of the target under some root weight.
                rows = {
                    v: row
                    for v, row in rows.items()
                    if any(
                        error_squared(part, tuple(w * x for x in v)) is not None
                        for w in weights
                        for part in (target[:half], target[half:])
                    )
                }
            ordered = sorted(rows)
            for size in range(1, min(len(rows), width) + 1):
                for vectors in combinations(ordered, size):
                    layer = tuple(rows[v] for v in vectors)
                    options = following.setdefault(vectors, [])
                    for tail in tails:
                        _insert(options, Solution((layer,) + tail.diagram, 0))
        states = following

    result: list[Solution] = []
    needed = sum(any(x != ZERO for x in part) for part in (target[:half], target[half:]))
    for children, tails in states.items():
        # A Pareto witness uses every child. Even a perfect completion needs
        # one edge per child and one per nonzero half of the target.
        at_least = max(needed, len(children))
        if all(
            any(
                old.error_squared == 0
                and _fits(old.shape, (1,) + tail.shape)
                and old.edges <= tail.edges + at_least
                for old in result
            )
            for tail in tails
        ):
            continue
        sides = _sides(children, weights, fanout)
        left = _matching(target[:half], sides)
        right = _matching(target[half:], sides)
        for (x, a), (y, b), tail in product(left, right, tails):
            _insert(result, Solution((((a, b),),) + tail.diagram, max(x, y)))
    return sorted(result, key=lambda s: (s.shape, s.edges, s.error_squared))


def _cost(s: Solution, node_cost: int, edge_cost: int) -> tuple[int, int, int]:
    nodes = sum(s.shape)
    return (node_cost * nodes + edge_cost * s.edges, s.edges, nodes)


def _check_cost(node_cost: int, edge_cost: int) -> None:
    if (
        any(not isinstance(c, int) or c < 0 for c in (node_cost, edge_cost))
        or node_cost + edge_cost == 0
    ):
        raise ValueError("cost weights must be nonnegative integers and not both zero")


def minimum_size(
    front: Iterable[Solution], epsilon: Rational, *, node_cost: int = 0, edge_cost: int = 1
) -> Solution | None:
    """Minimize a structural cost at bounded E. Default cost counts edges."""
    _check_cost(node_cost, edge_cost)
    _check_epsilon(epsilon)
    return min(
        (s for s in front if s.error_squared <= epsilon**2),
        key=lambda s: (_cost(s, node_cost, edge_cost), s.error_squared, s.shape),
        default=None,
    )


def minimum_error(
    front: Iterable[Solution], caps: Shape, *, node_cost: int = 0, edge_cost: int = 1
) -> Solution | None:
    """Minimize E subject to simultaneous layer caps, then break ties by size."""
    _check_cost(node_cost, edge_cost)
    _check_caps(caps, len(caps))
    return min(
        (s for s in front if _fits(s.shape, caps)),
        key=lambda s: (s.error_squared, _cost(s, node_cost, edge_cost), s.shape),
        default=None,
    )

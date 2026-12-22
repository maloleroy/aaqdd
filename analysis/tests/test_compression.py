from fractions import Fraction
from itertools import product
import unittest

import numpy as np

from compression import (
    Box,
    ONE,
    ZERO,
    Rational,
    Shape,
    Side,
    Solution,
    Table,
    cut_lower_bound,
    error_squared,
    evaluate,
    exact_widths,
    frontier,
    minimum_error,
    minimum_size,
    point,
    residual_enclosure,
    resource_lower_bounds,
    sparsify,
)

type Metrics = tuple[Shape, int, Rational]


def metrics(s: Solution) -> Metrics:
    return (s.shape, s.edges, s.error_squared)


def brute_two_qubits(
    targets: list[Table], palette: Table, fanout: int, width: int
) -> list[set[Metrics]]:
    """All labelled DAGs, retaining duplicate nodes, repeated edges and dead rows."""

    def sides(children: int) -> list[Side]:
        edges = tuple(product(palette, range(children)))
        return [s for i in range(fanout + 1) for s in product(edges, repeat=i)]

    scores: list[set[Metrics]] = [set() for _ in targets]
    for size in range(width + 1):
        for layer in product(product(sides(1), repeat=2), repeat=size):
            for root in product(sides(size), repeat=2):
                graph = ((root,), layer)
                result = evaluate(graph)
                for target, score in zip(targets, scores, strict=True):
                    e = error_squared(target, result)
                    if e is not None:
                        score.add(metrics(Solution(graph, e)))

    def better(a: Metrics, b: Metrics) -> bool:
        return a != b and a[0][1] <= b[0][1] and a[1] <= b[1] and a[2] <= b[2]

    return [{b for b in score if not any(better(a, b) for a in score)} for score in scores]


class GlobalCompressionTest(unittest.TestCase):
    def assert_replay(self, target: Table, s: Solution) -> None:
        self.assertEqual(error_squared(target, evaluate(s.diagram)), s.error_squared)
        live = {0}
        for layer in s.diagram:
            self.assertEqual(live, set(range(len(layer))))
            live = {j for row in layer for side in row for _, j in side}

    def test_exact_widths(self):
        zero = (ZERO,) * 8
        imaginary = point(0, Fraction(2, 3))
        cases = [
            (zero, (1, 0, 0)),
            ((ONE, imaginary, imaginary, imaginary * imaginary), (1, 1)),
            ((ONE, ZERO, ZERO, imaginary), (1, 2)),
            (tuple(map(point, (1, 0, 0, 1, 1, 1, 0, 0))), (1, 2, 2)),
            (
                tuple(point(int(i == j), int(i == j)) for i in range(4) for j in range(4)),
                (1, 2, 4, 2),
            ),
        ]
        for target, expected in cases:
            s = exact_widths(target)
            self.assertEqual(s.shape, expected)
            self.assert_replay(target, s)
            self.assertEqual(cut_lower_bound(target, expected), 0)
            for i, size in enumerate(expected[1:], 1):
                if size:
                    caps = expected[:i] + (size - 1,) + expected[i + 1 :]
                    self.assertGreater(cut_lower_bound(target, caps), 0)

    def test_complex_error_and_containment(self):
        center = point(1, -2)
        box = Box(-3, 2, -3, 1)
        self.assertEqual(error_squared((center,), (box,)), 25)
        self.assertEqual(error_squared((box,), (box,)), 41)
        self.assertIsNone(error_squared((box,), (center,)))
        self.assertEqual(Box(-1, 2, 3, 4) * Box(1, 3, -2, 0), Box(-3, 14, -1, 14))
        signed = ((ONE, 0), (point(-1), 0))
        bottom = (((Box(-1, 1), 0),), ())
        self.assertEqual(evaluate((((signed, ()),), (bottom,))), (Box(-2, 2), ZERO, ZERO, ZERO))

    def test_unrestricted_bounds(self):
        target = (ONE, ZERO, ZERO, ONE)
        self.assertEqual(cut_lower_bound(target, (1, 1)), Fraction(2, 3))
        self.assertEqual(resource_lower_bounds(target, Fraction(3, 5)), ((1, 2), 4))
        self.assertEqual(resource_lower_bounds(target, Fraction(2, 3)), ((1, 1), 4))
        self.assertEqual(resource_lower_bounds((ZERO,) * 8, 1), ((1, 0, 0), 0))
        baseline = residual_enclosure(target, (ZERO,) * 4)
        self.assertEqual(metrics(baseline), ((1, 1), 4, 1))
        self.assert_replay(target, baseline)
        for n in (1, 2, 3):
            nominal = (point(1, 2),) * (1 << n)
            target = nominal[:-1] + (point(Fraction(3, 2), 3),)
            lifted = residual_enclosure(target, nominal)
            self.assertEqual(lifted.shape, (1,) + (2,) * (n - 1))
            self.assertEqual(lifted.error_squared, 0 if n == 1 else Fraction(5, 4))
            self.assert_replay(target, lifted)

    def test_lossless_sparsification(self):
        signed = ((ONE, 0), (point(-1), 0))
        bottom = (((Box(-1, 1), 0),), ())
        original = (((signed, ()),), (bottom, bottom))
        reduced = sparsify(original)
        self.assertEqual(evaluate(original), evaluate(reduced))
        self.assertEqual(metrics(Solution(reduced, 0)), ((1, 1), 2, 0))
        self.assertEqual(reduced[0][0][0], ((point(2), 0),))

        weights = (Box(-2, 1, 3, 5), Box(0, 3, -1, 4), point(0, 1), point(Fraction(-5, 3)))
        leaves = tuple((((w, 0), (ONE, 0)), ((v, 0),)) for w, v in zip(weights, reversed(weights)))
        dense = tuple(product(weights, range(len(leaves))))
        graph = (((dense, tuple(reversed(dense))),), leaves)
        result = sparsify(graph)
        self.assertEqual(evaluate(graph), evaluate(result))
        self.assertTrue(all(len(side) <= 8 for side in result[0][0]))
        self.assertTrue(all(len(side) <= 1 for row in result[1] for side in row))
        self.assertEqual(sparsify(result), result)
        self.assertEqual(sparsify((((signed, ()),),)), ((((), ()),),))

    def test_exhaustive_labelled_graphs(self):
        targets = [
            (ZERO,) * 4,
            (ONE, ZERO, ZERO, ONE),
            (point(2), ONE, ONE, ONE),
            (ONE,) * 4,
            (Box(0, 1), ZERO, ZERO, ONE),
            (point(-1), ONE, ONE, point(-1)),
            (point(0, 1),) * 4,
        ]
        for palette, f, cap in [
            ((Box(1, 2),), 2, 2),
            ((ONE, Box(0, 1)), 1, 2),
            ((point(0, 1), Box(-1, 1)), 2, 1),
        ]:
            expected = brute_two_qubits(targets, palette, f, cap)
            for v, scores in zip(targets, expected, strict=True):
                found = frontier(v, palette, f, (1, cap))
                self.assertEqual(set(map(metrics, found)), scores)
                for s in found:
                    self.assert_replay(v, s)

    def test_additive_fanout(self):
        target = tuple(map(point, (0, 0, 1, 1, 0, 1, 1, 0)))
        self.assertEqual(metrics(exact_widths(target)), ((1, 2, 2), 9, 0))
        self.assertEqual(resource_lower_bounds(target, 0), ((1, 2, 2), 7))
        self.assertEqual(resource_lower_bounds(target, Fraction(1, 4)), ((1, 2, 2), 7))
        self.assertEqual(resource_lower_bounds(target, 1), ((1, 1, 1), 6))
        self.assertEqual(frontier(target, (ONE,), 1, (1, 2, 2)), [])
        (s,) = frontier(target, (ONE,), 2, (1, 2, 2))
        self.assertEqual(metrics(s), ((1, 2, 2), 8, 0))
        self.assert_replay(target, s)
        (repeated,) = frontier((point(2), ZERO), (ONE,), 2)
        self.assertEqual(repeated.diagram[0][0][0], ((ONE, 0), (ONE, 0)))

    def test_shape_and_error_queries(self):
        target = tuple(map(point, (5, 3, 13, 24, 18, 19, 18, 19)))
        palette = (Box(1, 2),)
        front = frontier(target, palette, 2, (1, 2, 2))
        self.assertEqual(
            list(map(metrics, front)),
            [
                ((1, 1, 1), 10, 46**2),
                ((1, 1, 2), 11, 29**2),
                ((1, 1, 2), 12, 21**2),
                ((1, 2, 1), 11, 20**2),
                ((1, 2, 2), 13, 19**2),
            ],
        )
        for s in front:
            self.assert_replay(target, s)
            self.assertGreaterEqual(s.error_squared, cut_lower_bound(target, s.shape) ** 2)
        self.assertIsNone(minimum_size(front, Fraction(189, 10)))
        self.assertEqual(minimum_size(front, 19), front[4])
        self.assertEqual(minimum_size(front, 21), front[3])
        self.assertEqual(minimum_size(front, 46), front[0])
        self.assertEqual(minimum_error(front, (1, 1, 2)), front[2])
        self.assertEqual(minimum_error(front, (1, 2, 1)), front[3])
        self.assertIsNone(minimum_error(front, (0, 2, 2)))

    def test_three_qubits_by_path_counts(self):
        # All 3,832,353 labelled graphs up to edge permutations. With only
        # [1,2] available, k paths for a word give [k,8k] independently of
        # how those paths share suffixes. No interval evaluator is needed.
        target = (5, 3, 13, 24, 18, 19, 18, 19)

        def layers(rows: int, columns: int) -> np.ndarray:
            sides = [x for x in product(range(3), repeat=columns) if sum(x) <= 2]
            plans = tuple(product(sides, repeat=2 * rows))
            return np.array(plans, dtype=np.int16).reshape((-1, rows, 2, columns))

        def counts(layer: np.ndarray) -> np.ndarray:
            return layer.sum(axis=(1, 2, 3))

        scores: set[tuple[int, int, int, int]] = set()
        for m, n in product([1, 2], repeat=2):
            root, middle, leaf = layers(1, m), layers(m, n), layers(n, 1)
            partial = np.einsum("arpj,bjqk->abpqk", root, middle)
            cost = counts(root)[:, None] + counts(middle)[None, :]
            for last, z in zip(leaf, counts(leaf), strict=True):
                k = np.einsum("abpqk,kth->abpqt", partial, last).reshape((*cost.shape, 8))
                ok = np.all((k <= target) & (target <= 8 * k), axis=2)
                err = np.maximum(8 * k - target, target - k).max(axis=2)
                for e in np.unique(cost[ok]):
                    scores.add((m, n, int(e + z), int(err[ok & (cost == e)].min())))
        expected = {
            (s[0], s[1], s[2], s[3] ** 2)
            for s in scores
            if not any(t != s and all(i <= j for i, j in zip(t, s, strict=True)) for t in scores)
        }
        found = frontier(tuple(map(point, target)), (Box(1, 2),), 2, (1, 2, 2))
        self.assertEqual({(*s.shape[1:], s.edges, s.error_squared) for s in found}, expected)

    def test_normalized_complex_bell(self):
        half = Fraction(1, 2)
        amplitude = point(half, half)
        target = (amplitude, ZERO, ZERO, amplitude)
        palette = (ONE, Box(0, half, 0, half), amplitude)
        front = frontier(target, palette, 1)
        self.assertEqual(front, frontier(target, reversed(palette), 1))
        self.assertEqual(list(map(metrics, front)), [((1, 1), 4, half), ((1, 2), 4, 0)])
        self.assertEqual(minimum_size(front, Fraction(3, 4), node_cost=1, edge_cost=0), front[0])
        self.assertEqual(minimum_size(front, half), front[1])
        for s in front:
            self.assert_replay(target, s)

    def test_palette_reduction_from_subset_sum(self):
        # With one digit per item, repeating an edge cannot reuse an item.
        radix = 40
        items = (2, 5, 8)
        shifts = tuple(radix**i for i in range(1, len(items) + 1))
        choices = tuple(point(s + d) for s, w in zip(shifts, items, strict=True) for d in (0, w))
        for t in (4, 7):
            target = (point(sum(shifts) + t), ZERO)
            front = frontier(target, choices, len(items))
            self.assertEqual(bool(front), t == 7)
            for s in front:
                self.assert_replay(target, s)

    def test_invalid_or_infeasible(self):
        for target in [(), (ONE,), (ONE,) * 3]:
            with self.assertRaises(ValueError):
                frontier(target, (ONE,), 1)
        with self.assertRaises(ValueError):
            frontier((ONE, ONE), (ONE,), 1, (1, 2))
        with self.assertRaises(ValueError):
            exact_widths((Box(0, 1), ONE))
        with self.assertRaises(TypeError):
            point(0.5)
        with self.assertRaises(ValueError):
            minimum_size([], -1)
        with self.assertRaises(ValueError):
            evaluate(((((), ((ONE, -1),)),),))
        self.assertEqual(frontier((ONE, ONE), (), 2), [])
        self.assertEqual(frontier((ONE, ONE), (ONE,), 0), [])
        self.assertEqual(frontier((ZERO, ZERO), (ONE,), 1, (0,)), [])


if __name__ == "__main__":
    unittest.main()

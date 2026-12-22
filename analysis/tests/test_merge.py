"""Exhaustive corner arithmetic and small witnesses for doc/MERGING.md."""

from fractions import Fraction
from itertools import product
import unittest

from merge import (
    LEAF,
    ONE,
    ZERO,
    Faces,
    Groups,
    Node,
    Prefix,
    Q,
    apply_groups,
    box,
    final_error_sq,
    layers,
    pair_bounds,
    point,
    rank,
    score,
)


def corners(x: Faces) -> list[tuple[Q, Q]]:
    return list(product((-x.left, x.right), (-x.bottom, x.top)))


def evaluate(node: Node, word: Prefix) -> Faces:
    """Deliberately unfold the graph and multiply all 16 pairs of corners."""
    if not word:
        return ONE
    result = ZERO
    for w, child in node.right if word[0] else node.left:
        values = corners(evaluate(child, word[1:]))
        products = [(a * x - b * y, a * y + b * x) for a, b in corners(w) for x, y in values]
        re, im = zip(*products, strict=True)
        result += box(min(re), max(re), min(im), max(im))
    return result


def distance_sq(old: Faces, new: Faces, farthest: bool) -> Q:
    if farthest:
        return max((x - a) ** 2 + (y - b) ** 2 for x, y in corners(new) for a, b in corners(old))
    return max(
        max(0, x - old.right, -old.left - x) ** 2 + max(0, y - old.top, -old.bottom - y) ** 2
        for x, y in corners(new)
    )


def row(a: Faces, b: Faces) -> Node:
    return Node(1, ((a, LEAF),), ((b, LEAF),))


def four_prefixes(values: tuple[int, int, int, int], divisor: int) -> Node:
    a, b, c, d = (row(point(i), point(i)) for i in values)
    w = point(Fraction(1, divisor))
    x = Node(2, ((w, a),), ((w, b),))
    y = Node(2, ((w, c),), ((w, d),))
    return Node(3, ((ONE, x),), ((ONE, y),))


def cut_instance(n: int, edges: list[tuple[int, int]], threshold: int | None = None) -> Node:
    """Encode Max-Cut by scoring one pair or selecting among three."""
    zero = Node(1, ((ONE, LEAF), (point(-1), LEAF)))

    def path(tail: Node, required: dict[int, int]) -> Node:
        for index in reversed(range(n)):
            edge = ((ONE, tail),)
            tail = Node(
                tail.height + 1,
                edge if required.get(index) != 1 else (),
                edge if required.get(index) != 0 else (),
            )
        return tail

    terms = tuple((ONE, path(zero, {i: bit, j: 1 - bit})) for i, j in edges for bit in (0, 1))
    empty = dict.fromkeys(range(n), 0)
    if threshold is None:
        return Node(n + 2, terms, ((ONE, path(row(ONE, ZERO), empty)),))

    b, c = row(ONE, ONE), row(point(2), point(2))
    t = Fraction(2 * threshold - 1, 3)
    half = point(Fraction(1, 2))
    right = (
        (point(t), path(b, empty)),
        (point(-t / 2), path(c, empty)),
        (half, path(b, empty | {0: 1})),
        (half, path(b, empty | {1: 1})),
    )
    return Node(n + 2, terms, right)


class MergeTest(unittest.TestCase):
    def check_scores(self, root: Node, height: int, reference: Node | None, by_side: bool) -> None:
        words = list(product((0, 1), repeat=root.height))
        old = {w: evaluate(root, w) for w in words}
        ref = old if reference is None else {w: evaluate(reference, w) for w in words}
        exact = rank(root, height, max_splits=None, reference=reference, by_side=by_side)
        coarse = {s.groups: s for s in rank(root, height, reference=reference, by_side=by_side)}
        fast = {pair: bound for bound, pair in pair_bounds(root, height, by_side=by_side)}
        for choice in exact:
            new = apply_groups(root, height, choice.groups, by_side=by_side)
            errors: dict[Prefix, Q] = {}
            for w in words:
                result = evaluate(new, w)
                self.assertEqual(result.hull(old[w]), result)
                errors[w] = distance_sq(ref[w], result, reference is not None)
            worst = max(errors.values())
            bound = coarse[choice.groups]
            self.assertEqual(bound.lower_sq, errors[bound.witness])
            self.assertLessEqual(bound.lower_sq, worst)
            self.assertLessEqual(worst, bound.upper_sq)
            if reference is None:
                self.assertLessEqual(worst, fast[choice.groups])
            self.assertEqual(choice.lower_sq, choice.upper_sq)
            self.assertEqual(choice.upper_sq, worst)
            self.assertEqual(errors[choice.witness], worst)

    def test_all_two_bit_rows(self):
        labels = (ZERO, ONE, point(0, -1), box(-1, 2, 0, 1))
        for a, b, c, d in product(labels, repeat=4):
            x, y = row(a, b), row(c, d)
            root = Node(
                2,
                ((box(-2, 1, -1, 0), x), (point(2, 1), y)),
                ((point(-1), x), (ONE, x), (box(0, 1), y)),
            )
            self.check_scores(root, 1, None, False)

    def test_shared_ancestors_and_descendants(self):
        a = row(point(-1, 2), box(0, 2, -3, 0))
        b, c = row(ONE, ZERO), row(box(-1, 2), point(0, 1))
        x = Node(2, ((ONE, a), (point(-1), a)), ((box(-1, 0, 1, 2), b),))
        y = Node(2, ((point(-1, 2), a), (ONE, c)), ((ONE, b),))
        root = Node(3, ((point(0, 1), x), (box(-1, 1), y)), ((ONE, y), (point(-1), x)))
        for height, by_side, reference in product((1, 2), (True, False), (None, root, Node(3))):
            self.check_scores(root, height, reference, by_side)

    def test_hidden_and_repeated_losses(self):
        a, b = row(point(2), point(2)), row(box(1, 2), box(1, 2))
        root = Node(2, ((box(0, 1), a),), ((ONE, b),))
        self.assertEqual(rank(root, 1)[0].upper_sq, 0)
        self.assertEqual(rank(root, 1, reference=root)[0].upper_sq, 4)
        x, y = Node(1), row(ONE, ONE)
        root = Node(2, ((ONE, x), (point(-1), x)), ((point(Fraction(1, 2)), y),))
        self.assertEqual(rank(root, 1)[0].upper_sq, 1)
        merged = apply_groups(root, 1, ((0, 1),))
        self.assertIs(merged.left[0][1], merged.left[1][1])
        self.assertEqual(evaluate(merged, (0, 0)), box(-1, 1))

    def test_by_side_can_preserve_a_nonuniform_row(self):
        root = Node(2, ((ONE, row(ONE, ZERO)),), ((ONE, row(ONE, ZERO)),))
        self.assertEqual(rank(root, 1)[0].upper_sq, 1)
        self.assertEqual(rank(root, 1, by_side=True)[0].upper_sq, 0)

    def test_local_heuristic_unbounded_ratio(self):
        cancel = ((ONE, LEAF), (point(-1), LEAF))
        a, b, c = Node(1, cancel, cancel), row(ONE, ONE), row(point(4), point(4))
        for m in (2, 1000):
            root = Node(
                2, ((point(m), a), (point(Fraction(1, 8)), c)), ((point(Fraction(1, 2)), b),)
            )
            scores = rank(root, 1, max_splits=None)
            self.assertEqual([s.upper_sq for s in scores], [Fraction(9, 4), m**2, 16 * m**2])
            self.assertEqual(scores[0].groups, ((1, 2),))
            self.assertEqual(min(pair_bounds(root, 1)), (Fraction(9, 4), ((1, 2),)))

    def test_greedy_can_miss_the_best_partition(self):
        root = four_prefixes((-24, -7, 7, 24), 50)
        pairs = rank(root, 1, max_splits=None)
        self.assertEqual(pairs[0].groups, ((1, 2),))
        first = apply_groups(root, 1, pairs[0].groups)
        self.assertEqual(len(layers(first)[1]), 3)
        second = rank(first, 1, max_splits=None, reference=root)
        self.assertEqual(second[0].upper_sq, Fraction(31, 50) ** 2)
        partitions = rank(root, 1, width=2, max_splits=None)
        self.assertEqual(len(set(s.groups for s in partitions)), 7)
        self.assertEqual(partitions[0].groups, ((0, 1), (2, 3)))
        self.assertEqual(partitions[0].upper_sq, Fraction(17, 50) ** 2)

    def test_partitions_match_every_two_step_sequence_with_additive_parents(self):
        a = row(point(-1), point(1, 2))
        b, c, d = row(ONE, ZERO), row(point(-1, 2), ONE), row(ZERO, ONE)
        root = Node(2, ((ONE, a), (-ONE, b), (point(2, -1), c)), ((-ONE, a), (ONE, d)))
        for by_side in (True, False):
            partitions = rank(root, 1, width=2, max_splits=None, by_side=by_side)
            words = list(product((0, 1), repeat=2))

            def images(graph: Node, groups: Groups) -> tuple[Faces, ...]:
                result = apply_groups(graph, 1, groups, by_side=by_side)
                return tuple(evaluate(result, w) for w in words)

            sequences = set()
            for first in rank(root, 1, by_side=by_side):
                intermediate = apply_groups(root, 1, first.groups, by_side=by_side)
                for second in rank(intermediate, 1, by_side=by_side):
                    sequences.add(images(intermediate, second.groups))
            self.assertEqual(sequences, {images(root, s.groups) for s in partitions})
            for entry in partitions:
                errors = [
                    distance_sq(evaluate(root, w), result, False)
                    for w, result in zip(words, images(root, entry.groups), strict=True)
                ]
                self.assertEqual(entry.upper_sq, max(errors))

    def test_future_gate_changes_best_pair(self):
        root = four_prefixes((-13, -7, 6, 14), 30)
        gate = [[point(int(i == j)) for i in range(8)] for j in range(8)]
        p, q = point(Fraction(3, 5)), point(Fraction(4, 5))
        for i in (0, 1):
            gate[i][i], gate[i][i + 2] = p, q
            gate[i + 2][i], gate[i + 2][i + 2] = q, -p
        scores = rank(root, 1, max_splits=None)
        self.assertEqual(scores[0].groups, ((0, 1),))
        final = {
            s.groups: final_error_sq(root, apply_groups(root, 1, s.groups), gate) for s in scores
        }
        self.assertEqual(final[((0, 1),)], Fraction(42, 150) ** 2)
        self.assertEqual(
            min(final.items(), key=lambda item: item[1]), (((2, 3),), Fraction(8, 30) ** 2)
        )

    def test_final_widening_through_a_complex_rotation(self):
        a = row(box(-1, 1, -2, 2), ZERO)
        b = row(box(-2, 2, -2, 2), ZERO)
        phase = point(Fraction(3, 5), Fraction(4, 5))
        gate = [[phase, ZERO], [ZERO, ONE]]
        self.assertEqual(final_error_sq(a, b, gate, widening=True), 1)
        # A reference box allows two independent choices. The two axes of
        # the rotated difference have radii 5 and 24/5.
        self.assertEqual(final_error_sq(a, b, gate), 25 + Fraction(24, 5) ** 2)
        with self.assertRaises(ValueError):
            final_error_sq(b, a, gate, widening=True)
        with self.assertRaises(ValueError):
            final_error_sq(a, b, [[box(-1, 1), ZERO], [ZERO, ONE]])

    def test_cut_bound_refines_to_exact(self):
        root = cut_instance(3, [(0, 1), (0, 2), (1, 2)])
        self.assertEqual(rank(root, 1)[0].upper_sq, 36)
        scores = [rank(root, 1, max_splits=k)[0] for k in (0, 1, 3, 8, None)]
        for prev, cur in zip(scores, scores[1:]):
            self.assertLessEqual(prev.lower_sq, cur.lower_sq)
            self.assertLessEqual(cur.upper_sq, prev.upper_sq)
        self.assertEqual((scores[-1].lower_sq, scores[-1].upper_sq), (4, 4))

    def test_best_pair_decides_max_cut(self):
        # The triangle has cut number 2, the path has cut number 3.
        for last, k in ((0, 2), (3, 3)):
            graph = cut_instance(4, [(0, 1), (1, 2), (2, last)], threshold=3)
            for by_side in (True, False):
                choices = rank(graph, 1, max_splits=None, by_side=by_side)
                self.assertEqual(
                    {s.groups: s.upper_sq for s in choices},
                    {((0, 1),): k**2, ((0, 2),): (2 * k) ** 2, ((1, 2),): Fraction(5, 2) ** 2},
                )
                self.assertEqual(choices[0].groups == ((1, 2),), k >= 3)
                self.assertEqual(
                    score(graph, 1, choices[0].groups, max_splits=None, by_side=by_side),
                    choices[0],
                )

    def test_sublinear_in_number_of_words_for_a_long_chain(self):
        root = Node(2, ((ONE, row(ONE, ONE)),), ((ONE, row(point(2), point(2))),))
        for h in range(3, 128):
            root = Node(h, ((ONE, root),), ((ONE, root),))
        best = rank(root, 1, max_splits=None)[0]
        self.assertEqual((best.upper_sq, best.lower_sq, best.splits), (1, 1, 0))

    def test_reject_invalid_cut(self):
        root = four_prefixes((-24, -7, 7, 24), 50)
        with self.assertRaises(ValueError):
            rank(root, 0)
        with self.assertRaises(ValueError):
            rank(root, 1, width=4)
        with self.assertRaises(ValueError):
            apply_groups(root, 1, ((0, 1), (1, 2)))
        with self.assertRaises(TypeError):
            point(1.0)

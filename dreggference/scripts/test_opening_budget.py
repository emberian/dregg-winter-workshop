import unittest
from itertools import product

from opening_budget import Parts, estimate, fitted, fixture_parts, occupied, quarter_layouts, room, schedules, staged, sweep
from settlement_budget import FIXTURES, immediate_call


class OpeningBudgetTest(unittest.TestCase):
    def test_layout_preference_changes_with_query_count(self):
        # Match only the classical query threshold and 22-bit credit.
        # Both sample errors are at most the reference threshold at 19,
        # while 18 draws would be insufficient in either code.
        from fractions import Fraction
        target = Fraction(19, 18 * 32) ** 17
        for theta in (Fraction(48_729, 1 << 20), Fraction(10_972, 1 << 18)):
            self.assertLessEqual(theta ** 19, target)
            self.assertGreater(theta ** 18, target)
        self.assertEqual(tuple(map(round, quarter_layouts(19, 32))), (54_099, 56_603))
        self.assertEqual(tuple(map(round, quarter_layouts(56))), (92_068, 87_184))
        for digest, threshold in ((32, 31), (42, 32), (48, 33)):
            for q in range(1, 59):
                quarter, rows = quarter_layouts(q, digest)
                self.assertEqual(rows < quarter, q >= threshold)

    def test_quarter_fixture(self):
        _, proof = immediate_call()
        tree = (FIXTURES / "jsp2-tree.bin").read_bytes()
        prefix, parts = fixture_parts(proof, tree)
        self.assertEqual(prefix, 21672)
        self.assertEqual(parts, Parts(591 * 48, 58 * 59 * 8, 257 * 40))
        self.assertEqual(len(proof) - prefix - sum(parts), 5960)
        with self.assertRaisesRegex(ValueError, "Sibling"):
            fixture_parts(proof, tree[:-1])

    def test_path_expectation_includes_duplicates(self):
        # Enumerate all 512 ordered triples and count missing siblings directly.
        total = 0
        for draws in product(range(8), repeat=3):
            nodes = set(draws)
            for _ in range(3):
                total += sum((i ^ 1) not in nodes for i in nodes)
                nodes = {i // 2 for i in nodes}
        expected = sum(2 * occupied(d, 3) - occupied(d + 1, 3) for d in range(3))
        self.assertAlmostEqual(total / 512, expected)

    def test_optimistic_screen(self):
        self.assertEqual(round(sum(estimate(9, 6, 58))), 66228)
        for loss, digest, best in [(2, 48, 63720), (1, 0, 23967)]:
            rows = list(sweep(loss, digest))
            self.assertEqual(len(rows), 54)
            self.assertEqual(round(min(sum(parts) for _, parts in rows)), best)

    def test_hiding_capacity_and_multistage(self):
        self.assertEqual(len(set(schedules())), 254)
        self.assertEqual([room(k, 58) for k in (5, 6, 7)], [7168, 9216, 7168])
        self.assertEqual(room(6, 62), 9216)
        self.assertEqual(room(6, 63), 6144)
        # One draw needs 64 base symbols and three of four extension symbols.
        self.assertEqual(staged(9, (6, 2), 1), Parts(48 * (17 + 15), 64 * 8 + 3 * 40, 65 * 40))
        self.assertEqual(round(fitted(2, 48, True)[0]), 89453)
        self.assertEqual(round(fitted(1, 0, True)[0]), 19765)


if __name__ == "__main__":
    unittest.main()

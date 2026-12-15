import unittest
from itertools import product

from opening_budget import Parts, estimate, fixture_parts, occupied, sweep
from settlement_budget import FIXTURES, immediate_call


class OpeningBudgetTest(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()

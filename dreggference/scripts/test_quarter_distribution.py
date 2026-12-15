import unittest
from collections import Counter
from itertools import product

from opening_budget import estimate, fixture_parts
from quarter_distribution import percentile, proof_bytes, quarter_counts, row_bytes, shape_counts
from settlement_budget import FIXTURES, immediate_call


class QuarterDistributionTest(unittest.TestCase):
    def test_all_small_draw_sequences(self):
        for height in range(4):
            for queries in range(1, 5):
                expected = Counter()
                for draws in product(range(1 << height), repeat=queries):
                    nodes = set(draws)
                    distinct = len(nodes)
                    siblings = 0
                    for _ in range(height):
                        siblings += sum((node ^ 1) not in nodes for node in nodes)
                        nodes = {node >> 1 for node in nodes}
                    expected[distinct, siblings] += 1
                self.assertEqual(shape_counts(height, queries), dict(expected))

    def test_row_lab(self):
        counts = quarter_counts(18, row_bytes)
        self.assertEqual(sum(counts.values()), 1 << (18 * 58))
        self.assertEqual(row_bytes(58, 645), 88_160)  # Quarter seed 23
        self.assertEqual(percentile(counts, 50), 88_592)
        self.assertEqual(max(counts), 90_896)

    def test_novel_basis_rows(self):
        counts = quarter_counts(18, row_bytes, 56)
        self.assertEqual(sum(counts.values()), 1 << (18 * 56))
        self.assertEqual(row_bytes(56, 635), 87_248)  # Quarter seed 23
        self.assertEqual(percentile(counts, 50), 87_200)
        self.assertEqual(max(counts), 89_408)

    def test_wire_layout(self):
        _, proof = immediate_call()
        tree = (FIXTURES / "jsp2-tree.bin").read_bytes()
        _, parts = fixture_parts(proof, tree)
        self.assertEqual(proof_bytes(parts.samples // (59 * 8), parts.paths // 48), len(proof))

    def test_quarter(self):
        counts = quarter_counts()
        total = sum(counts.values())
        self.assertEqual(total, 1 << (17 * 58))
        self.assertEqual((min(counts), max(counts)), (39_200, 96_200))
        self.assertEqual(counts[39_200], 1 << 17)
        mean = sum(size * n for size, n in counts.items()) / total
        self.assertAlmostEqual(mean, 21_672 + 5_960 + sum(estimate(9, 6, 58)))
        self.assertEqual([percentile(counts, p) for p in (1, 50, 99)], [92_648, 93_896, 94_856])
        below = sum(n for size, n in counts.items() if size < 80_000)
        self.assertLess(below << 134, total)
        self.assertGreater(below << 135, total)


if __name__ == "__main__":
    unittest.main()

import unittest

from settlement_budget import ORDER, SPANS, budget, costs, immediate_call


class SettlementBudgetTest(unittest.TestCase):
    def test_actual_quarter_encoding(self):
        call, proof = immediate_call()
        self.assertEqual((len(proof), len(call), call.count(0)), (93656, 94404, 850))
        self.assertEqual(int.from_bytes(call[324:356], "big"), 352)
        self.assertEqual(int.from_bytes(call[356:388], "big"), 352 + len(proof))
        self.assertEqual(call[4:324], call[420:740])
        self.assertEqual(call[740:], proof + bytes(8))
        self.assertEqual(costs(call), (1521264, 3771660, 3771660))

    def test_floor_is_a_maximum_not_a_surcharge(self):
        self.assertEqual(costs(b"\0\xff", 29), (21020, 21050, 21050))
        self.assertEqual(costs(b"\0\xff", 31), (21020, 21050, 21051))

    def test_checkpoint_budgets(self):
        call, proof = immediate_call()
        floor = costs(call)[1]
        order = costs(ORDER)[1]
        full = costs(ORDER + proof)[1]
        self.assertEqual((len(ORDER), order, full), (4648, 206920, 3935580))
        for n in SPANS:
            self.assertEqual(budget(n, order, floor), n * 3564740)
            self.assertEqual(budget(n, order, 1000000), n * 793080)
            self.assertEqual(budget(n, full, floor), -n * 163920)


if __name__ == "__main__":
    unittest.main()

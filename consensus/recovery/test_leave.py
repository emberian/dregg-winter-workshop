import unittest

if __package__:
    from .exit import quote
    from .leave import assess
else:
    from exit import quote
    from leave import assess


class Departure(unittest.TestCase):
    def assess(self, **overrides):
        return assess(
            "order",
            **dict(
                {
                    "complete": True,
                    "slot": 10,
                    "deadline": 85,
                    "available": 2078120,
                    "held": ("fund", "operator", "stage"),
                },
                **overrides,
            ),
        )

    def test_time_and_reserve(self):
        pay, clean = self.assess()
        self.assertEqual(
            (pay.latest_start, pay.backup, pay.outcome), (10, 2078120, "possible")
        )
        self.assertEqual(
            (clean.ready_by, clean.backup, clean.outcome), (89, 900880, "possible")
        )
        self.assertEqual(self.assess(slot=11)[0].outcome, "blocked")
        self.assertEqual(self.assess(available=2078119)[0].shortfall, 1)
        self.assertEqual(self.assess(available=900879)[1].shortfall, 1)
        self.assertEqual(self.assess(slot=85)[1].outcome, "possible")

    def test_distinct_rights(self):
        for remove in ("fund", "operator", "stage"):
            for path in self.assess(held={"fund", "operator", "stage"} - {remove}):
                self.assertEqual(path.outcome, "blocked")
                self.assertTrue(path.missing)
        pay, sweep = self.assess(complete=False)
        self.assertEqual((pay.outcome, sweep.outcome), ("blocked", "possible"))
        self.assertIn("complete:order", pay.missing)

    def test_unknown_cut(self):
        args = {
            "complete": None,
            "now": 10,
            "deadline": 85,
            "floor": 890880,
            "fee": 5000,
            "rent": 946560,
        }
        self.assertEqual(quote("order", **args), 2073120)
        with self.assertRaisesRegex(ValueError, "paid:order"):
            quote("order", payment=True, **args)

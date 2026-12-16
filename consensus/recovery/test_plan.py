"""Run with python3 -B -m unittest discover -s consensus/recovery -p test_plan.py."""

import itertools
import unittest

if __package__:
    from .plan import Turn, choose, compile_plan, every, seq
else:
    from plan import Turn, choose, compile_plan, every, seq


def feasible(steps, balances):
    """Forward execution of docs/notes/ExitLiquidity.lean's feasible relation."""
    balances = balances.copy()
    for t in steps:
        remaining = balances.get(t.role, 0) - t.fee
        if remaining < t.floor or remaining < t.debit:
            return False
        balances[t.role] = remaining - t.debit + t.credit
        if balances[t.role] < t.floor:
            return False
    return True


class PlanTests(unittest.TestCase):
    def test_bruteforce_forward_against_backward(self):
        alphabet = [
            Turn("tx", role, fee, floor, debit, credit)
            for role, fee, floor, debit, credit in itertools.product(
                ("a", "b"), (0, 1), (0, 2), (0, 3), (0, 4)
            )
        ]
        for steps in itertools.product(alphabet, repeat=2):
            (result,) = compile_plan(seq(*steps))
            for a, b in itertools.product(range(10), repeat=2):
                balances = {"a": a, "b": b}
                self.assertEqual(result.fits(balances), feasible(steps, balances))

    def test_commit_before_crash_cannot_borrow_hindsight(self):
        # The controller cannot choose which copy to retain after a crash
        # unless both copies survived until it learned the failure.
        cut = every(
            east_down=Turn("crash", "host", loses=("east",)),
            west_down=Turn("crash", "host", loses=("west",)),
        )
        copies = choose(
            east=Turn("retain", "host", loses=("west",)),
            west=Turn("retain", "host", loses=("east",)),
        )
        resume = choose(
            local=Turn("resume", "a", fee=3, needs=("east",)),
            remote=Turn("resume", "b", fee=7, needs=("west",)),
        )
        early = compile_plan(seq(copies, cut, resume), held=("east", "west"))
        self.assertEqual(len(early), 8)
        self.assertTrue(all(s.missing for s in early))
        late = compile_plan(seq(cut, resume), held=("east", "west"))
        (good,) = [s for s in late if not s.missing]
        self.assertEqual(
            [p.labels for p in good.paths],
            [("east_down", "remote"), ("west_down", "local")],
        )
        self.assertTrue(good.fits({"a": 3, "b": 7}))
        self.assertFalse(good.fits({"a": 3, "b": 6}))

    def test_distinct_balances_and_exclusive_alternatives(self):
        a = Turn("first", "vault", debit=8)
        b = Turn("second", "vault", debit=3)
        (alternate,) = compile_plan(every(first=a, second=b))
        (both,) = compile_plan(seq(a, b))
        self.assertEqual(alternate.required, {"vault": 8})
        self.assertEqual(both.required, {"vault": 11})
        (other,) = compile_plan(seq(Turn("fund", "other", credit=11), a, b))
        self.assertFalse(other.fits({"other": 11}))

    def test_retry_does_not_consume_again(self):
        send = Turn(
            "submit",
            "payer",
            fee=2,
            needs=("grant",),
            loses=("grant",),
            grants=("head",),
        )
        query = Turn("recover", "local", needs=("head",))
        plan = seq(send, choose(retry=query, resubmit=send))
        good, bad = compile_plan(plan, held=("grant",))
        self.assertTrue(good.fits({"payer": 2}))
        self.assertEqual(bad.missing, {"grant"})
        self.assertFalse(bad.fits({"payer": 100}))
        self.assertEqual(good.paths[0].held, {"head"})
        self.assertEqual(good.paths[0].steps, ("submit", "recover"))

    def test_deadline_and_late_grant(self):
        action = Turn(
            "pay", "worker", needs=("signer",), earliest=50, slots=3, deadline=54
        )
        (ok,) = compile_plan(action, now=49, held=("signer",))
        self.assertEqual(ok.paths[0].end, 53)
        self.assertTrue(ok.fits({}))
        (bad,) = compile_plan(
            seq(action, Turn("restore", "worker", grants=("signer",))), now=51
        )
        self.assertEqual(bad.missing, {"signer", "deadline:pay"})
        self.assertEqual(bad.paths[0].end, 54)

    def test_agave_liquidity(self):
        # Numbers from the signed private full and handoff runs. A writer
        # posts a bond; a closer purchases two markers before reimbursement.
        def crank(role):
            return Turn("crank", role, fee=5_000, floor=890_880)

        def spend(role):
            return Turn(
                "spend",
                role,
                fee=5_000,
                floor=890_880,
                debit=946_560 * 2,
                credit=2_106_000,
            )

        writer = seq(
            Turn("init", "writer", fee=5_000, floor=890_880, debit=25_000),
            *[crank("writer")] * 80,
        )
        spend_path = seq(writer, *[crank("closer")] * 29, spend("closer"))
        (whole,) = compile_plan(spend_path)
        self.assertEqual(whole.required, {"writer": 1_320_880, "closer": 2_043_120})
        for prior in range(1, 30):
            (split,) = compile_plan(
                seq(
                    *[crank("lost")] * prior,
                    Turn("departure", "lost", loses=("key:lost",)),
                    *[crank("fresh")] * (29 - prior),
                    spend("fresh"),
                ),
                held=("key:lost",),
            )
            self.assertEqual(
                sum(split.required.values()), whole.required["closer"] + 890_880
            )
            if prior == 15:
                self.assertEqual(split.required, {"lost": 965_880, "fresh": 1_968_120})
        for fee, expected in [(5_000, 895_880), (15_000, 905_880), (20_000, 915_880)]:
            sweep = seq(
                Turn(
                    "sweep",
                    "keeper",
                    fee=fee,
                    floor=890_880,
                    credit=15_000,
                    earliest=100,
                    grants=("swept",),
                ),
                Turn("recall", "keeper", fee=fee, floor=890_880, needs=("swept",)),
            )
            (result,) = compile_plan(sweep, now=99)
            self.assertEqual(result.required, {"keeper": expected})
            self.assertEqual(result.paths[0].end, 100)

    def test_cleanup_is_not_payment(self):
        # Same approved withdrawal. The lost writer is observable, but its
        # incomplete upload cannot support a payment after key loss.
        finish = Turn(
            "pay", "closer", needs=("complete",), grants=("cash",), deadline=80
        )
        cleanup = Turn(
            "sweep", "keeper", needs=("stage",), grants=("rent",), earliest=80
        )
        schedule = seq(
            every(
                completed=Turn("write", "writer", grants=("complete",), slots=1),
                interrupted=Turn("depart", "writer", loses=("key",)),
            ),
            choose(pay=finish, clean=cleanup),
        )
        held = ("key", "stage")
        quotes = compile_plan(schedule, held=held, now=78, goals=("cash",))
        self.assertFalse(any(q.fits({}) for q in quotes))
        self.assertTrue(
            any(
                q.fits({})
                for q in compile_plan(schedule, held=held, now=78, goals=("rent",))
            )
        )
        # Even a valid answer that was subsequently lost is insufficient.
        (lost,) = compile_plan(
            seq(finish, Turn("drop", "buyer", loses=("cash",))),
            held=("complete",),
            goals=("cash",),
        )
        self.assertEqual(lost.missing, {"cash"})

    def test_bounds(self):
        for value in (-1, True, 1.0):
            with self.assertRaises(ValueError):
                Turn("a", "p", debit=value)
        with self.assertRaises(ValueError):
            Turn("step", "p", grants=("same",), loses=("same",))
        with self.assertRaises(TypeError):
            Turn("step", "p", needs="ab")
        with self.assertRaises(ValueError):
            choose()
        optional = choose(one=seq(), two=seq())
        fork = every(a=optional, b=optional, c=optional)
        self.assertEqual(len(compile_plan(fork, limit=24)), 8)
        with self.assertRaisesRegex(ValueError, "budget"):
            compile_plan(fork, limit=23)


if __name__ == "__main__":
    unittest.main()

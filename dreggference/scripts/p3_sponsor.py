#!/usr/bin/env python3
"""Offline DirectP3Lab gas quotes and single-writer sponsorship model. No RPC."""
import argparse
import json
import unittest
from dataclasses import dataclass
from decimal import Decimal
from itertools import permutations, product
from pathlib import Path

NOTES = Path(__file__).resolve().parents[2] / "docs/notes"
OSAKA = 1 << 24
PRICE = 758_122_594  # wei per gas, fixed workshop scenario
USD = Decimal("1399.855")


def positive(n):
    if type(n) is not int or n <= 0:
        raise ValueError("expected positive integer")
    return n


@dataclass(frozen=True)
class Phase:
    name: str
    rate: int
    width: int
    gas: tuple  # observed successful path in transaction order
    stale: int = 0
    direct: int = 0  # joint archive's same-packet control, whole cohort

    salted: bool = False

    def limits(self, tight=False):
        if not tight:
            return (OSAKA,) * len(self.gas)
        # Proposed signing limits, independent of observed gasUsed.
        if self.width == 1:
            return ({5: 14_000_000, 8: 13_000_000}[self.rate], 150_000)
        cert = {8: 10_000_000, 16: 15_000_000}[self.width]
        row = {5: 9_000_000, 8: 8_000_000}[self.rate]
        return (cert,) + (row,) * self.width + (150_000,)


def phases(salted=False):
    solo = "p3-salted-delivery.json" if salted else "p3-delivery.json"
    joint = "p3-salted-joint.json" if salted else "p3-joint.json"
    for run in json.loads((NOTES / solo).read_text())["runs"]:
        r = run["receipt"]
        if r.get("salted", False) is not salted:
            raise ValueError("wrong solo quote profile")
        yield Phase("transfer", run["rate"], 1, (r["transfer"]["gas"], r["publication"]), salted=salted)
        for name, e in zip(("exit", "change"), r["exits"], strict=True):
            yield Phase(name, run["rate"], 1, (e["wire"]["gas"], e["publication"]), salted=salted)
    for run in json.loads((NOTES / joint).read_text())["runs"]:
        result = run["result"]
        if result.get("salted", False) is not salted or bool(result.get("encryptedDelivery")) != salted:
            raise ValueError("wrong batch quote profile")
        for p in run["phases"]:
            gas = (p["batch"]["gas"], *(s["gas"] for s in p["spends"]), p["publication"])
            if sum(gas) != p["total"] or sum(p["control"]) + p["ordinaryPublication"] != p["controlTotal"]:
                raise ValueError("joint archive totals")
            phase = Phase("exit" if p["exit"] else "transfer", p["rate"], len(p["spends"]),
                          gas, p["staleGas"], p["controlTotal"], salted=salted)
            if salted:
                caps = result["caps"]
                recorded = (caps["certificate"],) + (caps["row"],) * result["width"] + (caps["publication"],)
                if (not p["salted"] or p["rate"] != result["rate"] or recorded != phase.limits(True)
                        or any(cost > limit for cost, limit in zip(gas, recorded, strict=True))):
                    raise ValueError("inconsistent S03 signing limits")
            yield phase


class Sponsor:
    """Hold every attempt in one phase up front. Never pool surplus advances.

    risk is funded loss capacity in wei. Trusted inputs are unique settled
    cash transfers (id, wei), and definitive transaction outcomes by job/index.
    """

    def __init__(self, risk):
        if type(risk) is not int or risk < 0:
            raise ValueError("invalid risk")
        self.risk = risk
        self.jobs = {}
        self.receipts = set()

    @property
    def exposure(self):
        return sum(job.exposure for job in self.jobs.values())

    def _credit(self, transfer):
        key, value = transfer
        if not key or key in self.receipts:
            raise ValueError("missing or reused cash receipt")
        return positive(value)

    def admit(self, key, limits, price, advance=None):
        limits = list(limits)
        if not key or key in self.jobs or not limits or any(positive(n) > OSAKA for n in limits):
            raise ValueError("invalid job or gas limit")
        job = Job(limits, positive(price), self._credit(advance) if advance is not None else 0)
        if job.paid > sum(limits) * price:
            raise ValueError("advance exceeds ceiling")
        if self.exposure + job.exposure > self.risk:
            return False
        if advance:
            self.receipts.add(advance[0])
        self.jobs[key] = job
        return True

    def final(self, key, index, gas, price):
        """Both success and revert pay gas. Missing outcomes never call this."""
        job = self.jobs[key]
        if (type(index) is not int or not 0 <= index < len(job.remaining)
                or positive(gas) > job.remaining[index] or positive(price) > job.price):
            raise ValueError("invalid or duplicate final outcome")
        job.remaining[index] = 0
        job.charged += gas * price

    def reimburse(self, key, transfer):
        job = self.jobs[key]
        amount = self._credit(transfer)
        if job.paid + amount > job.charged:
            raise ValueError("no such unpaid charge")
        self.receipts.add(transfer[0])
        job.paid += amount


@dataclass
class Job:
    remaining: list
    price: int
    paid: int
    charged: int = 0

    @property
    def exposure(self):
        return max(0, self.charged + sum(self.remaining) * self.price - self.paid)


def quote(p, price, usd, tight, prepaid, risk):
    limits = p.limits(tight)
    cap = sum(limits) * price
    advance = cap if prepaid else 0
    sponsor = Sponsor(risk)
    accepted = sponsor.admit("phase", limits, price, ("deposit", advance) if prepaid else None)

    def dollars(wei):
        return f"{wei * usd / (10**18 * p.width):.2f}"

    result = dict(phase=p.name, rate=p.rate, width=p.width,
                  route="invoice batch" if p.width > 1 else "solo delivery",
                  limitsSource="proposed" if tight else "browser harness",
                  maxWeiPerGas=price, usdPerETH=str(usd), riskWei=risk, observedGas=sum(p.gas),
                  observedMeanUSD=dollars(sum(p.gas) * price), gasLimits=limits,
                  phaseCapWei=cap, seatCapWei=(cap + p.width - 1) // p.width,
                  meanCapUSD=dollars(cap), advanceWei=advance, minRiskWei=cap - advance,
                  admitted=accepted)
    if p.salted:
        result.update(profile="S03", route="encrypted batch" if p.width > 1 else "solo delivery")
        if p.width > 1:
            result["limitsSource"] = "recorded signing limits" if tight else "Osaka ceiling"
    if p.width > 1:
        result.update(directCohortGas=p.direct, certificateGas=p.gas[0],
                      firstStaleGas=p.stale, certificateAndStaleWei=(p.gas[0] + p.stale) * price)
    return result


class PolicyTests(unittest.TestCase):
    def test_receipts_and_limits(self):
        records = list(phases())
        self.assertEqual(len(records), 12)
        for p in records:
            self.assertEqual(len(p.gas), len(p.limits(True)))
            for tight in (False, True):
                costs = p.limits(tight)
                cap = sum(costs) * PRICE
                a = Sponsor(0)
                self.assertFalse(a.admit("x", costs, PRICE, ("funds", cap - 1)))
                self.assertTrue(a.admit("x", costs, PRICE, ("funds", cap)))
                for i, gas in enumerate(p.gas):
                    a.final("x", i, gas, PRICE)
                    self.assertEqual(a.exposure, 0)
                self.assertEqual(a.jobs["x"].charged, sum(p.gas) * PRICE)
        self.assertEqual(sum(sum(p.gas) for p in records if p.rate == 8 and p.width == 1), 35_709_574)
        self.assertEqual(sum(sum(p.gas) for p in records if p.width == 16), 253_187_872)

    def test_salted_phase_holds(self):
        cases = list(phases(salted=True))
        self.assertEqual(len(cases), 10)
        for phase in cases:
            bill = quote(phase, PRICE, USD, True, True, 0)
            self.assertTrue(bill["admitted"])
            self.assertEqual(bill["profile"], "S03")
            self.assertTrue(all(g <= limit for g, limit in zip(phase.gas, bill["gasLimits"], strict=True)))
            self.assertFalse(quote(phase, PRICE, USD, True, False, bill["phaseCapWei"] - 1)["admitted"])

    def test_disappearance_stale_and_global_hold(self):
        p = next(p for p in phases() if p.width == 16)
        limits = p.limits(True)
        a = Sponsor(sum(limits))
        self.assertTrue(a.admit("a", limits, 1))
        self.assertFalse(a.admit("b", [1], 1))
        a.final("a", 0, p.gas[0], 1)
        a.final("a", 1, p.stale, 1)
        self.assertEqual(a.exposure, 15_911_343 + sum(limits[2:]))
        self.assertFalse(a.admit("retry", [limits[0] + limits[1] - 15_911_343 + 1], 1))
        a.reimburse("a", ("paid", 15_911_343))
        self.assertEqual(a.exposure, sum(limits[2:]))
        self.assertTrue(a.admit("new", limits[:2], 1))
        self.assertEqual(a.exposure, a.risk)

    def test_fail_closed(self):
        a = Sponsor(100)
        self.assertTrue(a.admit("x", [10], 10, ("deposit", 50)))
        for bad in (lambda: a.admit("y", [10], 10, ("deposit", 50)),
                    lambda: a.admit("x", [1], 1),
                    lambda: a.admit("z", [OSAKA + 1], 1),
                    lambda: a.reimburse("x", ("paid", 1)),
                    lambda: a.final("x", 0, 1, 11),
                    lambda: a.final("x", 0, 11, 1),
                    lambda: a.final("x", 0, -1, 1)):
            self.assertRaises(ValueError, bad)
            self.assertEqual(a.exposure, 50)
        a.final("x", 0, 10, 10)
        self.assertRaises(ValueError, a.final, "x", 0, 1, 1)
        a.reimburse("x", ("paid", 50))
        self.assertEqual(a.exposure, 0)

    def test_interleaved_prefixes(self):
        # Two phases with partial advances. Every prefix may be the last.
        for order in permutations(range(4)):
            for bills in product((1, 10), repeat=4):
                a = Sponsor(20)
                for key in ("a", "b"):
                    self.assertTrue(a.admit(key, [10, 10], 1, (key, 10)))
                self.assertEqual(a.exposure, 20)
                outstanding = [10] * 4
                for i in order:
                    a.final("ab"[i // 2], i % 2, bills[i], 1)
                    outstanding[i] = bills[i]
                    expected = sum(max(0, sum(pair) - 10)
                                   for pair in (outstanding[:2], outstanding[2:]))
                    self.assertEqual(a.exposure, expected)
                    self.assertLessEqual(a.exposure, a.risk)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--salted", action="store_true", help="Price S03 encrypted delivery receipts")
    parser.add_argument("--rate", type=int, choices=(5, 8), default=8)
    parser.add_argument("--width", type=int, choices=(1, 8, 16), default=16)
    parser.add_argument("--phase", choices=("transfer", "exit", "change"), default="transfer")
    parser.add_argument("--max-wei-per-gas", type=int, default=PRICE)
    parser.add_argument("--usd-per-eth", type=Decimal, default=USD)
    parser.add_argument("--tight", action="store_true", help="use proposed lower gas limits")
    parser.add_argument("--prepaid", action="store_true", help="assume full irrevocable advance")
    parser.add_argument("--risk-wei", type=int, default=0, help="operator's funded loss allowance")
    args = parser.parse_args()
    if args.test:
        unittest.main(argv=["p3_sponsor"])
    case = next((p for p in phases(args.salted) if (p.rate, p.width, p.name) == (args.rate, args.width, args.phase)), None)
    if case is None:
        parser.error("no such archived phase")
    if args.max_wei_per_gas <= 0 or not args.usd_per_eth.is_finite() or args.usd_per_eth <= 0 or args.risk_wei < 0:
        parser.error("prices must be positive and risk nonnegative")
    print(json.dumps(quote(case, args.max_wei_per_gas, args.usd_per_eth,
                           args.tight, args.prepaid, args.risk_wei), indent=2))

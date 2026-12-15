#!/usr/bin/env python3
"""Price one approved public HOL workload. See receipt-pricing.md for limits."""
import argparse
from dataclasses import dataclass


# Local hol_library --prime-at-least 2026 --search runs from proof-delivery.md.
# Permit order follows math_support/prime.rs::budgets and math_support::verify.
THEOREM = "d82c05481ffe0e370610833b2408426c76d355288c8c2c96ce57ef35e83f2997"
PERMITS = {
    "standard": "b84ebe063a9c50b9e6a1fe7c28529bf36ac7c30a1815bf1356caf1d4bf14760a",
    "small": "3d26396e57a55f3028069d64995e97af20cf5f46c88da34c534f9cf8d1b9c7d2",
}


@dataclass(frozen=True)
class Trial:
    method: str
    shape: str
    size: int
    produce_ns: int
    verify_ns: int
    receipt: str = ""  # Only the saved realization can be named or cached.

    @property
    def label(self):
        return self.method + "/" + self.shape


# Durations in integer nanoseconds. A search also paid for five checks per trial.
RUNS = {
    1: (4_106_048_958, [
        Trial("trans", "standard", 454736, 1206840125, 14734125),
        Trial("trans", "small", 448752, 849449833, 13935167,
              "375ea9ce0f69b02b8e6c11778185477604be67728a0ac64a9b6e61157c2b9e30"),
        Trial("eq_mp", "standard", 456576, 964740375, 14492584),
        Trial("eq_mp", "small", 451856, 798187000, 14095666),
    ]),
    2: (4_831_380_000, [
        Trial("trans", "standard", 454448, 1318126750, 15103750),
        Trial("trans", "small", 447048, 858417042, 14092666,
              "84b955ee71de38033480cd7e330ce31195cbfc152386e10f66c0dcfd38782b23"),
        Trial("eq_mp", "standard", 453736, 1116076250, 15213583),
        Trial("eq_mp", "small", 449728, 1243489500, 14611833),
    ]),
}


@dataclass(frozen=True)
class Shape:
    object_bytes: int
    objects: int
    reads: int
    slot: int

    @property
    def post(self):
        # Two replicas. Per leg 24-byte request fields, 28 seal, 48 acknowledgement.
        return 2 * self.objects * (self.object_bytes + 100)

    @property
    def replies(self):
        return 2 * self.reads * (self.slot + 32)

    @property
    def pickup(self):
        # DPF key 18 + 17*log2(8), 8 epoch bytes, one request per slot per replica.
        return self.replies + 2 * self.reads * (8 + 18 + 17 * 3)


def shape(size, route, slot=0):
    if not 1 <= size <= 8 << 20:
        raise ValueError("receipt outside repository bounds")
    if route == "coded":
        cols = 1 << (max(4, (size + 127) // 128) - 1).bit_length()
        payload, count, reads = 8 * cols * 8, 4, 2
    elif route == "whole":
        payload, count, reads = size, 1, 1
    else:
        raise ValueError("unknown transport")
    needed = ((payload + 64 + 63) // 64) * 64
    if slot and (slot < needed or slot % 64):
        raise ValueError("slot does not fit a candidate or is not 64-byte aligned")
    return Shape(payload, count, reads, slot or needed)


def forecast(trial, route, mode, rate, checks, slot=0, cached="", state="none",
             recovery_ns=0, run=1):
    """Return one-time cost and cost per reader, both in ns-equivalent work."""
    s = shape(trial.size, route, slot)
    once = 0
    if mode == "produce":
        once += trial.produce_ns
    elif mode == "searched":
        if not trial.receipt or trial not in RUNS[run][1]:
            raise ValueError("only the recorded winner has a measured search cost")
        once += RUNS[run][0]
    if mode not in ("posted", "checkout"):
        once += s.post * rate
    fetches = s.reads
    reconstruct = recovery_ns if route == "coded" else 0
    if cached and cached == trial.receipt:
        if state == "receipt":
            fetches, reconstruct = 0, 0
        elif state == "group":
            fetches -= 1
    per_reader = checks * trial.verify_ns + reconstruct + fetches * (s.pickup // s.reads) * rate
    return once, per_reader


def crossover(a, b):
    """First positive integer audience where b costs no more than a, or None."""
    if sum(b) <= sum(a):
        return 1
    saving = a[1] - b[1]
    if saving <= 0:
        return None
    return (b[0] - a[0] + saving - 1) // saving


# The separate two-request Qrom148 control in evidence-plans.md. These
# requests never enter the Everyday80 candidate pool.
def pair_replies(route):
    def cold(n):
        return shape(n, route).replies
    left, right, selector = (cold(n) for n in (553408, 552992, 607784))
    return selector + left, left + right


def sweep():
    print("First-run production: readers until trans/small beats or ties eq_mp/small")
    print("ns/B   whole-auto  whole-fixed   coded  whole-auto 8 checks/reader")
    eq, tr = RUNS[1][1][3], RUNS[1][1][1]
    for rate in [0, 1, 10, 80, 800]:
        row = []
        for route, slot, checks in [("whole", 0, 1), ("whole", 458752, 1),
                                    ("coded", 0, 1), ("whole", 0, 8)]:
            row.append(crossover(*(forecast(x, route, "produce", rate, checks, slot)
                                    for x in (eq, tr))))
        print(f"{rate:4}", *(f"{v:12}" for v in row))
    print("First reader count recouping a full search vs producing eq_mp/small once")
    print("run    ns/B    whole-auto      coded")
    for run, (_, trials) in RUNS.items():
        winner = next(t for t in trials if t.receipt)
        baseline = next(t for t in trials if t.label == "eq_mp/small")
        for rate in (0, 80):
            row = []
            for route in ("whole", "coded"):
                a = forecast(baseline, route, "produce", rate, 1, run=run)
                b = forecast(winner, route, "searched", rate, 1, run=run)
                row.append(crossover(a, b))
            print(f"{run:3} {rate:7} {row[0]:13} {row[1]:10}")
    print("coded receipt B / group B / replies B")
    for n in (524287, 524288, 524289):
        s = shape(n, "coded")
        print(n, s.object_bytes, s.replies)
    print("Separate Qrom148 two-request control, cold DPF reply bodies only")
    print("route   selector + first  /  first + second")
    for route in ("whole", "coded"):
        print(route, *pair_replies(route))


def test():
    for run, expected in [(1, 897728), (2, 894400)]:
        t = RUNS[run][1][1]
        assert shape(t.size, "whole").replies == expected
        assert shape(t.size, "coded").replies == 1048960
        assert forecast(t, "coded", "searched", 0, 1, run=run)[0] == RUNS[run][0]
        assert forecast(t, "coded", "posted", 1, 1, cached=t.receipt, state="receipt") == (0, t.verify_ns)
        assert forecast(t, "coded", "posted", 1, 1, cached=t.receipt, state="group")[1] == t.verify_ns + 524634
        other = RUNS[3-run][1][1]
        assert forecast(other, "coded", "posted", 1, 1, cached=t.receipt, state="group")[1] == other.verify_ns + 1049268
    assert [crossover(forecast(RUNS[1][1][3], r, "produce", 80, 1, s),
                      forecast(RUNS[1][1][1], r, "produce", 80, 1, s))
            for r, s in [("whole", 0), ("whole", 458752), ("coded", 0)]] == [77, 317, 320]
    first, second = [trials[1] for _, trials in RUNS.values()]
    def checkout(t, route="whole", checks=1, cache="none"):
        return sum(forecast(t, route, "checkout", 80, checks, cached=first.receipt, state=cache))
    assert checkout(first) > checkout(second)
    assert checkout(first, checks=2) < checkout(second, checks=2)
    assert checkout(first, "coded") < checkout(second, "coded")
    assert checkout(first, cache="receipt") < checkout(second, cache="receipt")
    assert 2 * shape(451616, "whole").replies == 1806976
    assert shape(524288, "coded").object_bytes * 2 == shape(524289, "coded").object_bytes
    assert shape(1, "coded").object_bytes == 256
    assert pair_replies("whole") == (2322816, 2213248)
    assert pair_replies("coded") == (4195072, 4195072)
    assert crossover((1, 5), (8, 3)) == 4
    assert crossover((0, 5), (1, 6)) is None
    assert crossover((0, 5), (2, 3)) == 1
    print("Receipt, transport, cache and crossover controls passed.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=int, choices=RUNS, default=1)
    p.add_argument("--claim", choices=[THEOREM], default=THEOREM)
    p.add_argument("--shape", choices=["all", *PERMITS], default="all",
                   help="allowed Everyday80 envelope within the fixed policy")
    p.add_argument("--route", choices=["whole", "coded"], default="whole")
    p.add_argument("--mode", choices=["produce", "existing", "posted", "searched", "checkout"], default="produce")
    p.add_argument("--readers", type=int, default=1)
    p.add_argument("--checks", type=int, default=1, help="independent checks per reader after one pickup")
    p.add_argument("--ns-per-byte", type=int, default=0, help="aggregate transport charge")
    p.add_argument("--slot", type=int, default=0, help="fixed slot in bytes, zero for per-object sizing")
    p.add_argument("--recovery-us", type=int, default=0, help="coded reconstruction cost per reader")
    p.add_argument("--receipt", help="require exact previously selected SHA-256")
    p.add_argument("--cache", choices=["none", "group", "receipt"], default="none",
                   help="each reader already holds this much of the --run winner")
    p.add_argument("--sweep", action="store_true")
    p.add_argument("--test", action="store_true")
    a = p.parse_args()
    if a.test:
        return test()
    if a.sweep:
        return sweep()
    if min(a.readers, a.checks) < 1 or min(a.slot, a.ns_per_byte, a.recovery_us) < 0:
        p.error("positive readers and checks, nonnegative costs and slot size required")
    if a.route == "whole" and (a.cache == "group" or a.recovery_us):
        p.error("group cache and reconstruction apply to coded retrieval")
    if a.mode in ("produce", "searched") and (a.cache != "none" or a.receipt is not None):
        p.error("fresh production cannot assume an existing receipt digest or cache")
    if a.mode == "searched" and a.shape != "all":
        p.error("the recorded search used both permitted shapes")
    trials = RUNS[a.run][1]
    winner = next(t.receipt for t in trials if t.receipt)
    if a.mode == "checkout":
        trials = [t for _, group in RUNS.values() for t in group if t.receipt]
    if a.receipt is not None and not any(t.receipt and t.receipt == a.receipt for t in trials):
        p.error("receipt digest is not in the chosen run or checkout")
    ranked = []
    print("Fixed Everyday80 theorem", THEOREM)
    for name, digest in PERMITS.items():
        if a.shape in ("all", name):
            print("admit", name, digest)
    print("run", a.run, a.route, a.mode, "readers", a.readers, "checks/reader", a.checks,
          "ns/B", a.ns_per_byte, "reader cache", a.cache)
    print("Byte columns show a fresh publication, one cold reader and two frozen eight-slot boards.")
    print("candidate         slot_B   post_B    reply_B    frozen_B     once_ms    reader_ms   total_ms")
    for t in trials:
        if a.shape not in ("all", t.shape) or (a.receipt is not None and t.receipt != a.receipt):
            continue
        if a.mode == "searched" and not t.receipt:
            continue
        try:
            s = shape(t.size, a.route, a.slot)
            once, each = forecast(t, a.route, a.mode, a.ns_per_byte, a.checks,
                                  a.slot, winner, a.cache, a.recovery_us * 1000, a.run)
        except ValueError as exc:
            print(t.label, "ineligible:", exc)
            continue
        total = once + a.readers * each
        label = t.receipt[:12] if a.mode == "checkout" else t.label
        ranked.append((total, label))
        # Per replica: the raw frozen board plus its aligned u64 copy.
        print(f"{label:17} {s.slot:7} {s.post:9} {s.replies:9} {32*s.slot:11}"
              f" {once/1e6:11.3f} {each/1e6:11.3f} {total/1e6:11.3f}")
    if not ranked:
        p.error("no matching recorded candidate")
    ranked.sort()
    print("Lowest modeled work:", ranked[0][1])
    if len(ranked) > 1:
        margin = (ranked[1][0] - ranked[0][0]) / (a.readers * a.checks)
        print(f"Advantage vs runner-up per check: {margin/1000:.3f} us")
    if a.mode in ("posted", "existing") and not a.receipt:
        print("Counterfactual availability: only the selected receipt was saved in this run.")
    if a.mode == "checkout":
        print("Availability assumes both saved realizations remain reachable.")
    print("Recorded receipt SHA-256 for --run", a.run, winner)


if __name__ == "__main__":
    main()

"""Read-only recovery quote for the bonded full-exit profile.

Run as python -m consensus.recovery.leave --help. The caller supplies
confirmed facts. Neither this quote nor its job label is authorization.
"""

import argparse
import json
from dataclasses import asdict, dataclass

if __package__:
    from .exit import exit_path
    from .plan import compile_plan
else:
    from exit import exit_path
    from plan import compile_plan


@dataclass(frozen=True)
class Assessment:
    outcome: str
    obligation: str
    missing: tuple[str, ...]
    operator: int
    backup: int
    shortfall: int
    latest_start: int | None
    ready_by: int
    steps: tuple[str, ...]


def assess(
    label,
    *,
    complete,
    slot,
    deadline,
    available,
    held,
    floor=890880,
    fee=5000,
    rent=946560,
    turns=36,
    latency=2,
):
    """Assess one confirmed live stage. Never silently replace payment with cleanup.

    available is the remaining dedicated purse allowance after its floor
    and unrelated obligations. The result assumes bounded transaction
    latency, a fixed fee, fresh markers, valid proof and unspent notes.
    """
    if not isinstance(label, str) or not label or type(complete) is not bool:
        raise ValueError("expected job and observed completeness")
    for n in (slot, deadline, available, floor, fee, rent, turns, latency):
        if type(n) is not int or not 0 <= n < 2**64:
            raise ValueError("expected unsigned inputs")
    if not 1 <= turns <= 36 or not latency:
        raise ValueError("unsupported verification or latency bound")
    held = frozenset(held)
    options = []
    for pay in (True, False):
        job = exit_path(
            label,
            complete=pay,
            deadline=deadline,
            fee=fee,
            floor=floor,
            rent=rent,
            turns=turns,
            latency=latency,
        )
        # A signer can be appointed only by a surviving funding authority.
        facts = {"sign:" + label} if "operator" in held else set()
        if "stage" in held:
            facts.add("stage:" + label)
        if complete and "stage" in held:
            facts.add("complete:" + label)
        goals = ["recalled:" + label]
        if pay:
            goals.append("paid:" + label)
        (plan,) = compile_plan(job, held=facts, now=slot + latency, goals=goals)
        missing = set(plan.missing)
        if "fund" not in held:
            missing.add("fund:" + label)
        operator = plan.required["operator"]
        backup = operator + fee
        if backup >= 2**64 or plan.paths[0].end >= 2**64:
            raise ValueError("budget overflow")
        shortfall = max(0, backup - available)
        needed = "pay and reclaim" if pay else "cleanup only"
        options.append(
            Assessment(
                "blocked" if missing or shortfall else "possible",
                needed,
                tuple(sorted(missing)),
                operator,
                backup,
                shortfall,
                deadline - (turns + 1) * latency - 1 if pay else None,
                plan.paths[0].end,
                plan.paths[0].steps,
            )
        )
    return tuple(options)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("job")
    for key in ("slot", "deadline", "available"):
        ap.add_argument("--" + key, required=True, type=int)
    ap.add_argument(
        "--stage", choices=("complete", "partial", "missing"), required=True
    )
    ap.add_argument(
        "--fund", action="store_true", help="independent payer is available"
    )
    ap.add_argument("--operator", action="store_true", help="new operator can sign")
    ap.add_argument("--turns", type=int, default=36)
    ap.add_argument("--latency", type=int, default=2)
    args = ap.parse_args()
    held = {
        key
        for key, ok in (
            ("operator", args.operator),
            ("fund", args.fund),
            ("stage", args.stage != "missing"),
        )
        if ok
    }
    results = assess(
        args.job,
        complete=args.stage == "complete",
        slot=args.slot,
        deadline=args.deadline,
        available=args.available,
        held=held,
        turns=args.turns,
        latency=args.latency,
    )
    print(json.dumps([asdict(r) for r in results], indent=2))

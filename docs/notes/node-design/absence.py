"""Local rehearsal of one ETH claim. No journal, wallet, clock or RPC access.

Follow the checked-in Lean compiler output under explicit *hypotheses*.
Show requirements up to a specific effect, never infer payment from True.
"""
from pathlib import Path
from runpy import run_path

TABLES = run_path(str(Path(__file__).resolve().parents[3] /
                      "dreggference/web/ops/lease_program.py"))
# Classify actual Collection and Relay calls in bonsai_eth.py. The caller
# supplies capabilities, not host results. Unknown operations stop rehearsal.
NEEDS = {
    "finished": (), "early": ("journal",), "earned": ("journal",),
    "pin": ("chain",), "latest": ("chain",), "verifyVoucher": ("voucher",),
    "expiredUnpaid": (), "pinsMatch": ("chain",), "claim": ("journal",),
    "readClaim": ("journal",), "receipt": ("chain",), "openForRetry": (),
    "known": ("chain",), "nonceMatches": ("chain",), "latestMargin": ("chain",),
    "hasWire": (), "exactWire": (), "broadcast": ("submit",), "wait": (),
    "succeeded": (), "paidSafe": ("chain",), "settled": ("write",),
    "canSelect": ("policy",), "capacity": ("chain",), "estimate": ("chain",),
    "margin": (), "sign": ("signer",), "persistClaim": ("write",),
    "restoreWire": ("signer",),
}


def walk(role, answers, available):
    """Stop at the first missing dependency, unknown answer or terminal."""
    pc, rows = TABLES[role]
    path = []
    for _ in range(len(rows)):
        row = rows[pc]
        if isinstance(row, bool):
            return ("recorded" if row and path[-1:] == ["settled"] else "no record"), path
        op, yes, no = row
        if op not in NEEDS:
            return "unclassified " + op, path
        required = set(NEEDS[op])
        if role == "RELAY" and op == "readClaim":
            required.update(("expected_hash", "wire"))
        if role == "WORKER" and op == "finished":
            required.add("journal")
        missing = sorted(required - available)
        if missing:
            return f"{op} needs {','.join(missing)}", path
        replies = answers.get(op, ())
        count = path.count(op)
        if count >= len(replies) or type(replies[count]) is not bool:
            return "unknown " + op, path
        path.append(op)
        pc = yes if replies[count] else no
    raise ValueError("cycle in activity")


def scenario(role, selected, receipt, available):
    # One open, confirmed, unexpired lease, a valid voucher and independent
    # pins. If submission succeeds here, a successful safe receipt follows.
    positive = ("earned pin latest verifyVoucher pinsMatch readClaim openForRetry "
                "nonceMatches latestMargin hasWire exactWire broadcast wait succeeded "
                "paidSafe settled canSelect capacity estimate margin sign persistClaim")
    replies = {op: (True,) for op in positive.split()}
    replies.update(finished=(False,), early=(False,), expiredUnpaid=(False,),
                   claim=(selected,), known=(False,), receipt=(receipt, True))
    if receipt is None:
        del replies["receipt"]
    return walk(role, replies, available)


def main():
    laptop = {"chain", "voucher", "journal", "write", "policy", "expected_hash", "wire"}
    cases = [
        ("worker before selection", "WORKER", False, False, laptop | {"submit"}, "sign needs signer"),
        ("relay before selection", "RELAY", False, False, laptop | {"submit"}, "no record"),
        ("relay after export", "RELAY", True, False, laptop | {"submit"}, "recorded"),
        ("lost independent pin", "RELAY", True, True, laptop - {"expected_hash"},
         "readClaim needs expected_hash"),
        ("no RPC answer", "RELAY", True, None, laptop | {"submit"}, "unknown receipt"),
        ("no receipt or submitter", "RELAY", True, False, laptop, "broadcast needs submit"),
        ("receipt already present", "RELAY", True, True, laptop, "recorded"),
    ]
    for title, role, selected, receipt, devices, expected in cases:
        status, path = scenario(role, selected, receipt, devices)
        print(f"{title:<27} {status:<25} broadcasts={path.count('broadcast')}")
        assert status == expected
        assert ("broadcast" in path) == (title == "relay after export")
        if status == "recorded":
            assert path[-3:] == ["succeeded", "paidSafe", "settled"]
    # A terminal yes on the finished shortcut is not fresh evidence of collection.
    assert walk("WORKER", {"finished": (True,)}, laptop)[0] == "no record"


if __name__ == "__main__":
    main()

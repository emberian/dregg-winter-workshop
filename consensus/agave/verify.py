"""Cold replay. Receiver supplies separate trusted deployment and funded order policy."""

import json
import struct
import subprocess
import sys
from pathlib import Path

from capture import LOADER, PROGRAM, PROGRAM_DATA, dec, h, k

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research/bank"))
from delta import Change, Edge, Image, Route, check, footer

CLOCK = dec("SysvarC1ock11111111111111111111111111111111")


def image(x):
    if x is None:
        return None
    return Image(
        x["lamports"],
        bytes.fromhex(x["owner"]),
        bytes.fromhex(x["data"]),
        x["executable"],
    )


def authenticate(a, w):
    for field in ("genesis", "program", "elf", "version"):
        check(a[field] == w[field], "deployment")
    check(a["program"] == PROGRAM.hex(), "program")
    slot = w["slot"]
    check(0 < slot < 128, "short local run")
    cmd = [
        "target/debug/frozen-cert",
        a["key"],
        str(a["stake"]),
        str(a["version"]),
        str(slot),
        w["block"],
        w["signature"],
        w["bitmap"],
    ]
    check(subprocess.run(cmd, check=False).returncode == 0, "fast certificate")
    bank, last, _ = footer.extract(
        slot, a["version"], bytes.fromhex(w["block"]), w["footer"]
    )
    check(bank.hex() == w["bank"] and last.hex() == w["last"], "footer output")
    nanos = int.from_bytes(bytes.fromhex(w["footer"]["shreds"][1][1])[46:54], "little")
    return _open_bank(w, bank, last, nanos)


def _open_bank(w, bank, last, nanos):
    """Caller supplies a bank from a certificate or authenticated index."""
    slot = w["slot"]
    check(len(last) == 32, "tick length")
    check(len(w["parent_raw"]) == 4096, "parent vector length")
    rows = [
        Change(bytes.fromhex(x["key"]), image(x["old"]), image(x["new"]))
        for x in w["changes"]
    ]
    edge = Edge(
        bytes.fromhex(w["parent_inner"]),
        bytes.fromhex(w["parent_raw"]),
        w["signatures"],
        rows,
    )
    changed = edge.authenticate(bank, last)
    check(CLOCK in changed, "missing Clock")
    clock = changed[CLOCK]
    check(
        not clock.executable
        and clock.owner == dec("Sysvar1111111111111111111111111111111111111")
        and len(clock.data) == 40
        and int.from_bytes(clock.data[:8], "little") == slot,
        "clock",
    )
    [old] = [row.old for row in rows if row.key == CLOCK]
    check(
        old is not None
        and not old.executable
        and old.owner == clock.owner
        and len(old.data) == 40
        and int.from_bytes(old.data[:8], "little") == slot - 1,
        "old Clock",
    )
    # Transactions see the parent timestamp. The footer updates Clock at freeze.
    now = int.from_bytes(old.data[32:], "little", signed=True)
    frozen = int.from_bytes(clock.data[32:], "little", signed=True)
    check(
        0 < now <= frozen and (nanos is None or frozen == nanos // 10**9),
        "footer clock",
    )
    return rows, changed, now


def deployment(a, changed):
    check(PROGRAM in changed and PROGRAM_DATA in changed, "missing code opening")
    program, code = changed[PROGRAM], changed[PROGRAM_DATA]
    check(
        program.owner == LOADER
        and program.executable
        and program.data == struct.pack("<I", 2) + PROGRAM_DATA,
        "program",
    )
    check(
        code.owner == LOADER
        and not code.executable
        and code.data[:45] == struct.pack("<IQB", 3, 0, 1) + bytes(32),
        "genesis deployment",
    )
    check(h(code.data[45:]).hex() == a["elf"], "ELF")
    return code


def accept(a, p, w, credit=False):
    """Run7 control requires externally replayed deployment history."""
    record = _project(a, p, w["slot"], authenticate(a, w), credit)
    check(record.hex() == w["record"], "record")
    return record


def _project(a, p, slot, verified, credit):
    rows, changed, now = verified
    check(
        slot == p["slot"] and p["genesis"] == a["genesis"],
        "requested network or slot",
    )
    route = Route(
        bytes.fromhex(a["genesis"]),
        PROGRAM,
        p["tier"],
        bytes.fromhex(p["terms"]),
        bytes.fromhex(p["pin"]),
    )
    record = route.record(changed)
    check(
        record[145:177].hex() == p["payer"] and record[177:].hex() == p["payee"],
        "record",
    )
    stamp = int.from_bytes(record[137:145], "big")
    [marker] = [r for r in rows if r.key == record[64:96]]
    if credit:
        check(
            marker.old is not None
            and marker.old.owner == PROGRAM
            and not marker.old.executable
            and marker.old.data == marker.new.data
            and marker.old.lamports + 1 == marker.new.lamports
            and stamp <= now,
            "later credit",
        )
    else:
        check(
            stamp == now
            and (
                marker.old is None
                or (
                    marker.old.owner == bytes(32)
                    and not marker.old.data
                    and not marker.old.executable
                )
            ),
            "creation",
        )
    return record


def observe_credits(anchor, requests, witness):
    """One certified code opening, many receiver-selected historical reads.

    The caller pins the anchor and the requests. This local profile observes
    one-lamport credits only. No claimed result or route comes from the archive.
    """
    check(0 < len(requests) <= 64, "read budget")
    verified = authenticate(anchor, witness)
    return _credits(anchor, requests, witness, verified)


def _credits(anchor, requests, witness, verified):
    deployment(anchor, verified[1])
    records = []
    for request in requests:
        record = _project(anchor, request, witness["slot"], verified, True)
        check(
            request["outcome"] == {1: "fill", 2: "expiry"}[record[136]],
            "requested outcome",
        )
        records.append(record)
    return tuple(records)


def verify(d, gate=None, *, recovery=False):
    a = json.loads((d / "anchor.json").read_text())
    policy = json.loads((d / "policy.json").read_text())
    out = {}
    for name in (
        ("credit", "expire", "second")
        if recovery
        else ("fill", "credit", "expire", "second")
    ):
        w = json.loads((d / f"{name}.json").read_text())
        out[name] = accept(
            a,
            policy[name],
            w,
            name == "credit" or policy[name].get("reobserved", False),
        )
        if gate and name != "fill":
            gate(a, policy[name], w, out[name])
        print("verified", name, w["slot"], k(b"JSP2REV1/ACCOUNT/v1" + out[name]).hex())
    check(out["expire"] != out["second"], "delivery identity")
    if recovery:
        return out
    check(out["fill"] == out["credit"], "credit changed outcome")
    w = json.loads((d / "rollback.json").read_text())
    rows, _, _ = authenticate(a, w)
    check(
        w["slot"] == policy["rollback"]
        and all(row.key != out["fill"][64:96] for row in rows),
        "rollback marker",
    )
    return out


if __name__ == "__main__":
    verify(Path(sys.argv[1]))

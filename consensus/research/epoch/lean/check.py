"""Differential replay of the local Agave epoch fixture using lean-Solana-client."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent / "quorum/fixture.json"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def fixed(value, width):
    raw = bytes.fromhex(value)
    require(len(raw) == width and raw.hex() == value, "wrong hex field")
    return raw


def put_tables(work, doc):
    keys = [fixed(k, 48) for k in doc["keys"]]
    votes = [fixed(k, 32) for k in doc["vote_accounts"]]
    pops = [fixed(k, 96) for k in doc["account_bound_pops"]]
    require(len(keys) == len(set(keys)) == len(set(votes)) == len(votes) == len(pops) == 3, "fixture shape")
    # Keep the higher compressed key first in the tie control. A stable
    # stake-only sort would preserve the wrong relative order.
    order = [1, 2, 0]
    (work / "proofs.bin").write_bytes(b"".join(pops[i] for i in order))
    for epoch, weights in enumerate(doc["tables"], 1):
        body = struct.pack("<QQ", epoch, sum(weights))
        for rank in order:
            node = bytes([rank+4]) * 32
            body += votes[rank] + node + struct.pack("<QQ", weights[rank], 0) + keys[rank] + bytes(32)
        (work / ("first.stakes" if epoch == 1 else "second.stakes")).write_bytes(body)


def observe(work, case, version, request=None):
    block = fixed(case["block"], 32)
    signature = fixed(case["signature"], 96)
    bits = fixed(case["bitmap"], 4)
    # One fast aggregate and no rewards, in Alpenglow footer format.
    footer = struct.pack("<BQ", 1, case["slot"]) + block + signature
    footer += struct.pack("<H", len(bits)) + bits + bytes(3)
    row = struct.pack("<QQH", case["epoch"], case["carrier"], version) + footer
    (work / "case.bin").write_bytes(row)
    target = request or case
    (work / "request.bin").write_bytes(struct.pack("<Q", target["slot"]) + fixed(target["block"], 32))
    line = subprocess.check_output([work / "quorum"], cwd=work, text=True)
    if request is not None:
        require(line == "wrong target\n", "unexpected requested-target decision")
        return None
    return None if line == "registration refused\n" else tuple(map(int, line.split()))


def native_verdict(native, work, doc, case, expected, request=None):
    if native is None:
        return
    (work / "authority.json").write_text(json.dumps({k: v for k, v in doc.items() if k != "cases"}))
    (work / "cert.json").write_text(json.dumps(case))
    args = [native, "verify", "authority.json", "cert.json"]
    if request is not None:
        args.extend([str(request["slot"]), request["block"]])
    result = subprocess.run(args, cwd=work,
                            capture_output=True, text=True, check=False)
    require(result.returncode == expected, (case["name"], result.returncode, result.stderr))


def compare(work, doc, native):
    require(doc["first_epoch"] == 1 and doc["slots_per_epoch"] == 32, "schedule")
    require(doc["tables"] == [[50, 30, 20], [49, 30, 21]], "review changed distribution")
    put_tables(work, doc)
    seen = set()
    signed = {}
    for case in doc["cases"]:
        slot, carrier, epoch = case["slot"], case["carrier"], case["epoch"]
        n = {"00020003": 2, "00030007": 3}[case["bitmap"]]
        require(slot in (63, 64) and carrier == slot + 1 and epoch in (1, 2), "case scope")
        seen.add((slot, n, epoch))
        aggregate = (case["block"], case["signature"], case["bitmap"])
        require(signed.setdefault((slot, n), aggregate) == aggregate, "changed aggregate")
        power = sum(doc["tables"][epoch-1][:n])
        require(case["accepted"] is (power >= 80), "native raw decision")
        require(case["target_accepted"] is (slot == 63 or n == 3), "native target decision")
        expected = (slot, slot//32, carrier//32, power, 100, int(case["accepted"]),
                    int(case["target_accepted"]), int(n == 3), 0,
                    int(slot == 64 or n == 3), int(case["target_accepted"]))
        actual = observe(work, case, doc["version"])
        require(actual == expected, (case["name"], actual, expected))
    require(len(seen) == len(doc["cases"]) == 8, "incomplete epoch matrix")
    print("8 Lean/Agave trials matched. Slot 63 carried by 64 uses epoch 1 (80/100), 64 uses epoch 2 (79/100).")
    print("All three signers accepted at both targets. No target passed with missing tables.")
    print("A borrowed same-epoch cache flipped both two-signer decisions. Cold selection restored them.")
    trial = next(c for c in doc["cases"] if c["slot"] == 63 and c["epoch"] == 1
                 and c["bitmap"] == "00020003")
    for request in [dict(trial, slot=64), dict(trial, block="ff"*32)]:
        observe(work, trial, doc["version"], request)
        native_verdict(native, work, doc, trial, 1, request)
    print("A valid certificate cannot answer a different slot or block request.")
    for case, version in [(dict(trial, block="00"*32), doc["version"]),
                          (dict(trial, slot=62), doc["version"]),
                          (trial, doc["version"] ^ 1)]:
        result = observe(work, case, version)
        require(result[3:] == (0, 100, 0, 0, 0, 0, 0, 0), "vote payload changed")
        native_verdict(native, work, dict(doc, version=version), case, 1)
    print("Lean rejected changed block, target and shred version with zero verified stake.")
    require(doc["keys"][2] < doc["keys"][1], "tie order changed")
    tied = dict(doc, tables=[[60, 20, 20], doc["tables"][1]])
    put_tables(work, tied)
    for case, expected in [(trial, 0), (dict(trial, bitmap="00030005"), 1)]:
        result = observe(work, case, doc["version"])
        require(result[3:] == (80*expected, 100, expected, expected, 0, 0, 0, expected), "rank tie")
        native_verdict(native, work, tied, case, 1-expected)
    print("The same aggregate at a 20/20 tie needs ranks 0 and 2. The old bitmap fails.")
    for field in ("vote_accounts", "account_bound_pops"):
        changed = dict(doc, **{field: doc[field][::-1]})
        put_tables(work, changed)
        require(observe(work, trial, doc["version"]) is None, "registration unexpectedly admitted")
        native_verdict(native, work, changed, trial, 2)
    print("Swapped vote addresses and swapped possession proofs both refused.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("fixture", nargs="?", type=Path, default=FIXTURE)
    parser.add_argument("--native", type=Path, help="regenerate fixture with the Agave executable")
    args = parser.parse_args()
    doc = json.loads(args.fixture.read_text())
    if args.native:
        fresh = json.loads(subprocess.check_output([args.native.resolve(), "generate"]))
        require(doc == fresh, "Agave fixture differs")
        doc = fresh
    fork = args.fork.resolve()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        subprocess.run([fork / "bootstrap/leanc", "--whole", "--proven", "", "--kernel", "",
                        "-I", "rt", "-I", "lib", "-I", "client",
                        "-o", work / "quorum", HERE / "Quorum.lean"], cwd=fork, check=True)
        compare(work, doc, args.native.resolve() if args.native else None)


if __name__ == "__main__":
    main()

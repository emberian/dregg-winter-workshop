"""Offline differential. Run inside swarm-build. All archives are test data."""
from pathlib import Path
from types import SimpleNamespace
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "dreggference/scripts"))
from reverse_origin import Origin

def digest(data):
    return bytes.fromhex(subprocess.check_output(
        [HERE / "target/release/bank-xof", "keccak", data.hex()], text=True))


def run(*args, reject=False):
    t = time.monotonic()
    r = subprocess.run([HERE / "target/release/bank-xof", *args], capture_output=True, text=True)
    if reject:
        if r.returncode <= 0 or r.stdout or (args[0]=="verify" and "panicked" in r.stderr):
            raise AssertionError((args, r))
        print("refused", *args)
    else:
        if r.returncode:
            raise AssertionError((args, r.stderr))
        print(*args, round(1000 * (time.monotonic() - t), 2), "ms", r.stderr.strip())
    return r.stdout


def write(path, v):
    Path(path).write_text(json.dumps(v))
    return path


def check(v, policy, mode, name):
    run("prove", v, name, mode)
    result = json.loads(run("accept", v, name, mode, policy))
    assert result == json.loads(run("replay", v, "-", mode, policy))
    records = list(map(bytes.fromhex, result["records"]))
    origin = SimpleNamespace(account=records[-1][:96], digest=digest)
    root, index, branch = Origin.bank_proof(origin, records[-1], records[:-1])
    assert root.hex() == result["root"] and index == len(records) - 1
    print("Origin.bank_proof", root.hex(), index, len(branch))
    return records


def controls():
    v, p = HERE / "marker.json", HERE / "policy.json"
    records = check(v, p, "shared", "good")
    assert check(v, p, "repeat", "repeat") == records
    for mode in ["shared", "packed", "columns"]:
        for fault in ["counter", "splice", "high"]:
            run("prove", v, fault, mode, fault)
            run("verify", v, fault, mode, reject=True)
    assert check(v, p, "columns", "sorted") == records
    run("verify", v, "sorted", "packed", reject=True)
    blob = Path("good").read_bytes()
    for bad in [blob[:2047], blob[:2050], blob[:-1], blob + b"!", blob[:2048]+b"\xff"*4+blob[2052:]]:
        Path("broken").write_bytes(bad)
        run("verify", v, "broken", "shared", reject=True)
    # A full deletion contributes the negative term even with no new image.
    row=json.loads(v.read_text())["changes"][0]
    write("delete.json",dict(json.loads(v.read_text()),changes=[dict(row,old=row["new"],new=None)]))
    run("prove","delete.json","deleted","packed")
    run("verify","delete.json","deleted","packed")
    # A fully valid proof for the same 197-byte record but a different balance.
    wrong = json.loads(v.read_text())
    wrong["changes"][0]["new"]["lamports"] += 1
    write("wrong.json", wrong)
    run("prove", "wrong.json", "wrong", "shared")
    run("verify", "wrong.json", "wrong", "shared")
    run("verify", v, "wrong", "shared", reject=True)
    run("accept", "wrong.json", "wrong", "shared", p, reject=True)
    for field in ["bank", "pin", "genesis", "program", "terms"]:
        policy = json.loads(p.read_text())
        item = policy if field == "bank" else policy["routes"][0]
        item[field] = "00" * (len(item[field]) // 2)
        run("accept", v, "good", "shared", write("bad.json", policy), reject=True)
    row = wrong["changes"][0]
    for changes in [[row, row], [dict(row, old=row["new"])],
                    [dict(row, new=dict(row["new"], lamports=0))]]:
        run("replay", write("bad.json", dict(wrong, changes=changes)), "-", "shared", p, reject=True)
    # The unshared schedule would expand a SlotHistory-sized account
    # past this experimental prover's call budget.
    huge = dict(row, new=dict(row["new"], data="00"*131097))
    run("prove", write("huge.json", dict(wrong, changes=[huge])), "huge", "repeat", reject=True)
    # Force at least one inter-slab cut, multi-chunk parent links and both signs.
    account = row["new"]
    old = dict(account, data="ac" * 16384)
    extra = dict(key="00"*32, old=old, new=dict(old, data=old["data"][:-2]+"ef"))
    write("large.json", dict(wrong, changes=[extra, row]))
    for mode in ["prefix", "shared"]:
        run("prove", "large.json", mode, mode)
        run("verify", "large.json", mode, mode)
    assert Path("prefix").read_bytes()[:2048] == Path("shared").read_bytes()[:2048]
    data = bytearray(Path("shared").read_bytes())
    data[2048] ^= 1
    Path("tamper").write_bytes(data)
    run("verify", "large.json", "tamper", "shared", reject=True)


if __name__ == "__main__":
    args = [Path(path).resolve() for path in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as scratch:
        os.chdir(scratch)
        if args:
            check(*args, "shared", "edge")
        else:
            controls()

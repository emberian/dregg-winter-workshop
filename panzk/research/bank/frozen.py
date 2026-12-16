"""Cold replay and comparison to the existing Origin. Test pins only."""
import json
from pathlib import Path
from subprocess import CalledProcessError
import sys
import tempfile
import time

from check import HERE, Origin, SimpleNamespace, digest, run
from receive import load, receive


def refuses(p, v, wire, schedule):
    try:
        receive(p, v, wire, schedule)
    except (ValueError, CalledProcessError):
        return
    raise AssertionError("unexpected acceptance")


def exercise(policy, v, records, wire, schedule):
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)/"edge"
        source.write_text(json.dumps(v))
        run("prove", source, wire, schedule)
    results = []
    for path in [None, wire]:
        start = time.monotonic()
        result = receive(policy, v, path, schedule)
        print(result.pop("method"), "ms", 1000*(time.monotonic()-start), result["root"])
        results.append(result)
    assert results[0] == results[1]
    assert results[0]["records"] == records
    got = list(map(bytes.fromhex, records))
    origin = SimpleNamespace(account=got[-1][:96], digest=digest)
    root, index, path = Origin.bank_proof(origin, got[-1], got[:-1])
    assert root.hex() == results[0]["root"] and index == len(got)-1
    print("Origin.bank_proof", root.hex(), index, len(path))
    # Neither bank hash nor last tick may come from a self-reported field.
    fake = dict(v, record="", bank="00"*32, last="00"*32)
    assert receive(policy, fake, wire, schedule)["root"] == root.hex()
    refuses(dict(policy, block="00"*32), v, wire, schedule)
    refuses(policy, dict(v, changes=v["changes"][1:]), wire, schedule)
    refuses(policy, dict(v, signatures=v["signatures"]+1), wire, schedule)
    refuses(policy, v, Path(str(wire)+".missing"), schedule)
    if schedule in ("joined", "packed") and policy["block"] == load(HERE/"fixtures/fill.policy.json")["block"]:
        # Run2 joined layout. 2,464 bytes cross the only slab boundary.
        blob = wire.read_bytes()
        first = 2048 + 2464
        second = first
        for _ in range(3):
            second += 4 + int.from_bytes(blob[second:second+4], "little")
        assert first < second < len(blob)
        with tempfile.TemporaryDirectory() as tmp:
            damaged = Path(tmp)/"substitution"
            for offset in (2048, first-1):
                trial = bytearray(blob)
                trial[offset] ^= 1
                damaged.write_bytes(trial)
                refuses(policy, v, damaged, schedule)
            damaged.write_bytes(blob[:first]+blob[second:]+blob[first:second])
            refuses(policy, v, damaged, schedule)
    if len(got)>1:
        for i, route in enumerate(policy["routes"]):
            single = receive(dict(policy,routes=[route]), v, wire, schedule)
            assert single["records"] == [records[i]]
            assert single["root"] == digest(b"JSP2REV1/ACCOUNT/v1"+got[i]).hex()
        refuses(dict(policy,routes=[route,route]),v,wire,schedule)


if __name__ == "__main__":
    schedule, name, *witnesses=sys.argv[1:]
    if witnesses:
        # Offline comparison with E exports. In a live consumer these policy
        # fields must instead come from independent finality and funding pins.
        edges=[load(Path(f)) for f in witnesses]
        v=edges[0]
        assert all(x["changes"]==v["changes"] and x["block"]==v["block"] for x in edges)
        policy={k:v[k] for k in ["slot","version","block"]}
        policy["routes"]=[{k:x[k] for k in ["terms","tier","program","genesis","pin"]} for x in edges]
    else:
        v=load(HERE/"fixtures/fill.json.gz")
        edges=[v]
        policy=load(HERE/"fixtures/fill.policy.json")
    exercise(policy,v,[x["record"] for x in edges],Path(name),schedule)

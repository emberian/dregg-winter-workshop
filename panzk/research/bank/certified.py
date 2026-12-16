"""Run E's local single-validator fast certificate before F. No RPC or publication."""
import argparse
import json
from pathlib import Path
import subprocess
from receive import HERE, load, receive
from footer import check


def decode(s):
    n = 0
    for c in s:
        n = 58 * n + "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".index(c)
    return n.to_bytes(32, "big").hex()


CLOCK = decode("SysvarC1ock11111111111111111111111111111111")
SYSVAR = decode("Sysvar1111111111111111111111111111111111111")


def certified(anchor, orders, edge, archive, schedule, cert, credit=False, registration=None, fragments=None):
    # Anchor and orders are independently supplied by the receiver. Checking
    # the ELF label here cannot establish the historical loader state.
    for field in ("genesis", "program", "elf", "version"):
        check(anchor[field] == edge[field], "deployment")
    slot = edge["slot"]
    check(0 < slot < 128, "short local epoch")
    subprocess.run([cert, anchor["key"], str(anchor["stake"]), str(anchor["version"]),
                    str(slot), edge["block"], edge["signature"], edge["bitmap"]],
                   stdout=subprocess.DEVNULL, check=True)
    routes = []
    for order in orders:
        check(order["slot"] == slot and order["genesis"] == anchor["genesis"], "order scope")
        routes.append(dict(program=anchor["program"], genesis=anchor["genesis"],
                           tier=order["tier"], terms=order["terms"], pin=order["pin"]))
    policy = dict(block=edge["block"], slot=slot, version=anchor["version"], routes=routes)
    if schedule in ("fragment","frontier","reuse","cached","classical-reuse","classical-cached"):
        check(registration is not None, "missing local registration")
        for field in ("program","genesis","elf"):
            check(registration[field] == anchor[field], "wrong registration")
        policy["registration"] = registration
        policy["fragment_sha256"] = anchor["fragment_sha256"]
    result = receive(policy, edge, archive, schedule, fragments)
    rows = {bytes.fromhex(row["key"]).hex(): row for row in edge["changes"]}
    clock = rows[CLOCK]["new"]
    data = bytes.fromhex(clock["data"])
    check(clock["owner"] == SYSVAR and not clock["executable"] and len(data)==40
          and int.from_bytes(data[:8],"little")==slot, "clock")
    # Agave 4.5 Alpenglow updates the slot before executing but retains
    # parent time until the footer. Scope this to consecutive local slots.
    before = rows[CLOCK]["old"]
    check(before and before["owner"] == SYSVAR and not before["executable"], "old clock")
    prior = bytes.fromhex(before["data"])
    check(len(prior)==40 and int.from_bytes(prior[:8],"little")==slot-1, "parent slot")
    now = int.from_bytes(prior[32:], "little", signed=True)
    frozen = int.from_bytes(data[32:], "little", signed=True)
    nanos = int.from_bytes(bytes.fromhex(edge["footer"]["shreds"][1][1])[46:54],"little")
    check(0 < now <= frozen == nanos // 10**9, "freeze time")
    for order, text in zip(orders, result["records"], strict=True):
        record = bytes.fromhex(text)
        check(record[145:177].hex()==order["payer"] and record[177:].hex()==order["payee"],
              "settlement parties")
        if "outcome" in order:
            check(order["outcome"] == ("fill" if record[136] == 1 else "expiry"), "wrong outcome")
        stamp = int.from_bytes(record[137:145], "big")
        row = rows[record[64:96].hex()]
        old = row["old"]
        if credit:
            check(old is not None and old["owner"]==anchor["program"] and not old["executable"]
                  and old["data"]==row["new"]["data"] and stamp<=now
                  and old["lamports"]+1==row["new"]["lamports"], "later credit")
        else:
            check(stamp==now and (old is None or (old["owner"]=="00"*32
                  and not old["data"] and not old["executable"])), "creation")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("anchor", type=Path)
    p.add_argument("orders", type=Path)
    p.add_argument("edge", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("names", nargs="+")
    p.add_argument("--credit", action="store_true")
    p.add_argument("--schedule", default="joined")
    p.add_argument("--cert", type=Path, default=HERE.parents[2]/"consensus/agave/target/debug/frozen-cert")
    p.add_argument("--registration", type=Path, help="receiver-enrolled deployment. Never use an untrusted export here")
    a = p.parse_args()
    pins = load(a.orders)
    print(json.dumps(certified(load(a.anchor), [pins[n] for n in a.names], load(a.edge),
                               a.proof, a.schedule, a.cert, a.credit,
                               load(a.registration) if a.registration else None)))

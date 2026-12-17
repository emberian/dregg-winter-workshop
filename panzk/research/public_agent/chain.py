"""One independently authenticated Run10 clock input per turn.

The reader pins the slot-2 BlockId and the sole Agave 4.5 epoch-zero voter
independently of the packets. The caller must authenticate a resumed state
or replay from initial(). The footer time describes freeze, not execution.
A header alone establishes no account, transaction or settlement outcome.
"""

import gzip
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FIXTURE = HERE / "fixtures/run10-headers.json.gz"
CERT = ROOT / "consensus/agave/target/debug/frozen-cert"
sys.path.insert(0, str(HERE.parent / "bank"))
from receive import FOOTER_OPEN, check, opening

HEADER = struct.Struct("<BQIH IHBH")

# Same network and voter as consensus/research/deployment/pins.json.
GENESIS = "35d65c95f1c54c0b7e1e95c08ae1f85f6b2e482049711e0d86c8f6651f37ac5f"
VOTER = ("8c28d96c58cc661be8d0ec49f3dfc2e74b5c30e6897e227e1099c65504b32263"
         "e91a3df1547744e4377a464e172bd3ea")
STAKE = 999999997717120
VERSION = 64091
PRIOR = "1151fe1f1768bc86d05f34c83ca6e331f3170f24385ba48afd416500668eee16"
START, LAST = 2, 13


def initial():
    return {"slot": START, "block": PRIOR}


def packets(path=FIXTURE):
    """Read bounded untrusted inputs. Only advance authenticates an input."""
    with gzip.open(path, "rb") as file:
        raw = file.read(65537)
    check(len(raw) <= 65536, "oversized header fixture")
    items = json.loads(raw)
    check(type(items) is list and len(items) == LAST - START, "incomplete header fixture")
    return items


def _hex(text, n):
    check(type(text) is str and len(text) == 2*n, "hex field width")
    raw = bytes.fromhex(text)
    check(raw.hex() == text, "noncanonical hex")
    return raw


def advance(state, packet, cert=CERT):
    """Check one contiguous successor. Return a new public head and frozen facts."""
    check(type(state) is dict and set(state) == {"slot", "block"}, "prior schema")
    old = state["slot"]
    check(type(old) is int and START <= old < LAST, "prior slot")
    parent = _hex(state["block"], 32)
    check(old != START or state == initial(), "wrong initial block")
    fields = {"slot", "block", "signature", "bitmap", "footer"}
    check(type(packet) is dict and set(packet) == fields, "packet schema")
    slot = packet["slot"]
    check(type(slot) is int and slot == old+1, "nonconsecutive slot")
    block = _hex(packet["block"], 32)
    sig = _hex(packet["signature"], 96)
    bitmap = _hex(packet["bitmap"], 4)
    f = packet["footer"]
    check(type(f) is dict and set(f) == {"shreds", "prefix", "parent"}, "footer schema")
    check(type(f["parent"]) is list and len(f["parent"]) == 2
          and type(f["parent"][0]) is int and f["parent"][0] == old
          and _hex(f["parent"][1], 32) == parent, "parent link")
    check(type(f["prefix"]) is list and len(f["prefix"]) <= 1, "unexpected FEC count")
    for root in f["prefix"]:
        _hex(root, 20)
    check(type(f["shreds"]) is list and len(f["shreds"]) == 5, "footer width")
    for piece in f["shreds"]:
        check(type(piece) is list and len(piece) == 3, "shred schema")
        header, body, tail = piece
        check(HEADER.unpack(_hex(header, HEADER.size))[5] == 1, "shred parent distance")
        check(type(body) is str and len(body) <= 1926, "shred body")
        _hex(body, len(body)//2)
        _hex(tail, 152)
    opened = opening(slot, VERSION, block, f)
    check((opened["parent_slot"], opened["parent"]) == (old, parent.hex()),
          "wrong authenticated predecessor")
    # Fixed receiver-owned verifier and stake. The signed target is this
    # slot and BlockId. Only the extractor needs the successor carrier.
    command = [str(cert), VOTER, str(STAKE), str(VERSION), str(slot),
               block.hex(), sig.hex(), bitmap.hex()]
    try:
        result = subprocess.run(command, capture_output=True, timeout=10, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError("certificate verifier unavailable") from exc
    check(result.returncode == 0, "invalid fast certificate")
    head = {"slot": slot, "block": block.hex()}
    return head, dict(head, bank=opened["bank"], tick=opened["last"], time_ns=opened["producer_ns"])


def export_run10(directory, output, cert=CERT):
    """Use the native read-only exporter on a stopped Run10 ledger."""
    tool = os.environ.get("RUN10_HEADERS", ROOT / "consensus/target/debug/run10-headers")
    subprocess.run([tool, "--extract", directory, "--file", output, "--cert", cert], check=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert", type=Path, default=CERT)
    parser.add_argument("--extract", type=Path, help="stopped Run10 directory")
    parser.add_argument("--file", type=Path, default=FIXTURE)
    args = parser.parse_args()
    if args.extract:
        export_run10(args.extract, args.file, args.cert)
    else:
        tip = initial()
        for item in packets(args.file):
            tip, signal = advance(tip, item, args.cert)
            print(json.dumps(signal, sort_keys=True))

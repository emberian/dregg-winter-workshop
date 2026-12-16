#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["solders==0.29.0"]
# ///
"""Resume the exact Devnet verifier buffer after an interrupted CLI upload."""
import argparse
import hashlib
import json
import runpy
import struct
import time
from pathlib import Path
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey

pool = runpy.run_path(str(Path(__file__).with_name("fi-provision-pool.py")))
check, loader, writer = pool["check"], pool["LOADER"], pool["WRITER"]
buffer = Pubkey.from_string("DHYSFsTDPTvxbQstzxC7ebJrNu8D1LAGJjccq2CjjC6F")
expected = "9ba6096c6d62187f3947a7e2e899561ed73f33cf1f31d4c5e59192e895c2bca3"


def write(ix, data):
    return Instruction(loader, struct.pack("<IIQ", 1, ix, len(data)) + data,
                       [AccountMeta(buffer, False, True), AccountMeta(writer, True, False)])


def missing(rpc, source, width):
    header = struct.pack("<IB", 1, 1) + bytes(writer)
    raw = pool["unpack"](rpc.account(buffer), loader, len(header) + len(source))
    check(raw.startswith(header), "different buffer or authority")
    remote = raw[len(header):]
    return [(i, source[i:i+width]) for i in range(0, len(source), width)
            if remote[i:i+width] != source[i:i+width]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    # The v1 envelope admits 4096 bytes, but this loader rejects 3800-byte writes.
    parser.add_argument("--width", type=int, choices=[960], default=960)
    parser.add_argument("--apply", type=Path, metavar="DEVNET_WRITER_KEYPAIR")
    a = parser.parse_args()
    source = a.binary.read_bytes()
    check(hashlib.sha256(source).hexdigest() == expected, "wrong executable")
    rpc = pool["Devnet"](13_000_000, True)
    check(not rpc.account(pool["VERIFIER"]), "program already deployed")
    for attempt in range(6):
        todo = missing(rpc, source, a.width)
        print("remaining writes", len(todo), "fee reserved", rpc.reserved, flush=True)
        if not todo:
            print("Complete. Buffer matches SHA256", expected, flush=True)
            return
        rpc.simulate([write(*todo[0])], 0)
        if not a.apply:
            return
        if rpc.signer is None:
            try:
                rpc.signer = Keypair.from_bytes(bytes(json.loads(a.apply.read_bytes())))
            except Exception:
                raise RuntimeError("invalid keypair") from None
            check(rpc.signer.pubkey() == writer, "unexpected authority")
        for idx in range(0, len(todo), 40):
            blockhash = rpc.blockhash()
            for pos, block in todo[idx:idx+40]:
                rpc.send([write(pos, block)], blockhash, confirm=False)
            print("pass", attempt+1, "sent", min(idx+40, len(todo)), "of", len(todo), flush=True)
        time.sleep(3)
    check(not missing(rpc, source, a.width), "unconfirmed writes remain")


if __name__ == "__main__":
    main()

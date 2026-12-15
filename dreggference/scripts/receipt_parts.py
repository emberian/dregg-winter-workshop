"""Locally post, reconstruct and cold-check an independently pinned SemVM DAG.
This test uses no public RPC. Anvil checks only chunk delivery.
"""

import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_jaune import compile_programs
from row_effects import local_osaka, transaction_sender, word

CHUNK = 96 * 1024


def digest(rpc, data):
    return bytes.fromhex(rpc("web3_sha3", "0x" + data.hex())[2:])


def manifest(rpc, raw):
    if not 0 < len(raw) <= 8 * CHUNK:
        raise ValueError("unsupported receipt length")
    pieces = [raw[i : i + CHUNK] for i in range(0, len(raw), CHUNK)]
    header = word(len(raw)) + b"".join(digest(rpc, p) for p in pieces).ljust(256, b"\0")
    return digest(rpc, header), [header + word(i) + p for i, p in enumerate(pieces)]


def recover(rpc, address, root):
    topic = digest(rpc, b"Part(bytes32,uint256,bytes32)")
    logs = rpc(
        "eth_getLogs",
        {
            "address": address,
            "fromBlock": "0x0",
            "toBlock": "latest",
            "topics": ["0x" + topic.hex(), "0x" + root.hex()],
        },
    )
    chunks = {}
    for event in logs:
        tx = rpc("eth_getTransactionByHash", event["transactionHash"])
        if tx["to"] != address:
            continue  # this experiment recovers only direct submissions
        packet = bytes.fromhex(tx["input"][2:])
        j = int(event["topics"][2], 16)
        if (
            len(packet) <= 320
            or digest(rpc, packet[:288]) != root
            or packet[288:320] != word(j)
            or digest(rpc, packet[320:]) != packet[32 + 32 * j : 64 + 32 * j]
        ):
            continue
        chunks[j] = packet[320:]
    if not chunks or set(chunks) != set(range(len(chunks))):
        return None
    raw = b"".join(chunks[i] for i in range(len(chunks)))
    return raw if manifest(rpc, raw)[0] == root else None


def publish(rpc, address, raw):
    root, parts = manifest(rpc, raw)
    writers = [transaction_sender(rpc, i) for i in (0, 1)]
    calls = []
    for i, p in enumerate(reversed(parts)):
        if i == 1:
            assert recover(rpc, address, root) is None
        if i == 0:
            writers[0](p[:-1], address, False)
            writers[0](p[:-1] + bytes([p[-1] ^ 1]), address, False)
        r = writers[int(i > 0)](p, address)
        gas = int(r["gasUsed"], 16)
        floor = 21000 + 40 * len(p) - 30 * p.count(0)
        assert floor == gas <= 2**24
        calls.append(gas)
    return root, calls


def run(args):
    init, runtime = compile_programs(["ReceiptParts"], {"parts": "ReceiptParts.prog"})[
        "parts"
    ]
    with local_osaka() as rpc, TemporaryDirectory() as tmp:
        deploy = transaction_sender(rpc)(init)
        address = deploy["contractAddress"]
        assert rpc("eth_getCode", address, "latest") == "0x" + runtime.hex()
        for name, path in [("chain", args.frame), ("diamond", args.dag)]:
            raw = path.read_bytes()
            if name == "chain":
                n = int.from_bytes(raw[:8], "little")
                assert (
                    0 < n <= len(raw) - 8
                    and not any(raw[8 + n :])
                    and raw[8:12] == b"SSP1"
                )
                raw = raw[8 : 8 + n]
            root, calls = publish(rpc, address, raw)
            restored = recover(rpc, address, root)
            assert restored == raw
            report = {
                "kind": name,
                "bytes": len(raw),
                "zeros": raw.count(0),
                "root": root.hex(),
                "gas": sum(calls),
                "calls": calls,
                "runtime": len(runtime),
                "deploymentGas": int(deploy["gasUsed"], 16),
                "onchainProofCheck": False,
            }
            if name == "diamond":
                dest = Path(tmp) / "recovered"
                dest.write_bytes(restored)
                res = subprocess.run(
                    [args.verifier, "verify", args.pin, dest],
                    check=True,
                    capture_output=True,
                    text=True,
                    env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="2"),
                )
                assert "cold decision" in res.stdout
                report["native"] = res.stdout.strip().splitlines()
            print(json.dumps(report), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("frame", "dag", "pin", "verifier"):
        cli.add_argument("--" + arg, type=Path, required=True)
    if not __debug__:
        cli.error("enable assertions")
    run(cli.parse_args())

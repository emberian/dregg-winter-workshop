"""Check the original joint-zero packet's sampling and membership on local Osaka."""

import argparse
import hashlib
import json
from pathlib import Path
from keccak_openings import (
    HERE,
    compile_control,
    flip,
    local_osaka,
    sig,
    transaction_sender,
    word,
)


def compile_packet():
    files = ["KeccakOpenings", "BankSampling", "BankPacket"]
    parts = []
    for name in files:
        text = (HERE / (name + ".sol")).read_text()
        parts.extend(
            line
            for line in text.splitlines()
            if not line.startswith(("import ", "// SPDX", "pragma "))
        )
    return compile_control(
        "pragma solidity ^0.8.30;\n" + "\n".join(parts), "BankPacket"
    )


def extract(trace):
    # Only supply positions and the 40-byte symbols elided by the Rust PCS.
    # The contract derives the next positions, checks both sets and hashes.
    first, second = json.loads((trace / "trees.json").read_text())
    inner = {q: bytes.fromhex(f) for q, f in second["leaves"]}
    indices = [q for q, _ in first["leaves"]]
    return b"".join(q.to_bytes(2, "big") for q in indices) + b"".join(
        inner[q >> 3][(q % 8) * 40 : (q % 8 + 1) * 40] for q in indices
    )


def exercise(registration, packet, trace):
    pin = hashlib.sha256(registration.read_bytes()).digest()
    manifest = (packet / "manifest.json").read_bytes()
    proof = (packet / "proof.bin").read_bytes()
    advice = extract(trace)
    selector = sig("check(bytes,bytes,bytes)")
    code = compile_packet()

    def call(meta=manifest, wire=proof, side=advice):
        head = selector
        tail = bytearray()
        for part in (meta, wire, side):
            head += word(96 + len(tail))
            tail += word(len(part)) + part + bytes(-len(part) % 32)
        return head + tail

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        created = send(code + pin)
        address = created["contractAddress"]
        data = call()
        answer = rpc("eth_call", dict(data="0x" + data.hex(), to=address), "latest")
        statement = (trace / "statement.hex").read_text()[:64]
        frame = (trace / "frame.hex").read_text()
        assert answer[:130] == "0x" + statement + frame, answer
        body_gas = int(answer[130:], 16)
        receipt = send(data, address)
        tx = rpc("eth_getTransactionByHash", receipt["transactionHash"])
        assert int(tx["r"], 16) and int(tx["s"], 16)
        other = send(code + flip(pin, 0))["contractAddress"]
        send(data, other, success=False)
        controls = ["registration"]
        floor = 21000 + 40 * len(data) - 30 * data.count(0)
        assert int(receipt["gasUsed"], 16) == floor
        # One repeated inner query is enough to distinguish the two counts.
        trees = json.loads((trace / "trees.json").read_bytes())
        counts = [len(tree["leaves"]) for tree in trees]
        assert counts[0] == len(advice) // 42
        assert counts[1] == len({q >> 3 for q, _ in trees[0]["leaves"]})
        for name, bad in [
            ("manifest", call(meta=flip(manifest, 128))),
            ("trailing", call(wire=proof + b"!")),
            ("index", call(side=flip(advice, 1))),
            ("elided", call(side=flip(advice, len(advice) - 1))),
            ("short-advice", call(side=advice[:-1])),
            ("duplicate-query", call(side=advice[:2] + advice[:2] + advice[4:])),
            ("out-of-order", call(side=advice[2:4] + advice[:2] + advice[4:])),
            ("extra-advice", call(side=advice + bytes(42))),
        ]:
            send(bad, address, success=False)
            controls.append(name)
        for name, pos in [
            ("child0", 0),
            ("child1", 2048),
            ("length", 4096),
            ("outer", 4116),
            ("inner", 7252),
            ("wiring", 8432),
            ("magic", 10516),
            ("root", 10524),
            ("batch", 10580),
            ("lanes", 12628),
            ("sumcheck", 15196),
            ("fold", 16724),
            ("inner-root", 17452),
            ("final", 17508),
            ("base-length", 58516),
            ("base", 58524),
            ("sibling", len(proof) - 17),
            ("nonce", len(proof) - 16),
            ("canopy", len(proof) - 1),
        ]:
            send(call(wire=flip(proof, pos)), address, success=False)
            controls.append(name)
        return dict(
            key=statement,
            frame=frame,
            packet_sha256=hashlib.sha256(proof + manifest).hexdigest(),
            calldata=len(data),
            advice=len(advice),
            body_gas=body_gas,
            gas=int(receipt["gasUsed"], 16),
            floor=floor,
            leaves=counts,
            deployment=int(created["gasUsed"], 16),
            refused=controls,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["registration", "packet", "trace"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(exercise(args.registration, args.packet, args.trace), indent=2))

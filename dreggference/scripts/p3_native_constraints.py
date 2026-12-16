"""Emit P3NativeConstraints from Lean using warm dependencies in an isolated run.

--emit writes unlinked creation programs. A positional fixture is a raw
deferred terminal frame from p3_constraints.payload or the corresponding
native PCS internal call. Testing it separately does not verify a proof.
"""

import argparse
from pathlib import Path

from p3_native_jaune import compile_programs
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender


def name(rate):
    return {5: "constraints.bin", 8: "constraints-r8.bin"}[rate]


def emit_many(rates):
    specs = {f"rate{rate}": f"P3NativeConstraints.prog {rate}" for rate in rates}
    programs = compile_programs(["P3Wide", "P3NativeConstraints"], specs)
    return {rate: programs[f"rate{rate}"][0] for rate in rates}


def emit(rate):
    return emit_many([rate])[rate]


def test(programs, paths):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        addresses = {r: send(code)["contractAddress"] for r, code in programs.items()}
        for path in paths:
            wire = path.read_bytes()
            (rate,) = (r for r in programs if len(wire) == 2472 + PROFILES[r].fold)
            n0, n1, n2 = PROFILES[rate].counts
            target = addresses[rate]
            result = rpc(
                "eth_call", {"to": target, "data": "0x" + wire.hex()}, "latest"
            )
            assert int(result, 16) == 1
            gas = int(send(wire, target)["gasUsed"], 16)
            intrinsic = 21000 + 16 * len(wire) - 12 * wire.count(0)
            print(
                path.name,
                "rate",
                rate,
                "gas",
                gas,
                "above intrinsic",
                gas - intrinsic,
                flush=True,
            )
            changes = [
                216,
                768,
                792,
                816,
                840,
                864,
                888,
                1080,
                1272,
                1464,
                1704,
                2503,
                2503 + 32 * n0,
                2503 + 32 * (n0 + n1),
                2503 + 32 * (n0 + n1 + n2),
                len(wire) - 1,
            ]
            # Every final-polynomial coefficient and every coordinate of
            # one query in each tree exercises the fused two-variable fold
            # and the remaining single-variable folds independently.
            changes += [1704 + 24 * i for i in range(32)]
            point_start = 2472 + 32 * (n0 + n1 + n2)
            for count, width in ((n0, 13), (n1, 9), (n2, 5)):
                changes += [point_start + 32 * i + 31 for i in range(width)]
                point_start += 32 * count * width
            changes = sorted(set(changes))
            for i in changes:
                bad = bytearray(wire)
                bad[i] ^= 1
                send(bad, target, False)
            send(wire[:-1], target, False)
            send(wire + b"\0", target, False)
            print(path.name, len(changes) + 2, "mutations refused", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frames", nargs="*", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--rate", type=int, choices=PROFILES)
    args = parser.parse_args()
    programs = emit_many([args.rate] if args.rate else list(PROFILES))
    if args.emit:
        args.emit.mkdir(parents=True, exist_ok=True)
        for rate, code in programs.items():
            (args.emit / name(rate)).write_bytes(code)
    if args.frames:
        test(programs, args.frames)

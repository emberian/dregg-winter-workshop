"""Differential test of the Lean EvmDsl STIR kernel on loopback Osaka.

With no arguments, exercise both rates on synthetic rows. Optional fixture
directories supply draws.bin, tree{0,1,2}-rows.bin and final-poly.bin.
--controls compares gas with prior fold.bin and fold-r8.bin init code.
"""

import argparse
import struct
from pathlib import Path
from random import Random

from p3_fold import check_final, payload, reference
from p3_native_jaune import compile_programs
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender


def synthetic(profile, boundary):
    rng = Random(124 + boundary)
    data = bytearray(rng.randbytes(profile.draws + sum(profile.rows)))
    pos = 768
    for count, depth in profile.queries:
        # The first tree covers every Cantor vector individually.
        indices = [0, (1 << depth) - 1] + [1 << i for i in range(depth)]
        indices += [rng.randrange(1 << depth) for _ in range(count - len(indices))]
        struct.pack_into(f">{count}I", data, pos, *indices[:count])
        pos += 4 * count
    if boundary:
        for j in (11, 17, 23):
            data[24 * j : 24 * (j + 2)] = bytes(24) + (1).to_bytes(24, "little")
        data[profile.draws : profile.draws + 128] = b"\xff" * 128
        data[-384:] = b"\xff" * 384
    return data


def check(fixtures, controls):
    cases = {r: [] for r in PROFILES}
    for path in fixtures:
        draws = (path / "draws.bin").read_bytes()
        (profile,) = (p for p in PROFILES.values() if p.draws == len(draws))
        data = payload(path, draws, profile)
        check_final(path, data, profile)
        cases[profile.rate].append((path.name, data))

    programs = compile_programs(
        ["P3Wide", "P3NativeFold"],
        {f"fold{r}": f"P3NativeFold.prog {r}" for r in PROFILES},
    )
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        for rate, profile in PROFILES.items():
            init, runtime = programs[f"fold{rate}"]
            assert len(runtime) <= 24576
            address = send(init)["contractAddress"]
            targets = {"lean": address}
            if controls:
                name = "fold.bin" if rate == 5 else "fold-r8.bin"
                targets["control"] = send((controls / name).read_bytes())["contractAddress"]
            boundary = synthetic(profile, True)
            samples = [("random", synthetic(profile, False)), ("boundary", boundary)]
            for label, data in cases[rate] + samples:
                expected = reference(data, profile)
                assert len(expected) == profile.fold
                gas = {}
                for name, target in targets.items():
                    msg = dict(to=target, data="0x" + data.hex())
                    got = bytes.fromhex(rpc("eth_call", msg, "latest")[2:])
                    assert len(got) == profile.fold
                    if got != expected:
                        word = next(i for i in range(len(got)) if got[i] != expected[i]) // 32
                        raise AssertionError((rate, name, label, "mismatch at word", word))
                    intrinsic = 21000 + 16 * len(data) - 12 * data.count(0)
                    gas[name] = int(send(data, target)["gasUsed"], 16) - intrinsic
                print(rate, label, len(expected), "bytes matched, gas above intrinsic", gas)

            send(boundary, address, False, value=1)
            send(boundary[:-1], address, False)
            send(boundary + b"\0", address, False)
            pos = 768
            for count, depth in profile.queries:
                pos += 4 * count
                bad = bytearray(boundary)
                struct.pack_into(">I", bad, pos - 4, 1 << depth)
                send(bad, address, False)
            print(rate, "rejected nonzero value, short and long frames, and all three index overflows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path, nargs="*")
    parser.add_argument("--controls", type=Path)
    args = parser.parse_args()
    check(args.fixtures, args.controls)

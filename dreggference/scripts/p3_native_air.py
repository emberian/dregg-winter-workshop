"""Replay the direct private payment reductions and return the sole pending reading."""

import subprocess
from pathlib import Path

from p3_native_trace import Plan
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender

HERE = Path(__file__).resolve().parent
HEAD = 32 + 1632 + 72 + 1080 + 24


def hash256(data):
    return bytes.fromhex(
        subprocess.check_output(["cast", "keccak"], input=("0x" + data.hex()).encode())
        .decode()
        .strip()[2:]
    )


def key(profile, folded=False, *, salted=False):
    if salted:
        if not folded:
            raise ValueError("S03 requires the folded profile")
        return hash256(
            b"DWWP3S03\x03Pool5/Poly64-192/Keccak256/23/104/4/2/4/ood1/pow0/salt8/fold6/"
            + bytes([profile.rate])
            + Plan().encode()
        )
    return hash256(
        b"DREGG/P3/NATIVE/v1".ljust(32, b"\0")
        + hash256(Plan().encode())
        + bytes([profile.rate | (128 if folded else 0)])
    )


def compile_air(profile, folded, regular, ordinary):
    from p3_native_jaune import compile_programs

    vk = int.from_bytes(key(profile, folded), "big")
    expr = f"P3NativeAir.prog {vk} {int(regular, 16)} {int(ordinary, 16)}"
    return compile_programs(["P3Wide", "P3NativeAir"], {"air": expr})["air"][0]


def test(root, profile):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(init):
            return send(init)["contractAddress"]

        k = deploy((root / "P3NativeRegular.init.bin").read_bytes())
        w = deploy((root / "P3NativeOrdinary.init.bin").read_bytes())
        air = deploy(compile_air(profile, False, k, w))
        for name in ("transfer", "partial", "withdraw"):
            d = root / name
            assert (d / "program.bin").read_bytes() == key(profile)
            public = (d / "public.bin").read_bytes()
            proof = (d / "proof.bin").read_bytes()
            data = public + proof[:HEAD]
            out = bytes.fromhex(
                rpc("eth_call", {"to": air, "data": "0x" + data.hex()}, "latest")[2:]
            )
            assert (
                len(out) == 608
                and out[:32] == proof[:32]
                and out[-24:] == proof[HEAD - 24 : HEAD]
            )
            result = send(data, air)
            print(name, "air", int(result["gasUsed"], 16), "gas")
            (d / "opening-evm.bin").write_bytes(out + proof[HEAD:])
            for i in (0, 320, 352, 384, 2016, 2088, 2112, 3168):
                send(data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :], air, False)


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--rate", type=int, choices=PROFILES, default=5)
    args = cli.parse_args()
    profile = PROFILES[args.rate]
    test(args.root, profile)

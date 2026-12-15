"""Replay the direct private payment reductions and return the sole pending reading."""

import subprocess
from pathlib import Path

from p3_decision import solc
from p3_fold import arithmetic, conversion, pack64
from p3_native_trace import Plan
from p3_profile import NORMAL, PROFILES
from row_effects import local_osaka, transaction_sender, word

HERE = Path(__file__).resolve().parent
COMPILER = Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
HEAD = 32 + 1632 + 72 + 1080 + 24


def hash256(data):
    return bytes.fromhex(
        subprocess.check_output(["cast", "keccak"], input=("0x" + data.hex()).encode())
        .decode()
        .strip()[2:]
    )


def key(profile, folded=False):
    return hash256(
        b"DREGG/P3/NATIVE/v1".ljust(32, b"\0")
        + hash256(Plan().encode())
        + bytes([profile.rate | (128 if folded else 0)])
    )


def source(profile, folded=False):
    s = (HERE / "P3NativeAir.sol.in").read_text()
    load = conversion()
    other = (
        load[load.index("function readFold64") :]
        .replace("readFold", "readMem")
        .replace("calldataload", "mload")
    )
    powers = []
    for i in range(6):
        powers.append(
            f"k:=times(k,xor(1,times(at(v,{i}),{pack64(1 << (1 << i)) ^ 1})))"
        )
    return (
        s.replace("@PROGRAM@", "0x" + key(profile, folded).hex())
        .replace("@ARITHMETIC@", arithmetic())
        .replace("@LOAD@", load + other)
        .replace("@KPOW@", "\n".join(powers))
    )


def compile_air(profile=NORMAL, folded=False):
    return solc(source(profile, folded), COMPILER)


def test(root, profile, code):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(init):
            return send(init)["contractAddress"]

        k = deploy((root / "P3NativeRegular.init.bin").read_bytes())
        w = deploy((root / "P3NativeOrdinary.init.bin").read_bytes())
        air = deploy(code + word(int(k, 16)) + word(int(w, 16)))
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
    code = compile_air(profile)
    print("init", len(code))
    (args.root / "P3NativeAir.init.bin").write_bytes(code)
    test(args.root, profile, code)

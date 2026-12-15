"""Compare two ordinary wiring kernels through a complete native AIR reduction.

Run with a root containing P3NativeRegular.init.bin, P3NativeOrdinary.init.bin
and export{5,8}/{transfer,withdraw}/{public,program,proof}.bin. The baseline
is read from that root. The candidate is recompiled unless --warm is supplied.
The returned bit reading is a pending WHIR claim, with no vault authority.
"""

import argparse
from pathlib import Path

from p3_native_air import HEAD, PROFILES, compile_air, key
from p3_native_jaune import compile_programs, schedule
from p3_native_ordinary import check_schedule
from row_effects import local_osaka, transaction_sender


def compare(root, candidate):
    print("schedule", check_schedule())
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(code):
            return send(code)["contractAddress"]

        regular = deploy((root / "P3NativeRegular.init.bin").read_bytes())
        if candidate is None:
            table, _ = schedule(0)
            book = deploy(
                compile_programs(["P3Wide", "P3NativeOrdinary"], {"book": table})[
                    "book"
                ][0]
            )
            _, expr = schedule(int(book, 16))
            candidate = compile_programs(
                ["P3Wide", "P3NativeOrdinary"], {"ordinary": expr}
            )["ordinary"][0]
        kernels = (
            deploy((root / "P3NativeOrdinary.init.bin").read_bytes()),
            deploy(candidate),
        )
        for rate in (5, 8):
            base = root / f"export{rate}"
            expected = (base / "transfer/program.bin").read_bytes()
            profile = PROFILES[rate]
            folded = expected != key(profile)
            assert expected == key(profile, folded)
            targets = [
                deploy(compile_air(profile, folded, regular, k)) for k in kernels
            ]

            def run(target, data):
                out = rpc(
                    "eth_call", {"to": target, "data": "0x" + data.hex()}, "latest"
                )
                return bytes.fromhex(out[2:]), int(send(data, target)["gasUsed"], 16)

            for tag in ("transfer", "withdraw"):
                fixture = base / tag
                assert (fixture / "program.bin").read_bytes() == expected
                proof = (fixture / "proof.bin").read_bytes()
                data = (fixture / "public.bin").read_bytes() + proof[:HEAD]
                (old, before), (new, after) = [run(t, data) for t in targets]
                assert len(new) == 608 and old == new
                assert new[:32] == proof[:32] and new[-24:] == proof[HEAD - 24 : HEAD]
                print(rate, tag, before, after, "saved", before - after)
                for i in (0, 353, 2016, 3168):
                    send(
                        data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :],
                        targets[1],
                        False,
                    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--warm", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    compare(args.root, args.warm.read_bytes() if args.warm else None)

"""Direct P3 payment compiler. Emits only immutable programs and static tables."""

import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import p3_native_ordinary as ordinary
import p3_native_regular as regular
from p3_decision import solc
from p3_native_air import COMPILER, HERE, compile_air, key
from p3_native_decision import emit, modules
from p3_profile import PROFILES


def bundle(profile, folded, warm, programs):
    def code(name, compile_fn):
        if programs and (programs / name).is_file():
            return (programs / name).read_bytes()
        return compile_fn()

    def hexcode(b):
        return "0x" + b.hex()

    return {
        "rate": profile.rate,
        "folded": folded,
        "key": hexcode(key(profile, folded)),
        "kernels": [hexcode(x) for x in modules(profile, folded, warm)],
        "regular": hexcode(
            code("P3NativeRegular.init.bin", lambda: solc(regular.source(), COMPILER))
        ),
        "ordinary": hexcode(
            code("P3NativeOrdinary.init.bin", ordinary.compile_ordinary)
        ),
        "air": hexcode(compile_air(profile, folded)),
        "router": hexcode(solc((HERE / "NativePayment.sol.in").read_text(), COMPILER)),
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rate", type=int, choices=PROFILES, default=5)
    ap.add_argument("--folded", action="store_true")
    ap.add_argument("--warm", type=Path, help="Warm P3NativePCS subcontracts")
    ap.add_argument(
        "--programs", type=Path, help="Warm ordinary and regular wiring evaluators"
    )
    ap.add_argument(
        "--link",
        nargs=5,
        help="Link the opening verifier to the deployed kernel addresses",
    )
    ap.add_argument(
        "--export-public",
        type=Path,
        help="New directory for the public test packets only",
    )
    ap.add_argument(
        "--wasm", type=Path, help="Direct-only wallet WASM for a fresh Osaka exercise"
    )
    ap.add_argument(
        "--solana-exit", action="store_true",
        help="Withdraw the ETH note recovered from the local signed Solana reservation",
    )
    args = ap.parse_args()
    if args.solana_exit and (args.wasm is None or args.link):
        ap.error("--solana-exit requires --wasm and a fresh deployment")
    profile = PROFILES[args.rate]
    if args.link:
        print("0x" + emit(args.link, profile, args.folded)[0].hex())
    else:
        with TemporaryDirectory() as temp:
            data = bundle(profile, args.folded, args.warm, args.programs)
            if args.wasm is None:
                print(json.dumps(data))
            else:
                target = Path(temp) / "deployment.json"
                target.write_text(json.dumps(data))
                env = dict(
                    os.environ,
                    DSIG_THREADS="2",
                    LEAN_NUM_THREADS="1",
                    CARGO_BUILD_JOBS="2",
                    P3_NATIVE_WASM=str(args.wasm.resolve()),
                    P3_NATIVE_INIT=str(target),
                )
                env.pop("P3_NATIVE_PUBLIC", None)
                if args.export_public:
                    args.export_public.mkdir(mode=0o700)
                    env["P3_NATIVE_PUBLIC"] = str(args.export_public.resolve())
                mode = "--solana-exit" if args.solana_exit else "--settle"
                subprocess.run(
                    ["node", "scripts/evm-check.mjs", mode, "--native"],
                    cwd=HERE.parent / "web",
                    env=env,
                    check=True,
                )

"""Direct P3 payment compiler. Emits only immutable programs and static tables."""

import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_air import HERE, key
from p3_native_jaune import NAMES, bundle
from p3_profile import PROFILES

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rate", type=int, choices=PROFILES, default=5)
    ap.add_argument("--folded", action="store_true")
    ap.add_argument(
        "--link",
        nargs=1 + len(NAMES),
        help="Emit Lean bytecode for the vault followed by the proposed CREATE addresses",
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
        "--solana-exit",
        action="store_true",
        help="Withdraw the ETH note recovered from the local signed Solana reservation",
    )
    ap.add_argument(
        "--rfq",
        action="store_true",
        help="Two-wallet atomic exchange with direct proofs",
    )
    args = ap.parse_args()
    if args.rfq and (
        not args.wasm
        or args.solana_exit
        or args.link
        or not args.folded
        or args.export_public
    ):
        ap.error(
            "Use --rfq with --wasm --folded and without --export-public or --solana-exit"
        )
    if args.solana_exit and (args.wasm is None or args.link):
        ap.error("--solana-exit requires --wasm and a fresh deployment")
    profile = PROFILES[args.rate]
    if args.link:
        print(json.dumps(bundle(profile, args.folded, args.link[0], args.link[1:])))
    else:
        with TemporaryDirectory() as temp:
            data = {
                "rate": args.rate,
                "folded": args.folded,
                "key": "0x" + key(profile, args.folded).hex(),
                "names": NAMES,
            }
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
                mode = (
                    "--solana-exit"
                    if args.solana_exit
                    else "--rfq"
                    if args.rfq
                    else "--settle"
                )
                subprocess.run(
                    ["node", "scripts/evm-check.mjs", mode, "--native"],
                    cwd=HERE.parent / "web",
                    env=env,
                    check=True,
                )

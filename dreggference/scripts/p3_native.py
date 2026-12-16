"""Direct P3 payment compiler. Emits only immutable programs and static tables."""

import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_air import HERE, key
from p3_native_jaune import JOINT, NAMES, bundle
from p3_profile import PROFILES

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rate", type=int, choices=PROFILES, default=5)
    ap.add_argument("--folded", action="store_true")
    ap.add_argument(
        "--link",
        nargs="+",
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
    ap.add_argument(
        "--batch",
        action="store_true",
        help="Independent funded payments sharing the wiring check",
    )
    ap.add_argument("--axis-prover", type=Path, help="Local p3_batch_axis executable")
    ap.add_argument("--width", type=int, choices=(8, 16), default=8)
    ap.add_argument("--delivery", action="store_true")
    ap.add_argument(
        "--salted", action="store_true", help="isolated S03 salted delivery profile"
    )
    ap.add_argument("--split", action="store_true", help="Use three independent output recipients")
    ap.add_argument("--pair-notes", action="store_true", help="Redeem two independent incoming notes per recipient")
    ap.add_argument("--cash-out", action="store_true", help="One-call S03 withdrawal with no private outputs")
    args = ap.parse_args()
    if args.cash_out and (not args.salted or args.split or args.pair_notes):
        ap.error("--cash-out requires --salted delivery without --split or --pair-notes")
    if args.pair_notes and (not args.batch or not args.salted or args.split):
        ap.error("--pair-notes needs --batch --salted without --split")
    if args.split and not args.salted:
        ap.error("--split requires --salted delivery")
    if args.salted and (not args.delivery or args.export_public):
        ap.error("--salted requires --delivery, without packet export")
    if args.rfq and args.salted and (args.rate != 8 or args.split or args.cash_out):
        ap.error("S03 quotes require rate 8 without --split or --cash-out")
    if args.delivery and (
        (args.rfq and not args.salted)
        or args.solana_exit
        or not args.folded
        or (not args.link and not args.wasm)
    ):
        ap.error("delivery needs folded WASM")
    if args.width != 8 and not args.batch:
        ap.error("--width is for --batch")
    names = NAMES + JOINT if args.batch else NAMES
    if args.link and len(args.link) != 1 + len(names):
        ap.error("wrong CREATE sequence length")
    if args.batch and (
        not args.folded
        or args.rfq
        or args.solana_exit
        or args.export_public
        or (not args.link and not (args.axis_prover and args.wasm))
    ):
        ap.error(
            "batch requires --folded --axis-prover EXE --wasm FILE without RFQ or Solana exit"
        )
    if args.axis_prover and not args.batch:
        ap.error("--axis-prover requires --batch")
    if args.rfq and (
        (not args.wasm and not (args.link and args.salted))
        or args.solana_exit
        or (args.link and not args.salted)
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
        print(
            json.dumps(
                bundle(
                    profile,
                    args.folded,
                    args.link[0],
                    args.link[1:],
                    joint=args.batch,
                    width=args.width,
                    delivery=args.delivery,
                    salted=args.salted,
                    quote=args.rfq and args.salted,
                )
            )
        )
    else:
        with TemporaryDirectory() as temp:
            data = {
                "rate": args.rate,
                "folded": args.folded,
                "key": "0x" + key(profile, args.folded, salted=args.salted).hex(),
                "names": names,
                "batch": args.batch,
                "width": args.width,
                "delivery": args.delivery,
                "salted": args.salted,
                "quote": args.rfq and args.salted,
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
                env["P3_PAIR_NOTES"] = "1" if args.pair_notes else "0"
                env["P3_CASH_OUT"] = "1" if args.cash_out else "0"
                env["P3_SPLIT"] = "1" if args.split else "0"
                env["P3_NATIVE_FORMAT"] = "DWWP3S03" if args.salted else "DWWP3N01"
                env.pop("P3_NATIVE_PUBLIC", None)
                if args.batch:
                    env["P3_AXIS_PROVER"] = str(args.axis_prover.resolve(strict=True))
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

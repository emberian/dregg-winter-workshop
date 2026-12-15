"""Run the opt-in local browser + Osaka tests with isolated warm helper builds.

Provide a matching dsig-binfield rlib for the algebraic variants. Playwright,
WASM and ROW_TEST_BINARY resolution are the same as evm-check.mjs --settle.
"""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import row_accumulate
import row_layer_check

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=["layers", "stream", "service", "direct"])
    cli.add_argument("--rlib", type=Path)
    cli.add_argument(
        "--join",
        action="store_true",
        help="verify the last five terms early, share Y in the last call",
    )
    p3 = cli.add_mutually_exclusive_group()
    p3.add_argument(
        "--p3-rlib",
        type=Path,
        help="Build a local dot prover against the warm p3_binary_field library",
    )
    p3.add_argument(
        "--p3-driver",
        type=Path,
        help="Require a Plonky3 residual using the compiled p3_words helper",
    )
    cli.add_argument(
        "--p3-warm", type=Path, help="Directory of warm verifier creation code"
    )
    cli.add_argument(
        "--p3-swap",
        action="store_true",
        help="Also prove the same sum with the two operands exchanged",
    )
    cli.add_argument("--resident", action="store_true")
    cli.add_argument("--tower", type=Path)
    cli.add_argument("--reduce", action="store_true")
    cli.add_argument("--phi", action="store_true")
    cli.add_argument("--rfq", action="store_true")
    cli.add_argument("--standard128", action="store_true")
    cli.add_argument("--byte-dir", type=Path)
    args = cli.parse_args()
    use_p3 = args.p3_driver or args.p3_rlib
    if use_p3 and (args.mode in ("stream", "service") or args.rfq):
        cli.error("Plonky3 payment uses the individual direct or layers verifier")
    if (args.p3_swap or args.p3_warm) and not use_p3:
        cli.error("--p3-swap and --p3-warm require --p3-driver or --p3-rlib")
    if args.join and not args.phi:
        cli.error("--join requires --phi")
    if (
        args.rfq or args.phi or args.reduce or args.tower or args.resident
    ) and args.mode == "service":
        cli.error("the conditional service requires the normal solo verifier")
    if (args.phi or args.mode in ("layers", "stream")) and not args.rlib:
        cli.error("provide --rlib with the warm binary field implementation")
    env = dict(os.environ, DSIG_THREADS="2", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2")
    # Do not let a previous shell experiment change the selected route.
    for key in (
        "ROW_P3_DRIVER",
        "ROW_P3_SWAP",
        "ROW_P3_BUNDLE",
        "ROW_JOIN_PHI",
        "ROW_RESIDENT",
        "ROW_TOWER",
        "ROW_REDUCE",
        "ROW_BYTE_DIR",
        "ROW_PHI_PROVER",
        "ROW_LAYER_PROVER",
        "ROW_PAIR_PROVER",
    ):
        env.pop(key, None)
    if args.join:
        env["ROW_JOIN_PHI"] = "1"
    if args.resident:
        env["ROW_RESIDENT"] = "1"
    if args.tower:
        env["ROW_TOWER"] = str(args.tower.resolve())
    if args.reduce:
        env["ROW_REDUCE"] = "1"
    if args.byte_dir:
        env["ROW_BYTE_DIR"] = str(args.byte_dir.resolve())
    with TemporaryDirectory() as directory:
        root = Path(directory)
        if use_p3:
            import p3_dot

            if args.p3_rlib:
                import p3_words

                args.p3_driver = root / "dot-helper"
                p3_words.compile_kernel(args.p3_rlib.resolve(), args.p3_driver)

            p3_dot.prepare(root, env, args.p3_driver, args.p3_warm)
            if args.p3_swap:
                env["ROW_P3_SWAP"] = "1"

        if args.phi:
            import row_phi

            env["ROW_PHI_PROVER"] = str(
                row_phi.compile_prover(root, args.rlib.resolve())
            )
        if args.mode in ("layers", "stream"):
            env["ROW_LAYER_PROVER"] = str(
                row_layer_check.compile_prover(root, args.rlib.resolve())
            )
        if args.mode == "stream":
            env["ROW_PAIR_PROVER"] = str(
                row_accumulate.compile_prover(root, args.rlib.resolve())
            )
        cmd = ["node", "scripts/evm-check.mjs", "--rfq" if args.rfq else "--settle"]
        if args.mode != "direct":
            cmd.append("--" + args.mode)
        if args.standard128:
            cmd.append("--standard128")
        subprocess.run(
            cmd, cwd=Path(__file__).resolve().parents[1] / "web", env=env, check=True
        )

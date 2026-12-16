"""Issue a synthetic single-input exit and check it in a second native process."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

from row_program import RC, RHO

HERE = Path(__file__).resolve().parent
LIBS = ("p3_binary_field", "p3_binary_pcs", "p3_challenger", "p3_keccak",
        "p3_merkle_tree", "p3_whir", "p3_multilinear_util", "p3_symmetric", "postcard", "rand")


def build(deps, exe, env, browser=False, two_trees=False):
    opts = ["rustc", "--edition=2024", "-O", "-C", "codegen-units=1", "-L", f"dependency={deps}"]
    if two_trees:
        opts += ["--cfg", "exit_two_trees"]
    libs = LIBS if browser else (*LIBS, "serde_json")
    if browser and (deps.parents[2] / "cosets").is_file():
        marker = runpy.run_path(str(HERE.parent / "web/scripts/p3-native-build.py"))["marker"]
        release = HERE.parents[1] / "target/wasm32-unknown-unknown/release"
        opts += ["--cfg", "p3_stream_salts", "--cfg", "p3_cosets",
                 "-L", f"dependency={release / 'deps'}",
                 "-L", f"dependency={release.parents[1] / 'release/deps'}"]
        manifests = release.glob(".fingerprint/dreggfi-web-vault-*/lib-dreggfi_web_vault.json")
        for manifest in sorted(manifests, key=lambda p: p.stat().st_mtime_ns, reverse=True):
            libraries = {}
            for _, name, _, fingerprint in json.loads(manifest.read_text())["deps"]:
                if name in ("dsig_field", "zeroize"):
                    try:
                        stamp = marker(release, name, fingerprint)
                    except ValueError:
                        continue
                    suffix = stamp.parent.name.split("-")[-1]
                    libraries[name] = release / "deps" / f"lib{name}-{suffix}.rlib"
            if len(libraries) == 2 and all(path.is_file() for path in libraries.values()):
                for name, path in libraries.items():
                    opts.extend(["--extern", f"{name}={path}"])
                break
        else:
            raise RuntimeError("need warm single-threaded dsig_field and zeroize")
        libs += ("p3_binary_dft", "p3_commit", "p3_matrix")
    if browser:
        opts += ["-L", f"dependency={deps.parents[2] / 'release/deps'}", "--target", "wasm32-unknown-unknown", "--crate-type", "cdylib",
                 "-C", "target-feature=+simd128", "-C", "panic=abort", "-C", "strip=symbols"]
    else:
        opts += ["-C", "target-cpu=native"]
    for name in libs:
        lib, = deps.glob(f"lib{name}-*.rlib")
        opts.extend(["--extern", f"{name}={lib}"])
    subprocess.run([*opts, HERE / "p3_exit.rs", "-o", exe], check=True, env=env)


def measure(path):
    from row_effects import local_osaka, transaction_sender
    payload = (path / "request").read_bytes() + (path / "body.bin").read_bytes()
    with local_osaka() as rpc:
        address = rpc("eth_accounts")[1]
        if rpc("eth_getCode", address, "latest") != "0x":
            raise RuntimeError("expected a code-free control account")
        receipt = transaction_sender(rpc)(payload, address)
        gas = int(receipt["gasUsed"], 16)
        if gas != 21000 + 40 * len(payload) - 30 * payload.count(0):
            raise RuntimeError("unexpected calldata charge")
        intrinsic = 21000 + 16 * len(payload) - 12 * payload.count(0)
        print("Osaka data only", len(payload), "bytes,", gas, "gas, no EVM proof check")
        print("Intrinsic", intrinsic, "gas. Execution budget at 5M:",
              5_000_000 - intrinsic if gas <= 5_000_000 else "floor exceeds target")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--deps", type=Path, required=True, help="warm native Plonky3 release/deps")
    cli.add_argument("--browser-target", type=Path, help="warm p3-native-deps.py target")
    cli.add_argument("--meter", action="store_true", help="measure data alone on loopback Anvil")
    cli.add_argument("--out", type=Path, help="New directory for synthetic EVM packet inputs")
    cli.add_argument("--settle", action="store_true", help="Fund and withdraw a fresh browser note on loopback Osaka")
    cli.add_argument("--two-trees", action="store_true", help="Experimental opening schedule (5/4/6)")
    args = cli.parse_args()
    if args.two_trees and args.settle:
        cli.error("the two-tree schedule has no Osaka vault yet")
    if args.settle and (not args.browser_target or args.meter or not __debug__):
        cli.error("--settle requires --browser-target, assertions, and no --meter")
    with TemporaryDirectory(prefix="dww-exit-") as tmp:
        root = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            root.mkdir()
        plan = root / "keccak.rs"
        plan.write_text(f"Permutation {{ rc: {RC}, rho: {RHO} }}")
        env = dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1", EXIT_KECCAK=str(plan))
        exe = root / "exit"
        build(args.deps.resolve(strict=True), exe, dict(env, RUSTUP_TOOLCHAIN="nightly"), two_trees=args.two_trees)
        subprocess.run([exe, "plan", root], check=True, env=env)
        subprocess.run([exe, "issue", root], check=True, env=env)
        subprocess.run([exe, "verify", root], check=True, env=env)
        packet = root
        if args.browser_target:
            deps = args.browser_target.resolve(strict=True) / "wasm32-unknown-unknown/release/deps"
            build(deps, root / "exit.wasm", env, browser=True, two_trees=args.two_trees)
            if args.settle:
                from p3_exit_evm import run
                print(json.dumps(run(root, env)))
                return
            packet = root / "browser"
            packet.mkdir()
            subprocess.run(["node", HERE.parent / "web/scripts/p3-exit-check.mjs", root], check=True, env=env)
            subprocess.run([exe, "verify", packet], check=True, env=env)
            from p3_exit_evm import packet as check_packet
            check_packet(packet)
        if args.meter:
            measure(packet)


if __name__ == "__main__":
    main()

"""Run the Qrom148 application fixtures against an existing full debug build."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def libraries(build, selected, extra=()):
    # The filename hashes are not the fingerprints. Match the exact dependency
    # fingerprints of the chosen crate, so parallel feature builds cannot mix.
    fp = build / ".fingerprint"
    deps = build / "deps"
    wanted = {"dsig_binfield", "dsig_slab", "panzk_zktls", *extra}
    candidates = []
    for path in fp.glob("panzk-zkvm-*/lib-panzk_zkvm.json"):
        suffix = path.parent.name.split("-")[-1]
        lib = deps / f"libpanzk_zkvm-{suffix}.rlib"
        if lib.is_file() and (not selected or selected == suffix):
            candidates.append((lib.stat().st_mtime_ns, lib, path))
    for _, lib, path in sorted(candidates, reverse=True):
        info = json.loads(path.read_text())
        if "full" not in json.loads(info["features"]):
            continue
        result = {"panzk_zkvm": lib}
        for _, crate, _, number in info["deps"]:
            if crate not in wanted:
                continue
            for candidate in fp.glob(f"{crate.replace('_', '-')}-*/lib-{crate}"):
                suffix = candidate.parent.name.split("-")[-1]
                rlib = deps / f"lib{crate}-{suffix}.rlib"
                if rlib.is_file() and candidate.read_text().strip() == number.to_bytes(8, "little").hex():
                    result[crate] = rlib
                    break
        if wanted <= result.keys():
            return result
    raise SystemExit(f"No matching full PanZK library and dependencies under {build}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "target/debug")
    parser.add_argument("--lib", help="pin an existing libpanzk_zkvm-<hash>.rlib by hash")
    parser.add_argument("--save", type=Path, help="write proofs, books and statements in a new directory")
    args = parser.parse_args()
    build = args.build.resolve()
    libs = libraries(build, args.lib)
    env = dict(os.environ, DSIG_THREADS="2")
    with tempfile.TemporaryDirectory(prefix="guest-portfolio-") as tmp:
        exe = Path(tmp) / "portfolio"
        command = ["rustc", "--edition=2024", "-C", "codegen-units=1", "-L", f"dependency={build / 'deps'}"]
        for name, lib in libs.items():
            print(lib.name, file=sys.stderr)
            command.extend(["--extern", f"{name}={lib}"])
        subprocess.run([*command, HERE / "guest-portfolio.rs", "-o", exe], cwd=ROOT, env=env, check=True)
        run = [exe]
        if args.save:
            args.save.mkdir()
            run.append(args.save.resolve())
        result = subprocess.run(run, cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True)
        if args.save:
            with (args.save / "portfolio.tsv").open("xb") as output:
                output.write(result.stdout)
        sys.stdout.buffer.write(result.stdout)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""An explicit lb workspace build with the check desk's feature resolution.

  lb run --lane NAME -- 'scripts/cargo_unified.py test -p dregg-tab --lib -- tests::payword_step_is_sol_keccak256_single_block --exact'
  lb run --lane NAME -- 'scripts/cargo_unified.py check -p panzk-zkvm --lib'

Run at /w/dww. Ordinary cargo remains available for testing a package's own
defaults or a restricted feature set. Workspace features can enable additional
code and tests. Only Cargo is nightly. The compiler is the repository pin.
"""
import os
from pathlib import Path
import shlex
import sys

sys.dont_write_bytecode = True
import integrator as I


def main(args):
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        return
    if Path.cwd() != Path("/w/dww") or args[0] not in ("check", "test", "build"):
        sys.exit("Use scripts/cargo_unified.py {check,test,build} at /w/dww in lb run")
    selected = I.uniting(Path.cwd(), True)
    if not selected:
        sys.exit(f"Workspace features require Cargo {I.UNITING} and the rust-toolchain.toml compiler")
    cargo, flags, rustc = selected
    verb, *rest = args
    opts = rest[:rest.index("--")] if "--" in rest else rest
    jobs = os.environ.get("CARGO_BUILD_JOBS", "8")
    if not any(x.startswith(("-j", "--jobs=")) or x == "--jobs" for x in opts):
        rest = ["-j", jobs, *rest]
    # Keep lb's rustc wrapper, private server and CPU partition. Pass the real
    # job width to Cargo. CARGO_BUILD_JOBS itself is part of the sccache key.
    env = dict(os.environ, RUSTC=rustc, CARGO_BUILD_JOBS="8",
               CARGO_HOME=os.environ.get("CARGO_HOME", str(Path.home() / ".cargo")))
    env.update({k: v for k, v in I.BUILD_ENV.items() if k.startswith("CARGO_PROFILE_")})
    env.pop("CARGO_INCREMENTAL", None)
    profile = ["--config", "profile.dev.incremental=false", "--config", "profile.test.incremental=false"]
    for crate in I.QUICK:
        for mode in ("dev", "test"):
            profile += ["--config", f"profile.{mode}.package.{crate}.incremental=true"]
    lock = [] if "--locked" in opts or "--frozen" in opts else ["--locked"]
    os.execve(cargo, [cargo, verb, *lock, *shlex.split(flags), *profile, *rest], env)


if __name__ == "__main__":
    main(sys.argv[1:])

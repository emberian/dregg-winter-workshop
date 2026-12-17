"""Run the public SemVM opening measurement with matching warm dependencies."""
from pathlib import Path
import os
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
build = here.parents[1] / "target" / "debug"
portfolio = runpy.run_path(str(here / "guest-portfolio.py"))
libs = portfolio["libraries"](build, None, ("dsig_field", "dsig_compress", "dsig_realcrypto", "dsig_keccak_gkr"))
with tempfile.TemporaryDirectory(prefix="guest-opening-") as tmp:
    # Use the unchanged native verifier first. Its public interface does
    # not expose the claim points. Replay the same proof bytes in a
    # private copy with a single read-only tap at ClaimBatch entry.
    local = Path(tmp)
    src = here.parents[1] / "panzk/crates/panzk-zkvm/src"
    (local / "artifacts").symlink_to(src.parent / "artifacts")
    probe = local / "probe"
    probe.mkdir()
    (probe / "sem_vm").symlink_to(src / "sem_vm")
    native = (src / "sem_vm.rs").read_text()
    marker = "        let (reduced, batch_q, _batch_initial, batch_weight) ="
    if native.count(marker) != 1:
        raise RuntimeError("expected one ClaimBatch verification boundary")
    (probe / "sem_vm.rs").write_text(native.replace(marker, "        crate::observe(&all_claims, &all_sparse, t.clone());\n" + marker))
    (probe / "simd_jit.rs").symlink_to(src / "simd_jit.rs")
    (probe / "main.rs").write_text(
        'pub use panzk_zkvm::{bundle, fresh_zk_seed};\nmod sem_vm;\nmod simd_jit;\n'
        f'#[path="{here / "guest-opening.rs"}"] mod runner;\n'
        'pub use runner::observe;\nfn main() { runner::main() }\n'
    )
    exe = local / "measure"
    command = ["rustc", "--edition=2024", "-Adead_code", "-Ccodegen-units=2", "-Copt-level=1",
               "-L", f"dependency={build / 'deps'}"]
    for name, lib in libs.items():
        print(lib.name, file=sys.stderr)
        command.extend(["--extern", f"{name}={lib}"])
    env = dict(os.environ, DSIG_THREADS="2")
    subprocess.run([*command, probe / "main.rs", "-o", exe], check=True, env=env)
    subprocess.run([exe, *sys.argv[1:]], check=True, env=env)

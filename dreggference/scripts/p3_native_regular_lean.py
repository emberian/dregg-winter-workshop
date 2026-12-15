"""Emit the direct payment's regular hash wiring from Lean and test on local Osaka.

--browser-export ROOT compares with ROOT/P3NativeRegular.init.bin on the
public export{5,8}/{transfer,withdraw} proofs. --oracle runs the literal
Plan::forms scan from p3_native_regular.rs. These are wiring checks only.
"""

import argparse
import os
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_regular import crosscheck, reference, run, test_vectors

LEAN = Path(__file__).resolve().parents[1] / "lean"
MODULES = LEAN / "Dreggference/Evm"


@contextmanager
def slot(timeout=240):
    gate = Path("/tmp/dww-jaune-slot")
    deadline = time.monotonic() + timeout
    while True:
        try:
            gate.mkdir()
            break
        except FileExistsError:
            if time.monotonic() >= deadline:
                raise TimeoutError(f"Busy Lean emitter slot: {gate}") from None
            time.sleep(0.25)
    try:
        yield
    finally:
        gate.rmdir()


def emit(root=None):
    if root is None:
        with TemporaryDirectory() as directory:
            return emit(directory)
    root = Path(root).resolve()
    output = root / "P3NativeRegular.init.bin"
    src = (MODULES / "P3Wide.lean").read_text()
    app = (MODULES / "P3NativeRegular.lean").read_text()
    path = root / "EmitRegular.lean"
    path.write_text(
        app.replace("import Dreggference.Evm.P3Wide", src)
        + """
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let bytes ← match P3NativeRegular.prog.compile with
    | .ok bytes => pure bytes
    | .error err => throw (IO.userError err)
  let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
  IO.println s!"P3NativeRegular runtime {bytes.size} bytes, stack {progMaxStackDepth P3NativeRegular.prog}"
  IO.FS.writeBinFile args.head! init
"""
    )
    with slot():
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-s65536", "--run", path, output],
            cwd=LEAN,
            env=dict(os.environ, DSIG_THREADS="2", LEAN_NUM_THREADS="1"),
            check=True,
            stdout=sys.stderr,
            timeout=120,
        )
    return output.read_bytes()


def compare_browser(root, code):
    from p3_fold import pack
    from p3_native_hiding import data
    from p3_native_trace import Plan
    from row_effects import local_osaka, transaction_sender

    plan = Plan().encode()
    cases = []
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        old = send((root / "P3NativeRegular.init.bin").read_bytes())["contractAddress"]
        new = send(code)["contractAddress"]
        for rate in (5, 8):
            for leg in ("transfer", "withdraw"):
                path = root / f"export{rate}" / leg
                # The transcript replay returns u, gamma, eta, v, then PCS data.
                # The wiring kernel takes u, v, gamma and the public statement.
                draws = data(path, plan, rate, folded=True)
                raw = draws[:528] + draws[576:1128] + draws[528:552]
                raw += (path / "public.bin").read_bytes()
                expected = b"".join(pack(x).to_bytes(32, "big") for x in reference(raw))
                costs = []
                for addr in (old, new):
                    call = {"to": addr, "data": "0x" + raw.hex()}
                    result = rpc("eth_call", call, "latest")
                    assert bytes.fromhex(result[2:]) == expected, (rate, leg, addr)
                    costs.append(int(send(raw, addr)["gasUsed"], 16))
                send(raw, new, False, value=1)
                print(rate, leg, "baseline / Lean gas", *costs)
                cases.append(raw)
    return cases


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--meta", type=Path, help="prover-generated wire-meta.bin")
    cli.add_argument("--oracle", type=Path, help="compiled p3_native_regular.rs")
    cli.add_argument("--browser-export", type=Path)
    cli.add_argument("--emit", type=Path, help="new path for creation bytecode")
    args = cli.parse_args()
    if not __debug__:
        cli.error("tests require assertions")
    code = emit()
    cases = list(test_vectors(args.meta))
    browser = compare_browser(args.browser_export, code) if args.browser_export else []
    if args.oracle:
        crosscheck(args.oracle, cases[:4] + browser)
    run(code, cases)
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(code)

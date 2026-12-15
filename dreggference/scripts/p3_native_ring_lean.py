"""Emit the Lean ring verifier and exercise its two wire entries on local Osaka."""

import argparse
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_regular_lean import LEAN, MODULES, slot
from p3_native_ring import payload, test
from row_effects import local_osaka, transaction_sender


def emit(root=None, folded=True):
    if root is None:
        with TemporaryDirectory() as directory:
            return emit(directory, folded)
    root = Path(root).resolve()
    path = root / "EmitRing.lean"
    out = root / "P3NativeRing.init.bin"
    source = (MODULES / "P3NativeRing.lean").read_text()
    path.write_text(
        source.replace("import Dreggference.Evm.P3Wide", (MODULES / "P3Wide.lean").read_text())
        + """
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let prog := P3NativeRing.prog (args.contains "folded")
  let bytes ← match prog.compile with
    | .ok bytes => pure bytes
    | .error err => throw (IO.userError err)
  let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
  IO.println s!"P3NativeRing runtime {bytes.size} bytes, stack {progMaxStackDepth prog}"
  IO.FS.writeBinFile args.head! init
"""
    )
    with slot():
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-s65536", "--run", path, out,
             "folded" if folded else "direct"],
            cwd=LEAN,
            env=dict(os.environ, DSIG_THREADS="2", LEAN_NUM_THREADS="1"),
            check=True, stdout=sys.stderr, timeout=120,
        )
    return out.read_bytes()


def test_bindings(code, paths, folded):
    """Exercise nonpayable entries and the six Keccak-bound messages."""
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        addr = send(code)["contractAddress"]
        for path in paths:
            raw = payload(path, (path / "draws.bin").read_bytes(), folded)
            send(raw[432:576], addr, False, value=1)
            send(raw, addr, False, value=1)
            if folded:
                # The line transcript binds even draws not reused as coordinates.
                offsets = [24, 431, 2112, 2112 + 8*24, 2879]
                offsets += [2904 + 600*i + 24 for i in range(6)]
                for offset in offsets:
                    altered = bytearray(raw)
                    altered[offset] ^= 0x80
                    send(altered, addr, False)
            print(path.name, "rejected value on both entries",
                  "and 11 transcript changes" if folded else "")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--folded", action="store_true")
    cli.add_argument("--emit", type=Path)
    args = cli.parse_args()
    if not __debug__:
        cli.error("tests require assertions")
    code = emit(folded=args.folded)
    test(code, args.paths, args.folded)
    test_bindings(code, args.paths, args.folded)
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(code)

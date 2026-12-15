#!/usr/bin/env python3
"""Emit a standalone Lean control for the native encoder and the R_6 leaf bounds.
Run from this checkout with python3 docs/notes/review-lean.py > Control.lean
then run lean -j2 --run Control.lean using panzk/lean/lean-toolchain.
"""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[2]
src = root / "panzk/lean/PanZk"
book = (src / "ZkLean/SemVmBook.lean").read_text().split("def zlCheckExprLeafSrc :", 1)[1].split("\ndef ", 1)[0]
theorem = (src / "ZkLean/SemVmBookLeafBounds.lean").read_text().split("def ValidLeafIndex ", 1)[1].split("theorem ", 1)[0]
bounds = []
for i in (0, 1):
    match = re.search(rf"requireLtWhen t{i} d1 \(← SP.const (\w+)#64\)", book)
    if not match:
        raise ValueError("R_6 guard changed. Check its actual meaning before regenerating")
    bound = int(match.group(1), 0)
    if f"= {i}#64 → d1.toNat < {bound}" not in theorem:
        raise ValueError("Reconcile ValidLeafIndex with the R_6 guard")
    bounds.append(bound)

# Keep the actual definitions. Select pure Lean implementations of the three externs.
for f in (root / "dsig-v2/lean/Dsig/Emit/TurboShake.lean", src / "Native/Words.lean", src / "Native/Exprs.lean"):
    for line in f.read_text().splitlines():
        if not line.startswith(("import ", "@[extern ")):
            print(line)
print(f"def limits : List Nat := [{bounds[0]}, {bounds[1]}]")
for tag, (bound, width) in enumerate(zip(bounds, [16, 32])):
    print(f"""
theorem leaf{tag}_width (x : Nat) :
    x < {bound} ↔ (x + 1) % {2**width} = x + 1 := by
  constructor
  · intro h
    apply Nat.mod_eq_of_lt
    omega
  · intro h
    have := Nat.mod_lt (x + 1) (by decide : 0 < {2**width})
    omega
""")
print(r"""
open PanZk.Native

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def main (args : List String) : IO Unit := do
  let mut extra := 0
  for tag in [0, 1] do
    let lim := limits[tag]!
    for x in [0, lim-1, lim, lim+1, 2^64-1] do
      let input := writeWord (writeWord (zeros 48) 0 tag.toUInt64) 1 x.toUInt64
      let row := certExprs .empty input (zeros 64)
      let m := (readWord row 0).toNat
      let summary := if tag == 0 then (m / 65536) % 65536 else m / (2^32)
      if x < lim then
        unless row.size == 64 && summary == x+1 do
          throw (IO.userError "lost valid summary")
      else if row.size != 0 then
        extra := extra + 1
      IO.println s!"tag={tag} index={x} rowBytes={row.size} summary={summary} satisfiesIndexBound={decide (x < lim)}"
  IO.println s!"Rows built outside the necessary R_6 bound: {extra}"
  if args.contains "--strict" && extra != 0 then
    throw (IO.userError "producer emits rows excluded by the checker bound")
""")

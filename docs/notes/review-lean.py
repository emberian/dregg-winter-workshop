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
pool = (src / "Authmesh/Pool5JoinSplitAndPoiSlabEmit.lean").read_text()
for writer in ("JoinSplitWprg", "JoinSplitSlbc", "JoinSplitBankedSlbc", "AssociationProofSlbc"):
    body = pool.split(f"def emitPool5{writer} ", 1)[1].split(":= do", 1)[1]
    if body.strip().splitlines()[0] != "requireEmitterDepth d":
        raise ValueError(f"{writer} must validate depth before constructing its circuit")
print(pool[pool.index("private def requireEmitterDepth "):].split("\n\n", 1)[0])
print(pool[pool.index("def poiBusSchemaV1 "):].splitlines()[0])
print(pool[pool.index("def mkPoiPubIo "):pool.index("def Pool5PoiPubWires.toPubIo")])
pay = (src / "Authmesh/Pool5PayWordSlabEmit.lean").read_text()
print(pay[pay.index("def checkPayWordHost "):pay.index("/-- **Circuit Soundness (no hash assumption):**")])
pay_guard = pay.split("def emitPool5PayWordWprg ", 1)[1].split(":= do", 1)[1].split("  let c :=", 1)[0]
print("private def requirePayWordDepth (d maxSteps : Nat) : IO Unit := do" + pay_guard)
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
  let z := List.replicate 4 0#64
  let a := List.replicate 4 1#64
  let b := List.replicate 4 2#64
  let words := a ++ b ++ a ++ z ++ b ++ [10#64, 1#64] ++ a
  let refund := fun now binding => checkPayWordHost now 10#64 1#64 a b a z b binding words
  let tick := a ++ b ++ a ++ b ++ z ++ [10#64, 0#64] ++ a
  unless !refund 9#64 a && refund 10#64 a && refund 11#64 a && !refund 11#64 b &&
      checkPayWordHost 11#64 10#64 0#64 a b a b z a tick do
    throw (IO.userError "host slot, binding or mode mismatch")
  for i in [:26] do
    if checkPayWordHost 10#64 10#64 1#64 a b a z b a (words.set i (words[i]! + 1)) then
      throw (IO.userError s!"unbound PayWord word {i}")
  let first := mkPoiPubIo a poiBusSchemaV1 a b z 2#64
  let second := mkPoiPubIo a poiBusSchemaV1 b b z 2#64
  let admit := checkJoinSplitPoiV1 a a b b z 2#64
  unless admit first second && !admit second first do
    throw (IO.userError "ordered links mismatch")
  for i in [:18] do
    unless !admit (first.set i (first[i]! + 1)) second &&
        !admit first (second.set i (second[i]! + 1)) do
      throw (IO.userError s!"unbound PoI word {i}")
  IO.println "PayWord and ordered PoI host checks passed"
  for d in [0, 12, 16, 31, 32, 33, 2^64] do
    let admitted ← try
      requireEmitterDepth d
      pure true
    catch _ => pure false
    unless admitted == decide (d ≤ 31) do
      throw (IO.userError s!"incorrect admission for depth {d}")
  for (d, n) in [(12, 16), (31, 2^64-1), (32, 16), (12, 2^64)] do
    let admitted ← try
      requirePayWordDepth d n
      pure true
    catch _ => pure false
    unless admitted == decide (d ≤ 31 ∧ n < 2^64) do
      throw (IO.userError s!"incorrect PayWord admission for depth {d} and steps {n}")
  IO.println "All eleven emitter bounds passed"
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
      let lit := writeWord (writeWord (zeros 48) 0 8) 1 (2^64-1 : Nat).toUInt64
      let batch := certExprs .empty (lit ++ input ++ lit) (zeros 192)
      unless batch.size == (if x < lim then 192 else 0) do
        throw (IO.userError "bad middle-row handling")
      IO.println s!"tag={tag} index={x} rowBytes={row.size} summary={summary} satisfiesIndexBound={decide (x < lim)}"
  IO.println s!"Rows built outside the necessary R_6 bound: {extra}"
  if args.contains "--strict" && extra != 0 then
    throw (IO.userError "producer emits rows excluded by the checker bound")
""")

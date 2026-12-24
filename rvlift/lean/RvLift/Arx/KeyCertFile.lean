-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.CertifiedKey

/-!
# The certificate of a key as a file

`encodeCert` writes a `KeyOptCert` as `"RVKC"`, a version byte and base-128 numbers, a list after its length;
`decodeCert` reads it. No theorem depends on either: `verifyKeyCert` checks whatever was read.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx

set_option autoImplicit false

namespace CertFile

partial def num (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else num (b.push (n % 128 + 128).toUInt8) (n / 128)

def list {α : Type} (f : ByteArray → α → ByteArray) (b : ByteArray) (xs : List α) : ByteArray :=
  xs.foldl f (num b xs.length)

def nums (b : ByteArray) (xs : List Nat) : ByteArray := xs.foldl num b

def op (b : ByteArray) : AOp → ByteArray
  | .add i j => nums b [0, i, j]
  | .addc i c => nums b [1, i, c.toNat]
  | .lin c ts => list (fun b t => nums b [t.1, t.2.code.1.toNat, t.2.code.2]) (nums b [2, c.toNat]) ts
  | .andx i j k => nums b [3, i, j, k]
  | .mul i j => nums b [4, i, j]
  | .mulhi i j => nums b [5, i, j]
  | .copy i => nums b [6, i]
  | .sub i j => nums b [7, i, j]
  | .ltu i j => nums b [8, i, j]
  | .andc i c => nums b [9, i, c.toNat]
  | .sar i k => nums b [10, i, k]

def rep (b : ByteArray) : Rep → ByteArray
  | .kept q => nums b [0, q]
  | .input => num b 1
  | .konst c => nums b [2, c.toNat]
  | .cond g j => nums b [3, g, j]
  | .gone => num b 4

def pair (b : ByteArray) (p : Nat × Nat) : ByteArray := nums b [p.1, p.2]

def topt (b : ByteArray) (t : TOpt) : ByteArray :=
  let b := list num (list op (num b t.prog.inputs) t.prog.ops) t.prog.outputs
  let b := list num (num b t.np) t.keep.toList
  let b := list (fun b r => num b (r.elim 0 (· + 1))) b t.regs.toList
  let b := list rep b t.outs.toList
  let b := list (fun b g => list pair (num b g.1) g.2) b t.packs.toList
  list num b t.wd.toList

/-- A reader at a position of the file. -/
abbrev Rd := ReaderT ByteArray (StateT Nat Option)

def byte : Rd Nat := do
  let i ← get
  let some x := (← read)[i]? | failure
  set (i + 1)
  return x.toNat

/-- A number of at most ten digits. -/
def rnum : Rd Nat := do
  let mut v := 0
  for i in [0:10] do
    let x ← byte
    v := v + (x % 128) <<< (7 * i)
    if x < 128 then return v
  failure

def rlist {α : Type} (r : Rd α) : Rd (Array α) := do
  let mut a := #[]
  for _ in [0:← rnum] do a := a.push (← r)
  return a

def rword : Rd Word := return BitVec.ofNat 64 (← rnum)

def rsh : Rd Sh := do
  match ← rnum, ← rnum with
  | 0, _ => return .id
  | 1, k => return .rotr k
  | 2, k => return .shr k
  | 3, k => return .shl k
  | _, _ => failure

def rop : Rd AOp := do
  match ← rnum with
  | 0 => return .add (← rnum) (← rnum)
  | 1 => return .addc (← rnum) (← rword)
  | 2 => return .lin (← rword) (← rlist (return (← rnum, ← rsh))).toList
  | 3 => return .andx (← rnum) (← rnum) (← rnum)
  | 4 => return .mul (← rnum) (← rnum)
  | 5 => return .mulhi (← rnum) (← rnum)
  | 6 => return .copy (← rnum)
  | 7 => return .sub (← rnum) (← rnum)
  | 8 => return .ltu (← rnum) (← rnum)
  | 9 => return .andc (← rnum) (← rword)
  | 10 => return .sar (← rnum) (← rnum)
  | _ => failure

def rrep : Rd Rep := do
  match ← rnum with
  | 0 => return .kept (← rnum)
  | 1 => return .input
  | 2 => return .konst (← rword)
  | 3 => return .cond (← rnum) (← rnum)
  | 4 => return .gone
  | _ => failure

def rpair : Rd (Nat × Nat) := return (← rnum, ← rnum)

def rtopt : Rd TOpt := do
  let inputs ← rnum
  let ops ← rlist rop
  let outputs ← rlist rnum
  let np ← rnum
  let keep ← rlist rnum
  let regs ← rlist (return match ← rnum with | 0 => none | n + 1 => some n)
  let outs ← rlist rrep
  let packs ← rlist (return (← rnum, (← rlist rpair).toList))
  let wd ← rlist rnum
  return ⟨⟨inputs, ops.toList, outputs.toList⟩, np, keep, regs, outs, packs, wd⟩

def magic : List Nat := [0x52, 0x56, 0x4B, 0x43, 1]

end CertFile

open CertFile in
def encodeCert (c : KeyOptCert) : ByteArray :=
  list pair (list topt (nums .empty magic) c.progs.toList) c.dups

open CertFile in
def decodeCert (b : ByteArray) : Option KeyOptCert := do
  let r : Rd KeyOptCert := do
    for m in magic do unless (← byte) == m do failure
    let progs ← rlist rtopt
    let dups ← rlist rpair
    unless (← get) == (← read).size do failure
    return ⟨progs, dups.toList⟩
  return (← (r.run b).run 0).1

end RvLift.Arx

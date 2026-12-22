-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Spec.Syscall.Cpi
import Lean.Elab.Command

/-!
# The invoke syscalls on the slices they read

`Svm.Sys.invokeSignedCore` reads the instruction, the signer seeds, the account infos and the
passed accounts out of the caller's memory and writes the accounts back. The caller may have
hundreds of kilobytes mapped; the syscall looks at a few hundred bytes. A `Footprint` lists slices
of the caller's memory, and `Tracked.invokeSignedCore K` is the runtime's own
`invokeSignedCore` with every access to memory bytes checked against `K`: an access outside it
stops with a modelling gap.

`Tracked.f` is not written by hand. `track f` copies the definition of `Svm.Sys.f` from the
environment and puts the tracked version for each function in `trackedNames`. Only the functions
that touch bytes directly are written here.

`SolanaLift.Cpi.Sim` proves that a tracked run on a memory that is right on `K` alone is a run of
`Svm.Sys.invokeSignedCore` on the whole memory.
-/

namespace SolanaLift.Cpi
open Svm Svm.Sys

set_option autoImplicit false

/-- `len` bytes from offset `off` of the storage of `region`. -/
structure Slice where
  region : RegionId
  off : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- The slices a syscall may touch. `grow` admits the runtime's changes to the size of a region of
the input (`virtual_address_space_adjustments`). -/
structure Footprint where
  slices : List Slice
  grow : Bool := false

namespace Footprint

def covers (K : Footprint) (r : RegionId) (off n : Nat) : Bool :=
  n == 0 || K.slices.any fun s => decide (s.region = r) && (decide (s.off ≤ off) && decide (off + n ≤ s.off + s.len))

/-- Byte `i` of region `r` is in the footprint. -/
def Has (K : Footprint) (r : RegionId) (i : Nat) : Prop :=
  ∃ s ∈ K.slices, s.region = r ∧ s.off ≤ i ∧ i < s.off + s.len

/-- The bytes of `[l, l + n)` that `m` has are in the footprint. -/
def sees (K : Footprint) (m : Memory) (l : Loc) (n : Nat) : Bool :=
  K.covers l.region l.off (min n ((m.bytes l.region).size - l.off))

end Footprint

def outside {α : Type} : SysM α := throw (.gap (.syscall "an access outside the record"))

namespace Tracked

def readBytes (K : Footprint) (l : Loc) (n : Nat) : SysM ByteArray := do
  if K.sees (← getMem) l n then Sys.readBytes l n else outside

def writeBytes (K : Footprint) (l : Loc) (b : ByteArray) : SysM Unit := do
  let m ← getMem
  if K.sees m l b.size && (decide (l.off + b.size ≤ (m.bytes l.region).size) ||
      (K.grow && decide (l.off ≤ (m.bytes l.region).size))) then
    Sys.writeBytes l b
  else outside

def loadU64 (K : Footprint) (l : Loc) : SysM Nat := do
  if K.sees (← getMem) l 8 then Sys.loadU64 l else outside

def storeU64 (K : Footprint) (l : Loc) (v : Nat) : SysM Unit := do
  if K.sees (← getMem) l 8 then Sys.storeU64 l v else outside

def readSerialized (K : Footprint) (l : Option Loc) (n : Nat) : SysM ByteArray := do
  match l with
  | none => Sys.readSerialized none n
  | some l => if K.sees (← getMem) l n then Sys.readSerialized (some l) n else outside

def st (K : Footprint) (vaddr align sz : Nat) : SysM Loc := do
  if !K.grow && (← get).memCfg.vasAdjust then outside else Sys.st vaddr align sz

def updateCallerRegion (K : Footprint) (ca : CallerAccount) : SysM Unit :=
  if K.grow then Sys.updateCallerRegion ca else outside

end Tracked

open Lean Elab Command in
/-- `track f` defines `Tracked.f (K : Footprint)` as the body of `Svm.Sys.f` with `Tracked.g K`
for each `Svm.Sys.g` that has a tracked version. -/
elab "track " f:ident : command => do
  let ns := `SolanaLift.Cpi.Tracked
  let old := `Svm.Sys ++ f.getId
  let env ← getEnv
  let some (.defnInfo d) := env.find? old | throwErrorAt f "track: {old} is not a definition"
  let swap (K : Expr) (e : Expr) : Expr := e.replace fun
    | .const n us =>
      if `Svm.Sys |>.isPrefixOf n then
        let n' := ns ++ n.replacePrefix `Svm.Sys .anonymous
        if env.contains n' then some (mkApp (mkConst n' us) K) else none
      else none
    | _ => none
  liftTermElabM do
    let KT := mkConst ``Footprint
    let (ty, val) ← Meta.withLocalDeclD `K KT fun K => do
      return (← Meta.mkForallFVars #[K] d.type, ← Meta.mkLambdaFVars #[K] (swap K d.value))
    addAndCompile <| .defnDecl { d with name := ns ++ f.getId, type := ty, value := val }
  liftCoreM <| addDeclarationRangesFromSyntax (ns ++ f.getId) (← getRef) f

track readSlice
track writeSlice
track readSliceDescs
track readDescBytes
track sliceSt
track readPubkey
track translateInstruction
track translateSigners
track writeSerialized
track zeroSerialized
track translateCallerAccount
track translateAccounts
track updateCalleeAccount
track updateCallerAccount
track invokeSignedCore

end SolanaLift.Cpi

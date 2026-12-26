-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompile
import Dsig.Compiler.SlabCircuitCodec

/-!
# `Dsig.Compiler.SlabSupercompileCodec` — the bytes of an upgrade, read and checked

`checkUpgrade old new order passes`: the two circuits (`SLBC`), the order of the new one (`SLRN`) and the passes, as
`panzk_zkvm::solana_squared::bounty_hunter` writes them. `checkUpgrade_same`: when it answers, the two circuits that were read have a witness on the
same public words, and the order of the new one reaches every word. The readers here are not trusted for that: what they read is what is checked.
-/

namespace Dsig.Compiler.SlabSupercompileCodec

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile

set_option autoImplicit false

abbrev P (α : Type) := StateT (List UInt8) Option α

def u32 : P Nat := fun s => rdU32 s
def lin : P SlabLin := fun s => rdLin s
def row : P SlabAndRow := fun s => rdAndRow s
def mul : P SlabMul64Row := fun s => rdMulRow s

def many {α : Type} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do let a ← p; let r ← many p n; pure (a :: r)

def flag : P Bool := do match ← u32 with | 0 => pure false | 1 => pure true | _ => failure
def kind : P Kind := do match ← u32 with | 0 => pure .row | 1 => pure .carry | 2 => pure .sum | _ => failure

def fact : P (Nat × Src) := do
  let x ← u32
  let s : Src ← match ← u32 with
    | 0 => pure (.row (← u32))
    | 1 => pure (.mulLo (← u32) (← u32))
    | 2 => pure (.mulHi (← u32) (← u32))
    | 5 => pure (.read (← u32) (← u32) (← u32))
    | 6 => pure (.copy (← kind) (← u32) (← u32) (← u32) (← u32))
    | _ => failure
  pure (x, s)

def pass : P Pass := do
  match ← u32 with
  | 0 => pure (.subst (← many fact (← u32)))
  | 5 => pure (.shift (← mul) (← flag))
  | 1 => pure (.dead (← u32) (← kind) (← row))
  | 2 => pure (.deadMul (← u32) (← u32) (← mul))
  | 3 =>
    let q ← u32; let x ← u32; let k ← flag
    pure (.fuse q x (← lin) (← lin) k (← row) (← row) (← row))
  | 4 =>
    let l₁ ← u32; let h₁ ← u32; let l₂ ← u32; let h₂ ← u32; let x ← u32
    pure (.factor (← lin) (← lin) (← lin) l₁ h₁ l₂ h₂ x (← mul) (← mul) (← row) (← row))
  | _ => failure

def definition : P Def := do
  match ← u32 with
  | 0 => pure (.row (← u32) (← u32))
  | 2 => pure (.carry (← u32) (← u32))
  | 12 => pure (.sum (← u32) (← u32))
  | 5 => do let _ ← u32; let _ ← u32; pure (.mul (← u32))
  | 6 => pure (.div (← u32) (← u32) (← u32) (← u32))
  | 11 => pure (.read (← u32) (← u32))
  | _ => failure

/-- The words given and the definitions: `SLRN` v1 without calls and blocks. -/
def order : P (List Nat × List Def) := do
  unless (← u32) = 0x4e524c53 ∧ (← u32) = 1 do failure
  let ins ← many (do let w ← u32; let _ ← u32; pure w) (← u32)
  pure (ins, ← many definition (← u32))

/-- `p` reads all of the bytes. -/
def whole {α : Type} (p : P α) (b : ByteArray) : Option α :=
  match p (toL b) with
  | some (a, []) => some a
  | _ => none

/-- What the two circuits cost, when the passes lead from the first to the second and the order of the second reaches every word. -/
def checkUpgrade (old new ord passes : ByteArray) : Option (SlabSupercompile.Cost × SlabSupercompile.Cost) := do
  let a ← decodeSlabCircuitSlbc old
  let b ← decodeSlabCircuitSlbc new
  let (ins, ds) ← whole order ord
  let ps ← whole (do many pass (← u32)) passes
  let d ← replay ⟨a, []⟩ ps
  if a.blocks.isEmpty && d.calls.isEmpty && decide (d.base = b) && (Circuit.mk b []).runOkFast (fun _ => none) ins ds then
    some (costOf ⟨a, []⟩, costOf ⟨b, []⟩)
  else none

theorem checkUpgrade_same {old new ord passes : ByteArray} {k : SlabSupercompile.Cost × SlabSupercompile.Cost} (h : checkUpgrade old new ord passes = some k) :
    ∃ a b ins ds, decodeSlabCircuitSlbc old = some a ∧ decodeSlabCircuitSlbc new = some b ∧ Same ⟨a, []⟩ ⟨b, []⟩ ∧
      (Circuit.mk b []).runOkFast (fun _ => none) ins ds = true ∧ k = (costOf ⟨a, []⟩, costOf ⟨b, []⟩) := by
  simp only [checkUpgrade, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, ⟨ins, ds⟩, _, ps, _, d, hd, h⟩ := h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨e, c⟩, eb⟩, r⟩ := ok
    have ed : d = ⟨b, []⟩ := by obtain ⟨x, y⟩ := d; cases c; cases eb; rfl
    cases h
    exact ⟨a, b, ins, ds, ha, hb, ed ▸ replay_same e hd, r, rfl⟩
  · cases h

#assert_std_axioms checkUpgrade_same

end Dsig.Compiler.SlabSupercompileCodec

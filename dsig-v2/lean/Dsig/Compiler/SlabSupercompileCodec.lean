-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompile
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Tooth

/-!
# `Dsig.Compiler.SlabSupercompileCodec` — the bytes of an upgrade, read and checked

`checkUpgrade old new order passes`: the two circuits (`SLBC`), the order of the new one (`SLRN`) and the passes, as
`panzk_zkvm::solana_squared::bounty_hunter` writes them. `checkUpgrade_same`: when it answers, the two circuits that were read have a witness on the
same public words, and the order of the new one reaches every word. The exact input pairs, definitions and passes are recovered from the submitted bytes.
`checkUpgradeFrom` additionally checks each input against its position in the public prefix.
`checkUpgradeFrom_run` shows that starting with those public values recovers every word.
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
  | 14 => pure (.wdiv (← u32) (← u32) (← u32) (← u32) (← u32))
  | 7 => pure (.mcarry (← u32) (← u32) (← u32) (← u32))
  | 9 => pure (.ladd (← u32) (← u32))
  | 11 => pure (.read (← u32) (← u32))
  | _ => failure

/-- The words given and the definitions: `SLRN` v1 without calls and blocks. -/
def order : P (List (Nat × Nat) × List Def) := do
  unless (← u32) = 0x4e524c53 ∧ (← u32) = 1 do failure
  let ins ← many (do let w ← u32; let j ← u32; pure (w, j)) (← u32)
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
  if a.blocks.isEmpty && d.calls.isEmpty && decide (d.base = b) && (Circuit.mk b []).runOkFast (fun _ => none) (ins.map Prod.fst) ds then
    some (costOf ⟨a, []⟩, costOf ⟨b, []⟩)
  else none

theorem checkUpgrade_same {old new ord passes : ByteArray} {k : SlabSupercompile.Cost × SlabSupercompile.Cost} (h : checkUpgrade old new ord passes = some k) :
    ∃ a b ins ds ps, decodeSlabCircuitSlbc old = some a ∧ decodeSlabCircuitSlbc new = some b ∧
      whole order ord = some (ins, ds) ∧ whole (do many pass (← u32)) passes = some ps ∧
      replay ⟨a, []⟩ ps = some ⟨b, []⟩ ∧ Same ⟨a, []⟩ ⟨b, []⟩ ∧
      (Circuit.mk b []).runOkFast (fun _ => none) (ins.map Prod.fst) ds = true ∧ k = (costOf ⟨a, []⟩, costOf ⟨b, []⟩) := by
  simp only [checkUpgrade, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, ⟨ins, ds⟩, hord, ps, hps, d, hd, h⟩ := h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨e, c⟩, eb⟩, r⟩ := ok
    have ed : d = ⟨b, []⟩ := by obtain ⟨x, y⟩ := d; cases c; cases eb; rfl
    cases h
    rw [ed] at hd
    exact ⟨a, b, ins, ds, ps, ha, hb, hord, hps, hd, replay_same e hd, r, rfl⟩
  · cases h

/-- Each input word must name its own actual source in the prompt. -/
def inputsOk (nGiven : Nat) (b : SlabCircuit) (ins : List (Nat × Nat)) : Bool :=
  ins.all fun (i, j) => decide (j < nGiven ∧ b.pubIoWords[j]? = some i)

/-- Check an upgrade for a caller who knows just the first `nGiven` public words. -/
def checkUpgradeFrom (nGiven : Nat) (old new ord passes : ByteArray) :
    Option (SlabSupercompile.Cost × SlabSupercompile.Cost) := do
  let k ← checkUpgrade old new ord passes
  let b ← decodeSlabCircuitSlbc new
  let (ins, _) ← whole order ord
  if inputsOk nGiven b ins then some k else none

/-- The run uses the exact submitted definitions. It recovers the entire witness from
any initial memory containing the prompt, even if every other word is wrong. -/
theorem checkUpgradeFrom_run {nGiven : Nat} {old new ord passes : ByteArray} {k}
    (h : checkUpgradeFrom nGiven old new ord passes = some k) :
    checkUpgrade old new ord passes = some k ∧
    ∃ b ins ds, decodeSlabCircuitSlbc new = some b ∧ whole order ord = some (ins, ds) ∧
      (∀ p ∈ ins, p.2 < nGiven ∧ b.pubIoWords[p.2]? = some p.1) ∧
      ∀ pub w start, b.Sat pub w →
        (∀ j i, j < nGiven → b.pubIoWords[j]? = some i → pub[j]? = some (start i)) →
        ∀ i, i < b.numWords → (Circuit.mk b []).run (fun _ => none) ds start i = w i := by
  simp only [checkUpgradeFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k', hk, b, hb, ⟨ins, ds⟩, ho, h⟩ := h
  split at h
  · rename_i ok
    cases h
    obtain ⟨_, b', ins', ds', _, _, hb', ho', _, _, _, hr, _⟩ := checkUpgrade_same hk
    rw [hb] at hb'
    rw [ho] at ho'
    cases hb'
    cases ho'
    simp only [inputsOk, List.all_eq_true, decide_eq_true_eq] at ok
    refine ⟨hk, b, ins, ds, hb, ho, ok, ?_⟩
    intro pub w start sat init
    refine Circuit.run_eq _ _ (by intro _ _ _ _ hf; cases hf) _ _ (Circuit.runOk_of_fast hr)
      pub w start ⟨sat, by simp⟩ ?_
    intro i hi
    obtain ⟨⟨x, j⟩, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hj, he⟩ := ok (x, j) hp
    have hv := init j x hj he
    obtain ⟨hj', hx⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨hj'', hv'⟩ := List.getElem?_eq_some_iff.mp hv
    exact hv'.symm.trans ((sat.2.1 j hj'' hj').symm.trans (congrArg w hx))
  · cases h

/-- Initialize memory from the prompt alone. Repeated public wires get their
first value. Satisfaction forces every occurrence to have that value. -/
def promptMemory (b : SlabCircuit) (nGiven : Nat) (pub : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  (pub.take nGiven).getD ((b.pubIoWords.take nGiven).idxOf i) 0#64

theorem promptMemory_eq {b : SlabCircuit} {pub : List (BitVec 64)} {w}
    (sat : b.Sat pub w) {nGiven j i : Nat} (hj : j < nGiven) (he : b.pubIoWords[j]? = some i) :
    pub[j]? = some (promptMemory b nGiven pub i) := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp he
  have hp : j < pub.length := sat.1.symm ▸ h
  have hmem : i ∈ b.pubIoWords.take nGiven := List.mem_of_getElem?
    (by rw [List.getElem?_take, ite_eq_left hj]; exact he : (b.pubIoWords.take nGiven)[j]? = some i)
  let k := (b.pubIoWords.take nGiven).idxOf i
  have hk : k < (b.pubIoWords.take nGiven).length := List.idxOf_lt_length_of_mem hmem
  have hk' : k < b.pubIoWords.length := by rw [List.length_take] at hk; omega
  have ht : k < (pub.take nGiven).length := by simpa only [List.length_take, sat.1] using hk
  have hp' : k < pub.length := sat.1.symm ▸ hk'
  have ei : b.pubIoWords[k] = i := by
    have hx : (b.pubIoWords.take nGiven)[k] = i := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
    rwa [List.getElem_take] at hx
  unfold promptMemory
  rw [List.getElem?_eq_getElem hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some, List.getElem_take, ← sat.2.1 j hp h, ← sat.2.1 k hp' hk', e, ei]

/-- An old witness suffices. The verifier reconstructs a satisfying witness of
the new circuit on every in-range word, with no supplied initial memory. -/
theorem checkUpgradeFrom_execute {nGiven : Nat} {old new ord passes : ByteArray} {k}
    (h : checkUpgradeFrom nGiven old new ord passes = some k) {a : SlabCircuit}
    (ha : decodeSlabCircuitSlbc old = some a) {pub w} (hs : a.Sat pub w) :
    ∃ b ins ds w', decodeSlabCircuitSlbc new = some b ∧ whole order ord = some (ins, ds) ∧
      b.Sat pub w' ∧ ∀ i, i < b.numWords →
        (Circuit.mk b []).run (fun _ => none) ds (promptMemory b nGiven pub) i = w' i := by
  obtain ⟨hk, b, ins, ds, hb, ho, _, run⟩ := checkUpgradeFrom_run h
  obtain ⟨a', b', _, _, _, ha', hb', _, _, _, same, _, _⟩ := checkUpgrade_same hk
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  obtain ⟨w', hw'⟩ := (same pub).mp ⟨w, hs, by simp⟩
  exact ⟨b, ins, ds, w', hb, ho, hw'.1,
    run pub w' _ hw'.1 (fun _ _ hj he => promptMemory_eq hw'.1 hj he)⟩

/-- Marking every word as an input fools the coverage check alone. The output
cannot be taken from its own position or relabelled as the prompt. -/
#tooth output_as_input_rejected :
    let b : SlabCircuit := { numWords := 2, pubIoWords := [0, 1], andRows := [] }
    (Circuit.mk b []).runOkFast (fun _ => none) [0, 1] [] = true ∧
    inputsOk 1 b [(0, 0)] = true ∧ inputsOk 1 b [(0, 0), (1, 1)] = false ∧
    inputsOk 1 b [(0, 0), (1, 0)] = false := by
  intro b
  refine ⟨?_, by decide, by decide, by decide⟩
  change (List.range 2).all (insAll {} [0, 1]).contains = true
  rw [List.all_eq_true]
  exact fun i hi => insAll_mem _ _ i (.inl hi)

#assert_std_axioms checkUpgrade_same checkUpgradeFrom_run promptMemory_eq checkUpgradeFrom_execute output_as_input_rejected

/-- A caller can also pin the list of input slots, including its order. -/
def checkUpgradeExact (nGiven : Nat) (pinned : List (Nat × Nat)) (old new ord passes : ByteArray) :
    Option (SlabSupercompile.Cost × SlabSupercompile.Cost) := do
  let (ins, _) ← whole order ord
  if ins = pinned then checkUpgradeFrom nGiven old new ord passes else none

theorem checkUpgradeExact_run {nGiven : Nat} {pinned : List (Nat × Nat)} {old new ord passes : ByteArray} {k}
    (h : checkUpgradeExact nGiven pinned old new ord passes = some k) :
    checkUpgradeFrom nGiven old new ord passes = some k ∧
      ∃ b ds, decodeSlabCircuitSlbc new = some b ∧ whole order ord = some (pinned, ds) ∧
        (Circuit.mk b []).runOkFast (fun _ => none) (pinned.map Prod.fst) ds = true := by
  simp only [checkUpgradeExact, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, ds⟩, ho, h⟩ := h
  split at h
  · rename_i eq
    change ins = pinned at eq
    subst ins
    obtain ⟨_, b, _, _, _, _, hb, he, _, _, _, hr, _⟩ :=
      checkUpgrade_same (checkUpgradeFrom_run h).1
    rw [ho] at he
    cases he
    exact ⟨h, b, ds, hb, ho, hr⟩
  · cases h

private def copyRow : SlabAndRow := ⟨.word 0, .word 0, .word 1⟩
private def copyCircuit : SlabCircuit := { numWords := 2, pubIoWords := [0, 1], andRows := [copyRow] }
private def copyBytes := encodeSlabCircuitSlbc copyCircuit
private def copyOrder : ByteArray := ⟨#[83,76,82,78, 1,0,0,0, 1,0,0,0, 0,0,0,0, 0,0,0,0,
    1,0,0,0, 0,0,0,0, 1,0,0,0, 0,0,0,0]⟩
private def allInputs : ByteArray := ⟨#[83,76,82,78, 1,0,0,0, 2,0,0,0, 0,0,0,0, 0,0,0,0,
    1,0,0,0, 1,0,0,0, 0,0,0,0]⟩
private def noPasses : ByteArray := ⟨#[0,0,0,0]⟩

private theorem copy_runs :
    (Circuit.mk copyCircuit []).runOkFast (fun _ => none) [0] [.row 1 0] = true := by
  let start := insAll {} [0]
  have r : (Step.row 1 copyRow).reads.all (insAll {} [0]).contains = true := by
    rw [List.all_eq_true]
    intro i hi
    change i ∈ [0, 0] at hi
    exact insAll_mem _ _ i (.inl (by simpa using hi))
  have e : (Circuit.mk copyCircuit []).ix.step (fun _ => none) (.row 1 0) = some (.row 1 copyRow) :=
    by rw [Circuit.ix_step]; rfl
  have ok : (Step.row 1 copyRow).wf = true := by decide
  simp only [Circuit.runOkFast, Circuit.Ix.check, e, ok, r, Bool.and_self, ↓reduceIte]
  change (List.range 2).all (insAll start [1]).contains = true
  rw [List.all_eq_true]
  intro i hi
  apply insAll_mem
  rcases (show i = 0 ∨ i = 1 by change i ∈ [0,1] at hi; simpa using hi) with rfl | rfl
  · exact .inr (insAll_mem _ _ _ (.inl (by simp)))
  · exact .inl (by simp)

/-- One public input and one derived word. Replacing the submitted definition
by the all-input order fails the fixed-input check on the same circuit. -/
#tooth upgrade_one_definition_live :
    let c := costOf ⟨copyCircuit, []⟩
    checkUpgradeExact 1 [(0,0)] copyBytes copyBytes copyOrder noPasses = some (c,c) ∧
    whole order copyOrder = some ([(0,0)], [.row 1 0]) ∧
    checkUpgradeExact 1 [(0,0)] copyBytes copyBytes allInputs noPasses = none := by
  have dec : decodeSlabCircuitSlbc copyBytes = some copyCircuit :=
    decodeSlabCircuitSlbc_encode _ (by decide)
  have ho : whole order copyOrder = some ([(0,0)], [.row 1 0]) := by decide
  have hp : whole (do many pass (← u32)) noPasses = some [] := by decide
  have bad : whole order allInputs = some ([(0,0),(1,1)], []) := by decide
  refine ⟨?_, ho, ?_⟩
  · simp [checkUpgradeExact, checkUpgradeFrom, checkUpgrade, ho, hp, dec, replay,
      copy_runs, show copyCircuit.blocks = [] from rfl, show inputsOk 1 copyCircuit [(0,0)] = true from rfl]
  · simp [checkUpgradeExact, bad]

#assert_std_axioms checkUpgradeExact_run upgrade_one_definition_live

end Dsig.Compiler.SlabSupercompileCodec

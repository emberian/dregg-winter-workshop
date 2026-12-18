import PanZk.Zkvm.CycleWork
import Dsig.Sheetpan.LeafSound

/-! # The `base` field of `CycleSound.Residual`, for the registered Base key

A registration has a Base key whose table carries two Lean pieces besides
the parts every key shares: `Work.Base.template` (installed by
`work::base`) and `Leaf.template` (installed by `cycle::base_bind`).
`CycleWork.base_sound` and `LeafSound.leaf_holds` state what a table
satisfying each publishes: the leaf states its start `s`, publishes it, and
publishes the leaf digest `CycleWork.leafDigest perm s`. This file reads
the statement as `CycleSound` does (frame, five-word size, carried claim
over the 222 line coordinates with the mix and value slots last, the
layout `Cycle::read` reads) and proves the `base` field of `Residual` at
`L := leafDigest perm` for the experiment whose Base shells are exactly
such tables:

* `baseShell perm b`: the statement words `x` of a table on which both
  pieces hold, read as a frame, a size and a carry;
* `registered e kb St sh`: the experiment `e` admitting the starts `St`
  under every anchor, with Base shells `sh` under key digest `kb`;
* `base_frame`: what the two pieces fix besides the carry (an allowed
  start, its leaf digest, size zero), at any line width;
* `base_field`: for `registered e (k.digest .base) St (baseShell perm b)`
  and every start predicate `St` that admits what the key's rows allow
  (`BaseKey.Allows`), every Base shell admits its start and carries
  `neutral`; `CycleSound.base_of_neutral` turns it into `Residual.base`,
  so an instance of `Residual` for this experiment is
  `⟨base_of_neutral (base_field …), step, join, shared, resolve, resolve2⟩`
  with the other five fields still to discharge;
* its three instances: `base_stated` (`Start::Stated`: any start, bound by
  the digest alone), `base_constant` (`Start::Constant`:
  `St := (· = b.start)`), `base_checkpoint` (`Start::Checkpoint C`:
  `St s := leafDigest perm s = C`).

What `base_field` does not cover, and who does: that a Base receipt the
Slab verifier accepts has a table satisfying the key's registered rows
(knowledge soundness of the Slab proof and Fiat–Shamir, the cryptographic
assumptions outside `Residual`), that the key's Keccak coprocessor checks
`perm = keccakP12` on the tree segment's instances, and that the Rust Base
key installs these two pieces at these parameters (`work::base` and
`cycle::base_bind` load `work_base.spg` and `leaf.spg`, which
`sheetpan-pieces --check` compares with the Lean emission). Rows the key
adds beyond the two pieces only shrink the set of satisfying tables.
-/

namespace PanZk.Zkvm.CycleBase

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open Dsig.Sheetpan Dsig.Sheetpan.Gen
open PanZk.Zkvm.WordCompile (WordCircuit)

set_option autoImplicit false

/-- The line coordinates of a carried claim: `cycle.rs` `WIDTH - 2`. -/
abbrev ι := Fin 222

/-- The five size words from statement position `at`. -/
def countOf (x : Nat → UInt64) (pos0 : Nat) : Counter := fun i => word (x (pos0 + i))

/-- The extension element whose five limbs are the statement words from `at`. -/
def ext5 (x : Nat → UInt64) (pos0 : Nat) : E :=
  Dsig.BinField.BinExt320.ofWords (x pos0).toNat (x (pos0 + 1)).toNat (x (pos0 + 2)).toNat (x (pos0 + 3)).toNat
    (x (pos0 + 4)).toNat

/-- The carried claim from statement position `at`: 222 coordinates, then
    the mix (`cycle.rs` `B`) and the value (`S`), five words each. -/
def carryOf (x : Nat → UInt64) (pos0 : Nat) : Carry ι :=
  ⟨fun i => ext5 x (pos0 + 5 * i.val), ext5 x (pos0 + 5 * 222), ext5 x (pos0 + 5 * 223)⟩

/-- The statement position of a leaf's first size word (`Leaf.sizeAt`). -/
def sizeAt (lp : List Nat) : Nat := lp.getD 5 0 + 8 + 14 * lp.getD 6 0
/-- The statement position of a leaf's first carry word (`Leaf.carryAt`). -/
def carryAt (lp : List Nat) : Nat := sizeAt lp + 5

/-- What a Base key registers, besides the parts every key shares: the step
    program `c` under ports `p`, the constant start (`[]` when the leaf
    states its start freely), the checkpoint (`[]` for none), its statement
    padding and position, the work segment's word variables, the tree
    segment's Keccak instances and the first leaf digest block, and the
    leaf piece's parameter words. -/
structure BaseKey where
  c : WordCircuit
  p : Ports
  start : List Word
  checkpoint : List Word
  pad : Nat
  pos : Nat
  wordVars : Nat
  instances : Nat
  first : Nat
  treeLaneVars : Nat
  leaf : List Nat

/-- The Base work piece of a registration (`work::base`). -/
def BaseKey.work (b : BaseKey) : Piece :=
  Work.Base.template.piece (baseReg b.c b.p b.start b.checkpoint b.pad b.pos b.wordVars
    b.instances b.first b.treeLaneVars).params

/-- The leaf piece of a registration (`cycle::base_bind`). -/
def BaseKey.leafPiece (b : BaseKey) : Piece := Leaf.template.piece b.leaf

/-- A table on which the Base key's two pieces hold, with statement words
    `x`: the work piece over `seg` (local `0` work, `1` tree) and
    the leaf piece over `segL` (local `0` counter, `1` line). -/
def BaseKey.Holds (perm : List UInt64 → List UInt64) (b : BaseKey) (seg segL : Nat → Seg)
    (x : Nat → UInt64) : Prop :=
  b.work.WordsHold ops seg ∧ b.work.Linked seg ∧ b.work.Permuted perm seg ∧ b.work.Published seg x ∧
  b.leafPiece.WordsHold ops segL ∧ b.leafPiece.Published segL x

/-- The Base shells: the statement of a table on which the Base key's
    pieces hold, read as `Cycle::read` reads it. -/
def baseShell {A : Type} (perm : List UInt64 → List UInt64) (b : BaseKey) :
    List E → A → Frame → Counter → Carry ι → Prop :=
  fun _ _ f n y => ∃ seg segL x, b.Holds perm seg segL x ∧
    f = statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad ∧
    n = countOf x (sizeAt b.leaf) ∧ y = carryOf x (carryAt b.leaf)

/-- The experiment `e` for a registration admitting the starts `St` under
    every anchor, whose shells under key digest `kb` are `sh`. -/
def registered {A : Type} (e : Experiment A ι) (kb : Digest) (St : List Word → Prop)
    (sh : List E → A → Frame → Counter → Carry ι → Prop) : Experiment A ι :=
  { e with
    start := fun _ => St
    shell := fun tape d a f n y => (d = kb ∧ sh tape a f n y) ∨ (d ≠ kb ∧ e.shell tape d a f n y) }

/-- What the Base key's rows allow of a stated start `s`: one word per
    state word, the registered constant when there is one, and leaf digest
    the checkpoint when there is one. -/
def BaseKey.Allows (perm : List UInt64 → List UInt64) (b : BaseKey) (s : List Word) : Prop :=
  s.length = b.p.stateOut.length ∧ (b.start.length = b.p.stateOut.length → s = b.start) ∧
  (b.checkpoint.length = 4 → leafDigest perm s = fun i : Fin 4 => b.checkpoint.getD i.val 0)

theorem ext5_zero (x : Nat → UInt64) (pos0 : Nat) (h : ∀ j < 5, x (pos0 + j) = 0) : ext5 x pos0 = 0 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [ext5, h0, h1, h2, h3, h4, UInt64.toNat_zero]
  decide +kernel

/-- **What the Base key's two pieces fix of a table, besides its carry.**
    On every table on which they hold, the stated frame's state is a start
    the key's rows allow, its digest is the leaf digest of that start, and
    its size is zero. The carry is left to the leaf piece's line width:
    `base_field` reads it at the registered width, and a leaf whose further
    rows hold its carry (`CycleVerified.base_verified`) registers width 0. -/
theorem base_frame (perm : List UInt64 → List UInt64) (b : BaseKey) (seg segL : Nat → Seg)
    (x : Nat → UInt64) (hs : 0 < b.p.stateOut.length) (hold : b.Holds perm seg segL x) :
    b.Allows perm (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state ∧
      (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).digest =
        leafDigest perm (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state ∧
      value (countOf x (sizeAt b.leaf)) = 0 := by
  obtain ⟨hW, hL, hP, hX, hW', hX'⟩ := hold
  obtain ⟨hdig, hstart, hchk, -, -⟩ :=
    base_sound perm b.c b.p b.start b.checkpoint b.pad b.pos b.wordVars b.instances
      b.first b.treeLaneVars seg x hs hW hL hP hX
  obtain ⟨-, hsize, -⟩ := LeafSound.leaf_holds ops b.leaf segL x ops_zero hW' hX'
  refine ⟨⟨by simp [statementFrame], hstart, fun h4 => hdig.symm.trans (hchk h4)⟩, hdig, ?_⟩
  have hz : ∀ i : Fin 5, countOf x (sizeAt b.leaf) i = 0 := fun i => by
    simp only [countOf, sizeAt, hsize i.val i.isLt, word]; rfl
  simp [value, hz]

/-- **`Residual.base` for the registered Base key**, in the form
    `CycleSound.base_of_neutral` takes. Every Base shell of
    `registered e (k.digest .base) St (baseShell perm b)` states a start `s` that
    `St` admits, with state `s`, digest `leafDigest perm s`, size zero and
    the neutral carry. `hst` (that `St` admits every start the key's rows
    allow) is discharged by each instance below; `hs` is checked by
    `work::base`; `hwidth` holds because `cycle::base_bind` passes `WIDTH` =
    224 as the leaf's width. -/
theorem base_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    (b : BaseKey) (St : List Word → Prop) (hst : ∀ s, b.Allows perm s → St s)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y, (registered e (k.digest .base) St (baseShell perm b)).shell tape (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) St (baseShell perm b)).start a s ∧ f.state = s ∧
        f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral := by
  intro tape a f n y hsh
  obtain ⟨-, seg, segL, x, hold, rfl, rfl, rfl⟩ | ⟨hne, -⟩ := hsh
  · obtain ⟨hall, hdig, hval⟩ := base_frame perm b seg segL x hs hold
    obtain ⟨-, -, -, -, hW', hX'⟩ := hold
    obtain ⟨-, -, hcarry⟩ := LeafSound.leaf_holds ops b.leaf segL x ops_zero hW' hX'
    refine ⟨_, hst _ hall, rfl, hdig, hval, ?_⟩
    have hc : ∀ i < 224, ext5 x (carryAt b.leaf + 5 * i) = 0 := fun i hi =>
      ext5_zero x _ fun j hj => by
        have := hcarry i (by omega) j hj
        simpa [carryAt, sizeAt, Nat.add_assoc] using this
    simp only [carryOf, neutral]
    congr 1
    · funext i; exact hc i.val (by omega)
    · exact hc 222 (by decide)
    · exact hc 223 (by decide)
  · exact absurd rfl hne

/-- **A' (`Start::Stated`).** Any start: the leaf digest is its only
    record. The field at `St := fun _ => True`. -/
theorem base_stated (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    (b : BaseKey) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y, (registered e (k.digest .base) (fun _ => True) (baseShell perm b)).shell tape (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) (fun _ => True) (baseShell perm b)).start a s ∧ f.state = s ∧
        f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  base_field perm e k b _ (fun _ _ => trivial) hs hwidth

/-- **A constant start (`Start::Constant`).** The field at
    `St := (· = b.start)`; `hlen` is checked by `work::base` (one start word
    per state word). -/
theorem base_constant (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    (b : BaseKey) (hlen : b.start.length = b.p.stateOut.length) (hs : 0 < b.p.stateOut.length)
    (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y, (registered e (k.digest .base) (· = b.start) (baseShell perm b)).shell tape (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) (· = b.start) (baseShell perm b)).start a s ∧ f.state = s ∧
        f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  base_field perm e k b _ (fun _ h => h.2.1 hlen) hs hwidth

/-- **A checkpoint (`Start::Checkpoint`, form A).** Any start whose leaf
    digest is the registered checkpoint `C`: the field at
    `St s := leafDigest perm s = C`. `hC` is how `work::base` writes `C`
    into the key (`Base.Reg.checkpoint`). -/
theorem base_checkpoint (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι)
    (k : KeyList ι) (b : BaseKey) (C : Hash) (hC : b.checkpoint = [C 0, C 1, C 2, C 3])
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y,
      (registered e (k.digest .base) (fun s => leafDigest perm s = C) (baseShell perm b)).shell tape (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) (fun s => leafDigest perm s = C) (baseShell perm b)).start a s ∧
        f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral := by
  refine base_field perm e k b _ (fun s h => ?_) hs hwidth
  rw [h.2.2 (by simp [hC])]
  funext i
  rw [hC]
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Each instance fills the `base` field of `Residual` for its registered
    experiment: replacing that field of any instance by the theorem
    typechecks. -/
example {A : Type} {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop} {H : Compress} {G : Combine}
    (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : KeyList ι) (p : Play ι) (b : BaseKey)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (h : Residual R J (leafDigest perm) H G k p (registered e (k.digest .base) (fun _ => True) (baseShell perm b))) :
    Residual R J (leafDigest perm) H G k p (registered e (k.digest .base) (fun _ => True) (baseShell perm b)) :=
  { h with base := base_of_neutral (base_stated perm e k b hs hwidth) }

#assert_std_axioms base_frame base_field base_stated base_constant base_checkpoint

end PanZk.Zkvm.CycleBase

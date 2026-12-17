import PanZk.Zkvm.CycleWork
import Dsig.Sheetpan.LeafSound

/-! # The `base` field of `CycleSound.Residual`, for the registered Base key

A registration with a constant start has a Base key whose table carries
two Lean pieces besides the parts every key shares: `Work.Base.template`
(installed by `work::base`) and `Leaf.template` (installed by
`cycle::base_bind`). `CycleWork.base_sound` and `LeafSound.leaf_holds`
state what a table satisfying each publishes. This file reads the
statement as `CycleSound` does (frame, five-word size, carried claim over
the 222 line coordinates with the mix and value slots last, the layout
`Cycle::read` reads) and proves the `base` field of `Residual` for the
experiment whose Base shells are exactly such tables:

* `baseShell`: the statement words `x` of a table on which both pieces
  hold, read as a frame, a size and a carry;
* `registered e kb St sh`: the experiment `e` admitting the starts `St`
  under every anchor, with Base shells `sh` under key digest `kb`;
* `base_field`: `Residual.base` for `registered e k.base (· = b.start)
  (baseShell b)`, the constant start, at the leaf digest this template
  publishes (zero, whatever the start), with exactly the type of that
  field, so an instance of `Residual` for this experiment is
  `⟨base_field …, step, join, shared, resolve, resolve2⟩` with the other
  five fields still to discharge.

What `base_field` does not cover, and who does: that a Base receipt the
Slab verifier accepts has a table satisfying the key's registered rows
(knowledge soundness of the Slab proof and Fiat–Shamir, the cryptographic
assumptions outside `Residual`), and that the Rust Base key installs these
two pieces at these parameters (`work::base` and `cycle::base_bind` load
`work_base.spg` and `leaf.spg`, which `sheetpan-pieces --check` compares
with the Lean emission). Rows the key adds beyond the two pieces only
shrink the set of satisfying tables.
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
    program `c` under ports `p` with constant start `start`, its statement
    padding and position, the work segment's word variables, the pin word
    of the child statement layout, and the leaf piece's parameter words. -/
structure BaseKey where
  c : WordCircuit
  p : Ports
  start : List Word
  pinWord : Nat
  pad : Nat
  pos : Nat
  wordVars : Nat
  leaf : List Nat

/-- The Base work piece of a registration (`work::base`, no anchor). -/
def BaseKey.work (b : BaseKey) : Piece :=
  Work.Base.template.piece (baseReg b.c b.p false b.start 0 b.pinWord b.pad b.pos b.wordVars).params

/-- The leaf piece of a registration (`cycle::base_bind`). -/
def BaseKey.leafPiece (b : BaseKey) : Piece := Leaf.template.piece b.leaf

/-- A table on which the Base key's two pieces hold, with statement words
    `x`: the work piece over `seg` (local `0` work, `1` main) and the leaf
    piece over `segL` (local `0` counter, `1` line). -/
def BaseKey.Holds (b : BaseKey) (seg segL : Nat → Seg) (x : Nat → UInt64) : Prop :=
  b.work.WordsHold ops seg ∧ b.work.Linked seg ∧ b.work.Published seg x ∧
  b.leafPiece.WordsHold ops segL ∧ b.leafPiece.Published segL x

/-- The Base shells: the statement of a table on which the Base key's
    pieces hold, read as `Cycle::read` reads it. -/
def baseShell {A : Type} (b : BaseKey) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun _ _ f n y => ∃ seg segL x, b.Holds seg segL x ∧
    f = statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad ∧
    n = countOf x (sizeAt b.leaf) ∧ y = carryOf x (carryAt b.leaf)

/-- The experiment `e` for a registration admitting the starts `St` under
    every anchor, whose shells under key digest `kb` are `sh`. A constant
    start is `St := (· = start)`. -/
def registered {A : Type} (e : Experiment A ι) (kb : Digest) (St : List Word → Prop)
    (sh : List E → A → Frame → Counter → Carry ι → Prop) : Experiment A ι :=
  { e with
    start := fun _ => St
    shell := fun tape d a f n y => (d = kb ∧ sh tape a f n y) ∨ (d ≠ kb ∧ e.shell tape d a f n y) }

theorem ext5_zero (x : Nat → UInt64) (pos0 : Nat) (h : ∀ j < 5, x (pos0 + j) = 0) : ext5 x pos0 = 0 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [ext5, h0, h1, h2, h3, h4, UInt64.toNat_zero]
  decide +kernel

/-- **`Residual.base` for the registered Base key with a constant start.**
    Every Base shell of `registered e k.base (· = b.start) (baseShell b)`
    states the start `b.start`, with the digest `Work.Base.template`
    publishes for a leaf (zero, so the leaf digest is `fun _ _ => 0`), size
    zero and the neutral carry. `hlen` is checked by `work::base` (the start has one word per
    state word); `hwidth` holds because `cycle::base_bind` passes `WIDTH`
    = 224 as the leaf's width. -/
theorem base_field {A : Type} (e : Experiment A ι) (k : Keys ι) (b : BaseKey)
    (hlen : b.start.length = b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y,
      (registered e k.base (· = b.start) (baseShell b)).shell tape k.base a f n y →
      ∃ s, (registered e k.base (· = b.start) (baseShell b)).start a s ∧ f.state = s ∧
        f.digest = (fun (_ : List Word) (_ : Fin 4) => (0 : Word)) s ∧ value n = 0 ∧
        y = neutral := by
  intro tape a f n y hs
  obtain ⟨-, seg, segL, x, ⟨hW, hL, hX, hW', hX'⟩, rfl, rfl, rfl⟩ | ⟨hne, -⟩ := hs
  · obtain ⟨hst, -, hdig, -⟩ :=
      base_sound b.c b.p false b.start 0 b.pinWord b.pad b.pos b.wordVars seg x (fun _ => hlen) hW hL hX
    obtain ⟨-, hsize, hcarry⟩ := LeafSound.leaf_holds ops b.leaf segL x ops_zero hW' hX'
    refine ⟨b.start, rfl, by simpa using hst, hdig, ?_, ?_⟩
    · have hz : ∀ i : Fin 5, countOf x (sizeAt b.leaf) i = 0 := fun i => by
        simp only [countOf, sizeAt, hsize i.val i.isLt, word]; rfl
      simp [value, hz]
    · have hc : ∀ i < 224, ext5 x (carryAt b.leaf + 5 * i) = 0 := fun i hi =>
        ext5_zero x _ fun j hj => by
          have := hcarry i (by omega) j hj
          simpa [carryAt, sizeAt, Nat.add_assoc] using this
      simp only [carryOf, neutral]
      congr 1
      · funext i; exact hc i.val (by omega)
      · exact hc 222 (by decide)
      · exact hc 223 (by decide)
  · exact absurd rfl hne

/-- `base_field` fills the `base` field of `Residual` for the registered
    experiment: replacing that field of any instance by the theorem
    typechecks. -/
example {A : Type} {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop} {H : Compress} {G : Combine}
    (e : Experiment A ι) (k : Keys ι) (p : Play ι) (b : BaseKey)
    (hlen : b.start.length = b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (h : Residual R J (fun _ _ => 0) H G k p (registered e k.base (· = b.start) (baseShell b))) :
    Residual R J (fun _ _ => 0) H G k p (registered e k.base (· = b.start) (baseShell b)) :=
  { h with base := base_field e k b hlen hwidth }

end PanZk.Zkvm.CycleBase

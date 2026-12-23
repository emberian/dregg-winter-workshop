-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningRounds
import Dsig.Spine.BinPcsVerify

/-!
# The claim the rounds of an opening start from, as steps

The sum-check of an opening of one claim starts from `Σ_(k < 64 w) α^k c_k`, where `c_k` is the word of `GF(2^64)` whose bit `u` is bit `k` of lane `u`
(`BinPcsVerify.sigmaOf`, `ring_sigma` in `dsig_binfield::pcs`): `ringClaim`, over any challenge field. A step cannot read a bit of a word, so the
words `c_k` are given: `64 w` values of some stream, each a word followed by `w - 1` zero words. `startSteps` sums the values by Horner's rule,
`64 w - 1` products.

* `startSteps_spec`: the steps check nothing and leave the sum.
* `start_ringClaim`: where each given word is followed by zero words (`Pads`) and the given words are the lanes' bits with word and place exchanged
  (`Transposed`), the sum is `ringClaim` of the lanes.
* `startProg` states the value `TransparentOpeningRounds.openingSteps` takes as given, and `start_accepts` is what it accepts.

`Pads` and `Transposed` are for the table that holds the words to say: equations between cells, with no product.
-/

namespace PanZk.Zkvm.TransparentOpeningClaim

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentOpeningRounds
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (sigma cl ofLimb0)
open Dsig.Spine (packedRow extBit packBits packBits_testBit combinedProverLane)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The claim -/

/-- **The claim the sum-check of an opening of one claim starts from**: `Σ_(k < F.bits) α^k c_k`, `c_k` the word whose bit `u` is bit `k` of lane
`u`. -/
def ringClaim (lanes : Nat → F.E) (α : F.E) : F.E := sigma F.bits (fun k => ofLimb0 (packedRow lanes k)) α

/-- Over `GF(2^320)` it is the verifier's `sigmaOf` of a proof with one claim. -/
theorem sigmaOf_one (pf : Dsig.Spine.BinPcsVerify.Proof) (η α : bin320.E) :
    Dsig.Spine.BinPcsVerify.sigmaOf pf 1 η α = ringClaim (F := bin320) (Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0) α := by
  rw [Dsig.Spine.BinPcsVerify.sigmaOf_eq]
  have h : combinedProverLane 1 (Dsig.Spine.BinPcsVerify.laneEvalsOf pf) η = Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 := by
    funext u
    show CommRingOps.add (Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 u) (CommRingOps.mul η CommRingOps.zero) = _
    rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  rw [h]
  rfl

/-- Lane `u` of an opening whose first absorbed word is `a`. -/
def laneAt (S : Streams) (a u : Nat) : F.E := extAt S 0 (a + F.words * u)

/-! ## A given word as a value -/

/-- The `F.words - 1` words after word `off` of stream `st` are zero. -/
def Pads (F : ChallengeField) (S : Streams) (st off : Nat) : Prop := ∀ l, l < F.words - 1 → S st (off + 1 + l) = 0#64

variable {S : Streams}

/-- A word followed by zero words is the word's value in the base field. -/
theorem extAt_pads {st off : Nat} (h : Pads F S st off) :
    (extAt S st off : F.E) = ofLimb0 (GF2_64.ofNat (S st off).toNat) := by
  apply Dsig.BinField.K.ext
  show (List.range F.words).map (fun l => GF2_64.ofNat (((List.range F.words).map fun l => (S st (off + l)).toNat).getD l 0)) =
    GF2_64.ofNat (S st off).toNat :: List.replicate (F.words - 1) CommRingOps.zero
  have hw := words_pos F
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_cons, List.length_replicate]; omega
  intro i h1 h2
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact h1), List.getElem_map, List.getElem_range, Option.getD_some]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem_cons_succ, List.getElem_replicate, show off + (i + 1) = off + 1 + i by omega, h i (by omega)]
    rfl

/-! ## Horner's rule -/

/-- `Σ_i α^i t_i`, a product a value after the first. -/
def hornerSteps (α : V) : List V → VM F V
  | [] => const 0
  | [t] => pure t
  | t :: ts => do
    let r ← hornerSteps α ts
    let p ← mul α r
    add t p

theorem evalCoeffs_single (t x : F.E) : UniPoly.evalCoeffs [t] x = t := by
  show CommRingOps.add t (CommRingOps.mul x CommRingOps.zero) = t
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem hornerSteps_spec {α : V} {x : F.E} : ∀ (ts : List V) (xs : List F.E) (s : St F), Inv S s → Holds S s α x → HoldsL S s ts xs →
    Spec S s (hornerSteps α ts) True (fun r s' => Holds S s' r (UniPoly.evalCoeffs xs x) ∧ Same s s')
  | [], _, s, h, _, hv => by
    cases hv
    exact (const_spec h 0).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  | [_], _, s, h, _, hv => by
    cases hv with | cons h1 h2 =>
    cases h2
    rw [evalCoeffs_single]
    exact Spec.pure h _ ⟨h1, rfl, rfl⟩
  | t :: t' :: ts, _, s, h, hα, hv => by
    cases hv with | cons h1 h2 =>
    refine Spec.bindT (hornerSteps_spec (t' :: ts) _ s h hα h2) ?_
    rintro r s1 hE1 ⟨hr, c1, e1⟩
    refine Spec.bindT (mul_spec hE1.inv (hα.mono hE1) hr) ?_
    rintro p s2 hE2 ⟨hp, c2, e2⟩
    exact (add_spec hE2.inv ((h1.mono hE1).mono hE2) hp).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1, hq.2.1.trans (c2.trans c1), hq.2.2.trans (e2.trans e1)⟩

/-! ## The steps -/

/-- The given words of stream `st` from word `at_` on as values, word `j` at `at_ + F.words * j`. -/
def givenWords (F : ChallengeField) (S : Streams) (st at_ : Nat) : List F.E :=
  (List.range F.bits).map fun j => extAt S st (at_ + F.words * j)

/-- The sum of the `F.bits` given words of stream `st` from word `at_` on, by powers of `α`. -/
def startSteps (st at_ : Nat) (α : V) : VM F V := do
  let ts ← (List.range F.bits).mapM fun j => value (.input st (at_ + F.words * j))
  hornerSteps α ts

/-- **What the steps leave**: the given words' sum by powers of `α`. They check nothing. -/
theorem startSteps_spec {s : St F} (h : Inv S s) (st at_ : Nat) {α : V} {x : F.E} (hα : Holds S s α x) :
    Spec S s (startSteps st at_ α) True
      (fun r s' => Holds S s' r (UniPoly.evalCoeffs (givenWords F S st at_) x) ∧ Same s s') := by
  unfold startSteps
  refine Spec.bindT ((Spec.mapM _ (List.range F.bits) (fun j g s' => Holds S s' g (extAt S st (at_ + F.words * j)))
    (fun _ s' => Same s s') (fun _ => True) (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ s h ⟨rfl, rfl⟩).conseq
    (by simp) fun _ _ _ hq => hq) ?_
  · intro i hi s1 h1 hs
    rw [List.getElem_range]
    exact (value_spec h1 (op := .input st (at_ + F.words * i)) rfl).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1, hq.2.1.trans hs.1, hq.2.2.trans hs.2⟩
  · rintro ts s1 hE ⟨hl, hts, hs⟩
    rw [List.length_range] at hl
    have hL : HoldsL S s1 ts (givenWords F S st at_) := by
      have := All₂.of_index ts (fun j => (extAt S st (at_ + F.words * j) : F.E)) hts
      rwa [hl] at this
    exact (hornerSteps_spec ts _ s1 hE.inv (hα.mono hE) hL).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans hs.1, hq.2.2.trans hs.2⟩

/-! ## The sum is the claim -/

/-- **The given words are the lanes' bits with word and place exchanged**: bit `u` of given word `k` is bit `k % 64` of word `k / 64` of lane
`u`, the lanes from absorbed word `a` on. -/
def Transposed (F : ChallengeField) (S : Streams) (a st at_ : Nat) : Prop :=
  ∀ k, k < F.bits → ∀ u, u < 64 →
    (S st (at_ + F.words * k)).toNat.testBit u = (S 0 (a + F.words * u + k / 64)).toNat.testBit (k % 64)

theorem cl_eq_map {R : Type} : ∀ (n : Nat) (c : Nat → R), cl n c = (List.range n).map c
  | 0, _ => rfl
  | n + 1, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show c 0 :: cl n _ = _
    rw [cl_eq_map n]
    rfl

/-- Bit `k` of a value read from a stream is bit `k % 64` of its word `k / 64`. -/
theorem extBit_extAt (st off k : Nat) (hk : k < F.bits) :
    extBit (extAt S st off : F.E) k = (S st (off + k / 64)).toNat.testBit (k % 64) := by
  have hl : k / 64 < F.words := by have := F.bits_eq_words; omega
  unfold extBit
  rw [GF64.coeff_eq_getD]
  show (((List.range F.words).map (fun l => GF2_64.ofNat (((List.range F.words).map fun l => (S st (off + l)).toNat).getD l 0))).getD (k / 64)
    CommRingOps.zero).val.testBit (k % 64) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hl), Option.getD_some,
    List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hl), Option.getD_some, List.getElem_map, List.getElem_range]
  show ((S st (off + k / 64)).toNat % 2 ^ 64).testBit (k % 64) = _
  rw [Nat.mod_eq_of_lt (S st (off + k / 64)).isLt]

/-- A transposed given word is the verifier's packed row of the lanes. -/
theorem word_packedRow {a st at_ : Nat} (ht : Transposed F S a st at_) (k : Nat) (hk : k < F.bits) :
    GF2_64.ofNat (S st (at_ + F.words * k)).toNat = packedRow (laneAt (F := F) S a) k := by
  apply GF2_64.ext
  show (S st (at_ + F.words * k)).toNat % 2 ^ 64 = packBits 64 (fun u => extBit (laneAt (F := F) S a u) k)
  rw [Nat.mod_eq_of_lt (S st (at_ + F.words * k)).isLt]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [packBits_testBit]
  by_cases hu : u < 64
  · rw [ht k hk u hu, decide_eq_true hu, Bool.true_and, laneAt, extBit_extAt _ _ _ hk]
  · rw [decide_eq_false hu, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (S st (at_ + F.words * k)).isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hu)))

/-- **The sum the steps leave is the claim**: where every given word is followed by zero words and the given words are the lanes' transposed, their
sum by powers of `α` is `ringClaim` of the lanes. -/
theorem start_ringClaim {a st at_ : Nat} (hp : ∀ j, j < F.bits → Pads F S st (at_ + F.words * j)) (ht : Transposed F S a st at_) (α : F.E) :
    UniPoly.evalCoeffs (givenWords F S st at_) α = ringClaim (laneAt S a) α := by
  unfold ringClaim sigma givenWords
  rw [cl_eq_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < F.bits := List.mem_range.mp hk
  rw [extAt_pads (hp k hk'), word_packedRow ht k hk']

/-! ## The program that states the claim -/

/-- The claim the rounds of an opening start from, stated: the opening's coin `α` is the second value of drawn block `b`, the given words are in
stream `st` from word `at_` on, and the claim is the next value of the exports stream, where `openingSteps` reads it. -/
def startProg (b st at_ : Nat) : VM F Unit := do
  let α ← value (.input 1 (17 * b + F.words))
  let c ← startSteps st at_ α
  export1 c

/-- **The program accepts exactly the streams in which** the next value of the exports stream is the given words' sum by powers of `α`. -/
theorem start_accepts (b st at_ : Nat) (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((startProg (F := F) b st at_).run { cur, epos }).2.prog S ↔
      (extAt S 2 epos : F.E) = UniPoly.evalCoeffs (givenWords F S st at_) (extAt S 1 (17 * b + F.words)) := by
  have h0 : Inv S ({ cur, epos } : St F) := inv_init cur epos
  refine accepts_iff _ cur epos (Spec.bindT (Q := fun _ _ => True) (value_spec h0 (op := .input 1 (17 * b + F.words)) rfl) ?_).1
  rintro α s1 hE1 ⟨hα, c1, e1⟩
  refine Spec.bindT (startSteps_spec hE1.inv st at_ hα) ?_
  rintro c s2 hE2 ⟨hc, c2, e2⟩
  refine (export1_spec hE2.inv hc).conseq ?_ fun _ _ _ _ => trivial
  rw [e2, e1]

/-- **Where each given word is followed by zero words and the given words are the lanes' transposed, the program accepts exactly when the next
value of the exports stream is the claim** the verifier forms from the lanes. -/
theorem start_accepts_ringClaim (a b st at_ : Nat) (cur : Cursor) (epos : Nat) (S : Streams)
    (hp : ∀ j, j < F.bits → Pads F S st (at_ + F.words * j)) (ht : Transposed F S a st at_) :
    accepts ((startProg (F := F) b st at_).run { cur, epos }).2.prog S ↔
      (extAt S 2 epos : F.E) = ringClaim (laneAt S a) (extAt S 1 (17 * b + F.words)) := by
  rw [start_accepts, start_ringClaim hp ht]

#assert_std_axioms sigmaOf_one extAt_pads hornerSteps_spec startSteps_spec word_packedRow start_ringClaim start_accepts
  start_accepts_ringClaim

end PanZk.Zkvm.TransparentOpeningClaim

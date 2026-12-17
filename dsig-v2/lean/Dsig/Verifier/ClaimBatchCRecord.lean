import Dsig.Verifier.ClaimBatchCSound
import Dsig.Verifier.WiringCRecord

/-! # The compiled claim-batch weight as a straight-line program

`Dsig.Verifier.ClaimBatchC.batchWeight` reads the layout's words and `UInt64` arguments for its
control flow and a field value only through `isZero`, so for fixed words it is a straight-line
program in the operations. This module records it, as `Dsig.Verifier.WiringCRecord` records the
wiring weight, and proves the program computes the weight the claim batch's final check
multiplies by.

* `Hom φ ψ`: a map of handles and scratch tokens that commutes with every operation of
  `ClaimBatchC.Ops` and reads the same words. Each definition of `ClaimBatchC` is carried through
  it (`*_hom`), up to `batchWeight_hom` and `wordsOk_hom`.
* `instTree w`: the recording instance over the words `w`, on `WiringCRecord.TreeOf w` (the same
  carrier as the wiring's, so one tree type serves every module recorded on one key): handles are
  operation trees, `isZero` is `false`, `eq` reads record as products of coordinates.
* `evalHom`: tree evaluation at a point (`WiringCRecord.AtPoint`) is a `Hom` to the model of
  `ClaimBatchCSound` at that point with the zero test `false` (`WiringCRecord.envAt`).
* `recordBatch w K`: the program of `Σ_{i<K} γ^i t_i`, `Trace.linearize` of the recorded value.
* `recordBatch_eval`: **for every point**, replaying `recordBatch w K` gives `ClaimBatch.weightAt`
  of the claims' linear claims on `decode w` (`ClaimBatchCSound.batchWeight_eq_weightAt'`).
  Hypotheses: `Char2 F`, and `wordsOk` of the words, which the code checks itself
  (`cb_words_ok`) and the recording instance checks the same way. -/

namespace Dsig.Verifier.ClaimBatchCRecord

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit
open Dsig.Verifier.ClaimBatchCSound hiding cx
open Dsig.Verifier.WiringCRecord (TreeOf AtPoint envAt eqTree_at)
open Dsig.Verifier.WiringCSound (Env Model)
open Dsig.Compiler.Trace
open Dsig.Piop Dsig.Piop.Twist Dsig.Spine.ClaimBatch CommRingOps LawfulCommRing

set_option autoImplicit false

/-- A map between two instances that commutes with every operation, the scratch list's
    included, and reads the same words. -/
structure Hom {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop where
  mul : ∀ a b, φ (Ops.mul a b) = Ops.mul (φ a) (φ b)
  add : ∀ a b, φ (Ops.add a b) = Ops.add (φ a) (φ b)
  zero : φ (Ops.zero (H := H₁)) = Ops.zero
  one : φ (Ops.one (H := H₁)) = Ops.one
  coord : ∀ i, φ (Ops.coord i) = Ops.coord i
  eq : ∀ b n i, φ (Ops.eq b n i) = Ops.eq b n i
  word : ∀ i, Ops.word H₁ i = Ops.word H₂ i
  push : ∀ t h, ψ (Ops.push t h) = Ops.push (ψ t) (φ h)
  get : ∀ t i, φ (Ops.get t i) = Ops.get (ψ t) i
  len : ∀ t, Ops.len (H := H₂) (ψ t) = Ops.len (H := H₁) t
  isZero : ∀ h, Ops.isZero (φ h) = Ops.isZero h

section hom

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

/-! ## The layout's words -/

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i

theorem oA_hom : oA H₁ = oA H₂ := by simp only [oA, oP, nSegs, nPieces, rd_hom hφ]

theorem oP_hom : oP H₁ = oP H₂ := by simp only [oP, nSegs, rd_hom hφ]

theorem axesVarsFrom_hom (kEnd k acc : UInt64) : axesVarsFrom H₁ kEnd k acc = axesVarsFrom H₂ kEnd k acc := by
  conv => lhs; rw [axesVarsFrom]
  conv => rhs; rw [axesVarsFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_hom hφ, oA_hom hφ, axesVarsFrom_hom kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

theorem axesFreeFrom_hom (kEnd k acc : UInt64) : axesFreeFrom H₁ kEnd k acc = axesFreeFrom H₂ kEnd k acc := by
  conv => lhs; rw [axesFreeFrom]
  conv => rhs; rw [axesFreeFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_hom hφ, oA_hom hφ, axesFreeFrom_hom kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

/-- **The words the code accepts are the same at both instances.** -/
theorem wordsOk_hom : wordsOk H₁ = wordsOk H₂ := by
  have ha : axisOk H₁ = axisOk H₂ := funext fun a => by simp only [axisOk, rd_hom hφ, oA_hom hφ]
  have hp : ∀ v, pieceOk H₁ v = pieceOk H₂ v := fun v => funext fun q => by
    simp only [pieceOk, rd_hom hφ, oP_hom hφ, nAxes, ncVars, axesVarsFrom_hom hφ, axesFreeFrom_hom hφ]; rfl
  have hs : segOk H₁ = segOk H₂ := funext fun s => by simp only [segOk, rd_hom hφ, nVars, nPieces, hp]; rfl
  simp only [wordsOk, nVars, ncVars, isTiled, nSegs, nPieces, nAxes, rd_hom hφ, ha, hs]; rfl

/-! ## The weights -/

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

theorem zero_hom : φ (ClaimBatchC.zero (H := H₁)) = ClaimBatchC.zero := hφ.zero
theorem one_hom : φ (ClaimBatchC.one (H := H₁)) = ClaimBatchC.one := hφ.one

theorem eqBit_hom (x : H₁) (b : Bool) : φ (ClaimBatchC.eqBit x b) = ClaimBatchC.eqBit (φ x) b := by
  unfold ClaimBatchC.eqBit; cases b <;> simp [hφ.add, one_hom hφ]

theorem pairProd_hom (a b k j : UInt64) (acc : H₁) :
    φ (pairProd a b k j acc) = pairProd a b k j (φ acc) := by
  conv => lhs; rw [pairProd]
  conv => rhs; rw [pairProd]
  by_cases h : j < k
  · simp only [h, ↓reduceDIte, pairProd_hom a b k (j + 1), hφ.mul, hφ.add, hφ.coord, one_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (k - j).toNat
decreasing_by exact sub_succ_lt h

theorem eqGo_hom (b n k j : UInt64) (acc : H₁) : φ (eqGo b n k j acc) = eqGo b n k j (φ acc) := by
  conv => lhs; rw [eqGo]
  conv => rhs; rw [eqGo]
  by_cases h : j < n
  · simp only [h, ↓reduceDIte, apply_ite φ, hφ.isZero, eqGo_hom b n k (j + 1), hφ.mul, eqBit_hom hφ,
      hφ.coord]
  · simp only [h, ↓reduceDIte]
termination_by (n - j).toNat
decreasing_by exact sub_succ_lt h

theorem eqAtC_hom (b n k : UInt64) : φ (eqAtC (H := H₁) b n k) = eqAtC (H := H₂) b n k := by
  unfold eqAtC; simp only [apply_ite φ, zero_hom hφ, eqGo_hom hφ, one_hom hφ]

theorem prefixGo_hom (zb live j : UInt64) (p e : H₁) :
    φ (prefixGo zb live j p e) = prefixGo zb live j (φ p) (φ e) := by
  conv => lhs; rw [prefixGo]
  conv => rhs; rw [prefixGo]
  by_cases h : 0 < j
  · simp only [h, ↓reduceDIte]
    split
    · rw [prefixGo_hom zb live (j - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
    · rw [prefixGo_hom zb live (j - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by j.toNat
decreasing_by all_goals exact pred_lt h

theorem prefixAt_hom (zb v live : UInt64) : φ (prefixAt (H := H₁) zb v live) = prefixAt (H := H₂) zb v live := by
  unfold prefixAt; simp only [apply_ite φ, prefixGo_hom hφ, zero_hom hφ, one_hom hφ]

theorem axesGo_hom (zb nc sel kEnd k zpos rpos : UInt64) (acc : H₁) :
    φ (axesGo zb nc sel kEnd k zpos rpos acc) = axesGo zb nc sel kEnd k zpos rpos (φ acc) := by
  conv => lhs; rw [axesGo]
  conv => rhs; rw [axesGo]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_hom hφ, oA_hom hφ]
    split
    · simp only [apply_ite φ, zero_hom hφ, axesGo_hom zb nc sel kEnd (k + 1)]
      simp only [← hφ.isZero, pairProd_hom hφ, hφ.mul, eqAtC_hom hφ]
    · simp only [axesGo_hom zb nc sel kEnd (k + 1), hφ.mul, hφ.add, one_hom hφ, prefixAt_hom hφ]
  · simp only [h, ↓reduceDIte, hφ.mul, hφ.eq]
termination_by (kEnd - k).toNat
decreasing_by all_goals exact sub_succ_lt h

theorem pieceTerm_hom (zb rb nc q : UInt64) : φ (pieceTerm (H := H₁) zb rb nc q) = pieceTerm (H := H₂) zb rb nc q := by
  unfold pieceTerm; simp only [axesGo_hom hφ, rd_hom hφ, oP_hom hφ, one_hom hφ]

theorem piecesGo_hom (zb rb nc qEnd q : UInt64) (acc : H₁) :
    φ (piecesGo zb rb nc qEnd q acc) = piecesGo zb rb nc qEnd q (φ acc) := by
  conv => lhs; rw [piecesGo]
  conv => rhs; rw [piecesGo]
  by_cases h : q < qEnd
  · simp only [h, ↓reduceDIte, piecesGo_hom zb rb nc qEnd (q + 1), hφ.add, pieceTerm_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt h

theorem segsGo_hom (zb rb n nc nS s : UInt64) (acc : H₁) :
    φ (segsGo zb rb n nc nS s acc) = segsGo zb rb n nc nS s (φ acc) := by
  conv => lhs; rw [segsGo]
  conv => rhs; rw [segsGo]
  by_cases h : s < nS
  · simp only [h, ↓reduceDIte, rd_hom hφ, apply_ite φ, segsGo_hom zb rb n nc nS (s + 1)]
    simp only [← hφ.isZero, hφ.add, hφ.mul, eqAtC_hom hφ, piecesGo_hom hφ, zero_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (nS - s).toNat
decreasing_by all_goals exact sub_succ_lt h

theorem claimWeight_hom (zb rb : UInt64) : φ (claimWeight (H := H₁) zb rb) = claimWeight (H := H₂) zb rb := by
  unfold claimWeight
  simp only [isTiled, nVars, ncVars, nSegs, rd_hom hφ, apply_ite φ, hφ.mul, pairProd_hom hφ, segsGo_hom hφ,
    one_hom hφ, zero_hom hφ]
  rfl

theorem batchGo_hom (zb rb n K : UInt64) (γ : H₁) (i : UInt64) (pw acc : H₁) :
    φ (batchGo zb rb n K γ i pw acc) = batchGo zb rb n K (φ γ) i (φ pw) (φ acc) := by
  conv => lhs; rw [batchGo]
  conv => rhs; rw [batchGo]
  by_cases h : i < K
  · simp only [h, ↓reduceDIte, batchGo_hom zb rb n K γ (i + 1), hφ.mul, hφ.add, claimWeight_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt h

/-- **The claim batch's weight is straight-line in the operations.** -/
theorem batchWeight_hom (K : UInt64) : φ (ClaimBatchC.batchWeight (H := H₁) K) = ClaimBatchC.batchWeight (H := H₂) K := by
  unfold ClaimBatchC.batchWeight
  simp only [nVars, rd_hom hφ, batchGo_hom hφ, hφ.coord, one_hom hφ, zero_hom hφ]

end hom

/-! ## The recording instance -/

/-- The recording instance over the layout's words `w`: handles are operation trees. -/
instance instTree (w : UInt64 → UInt64) : Ops (TreeOf w) (Array Tree) where
  mul := mkMul
  add := mkAdd
  zero := zeroT
  one := oneT
  coord i := .leaf (.coord i)
  eq b n i := eqTree b n.toNat i.toNat
  word := w
  push t h := t.push h
  get t i := t.getD i.toNat zeroT
  len t := UInt64.ofNat t.size
  isZero _ := false

/-- The program of `Σ_{i < K} γ^i t_i` for the words `w`: its steps and the register of its
    result. Claim `j`'s point is the `n` coordinates from `j n`, `γ` coordinate `K n`, `ρ` the
    `nc` from `K n + 1`. -/
def recordBatch (w : UInt64 → UInt64) (K : UInt64) : Array Step × Nat :=
  linearize [] (ClaimBatchC.batchWeight (H := TreeOf w) K)

variable {F : Type} [LawfulCommRing F]

/-- **Tree evaluation at a point is a map of instances.** -/
theorem evalHom {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64) :
    Hom (H₁ := TreeOf w) (T₁ := Array Tree) (H₂ := Model (envAt x w)) (T₂ := List F)
      (Tree.eval I) (fun t => t.toList.map (Tree.eval I)) where
  mul a b := mkMul_eval _ a b
  add a b := mkAdd_eval _ a b
  zero := rfl
  one := rfl
  coord i := hI i
  eq b n i := eqTree_at hI b n i
  word _ := rfl
  push t h := (congrArg (List.map _) Array.toList_push).trans (List.map_append ..)
  get t i := by
    show Tree.eval I (t.getD i.toNat zeroT) = (t.toList.map (Tree.eval I)).getD i.toNat CommRingOps.zero
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
    cases t[i.toNat]? <;> rfl
  len t := by simp [Ops.len]
  isZero _ := rfl

/-- **The recorded program computes the claim batch's weight.** In characteristic two, for words
    `w` the recording instance accepts (`wordsOk`, the check `cb_words_ok` runs) and every point
    `x` read by the leaves (`AtPoint`), replaying `recordBatch w K` gives, at its result register,
    `ClaimBatch.weightAt γ` of the `K` claims' linear claims on `decode w` at `ρ`, for any claimed
    values `vs` (the weight does not read them): the claims' points from `0`, `γ` coordinate
    `K n`, `ρ` the `nc` coordinates from `K n + 1` (`rhoAt`). Hypotheses: `Char2 F` (true of
    `GF(2^320)`), `hok` (the receiver's check on the words), `hK` (fewer than `2 ^ 24` claims, the
    receiver's `countOk`), `AtPoint I x` (the caller's reading of the point), `hvs` (one value per
    claim). -/
theorem recordBatch_eval (h2 : Char2 F) {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64)
    (hok : wordsOk (TreeOf w) = true) (K : UInt64) (hK : K.toNat < 2 ^ 24) (vs : List F)
    (hvs : vs.length = K.toNat) :
    (replay I (recordBatch w K).1).getD (recordBatch w K).2 CommRingOps.zero =
      weightAt (x.getD (K * w 1).toNat zero) (((claimPoints (envAt x w) K.toNat).zip vs).map (decode w).linClaim)
        (vecN x (rhoAt (envAt x w) K) (w 2).toNat) := by
  have hH := evalHom hI w
  rw [wordsOk_hom hH] at hok
  refine (linearize_getD I _ _).trans ((batchWeight_hom hH K).trans ?_)
  exact batchWeight_eq_weightAt' (env := envAt x w) h2 hok K hK vs hvs

#assert_std_axioms batchWeight_hom wordsOk_hom recordBatch_eval

end Dsig.Verifier.ClaimBatchCRecord

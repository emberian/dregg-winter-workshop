import Dsig.Verifier.WordRowsCSound
import Dsig.Verifier.WordRowsCEval
import Dsig.Verifier.WiringCRecord

/-! # The compiled word-row weights as straight-line programs

`Dsig.Verifier.WordRowsC.weightAt` and `constAt` read the statement's words and `UInt64`
arguments for their control flow and a field value only through `isZero`, so for a fixed word
system each is a straight-line program in the operations. This module records them as
`Dsig.Verifier.WiringCRecord` records the wiring weight.

* `Hom φ ψ`: a map of handles and scratch tokens that commutes with every operation of
  `WordRowsC.Ops` (`strideSum` included) and reads the same words. Each definition of `WordRowsC`
  is carried through it (`*_hom`), up to `weightAt_hom`, `constAt_hom`, `rowDotAt_hom` and
  `rowVarsOf_hom`.
* `instTree w`: the recording instance over the words `w` on `WiringCRecord.TreeOf w`: handles
  are operation trees, `isZero` is `false`, `eq` reads record as products of coordinates, and
  `strideSum` is the compiled `WiringC.strideSum` at the wiring's recording instance
  (`WiringCRecord.instTree`), as the Rust's `wr_stride_sum` is `sw_stride_sum` on the same arena:
  the carry automaton is recorded by its one definition.
* `evalHom`: tree evaluation at a point is a `Hom` to `WordRowsCSound.instModel` at that point
  with the zero test `false` and the compiled strided sum (`WordRowsCSound.Env.plain`); its
  `strideSum` field is `WiringCRecord.strideSum_hom` of the wiring's `evalHom`.
* `recordWeight w rv wv`, `recordConst w rv`, `recordRowDot w rv`: the programs,
  `Trace.linearize` of the pushed result.
* `recordWeight_eval`, `recordConst_eval`, `recordRowDot_eval`: **for every point**, replaying the program gives the
  value the compiled definition pushes at the model instance (`WordRowsCSound.instModel`) at that
  point. That value is the specification's (`WordSys.weight`, `constSum`, `rowDot`) by the word-row
  module's own top theorem, which composes here once it is proved. No hypothesis: the recording
  reads the words as the code does, whatever they are. -/

namespace Dsig.Verifier.WordRowsCRecord

open Dsig.Verifier.WordRowsC
open Dsig.Verifier.WiringCRecord (TreeOf AtPoint envAt eqTree_at)
open Dsig.Compiler.Trace
open Dsig.Piop CommRingOps LawfulCommRing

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
  addEqMul : ∀ a h b n i, φ (Ops.addEqMul a h b n i) = Ops.addEqMul (φ a) (φ h) b n i
  strideSum : ∀ t zb K wb n base stride count,
    ψ (Ops.strideSum (H := H₁) t zb K wb n base stride count) =
      Ops.strideSum (H := H₂) (ψ t) zb K wb n base stride count

theorem loop_unfold {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc = if i < n then loop n f (i + 1) (f acc i) else acc := by
  conv => lhs; rw [loop]
  by_cases h : i < n <;> simp [h]

/-- `g` carried through a loop whose step `g` commutes with. -/
theorem loop_map {α β : Type} (g : α → β) (n : UInt64) (f : α → UInt64 → α) (f' : β → UInt64 → β)
    (h : ∀ a i, g (f a i) = f' (g a) i) (i : UInt64) (acc : α) (acc' : β) (ha : g acc = acc') :
    g (loop n f i acc) = loop n f' i acc' := by
  subst ha
  induction i, acc using loop.induct n f with
  | case1 i acc hi ih =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte, ih, h]
  | case2 i acc hi =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte]

/-- `g` carried through a `loopWhile` whose step `g` commutes with. -/
theorem loopWhile_map {α β : Type} (g : α → β) (n : UInt64) (p : UInt64 → Bool) (f : α → UInt64 → α)
    (f' : β → UInt64 → β) (h : ∀ a i, g (f a i) = f' (g a) i) (i : UInt64) (acc : α) (acc' : β)
    (ha : g acc = acc') : g (loopWhile n p f i acc) = loopWhile n p f' i acc' := by
  subst ha
  induction i, acc using loopWhile.induct n p f with
  | case1 i acc hi hpi ih =>
    conv => lhs; rw [loopWhile]
    conv => rhs; rw [loopWhile]
    simp only [hi, ↓reduceDIte, hpi, ↓reduceIte, ih, h]
  | case2 i acc hi hpi =>
    conv => lhs; rw [loopWhile]
    conv => rhs; rw [loopWhile]
    simp only [hi, ↓reduceDIte, hpi, Bool.false_eq_true, ↓reduceIte]
  | case3 i acc hi =>
    conv => lhs; rw [loopWhile]
    conv => rhs; rw [loopWhile]
    simp only [hi, ↓reduceDIte]

section hom

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-! ## Handles, words and the scratch list -/

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i

theorem zero_hom : φ (WordRowsC.zero (H := H₁)) = WordRowsC.zero := hφ.zero
theorem one_hom : φ (WordRowsC.one (H := H₁)) = WordRowsC.one := hφ.one

theorem top_hom (t : T₁) : φ (top (H := H₁) t) = top (H := H₂) (ψ t) := by
  unfold top; rw [hφ.get, hφ.len]

theorem mulz_hom (a b : H₁) : φ (mulz a b) = mulz (φ a) (φ b) := by
  unfold mulz; rw [hφ.isZero]; split <;> simp only [zero_hom hφ, hφ.mul]

theorem sum_hom (n : UInt64) (f : UInt64 → H₁) : φ (sum n f) = sum n fun i => φ (f i) := by
  unfold sum
  exact loop_map φ n _ _ (fun a i => hφ.add a (f i)) 0 _ _ (zero_hom hφ)

theorem sumEq_hom (n bV kV : UInt64) (g : UInt64 → H₁) :
    φ (sumEq n bV kV g) = sumEq n bV kV fun k => φ (g k) := by
  unfold sumEq
  exact loop_map φ n _ _ (fun a k => hφ.addEqMul a (g k) bV kV k) 0 _ _ (zero_hom hφ)

theorem sumIf_hom (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → H₁) :
    φ (sumIf n p f) = sumIf n p fun i => φ (f i) := by
  unfold sumIf
  exact loop_map φ n _ _ (fun a i => by by_cases h : p i <;> simp [h, hφ.add]) 0 _ _ (zero_hom hφ)

theorem termWord_hom (a k : UInt64) : termWord H₁ a k = termWord H₂ a k := by
  simp only [termWord, rd_hom hφ]

theorem termOp_hom (a k : UInt64) : termOp H₁ a k = termOp H₂ a k := by
  simp only [termOp, rd_hom hφ]

/-! ## Rows -/

theorem bitsOf_hom (v : UInt64) : φ (bitsOf (H := H₁) v) = bitsOf (H := H₂) v := by
  unfold bitsOf; simp only [sumIf_hom hφ, hφ.eq]

theorem kernelAt_hom (op hb : UInt64) : φ (kernelAt (H := H₁) op hb) = kernelAt (H := H₂) op hb := by
  unfold kernelAt; simp only [sumIf_hom hφ, hφ.eq, hφ.mul]

theorem srcWAt_hom (op src : UInt64) : φ (srcWAt (H := H₁) op src) = srcWAt (H := H₂) op src := by
  unfold srcWAt; simp only [sumIf_hom hφ, hφ.eq]

theorem sideFold_hom (a i s : UInt64) (step : H₁ → UInt64 → H₁) (step' : H₂ → UInt64 → H₂)
    (hs : ∀ acc k, φ (step acc k) = step' (φ acc) k) :
    φ (sideFold a i s step) = sideFold a i s step' := by
  unfold sideFold
  simp only [rd_hom hφ]
  apply loop_map
  · intro acc k; exact hs acc _
  · exact zero_hom hφ

theorem rowFold_hom (sb a i : UInt64) (step : H₁ → UInt64 → H₁) (step' : H₂ → UInt64 → H₂)
    (hs : ∀ acc k, φ (step acc k) = step' (φ acc) k) :
    φ (rowFold sb a i step) = rowFold sb a i step' := by
  unfold rowFold
  simp only [sum_hom hφ, mulz_hom hφ, hφ.coord, sideFold_hom hφ a i _ step step' hs]

theorem rowConstAt_hom (sb a i : UInt64) : φ (rowConstAt (H := H₁) sb a i) = rowConstAt (H := H₂) sb a i := by
  unfold rowConstAt; simp only [sum_hom hφ, mulz_hom hφ, hφ.coord, bitsOf_hom hφ, rd_hom hφ]

/-! ## The placement -/

theorem itemVars_hom (j : UInt64) : itemVars H₁ j = itemVars H₂ j := by
  simp only [itemVars, rd_hom hφ]

theorem sizeFrom_hom (nI j acc : UInt64) : sizeFrom H₁ nI j acc = sizeFrom H₂ nI j acc := by
  conv => lhs; rw [sizeFrom]
  conv => rhs; rw [sizeFrom]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVars_hom hφ, sizeFrom_hom nI (j + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- **The row variables read only the words.** -/
theorem rowVarsOf_hom : rowVarsOf H₁ = rowVarsOf H₂ := by
  simp only [rowVarsOf, sizeFrom_hom hφ, rd_hom hφ]

theorem maxFrom_hom (nI j acc : UInt64) : maxFrom H₁ nI j acc = maxFrom H₂ nI j acc := by
  conv => lhs; rw [maxFrom]
  conv => rhs; rw [maxFrom]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVars_hom hφ, maxFrom_hom nI (j + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-! ## The step weight -/

theorem kernels_hom (t : T₁) (hb : UInt64) : ψ (kernels (H := H₁) t hb) = kernels (H := H₂) (ψ t) hb := by
  unfold kernels
  simp only [rd_hom hφ]
  exact loop_map ψ _ _ _ (fun t' o => by rw [hφ.push, kernelAt_hom hφ]) 0 _ _ rfl

theorem flatWeight_hom (t : T₁) (kb rv wb wv sb base : UInt64) :
    φ (flatWeight t kb rv wb wv sb base) = flatWeight (H := H₂) (ψ t) kb rv wb wv sb base := by
  unfold flatWeight
  simp only [mulz_hom hφ, hφ.eq, sumEq_hom hφ, rd_hom hφ]
  congr 1; congr 1; funext i
  exact rowFold_hom hφ _ _ _ _ _ fun acc k => by
    rw [hφ.addEqMul, hφ.get, termOp_hom hφ, termWord_hom hφ]

theorem groupFold_hom (a c : UInt64) (step : H₁ → UInt64 → H₁) (step' : H₂ → UInt64 → H₂)
    (hs : ∀ acc e, φ (step acc e) = step' (φ acc) e) (acc : H₁) :
    φ (groupFold a c step acc) = groupFold a c step' (φ acc) := by
  unfold groupFold
  simp only [rd_hom hφ]
  apply loop_map
  · intro acc k; exact hs acc _
  · rfl

theorem entryAdd_hom (sb tv e : UInt64) (acc v : H₁) :
    φ (entryAdd sb tv e acc v) = entryAdd (H := H₂) sb tv e (φ acc) (φ v) := by
  unfold entryAdd
  simp only [hφ.addEqMul, hφ.mul, hφ.coord, rd_hom hφ]

theorem refCoeff_hom (t : T₁) (kb sb a tv c : UInt64) :
    φ (refCoeff t kb sb a tv c) = refCoeff (H := H₂) (ψ t) kb sb a tv c := by
  unfold refCoeff
  rw [groupFold_hom hφ a c _ (fun acc e => entryAdd sb tv e acc (Ops.get (ψ t) (kb + rd H₂ (e + 2))))
    (fun acc e => by simp only [entryAdd_hom hφ, hφ.get, rd_hom hφ]), zero_hom hφ]

theorem blockRefs_hom (t : T₁) (kb wb wv sb r a tv iv count nRefs oRefs c : UInt64) (acc : H₁) :
    ψ (blockRefs t kb wb wv sb r a tv iv count nRefs oRefs c acc) =
      blockRefs (ψ t) kb wb wv sb r a tv iv count nRefs oRefs c (φ acc) := by
  conv => lhs; rw [blockRefs]
  conv => rhs; rw [blockRefs]
  by_cases h : c < nRefs
  · simp only [h, ↓reduceDIte, rd_hom hφ, hφ.len]
    split
    · split
      · rw [blockRefs_hom _ kb wb wv sb r a tv iv count nRefs oRefs (c + 1)]
        simp only [hφ.add, mulz_hom hφ, top_hom hφ, refCoeff_hom hφ, hφ.strideSum]
      · exact hφ.push _ _
    · rw [blockRefs_hom _ kb wb wv sb r a tv iv count nRefs oRefs (c + 1)]
  · simp only [h, ↓reduceDIte, hφ.push]
termination_by (nRefs - c).toNat
decreasing_by all_goals exact sub_succ_lt h

theorem blockWeight_hom (t : T₁) (kb rv wb wv sb b base : UInt64) :
    ψ (blockWeight (H := H₁) t kb rv wb wv sb b base) = blockWeight (H := H₂) (ψ t) kb rv wb wv sb b base := by
  unfold blockWeight
  simp only [rd_hom hφ, apply_ite ψ, hφ.push, zero_hom hφ, blockRefs_hom hφ, hφ.mul, top_hom hφ]
  simp only [← hφ.isZero, hφ.eq]

/-! ## The constant offset -/

theorem profiles_hom (t : T₁) : ψ (profiles (H := H₁) t) = profiles (H := H₂) (ψ t) := by
  unfold profiles
  simp only [rd_hom hφ]
  exact loop_map ψ _ _ _ (fun t' i => by rw [hφ.push, srcWAt_hom hφ]) 0 _ _ rfl

theorem flatConst_hom (rv sb base : UInt64) : φ (flatConst (H := H₁) rv sb base) = flatConst (H := H₂) rv sb base := by
  unfold flatConst
  simp only [mulz_hom hφ, hφ.eq, sumEq_hom hφ, rd_hom hφ, rowConstAt_hom hφ]

theorem prefRun_hom (zb count k : UInt64) (pre acc : H₁) :
    φ (prefRun zb count k pre acc) = prefRun zb count k (φ pre) (φ acc) := by
  conv => lhs; rw [prefRun]
  conv => rhs; rw [prefRun]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte]
    split
    · rw [prefRun_hom zb count (k - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
    · rw [prefRun_hom zb count (k - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by all_goals exact (by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp at this ⊢; omega))]
  simp; omega)

theorem eqPrefix_hom (zb iv count : UInt64) : φ (eqPrefix (H := H₁) zb iv count) = eqPrefix (H := H₂) zb iv count := by
  unfold eqPrefix; simp only [apply_ite φ, zero_hom hφ, one_hom hφ, prefRun_hom hφ]

theorem emit_hom (s : UInt64) (a w bw : H₁) : φ (WordRowsC.emit s a w bw) = WordRowsC.emit s (φ a) (φ w) (φ bw) := by
  unfold WordRowsC.emit; simp only [apply_ite φ, hφ.add, hφ.mul]

theorem fullCell_hom (nc bk : UInt64) (r0 r1 w0 w1 a0 a1 bw : H₁) (wantW : Bool) :
    φ (fullCell nc bk r0 r1 w0 w1 a0 a1 bw wantW) =
      fullCell nc bk (φ r0) (φ r1) (φ w0) (φ w1) (φ a0) (φ a1) (φ bw) wantW := by
  unfold fullCell; simp only [hφ.add, apply_ite φ, hφ.mul, emit_hom hφ, zero_hom hφ]

theorem genCell_hom (nc : UInt64) (ncmp : Bool) (bk cb : UInt64) (r0 r1 wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 bw : H₁)
    (wantW past : Bool) :
    φ (genCell nc ncmp bk cb r0 r1 wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 bw wantW past) =
      genCell nc ncmp bk cb (φ r0) (φ r1) (φ wl0) (φ wl1) (φ wg0) (φ wg1) (φ al0) (φ al1) (φ ag0) (φ ag1)
        (φ bw) wantW past := by
  unfold genCell; simp only [hφ.add, apply_ite φ, hφ.mul, emit_hom hφ, zero_hom hφ]

theorem indexFullRun_hom (t : T₁) (zb iv base pb k : UInt64) (w0 w1 a0 a1 : H₁) :
    φ (indexFullRun t zb iv base pb k w0 w1 a0 a1) =
      indexFullRun (ψ t) zb iv base pb k (φ w0) (φ w1) (φ a0) (φ a1) := by
  conv => lhs; rw [indexFullRun]
  conv => rhs; rw [indexFullRun]
  by_cases h : k < 64
  · simp only [h, ↓reduceDIte, indexFullRun_hom t zb iv base pb (k + 1), fullCell_hom hφ, apply_ite φ,
      hφ.add, hφ.coord, one_hom hφ, zero_hom hφ, hφ.get]
  · simp only [h, ↓reduceDIte, hφ.add]
termination_by (64 - k).toNat
decreasing_by exact sub_succ_lt h

theorem indexGenRun_hom (t : T₁) (zb iv base count pb k : UInt64) (wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : H₁) :
    φ (indexGenRun t zb iv base count pb k wl0 wl1 wg0 wg1 al0 al1 ag0 ag1) =
      indexGenRun (ψ t) zb iv base count pb k (φ wl0) (φ wl1) (φ wg0) (φ wg1) (φ al0) (φ al1) (φ ag0)
        (φ ag1) := by
  conv => lhs; rw [indexGenRun]
  conv => rhs; rw [indexGenRun]
  by_cases h : k < 64
  · simp only [h, ↓reduceDIte, indexGenRun_hom t zb iv base count pb (k + 1), genCell_hom hφ, apply_ite φ,
      hφ.add, hφ.coord, one_hom hφ, zero_hom hφ, hφ.get]
  · simp only [h, ↓reduceDIte, hφ.add]
termination_by (64 - k).toNat
decreasing_by exact sub_succ_lt h

theorem indexAuto_hom (t : T₁) (zb iv base count pb : UInt64) :
    φ (indexAuto t zb iv base count pb) = indexAuto (H := H₂) (ψ t) zb iv base count pb := by
  unfold indexAuto
  simp only [apply_ite φ, zero_hom hφ, indexFullRun_hom hφ, indexGenRun_hom hφ, one_hom hφ]

theorem indexWAt_hom (t : T₁) (pb sb a tv nRefs oRefs src : UInt64) :
    φ (indexWAt t pb sb a tv nRefs oRefs src) = indexWAt (H := H₂) (ψ t) pb sb a tv nRefs oRefs src := by
  unfold indexWAt
  simp only [rd_hom hφ]
  exact loopWhile_map φ _ _ _ _ (fun acc c =>
    groupFold_hom hφ _ _ _ _ (fun acc e => by simp only [entryAdd_hom hφ, hφ.get]) _) 0 _ _ (zero_hom hφ)

theorem hasIndex_hom (oRefs nRefs c : UInt64) : hasIndex H₁ oRefs nRefs c = hasIndex H₂ oRefs nRefs c := by
  conv => lhs; rw [hasIndex]
  conv => rhs; rw [hasIndex]
  by_cases h : c < nRefs
  · simp only [h, ↓reduceDIte, rd_hom hφ, hasIndex_hom oRefs nRefs (c + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nRefs - c).toNat
decreasing_by exact sub_succ_lt h

theorem blockConst_hom (t : T₁) (pb rv sb b base : UInt64) :
    ψ (blockConst (H := H₁) t pb rv sb b base) = blockConst (H := H₂) (ψ t) pb rv sb b base := by
  unfold blockConst
  simp only [rd_hom hφ, hasIndex_hom hφ]
  have hl : ∀ t0 : T₁, ψ (loop 64 (fun (t' : T₁) src =>
        Ops.push t' (indexWAt t0 pb sb (rd H₂ (rd H₂ 6 + 5 * b + 4)) (clog (rd H₂ (rd H₂ (rd H₂ 6 + 5 * b + 4))))
          (rd H₂ (rd H₂ 6 + 5 * b + 2)) (rd H₂ (rd H₂ 6 + 5 * b + 3)) src : H₁)) 0 t0) =
      loop 64 (fun (t' : T₂) src =>
        Ops.push t' (indexWAt (ψ t0) pb sb (rd H₂ (rd H₂ 6 + 5 * b + 4)) (clog (rd H₂ (rd H₂ (rd H₂ 6 + 5 * b + 4))))
          (rd H₂ (rd H₂ 6 + 5 * b + 2)) (rd H₂ (rd H₂ 6 + 5 * b + 3)) src : H₂)) 0 (ψ t0) :=
    fun t0 => loop_map ψ _ _ _ (fun t' src => by rw [hφ.push, indexWAt_hom hφ]) 0 _ _ rfl
  simp only [apply_ite ψ, hφ.push, zero_hom hφ, hφ.mul, hφ.add, mulz_hom hφ, sumEq_hom hφ, rowConstAt_hom hφ,
    eqPrefix_hom hφ, indexAuto_hom hφ, hl, hφ.len]
  simp only [← hφ.isZero, hφ.eq]

/-! ## The row weight -/

theorem innerRun_hom (ab bb n count k : UInt64) (s f : H₁) :
    φ (innerRun ab bb n count k s f) = innerRun ab bb n count k (φ s) (φ f) := by
  conv => lhs; rw [innerRun]
  conv => rhs; rw [innerRun]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte, innerRun_hom ab bb n count (k + 1), apply_ite φ, hφ.add, hφ.mul, hφ.coord,
      one_hom hφ]
  · simp only [h, ↓reduceDIte, apply_ite φ]
termination_by (n - k).toNat
decreasing_by exact sub_succ_lt h

theorem innerPrefix_hom (ab bb n count : UInt64) :
    φ (innerPrefix (H := H₁) ab bb n count) = innerPrefix (H := H₂) ab bb n count := by
  unfold innerPrefix; rw [innerRun_hom hφ, zero_hom hφ, one_hom hφ]

theorem itemDot_hom (rv j base : UInt64) : φ (itemDot (H := H₁) rv j base) = itemDot (H := H₂) rv j base := by
  unfold itemDot
  simp only [apply_ite φ, rd_hom hφ, mulz_hom hφ, hφ.mul, hφ.eq, innerPrefix_hom hφ]

/-! ## The walk -/

theorem walk_hom (nI : UInt64) (item : T₁ → UInt64 → UInt64 → T₁) (item' : T₂ → UInt64 → UInt64 → T₂)
    (hi : ∀ t j c, ψ (item t j c) = item' (ψ t) j c) (t : T₁) (v j nxt cursor : UInt64) (acc : H₁) :
    ψ (walk nI item t v j nxt cursor acc) = walk nI item' (ψ t) v j nxt cursor (φ acc) := by
  conv => lhs; rw [walk]
  conv => rhs; rw [walk]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVars_hom hφ]
    split
    · rw [walk_hom nI item item' hi _ v (j + 1)]
      simp only [hφ.add, top_hom hφ, hi]
    · rw [walk_hom nI item item' hi _ v (j + 1)]
  · simp only [h, ↓reduceDIte]
    by_cases hv : nxt < v
    · simp only [hv, ↓reduceDIte]
      rw [walk_hom nI item item' hi _ nxt 0]
    · simp only [hv, ↓reduceDIte]
      rw [hφ.push]
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (sub_succ_lt h)
    | exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 hv)

theorem walkAll_hom (t : T₁) (item : T₁ → UInt64 → UInt64 → T₁) (item' : T₂ → UInt64 → UInt64 → T₂)
    (hi : ∀ t j c, ψ (item t j c) = item' (ψ t) j c) :
    ψ (walkAll H₁ t item) = walkAll H₂ (ψ t) item' := by
  unfold walkAll
  simp only [rd_hom hφ, maxFrom_hom hφ]
  rw [walk_hom hφ _ item item' hi, zero_hom hφ]

/-- **The step weight is straight-line in the operations.** -/
theorem weightAt_hom (t : T₁) (rv wv : UInt64) :
    ψ (weightAt (H := H₁) t rv wv) = weightAt (H := H₂) (ψ t) rv wv := by
  unfold weightAt
  simp only [hφ.len]
  rw [walkAll_hom hφ _ _ (fun t' j c => if j == 0 then
      Ops.push t' (flatWeight (H := H₂) t' (Ops.len (H := H₁) t) rv (12 + rv) wv (12 + rv + wv) c)
      else blockWeight (H := H₂) t' (Ops.len (H := H₁) t) rv (12 + rv) wv (12 + rv + wv) (j - 1) c)
    (fun t' j c => by simp only [apply_ite ψ, hφ.push, flatWeight_hom hφ, blockWeight_hom hφ]),
    kernels_hom hφ]

/-- **The constant offset is straight-line in the operations.** -/
theorem constAt_hom (t : T₁) (rv : UInt64) :
    ψ (constAt (H := H₁) t rv) = constAt (H := H₂) (ψ t) rv := by
  unfold constAt
  simp only [hφ.len]
  rw [walkAll_hom hφ _ _ (fun t' j c => if j == 0 then Ops.push t' (flatConst (H := H₂) rv (6 + rv) c)
      else blockConst (H := H₂) t' (Ops.len (H := H₁) t) rv (6 + rv) (j - 1) c)
    (fun t' j c => by simp only [apply_ite ψ, hφ.push, flatConst_hom hφ, blockConst_hom hφ]),
    profiles_hom hφ]

/-- **The row weight is straight-line in the operations.** -/
theorem rowDotAt_hom (t : T₁) (rv : UInt64) :
    ψ (rowDotAt (H := H₁) t rv) = rowDotAt (H := H₂) (ψ t) rv := by
  unfold rowDotAt
  rw [walkAll_hom hφ _ _ (fun t' j c => Ops.push t' (itemDot (H := H₂) rv j c))
    (fun t' j c => by rw [hφ.push, itemDot_hom hφ])]

end hom

/-! ## The recording instance -/

/-- The recording instance over the word system's words `w`: handles are operation trees, and
    `strideSum` is the wiring's compiled `strideSum` recorded at `WiringCRecord.instTree w`. -/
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
  addEqMul a h b n i := mkAdd a (mkMul h (eqTree b n.toNat i.toNat))
  strideSum t zb K wb n base stride count := WiringC.strideSum (H := TreeOf w) t zb K wb n base stride count

/-- The program of the step weight for the words `w` at `rv` row and `wv` word variables: its
    steps and the register of its result. The point is laid out as `WordRowsC`'s module doc
    says. -/
def recordWeight (w : UInt64 → UInt64) (rv wv : UInt64) : Array Step × Nat :=
  linearize [] (top (H := TreeOf w) (weightAt (H := TreeOf w) #[] rv wv))

/-- The program of the constant offset. -/
def recordConst (w : UInt64 → UInt64) (rv : UInt64) : Array Step × Nat :=
  linearize [] (top (H := TreeOf w) (constAt (H := TreeOf w) #[] rv))

/-- The program of the row weight (`τ_i` the `rv` coordinates from `0`, `r_i` the `rv` from
    `rv`). -/
def recordRowDot (w : UInt64 → UInt64) (rv : UInt64) : Array Step × Nat :=
  linearize [] (top (H := TreeOf w) (rowDotAt (H := TreeOf w) #[] rv))

variable {F : Type} [LawfulCommRing F]

/-- The step weight `WordRowsC.weightAt` pushes at the model instance at the point `x`
    (`WordRowsCSound.instModel`, zero test `false`), from an empty scratch list. -/
noncomputable def weightVal (x : List F) (w : UInt64 → UInt64) (rv wv : UInt64) : F :=
  top (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) (weightAt (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) [] rv wv)

/-- The constant offset `WordRowsC.constAt` pushes at the model instance at `x`. -/
noncomputable def constVal (x : List F) (w : UInt64 → UInt64) (rv : UInt64) : F :=
  top (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) (constAt (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) [] rv)

/-- The row weight `WordRowsC.rowDotAt` pushes at the model instance at `x`. -/
noncomputable def rowDotVal (x : List F) (w : UInt64 → UInt64) (rv : UInt64) : F :=
  top (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) (rowDotAt (H := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) [] rv)

/-- **Tree evaluation at a point is a map of instances.** -/
theorem evalHom {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64) :
    Hom (H₁ := TreeOf w) (T₁ := Array Tree) (H₂ := WordRowsCSound.Model (WordRowsCSound.Env.plain (envAt x w))) (T₂ := List F)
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
  addEqMul a h b n i :=
    (mkAdd_eval I a _).trans (congrArg _ ((mkMul_eval I h _).trans (congrArg _ (eqTree_at hI b n i))))
  strideSum t zb K wb n base stride count :=
    WiringCRecord.strideSum_hom (WiringCRecord.evalHom hI w) t zb K wb n base stride count

/-- **The recorded step weight is the compiled definition's value at every point.** For every
    point `x` and leaves `I` reading it (`AtPoint`), replaying `recordWeight w rv wv` gives, at its
    result register, the value `WordRowsC.weightAt` pushes at the model instance at `x` (the one
    the Rust kernels compute, `WordRowsCSound.instModel`). Hypothesis: `AtPoint I x` (the caller's
    reading of the point). -/
theorem recordWeight_eval {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64) (rv wv : UInt64) :
    (replay I (recordWeight w rv wv).1).getD (recordWeight w rv wv).2 CommRingOps.zero = weightVal x w rv wv := by
  have hH := evalHom hI w
  have e := weightAt_hom hH #[] rv wv
  simp only [List.map_nil] at e
  exact (linearize_getD I _ _).trans ((top_hom hH _).trans (congrArg _ e))

/-- **The recorded constant offset is the compiled definition's value at every point.** -/
theorem recordConst_eval {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64) (rv : UInt64) :
    (replay I (recordConst w rv).1).getD (recordConst w rv).2 CommRingOps.zero = constVal x w rv := by
  have hH := evalHom hI w
  have e := constAt_hom hH #[] rv
  simp only [List.map_nil] at e
  exact (linearize_getD I _ _).trans ((top_hom hH _).trans (congrArg _ e))

/-- **The recorded row weight is the compiled definition's value at every point.** -/
theorem recordRowDot_eval {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64) (rv : UInt64) :
    (replay I (recordRowDot w rv).1).getD (recordRowDot w rv).2 CommRingOps.zero = rowDotVal x w rv := by
  have hH := evalHom hI w
  have e := rowDotAt_hom hH #[] rv
  simp only [List.map_nil] at e
  exact (linearize_getD I _ _).trans ((top_hom hH _).trans (congrArg _ e))

/-- **The recorded row weight is `WordSys.rowDot`.** For words the receiver accepts (`WordsOk`,
    the compiled `wordsOk`; row variables below 64, `WordRowsEval::new`'s check) and every point
    `x = τ_i ++ r_i` with both halves of the row variables' length, replaying the program
    recorded at the statement's own row variables gives `(decode w).rowDot τ_i r_i`
    (`WordRowsCEval.rowDotAt_eq` carried through `recordRowDot_eval`). Hypotheses: `hw`, `hrv`
    (the receiver's checks on the words), `hp` (the caller's point), `AtPoint I x`. -/
theorem recordRowDot_spec {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64)
    (hw : WordRowsCWords.WordsOk w) (hrv : (rowVarsOf (TreeOf w)).toNat < 64) (τI rI : List F)
    (hp : x = τI ++ rI ∧ τI.length = (WordRowsCWords.decode w).rowVars ∧
      rI.length = (WordRowsCWords.decode w).rowVars) :
    (replay I (recordRowDot w (rowVarsOf (TreeOf w))).1).getD (recordRowDot w (rowVarsOf (TreeOf w))).2
        CommRingOps.zero = (WordRowsCWords.decode w).rowDot τI rI := by
  have hH := evalHom hI w
  have hr := rowVarsOf_hom hH
  rw [recordRowDot_eval hI w, rowDotVal, hr]
  rw [hr] at hrv
  obtain ⟨tl, e1, -, e2⟩ := WordRowsCEval.rowDotAt_eq (env := WordRowsCSound.Env.plain (envAt x w)) hw hrv τI rI hp [] (by simp)
  rw [e1]
  simp only [List.nil_append] at e2 ⊢
  exact e2

#assert_std_axioms weightAt_hom constAt_hom rowDotAt_hom rowVarsOf_hom recordWeight_eval recordConst_eval
  recordRowDot_eval recordRowDot_spec

end Dsig.Verifier.WordRowsCRecord

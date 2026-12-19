import Dsig.Compiler.Trace
import Dsig.Verifier.WiringCEval

/-! # The compiled wiring weight as a straight-line program

`Dsig.Verifier.WiringC.evalAt` reads the statement's words and `UInt64`
arguments for its control flow and a field value only through `isZero`. So
for a fixed statement it is a straight-line program in the operations; this
module records it and proves the program computes `W~`.

* `Hom φ ψ`: a map of handles `φ` and of scratch tokens `ψ` that commutes with
  every operation of `WiringC.Ops` (the scratch list's `push`, `get` and `len`
  included) and reads the same words. Each definition of `WiringC` is carried
  through it (`*_hom`), up to `evalAt_hom`: `ψ (evalAt tgt t mu n) = evalAt tgt
  (ψ t) mu n`. The `isZero` field asks both instances to answer alike, which
  is why `WiringCSound.Env` takes any sound zero test.
* `instTree w`: the recording instance over the words `w`, the free instance of
  `Dsig.Compiler.Trace`: handles are operation trees, the scratch list is an
  `Array` of trees, and `isZero` is `false`, so the recorded program is the one
  with no product skipped and is the same at every point. Products and sums with
  a structural zero or one fold (`Trace.mkMul`, `Trace.mkAdd`).
* `evalHom`: tree evaluation, with leaves reading the point `x` (`AtPoint`),
  is a `Hom` from `instTree w` to the model at `x` whose zero test is `false`
  (`envAt`).
* `record w mu n`: the program, `Trace.linearize` of the pushed result: only
  the steps the result depends on (the scratch list also holds rows and table
  entries the result never reads). `eq` reads record as products of
  coordinates (`Trace.eqTree`), so the program's inputs are the point's
  coordinates and constants only.
* `record_eval`: **for every point**, replaying `record w μ n` gives, at its
  result register, `(decode w).weightAt r ρ` (`WiringCEval.evalAt_weight_eq`),
  and `record_mle` the multilinear extension of the expanded constraint list's
  weights (`WiringCEval.evalAt_mle`). Hypotheses: `WordsOk w` and
  `(decode w).ok`, which the receiver checks on the words before it records.
-/

namespace Dsig.Verifier.WiringCRecord

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Verifier.WiringCWords Dsig.Verifier.WiringCEval
open Dsig.Compiler.Trace
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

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

section hom

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-! ## Handles and the scratch list -/

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i

theorem zero_hom : φ (WiringC.zero (H := H₁)) = WiringC.zero := hφ.zero
theorem one_hom : φ (WiringC.one (H := H₁)) = WiringC.one := hφ.one

theorem top_hom (t : T₁) : φ (top (H := H₁) t) = top (H := H₂) (ψ t) := by
  unfold top; rw [hφ.get, hφ.len]

theorem mulz_hom (a b : H₁) : φ (mulz a b) = mulz (φ a) (φ b) := by
  unfold mulz; rw [hφ.isZero]; split <;> simp only [zero_hom hφ, hφ.mul]

theorem eqBit_hom (x : H₁) (b : Bool) : φ (WiringC.eqBit x b) = WiringC.eqBit (φ x) b := by
  unfold WiringC.eqBit; cases b <;> simp [hφ.add, one_hom hφ]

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

/-! ## The automaton -/

theorem cell_hom (t : T₁) (row L : UInt64) (cmp : Bool) (c : UInt64) :
    φ (cell (H := H₁) t row L cmp c) = cell (H := H₂) (ψ t) row L cmp c := by
  unfold cell; rw [hφ.get]

theorem src_hom (t : T₁) (row L : UInt64) (cb u ncmp : Bool) (c : UInt64) :
    φ (src (H := H₁) t row L cb u ncmp c) = src (H := H₂) (ψ t) row L cb u ncmp c := by
  unfold src; simp only [apply_ite φ, hφ.add, cell_hom hφ, zero_hom hφ]

theorem term_hom (t : T₁) (row L s : UInt64) (bb cb ncmp : Bool) (nc : UInt64) (u e : Bool) (p : H₁) :
    φ (term t row L s bb cb ncmp nc u e p) = term (ψ t) row L s bb cb ncmp nc u e (φ p) := by
  unfold term; simp only [apply_ite φ, mulz_hom hφ, src_hom hφ, zero_hom hφ]

theorem next_hom (t : T₁) (row L s : UInt64) (bb cb ncmp : Bool) (p00 p01 p10 p11 : H₁) (nc : UInt64) :
    φ (next t row L s bb cb ncmp p00 p01 p10 p11 nc) =
      next (ψ t) row L s bb cb ncmp (φ p00) (φ p01) (φ p10) (φ p11) nc := by
  unfold next; simp only [hφ.add, term_hom hφ]

theorem step_hom (t : T₁) (row L s : UInt64) (bb cb full : Bool) (zk wk : H₁) :
    ψ (step t row L s bb cb full zk wk) = step (ψ t) row L s bb cb full (φ zk) (φ wk) := by
  unfold step
  apply loop_map
  · intro a i; simp only [hφ.push, apply_ite φ, zero_hom hφ, next_hom hφ, hφ.mul, eqBit_hom hφ]
  · apply loop_map
    · intro a i; simp only [hφ.push, next_hom hφ, hφ.mul, eqBit_hom hφ]
    · rfl

theorem run_hom (t : T₁) (zb wb K L s base cnt : UInt64) (full : Bool) :
    ψ (run (H := H₁) t zb wb K L s base cnt full) = run (H := H₂) (ψ t) zb wb K L s base cnt full := by
  unfold run
  apply loop_map
  · intro a j; simp only [step_hom hφ, hφ.coord, hφ.len]
  · apply loop_map
    · intro a i; simp only [hφ.push, zero_hom hφ]
    · apply loop_map
      · intro a c; simp only [hφ.push, apply_ite φ, one_hom hφ, zero_hom hφ]
      · rfl

theorem affine_hom (t : T₁) (zb K wb n base s count : UInt64) :
    ψ (affine (H := H₁) t zb K wb n base s count) = affine (H := H₂) (ψ t) zb K wb n base s count := by
  unfold affine
  simp only [← run_hom hφ]
  simp only [hφ.push, sum_hom hφ, mulz_hom hφ, cell_hom hφ, hφ.eq, hφ.len]

theorem strideSum_hom (t : T₁) (zb K wb n base stride count : UInt64) :
    ψ (strideSum (H := H₁) t zb K wb n base stride count) = strideSum (H := H₂) (ψ t) zb K wb n base stride count := by
  unfold strideSum
  simp only [apply_ite ψ, hφ.push, affine_hom hφ, hφ.mul, hφ.eq, top_hom hφ, sum_hom hφ, mulz_hom hφ]

theorem bitRun_hom (t : T₁) (rbb wb B lo width : UInt64) :
    ψ (bitRun (H := H₁) t rbb wb B lo width) = bitRun (H := H₂) (ψ t) rbb wb B lo width := by
  unfold bitRun; exact run_hom hφ _ _ _ _ _ _ _ _ _

theorem stridedSideCore_hom (t : T₁) (rkb K rbb B wb n start stride count width : UInt64) :
    ψ (stridedSideCore (H := H₁) t rkb K rbb B wb n start stride count width) =
      stridedSideCore (H := H₂) (ψ t) rkb K rbb B wb n start stride count width := by
  unfold stridedSideCore
  simp only [← bitRun_hom hφ, ← strideSum_hom hφ]
  simp only [apply_ite ψ, hφ.push, hφ.add, hφ.mul, cell_hom hφ, top_hom hφ, zero_hom hφ, hφ.len,
    sum_hom hφ, mulz_hom hφ, hφ.eq]

theorem stridedSide_hom (t : T₁) (rkb K rbb B wb n start stride count width : UInt64) :
    ψ (stridedSide (H := H₁) t rkb K rbb B wb n start stride count width) =
      stridedSide (H := H₂) (ψ t) rkb K rbb B wb n start stride count width := by
  unfold stridedSide
  simp only [apply_ite ψ, hφ.push, zero_hom hφ, stridedSideCore_hom hφ, hφ.isZero, hφ.eq]
  simp only [← hφ.eq, hφ.isZero]

/-! ## The statement's words -/

theorem cnt_hom (k : UInt64) : cnt H₁ k = cnt H₂ k := rd_hom hφ _

theorem offsets_hom : oFx H₁ = oFx H₂ ∧ oWc H₁ = oWc H₂ ∧ oFw H₁ = oFw H₂ ∧ oSc H₁ = oSc H₂ ∧
    oSf H₁ = oSf H₂ ∧ oSt H₁ = oSt H₂ ∧ oSz H₁ = oSz H₂ ∧ oSl H₁ = oSl H₂ := by
  simp only [oSl, oSz, oSt, oSf, oSc, oFw, oWc, oFx, cnt_hom hφ, and_self]

theorem fam_hom : oFm H₁ = oFm H₂ ∧ famCount H₁ = famCount H₂ ∧ nTab H₁ = nTab H₂ ∧ oFr H₁ = oFr H₂ := by
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := offsets_hom hφ
  simp only [oFr, nTab, famCount, oFm, cnt_hom hφ, h8, rd_hom hφ, and_self]

theorem nItems_hom : nItems H₁ = nItems H₂ := by simp only [nItems, cnt_hom hφ, (fam_hom hφ).2.1]

theorem legacyFlat_hom : legacyFlat H₁ = legacyFlat H₂ := by
  simp only [legacyFlat, cnt_hom hφ, (fam_hom hφ).2.1]

theorem itemCountAt_hom (c6 c7 c8 o6 o7 o8 o9 j : UInt64) :
    itemCountAt H₁ c6 c7 c8 o6 o7 o8 o9 j = itemCountAt H₂ c6 c7 c8 o6 o7 o8 o9 j := by
  simp only [itemCountAt, famRecs, cnt_hom hφ, rd_hom hφ]

theorem itemWidthAt_hom (c6 c7 c8 o6 o7 o8 o9 j : UInt64) :
    itemWidthAt H₁ c6 c7 c8 o6 o7 o8 o9 j = itemWidthAt H₂ c6 c7 c8 o6 o7 o8 o9 j := by
  simp only [itemWidthAt, rd_hom hφ]

theorem itemVarsAt_hom (c6 c7 c8 o6 o7 o8 o9 j : UInt64) :
    itemVarsAt H₁ c6 c7 c8 o6 o7 o8 o9 j = itemVarsAt H₂ c6 c7 c8 o6 o7 o8 o9 j := by
  simp only [itemVarsAt, itemCountAt_hom hφ, itemWidthAt_hom hφ]

theorem itemVars_hom (j : UInt64) : itemVars H₁ j = itemVars H₂ j := by
  obtain ⟨-, -, -, -, -, h6, h7, h8⟩ := offsets_hom hφ
  simp only [itemVars, cnt_hom hφ, h6, h7, h8, (fam_hom hφ).2.2.2, itemVarsAt_hom hφ]

theorem sizeFrom_hom (nI j acc : UInt64) : sizeFrom H₁ nI j acc = sizeFrom H₂ nI j acc := by
  conv => lhs; rw [sizeFrom]
  conv => rhs; rw [sizeFrom]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVars_hom hφ, sizeFrom_hom nI (j + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

theorem maxFrom_hom (c6 c7 c8 o6 o7 o8 o9 nI j acc : UInt64) :
    maxFrom H₁ c6 c7 c8 o6 o7 o8 o9 nI j acc = maxFrom H₂ c6 c7 c8 o6 o7 o8 o9 nI j acc := by
  conv => lhs; rw [maxFrom]
  conv => rhs; rw [maxFrom]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVarsAt_hom hφ, maxFrom_hom c6 c7 c8 o6 o7 o8 o9 nI (j + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- The number of challenges reads only the words. -/
theorem muOf_hom : muOf H₁ = muOf H₂ := by
  unfold muOf; simp only [legacyFlat_hom hφ, cnt_hom hφ, nItems_hom hφ, sizeFrom_hom hφ]

/-! ## A key's wiring -/

theorem runTable_hom (t : T₁) (wb : UInt64) : ψ (runTable (H := H₁) t wb) = runTable (H := H₂) (ψ t) wb := by
  unfold runTable
  simp only [hφ.len]
  apply loop_map
  · intro a i
    simp only [hφ.push, apply_ite φ, hφ.add, hφ.get, hφ.mul, hφ.eq, zero_hom hφ]
  · rfl

theorem runAt_hom (acc : H₁) (t : T₁) (tb wb n p len : UInt64) :
    φ (runAt acc t tb wb n p len) = runAt (φ acc) (ψ t) tb wb n p len := by
  unfold runAt; simp only [apply_ite φ, hφ.addEqMul, hφ.get]

theorem bitsAt_hom (v len : UInt64) : φ (bitsAt (H := H₁) v len) = bitsAt (H := H₂) v len := by
  unfold bitsAt; simp only [sumIf_hom hφ, hφ.eq]

theorem diagTable_hom (t : T₁) (rb xb : UInt64) :
    ψ (diagTable (H := H₁) t rb xb) = diagTable (H := H₂) (ψ t) rb xb := by
  unfold diagTable
  apply loop_map
  · intro a i
    simp only [hφ.push, apply_ite φ, zero_hom hφ, hφ.add, hφ.mul, hφ.eq, top_hom hφ]
  · rfl

theorem band_hom (t : T₁) (td xb nx : UInt64) :
    ∀ (m ok x : UInt64) (acc : H₁), φ (band t td xb nx ok x m acc) = band (ψ t) td xb nx ok x m (φ acc) := by
  suffices H : ∀ M (m ok x : UInt64) (acc : H₁), m.toNat = M →
      φ (band t td xb nx ok x m acc) = band (ψ t) td xb nx ok x m (φ acc) from
    fun m ok x acc => H _ m ok x acc rfl
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
  intro m ok x acc hM
  conv => lhs; rw [band]
  conv => rhs; rw [band]
  by_cases h : 0 < m
  · simp only [h, ↓reduceDIte]
    generalize (if m ≤ 64 - (x &&& 63) then m else 64 - (x &&& 63)) = s
    by_cases hs : 1 ≤ s ∧ s ≤ m
    · rw [dite_eq_left hs, dite_eq_left hs, ih _ (by rw [← hM]; exact sub_lt_of_le hs.1 hs.2) _ _ _ _ rfl]
      congr 1
      simp only [apply_ite φ, hφ.add, hφ.mul, hφ.get, hφ.eq]
      simp only [← hφ.eq, hφ.isZero]
    · rw [dite_eq_right hs, dite_eq_right hs]
  · simp only [h, ↓reduceDIte]

theorem recPos_hom (o rs k e : UInt64) : recPos H₁ o rs k e = recPos H₂ o rs k e := by
  simp only [recPos, rd_hom hφ]

theorem recLen_hom (o rs k : UInt64) : recLen H₁ o rs k = recLen H₂ o rs k := by
  simp only [recLen, rd_hom hφ]

theorem stretchN_hom (o rs kend p0 q0 len dp dq : UInt64) :
    ∀ k j, stretchN H₁ o rs kend p0 q0 len dp dq k j = stretchN H₂ o rs kend p0 q0 len dp dq k j := by
  suffices H : ∀ D (k j : UInt64), kend.toNat - k.toNat = D →
      stretchN H₁ o rs kend p0 q0 len dp dq k j = stretchN H₂ o rs kend p0 q0 len dp dq k j from
    fun k j => H _ k j rfl
  intro D
  induction D with
  | zero =>
    intro k j hD
    have h : ¬ k < kend := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    conv => lhs; rw [stretchN]
    conv => rhs; rw [stretchN]
    simp only [h, ↓reduceDIte]
  | succ D ih =>
    intro k j hD
    have h : k < kend := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; have := kend.toNat_lt; simp only [UInt64.reduceToNat]; omega
    conv => lhs; rw [stretchN]
    conv => rhs; rw [stretchN]
    simp only [h, ↓reduceDIte, recPos_hom hφ, recLen_hom hφ]
    split
    · rw [ih _ _ (by omega)]
    · rfl

theorem sideAt_hom (t : T₁) (tb wb n d p len ok m : UInt64) :
    φ (sideAt (H := H₁) t tb wb n d p len ok m) = sideAt (H := H₂) (ψ t) tb wb n d p len ok m := by
  unfold sideAt
  simp only [apply_ite φ, mulz_hom hφ, band_hom hφ, hφ.get, hφ.add, zero_hom hφ]

theorem grp_hom (t : T₁) (tb wb n o rs kend : UInt64) :
    ∀ (k : UInt64) (acc : H₁), φ (grp t tb wb n o rs k kend acc) = grp (ψ t) tb wb n o rs k kend (φ acc) := by
  suffices H : ∀ D (k : UInt64) (acc : H₁), (kend - k).toNat = D →
      φ (grp t tb wb n o rs k kend acc) = grp (ψ t) tb wb n o rs k kend (φ acc) from
    fun k acc => H _ k acc rfl
  intro D
  induction D using Nat.strongRecOn with
  | _ D ih =>
  intro k acc hD
  conv => lhs; rw [grp]
  conv => rhs; rw [grp]
  by_cases h : k < kend
  · simp only [h, ↓reduceDIte, recPos_hom hφ, recLen_hom hφ, stretchN_hom hφ]
    generalize recPos H₂ o rs k 0 = p
    generalize recPos H₂ o rs k 1 = q
    generalize recLen H₂ o rs k = len
    generalize (decide (k + 1 < kend) && recLen H₂ o rs (k + 1) == len) = more
    generalize (if more = true then recPos H₂ o rs (k + 1) 0 - p else 64) = dp
    generalize (if more = true then recPos H₂ o rs (k + 1) 1 - q else 64) = dq
    generalize (if more = true then stretchN H₂ o rs kend p q len dp dq (k + 2) 2 else 1) = m
    by_cases hC : (decide (1 ≤ len) && decide (p < pow2 62) && decide (q < pow2 62) && unitOk dp p len &&
        unitOk dq q len) = true
    · rw [ite_eq_left hC, ite_eq_left hC]
      by_cases hm : 1 ≤ m ∧ m ≤ kend - k
      · rw [dite_eq_left hm, dite_eq_left hm, ih _ (by rw [← hD]; exact sub_add_lt h hm.1 hm.2) _ _ rfl]
        congr 1
        simp only [apply_ite φ, hφ.add, sideAt_hom hφ]
        simp only [← sideAt_hom hφ, hφ.isZero]
      · rw [dite_eq_right hm, dite_eq_right hm]
    · rw [ite_eq_right hC, ite_eq_right hC, ih _ (by rw [← hD]; exact sub_succ_lt h) _ _ rfl, hφ.addEqMul,
        runAt_hom hφ, runAt_hom hφ, zero_hom hφ]
  · simp only [h, ↓reduceDIte]

theorem sumRuns_hom (t : T₁) (tb wb n o rs c kV : UInt64) :
    φ (sumRuns (H := H₁) t tb wb n o rs c kV) = sumRuns (H := H₂) (ψ t) tb wb n o rs c kV := by
  unfold sumRuns
  simp only [sumEq_hom hφ, grp_hom hφ, zero_hom hφ]

theorem bandAbs_hom (t : T₁) (td zb nz xb nx : UInt64) :
    ∀ (m k x : UInt64) (acc : H₁), φ (bandAbs t td zb nz xb nx k x m acc) =
      bandAbs (ψ t) td zb nz xb nx k x m (φ acc) := by
  suffices H : ∀ M (m k x : UInt64) (acc : H₁), m.toNat = M →
      φ (bandAbs t td zb nz xb nx k x m acc) = bandAbs (ψ t) td zb nz xb nx k x m (φ acc) from
    fun m k x acc => H _ m k x acc rfl
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
  intro m k x acc hM
  conv => lhs; rw [bandAbs]
  conv => rhs; rw [bandAbs]
  by_cases h : 0 < m
  · simp only [h, ↓reduceDIte]
    generalize (if m ≤ 64 - (k &&& 63) then m else 64 - (k &&& 63)) = s
    by_cases hs : 1 ≤ s ∧ s ≤ m
    · rw [dite_eq_left hs, dite_eq_left hs, ih _ (by rw [← hM]; exact sub_lt_of_le hs.1 hs.2) _ _ _ _ rfl]
      congr 1
      simp only [apply_ite φ, hφ.addEqMul, band_hom hφ, zero_hom hφ]
      simp only [← zero_hom hφ, ← band_hom hφ, hφ.isZero]
    · rw [dite_eq_right hs, dite_eq_right hs]
  · simp only [h, ↓reduceDIte]

theorem eqPreGo_hom (b c : UInt64) : ∀ (U : Nat) (u : UInt64) (acc pre : H₁), u.toNat = U →
    φ (eqPreGo b c u acc pre) = eqPreGo b c u (φ acc) (φ pre) := by
  intro U
  induction U with
  | zero =>
    intro u acc pre hu
    have h : ¬ 0 < u := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega
    conv => lhs; rw [eqPreGo]
    conv => rhs; rw [eqPreGo]
    simp only [h, ↓reduceDIte]
  | succ m ih =>
    intro u acc pre hu
    have h : 0 < u := UInt64.lt_iff_toNat_lt.2 (by simp only [UInt64.reduceToNat]; omega)
    have hu1 : (u - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega)), hu]; rfl
    conv => lhs; rw [eqPreGo]
    conv => rhs; rw [eqPreGo]
    simp only [h, ↓reduceDIte]
    split
    · rw [ih _ _ _ hu1, hφ.add, hφ.mul, hφ.mul, hφ.add, one_hom hφ, hφ.coord]
    · rw [ih _ _ _ hu1, hφ.mul, hφ.add, one_hom hφ, hφ.coord]

theorem eqPre_hom (b K c : UInt64) : φ (eqPre (H := H₁) b K c) = eqPre (H := H₂) b K c := by
  unfold eqPre
  split
  · exact one_hom hφ
  · rw [eqPreGo_hom hφ b c _ K _ _ rfl, zero_hom hφ, one_hom hφ]

theorem tabFind_hom (od nT zb xo : UInt64) : ∀ k, tabFind H₁ od nT zb xo k = tabFind H₂ od nT zb xo k := by
  intro k
  induction k using tabFind.induct H₁ od nT zb xo with
  | case1 k hk hm =>
    rw [tabFind, dite_eq_left hk, ite_eq_left hm, tabFind, dite_eq_left hk, ite_eq_left (by
      simpa only [rd_hom hφ] using hm)]
  | case2 k hk hm ih =>
    conv => lhs; rw [tabFind, dite_eq_left hk, ite_eq_right hm]
    conv => rhs; rw [tabFind, dite_eq_left hk, ite_eq_right (by simpa only [rd_hom hφ] using hm)]
    exact ih
  | case3 k hk => rw [tabFind, dite_eq_right hk, tabFind, dite_eq_right hk]

theorem unitBits_hom (t : T₁) (tb g w : UInt64) :
    φ (unitBits (H := H₁) t tb g w) = unitBits (H := H₂) (ψ t) tb g w := by
  unfold unitBits; simp only [apply_ite φ, hφ.get, hφ.add]

theorem famPort_hom (t : T₁) (tb mu n gs zb nI B : UInt64) (q : H₁) (od nT off st : UInt64) :
    φ (famPort t tb mu n gs zb nI B q od nT off st) = famPort (ψ t) tb mu n gs zb nI B (φ q) od nT off st := by
  unfold famPort
  simp only [apply_ite φ, mulz_hom hφ, hφ.eq, bandAbs_hom hφ, zero_hom hφ, sum_hom hφ, tabFind_hom hφ]

theorem famAt_hom (t : T₁) (tb mu n o base : UInt64) :
    φ (famAt (H := H₁) t tb mu n o base) = famAt (H := H₂) (ψ t) tb mu n o base := by
  unfold famAt
  simp only [rd_hom hφ, (fam_hom hφ).1, (fam_hom hφ).2.2.1]
  split
  · rw [hφ.add, hφ.mul, hφ.mul, unitBits_hom hφ, unitBits_hom hφ, sumEq_hom hφ]
    congr 2
    · congr 1; funext p; rw [famPort_hom hφ, mulz_hom hφ, hφ.eq, eqPre_hom hφ]
    · congr 1
      exact loop_map φ _ _ _ (fun a i => bandAbs_hom hφ _ _ _ _ _ _ _ _ _ a) 0 _ _ (zero_hom hφ)
  · rw [sum_hom hφ]
    congr 1; funext i
    rw [sum_hom hφ]
    congr 1; funext p
    rw [mulz_hom hφ, runAt_hom hφ, runAt_hom hφ, zero_hom hφ, hφ.eq]

theorem famTables_hom (t : T₁) (od nT wb : UInt64) :
    ψ (famTables (H := H₁) t od nT wb) = famTables (H := H₂) (ψ t) od nT wb := by
  unfold famTables
  apply loop_map
  · intro a k
    rw [diagTable_hom hφ, rd_hom hφ, rd_hom hφ]
  · rfl

theorem listAt_hom (tgt : Bool) (t : T₁) (tb wb n j bV kV : UInt64) :
    φ (listAt tgt t tb wb n j bV kV) = listAt tgt (ψ t) tb wb n j bV kV := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := offsets_hom hφ
  unfold listAt
  simp only [apply_ite φ, zero_hom hφ, sumEq_hom hφ, sumIf_hom hφ, sum_hom hφ, hφ.eq, hφ.add, hφ.mul,
    hφ.get, bitsAt_hom hφ, runAt_hom hφ, rd_hom hφ, cnt_hom hφ, h1, h2, h3, h4, h5, sumRuns_hom hφ]

theorem blockAt_hom (tgt : Bool) (t : T₁) (mu n tb c6 c7 c8 o6 o7 o8 o9 j base : UInt64) :
    ψ (blockAt (H := H₁) tgt t mu n tb c6 c7 c8 o6 o7 o8 o9 j base) =
      blockAt (H := H₂) tgt (ψ t) mu n tb c6 c7 c8 o6 o7 o8 o9 j base := by
  unfold blockAt
  simp only [itemWidthAt_hom hφ, itemCountAt_hom hφ]
  simp only [apply_ite ψ, hφ.push, hφ.mul, hφ.add, hφ.eq, listAt_hom hφ, zero_hom hφ, stridedSide_hom hφ,
    top_hom hφ, rd_hom hφ, sum_hom hφ, bitsAt_hom hφ, famAt_hom hφ]

theorem walk_hom (tgt : Bool) (mu n nI tb c6 c7 c8 o6 o7 o8 o9 : UInt64) (t : T₁) (v j nxt cursor : UInt64)
    (acc : H₁) :
    ψ (walk (H := H₁) tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 t v j nxt cursor acc) =
      walk (H := H₂) tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 (ψ t) v j nxt cursor (φ acc) := by
  conv => lhs; rw [walk]
  conv => rhs; rw [walk]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVarsAt_hom hφ]
    split
    · rw [walk_hom tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 _ v (j + 1), blockAt_hom hφ, hφ.add, top_hom hφ,
        blockAt_hom hφ]
    · rw [walk_hom tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 _ v (j + 1)]
  · simp only [h, ↓reduceDIte]
    by_cases hv : nxt < v
    · simp only [hv, ↓reduceDIte]
      rw [walk_hom tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 _ _ 0]
    · simp only [hv, ↓reduceDIte]
      rw [hφ.push]
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (sub_succ_lt h)
    | exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 hv)

/-- **The wiring evaluation is straight-line in the operations.** -/
theorem evalAt_hom (tgt : Bool) (t : T₁) (mu n : UInt64) :
    ψ (evalAt (H := H₁) tgt t mu n) = evalAt (H := H₂) tgt (ψ t) mu n := by
  obtain ⟨h1, -, -, -, -, h6, h7, h8⟩ := offsets_hom hφ
  obtain ⟨f1, f2, f3, f4⟩ := fam_hom hφ
  unfold evalAt
  simp only [legacyFlat_hom hφ, nItems_hom hφ, cnt_hom hφ, h1, h6, h7, h8, f1, f2, f3, f4, hφ.len, maxFrom_hom hφ]
  split
  · simp only [apply_ite ψ, hφ.push, sumIf_hom hφ, sum_hom hφ, hφ.eq, hφ.add, hφ.mul, rd_hom hφ, cnt_hom hφ,
      h1]
  · rw [walk_hom hφ, zero_hom hφ]
    simp only [apply_ite ψ, runTable_hom hφ, diagTable_hom hφ, famTables_hom hφ]

end hom

/-! ## The recording instance -/

/-- The recording instance over the statement's words `w`: handles are operation trees. -/
def TreeOf (_ : UInt64 → UInt64) : Type := Tree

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

/-- The program of `W~` for the words `w` at `μ = mu` and `n` table coordinates: its steps and
    the register of its result. -/
def record (w : UInt64 → UInt64) (mu n : UInt64) : Array Step × Nat :=
  linearize [] (top (H := TreeOf w) (evalAt (H := TreeOf w) false #[] mu n))

/-- `record` at the statement's own `μ`. -/
def recordWeight (w : UInt64 → UInt64) (n : UInt64) : Array Step × Nat :=
  record w (muOf (TreeOf w)) n

variable {F : Type} [LawfulCommRing F]

/-- The leaves read the point `x` (constraint point, then table point) as the model does: coordinate
    `i` is `x[i]`, zero past the point. The wiring reads no transcript values. -/
def AtPoint (I : Interp F) (x : List F) : Prop := ∀ i, I.coord i = x.getD i.toNat CommRingOps.zero

theorem eqTree_at {I : Interp F} {x : List F} (hI : AtPoint I x) (b n i : UInt64) :
    (eqTree b n.toNat i.toNat).eval I = eqVec (vec x b n) i.toNat := by
  rw [eqTree_eval I n.toNat b i.toNat]
  congr 1
  exact List.map_congr_left fun u _ => hI _

/-- The model at `x` and words `w` whose zero test is `false`. -/
def envAt (x : List F) (w : UInt64 → UInt64) : Env F := ⟨x, w, fun _ => false, fun _ h => nomatch h⟩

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
  addEqMul a h b n i :=
    (mkAdd_eval I a _).trans (congrArg _ ((mkMul_eval I h _).trans (congrArg _ (eqTree_at hI b n i))))

/-- **The recorded program computes `W~`.** For every point `x` (the constraint point `r` in the
    first `μ` coordinates, the table point `ρ` in the `n` after them) and leaves `I` reading it,
    replaying `recordWeight w n` gives, at its result register, `(decode w).weightAt r ρ`.
    Hypotheses: `WordsOk w` and `(decode w).ok` (the receiver checks both on the words),
    `6 ≤ n ≤ 64` (the caller's point), `AtPoint I x` (the caller's reading of the point), `Char2 F`
    (the field is `GF(2^320)`). -/
theorem record_eval (h2 : Char2 F) {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64)
    (hw : WordsOk w) (hok : (decode w).ok) (n : UInt64) (hn6 : 6 ≤ n.toNat) (hn : n.toNat ≤ 64) :
    (replay I (recordWeight w n).1).getD (recordWeight w n).2 CommRingOps.zero =
      (decode w).weightAt (vec x 0 (muOf (TreeOf w))) (vec x (muOf (TreeOf w)) n) := by
  have hH := evalHom hI w
  obtain ⟨tl, e1, -, e3⟩ := evalAt_weight_eq (env := envAt x w) hw hok h2 [] n (by simp) hn6 hn
  rw [← muOf_hom hH] at e1 e3
  have e2 := evalAt_hom hH false #[] (muOf (TreeOf w)) n
  simp only [Array.toList_empty, List.map_nil] at e2
  refine (linearize_getD I _ _).trans ((top_hom hH _).trans ?_)
  show top (H := Model (envAt x w))
    ((evalAt (H := TreeOf w) false #[] (muOf (TreeOf w)) n).toList.map (Tree.eval I)) = _
  rw [e2, e1]
  exact e3

/-- **The recorded program computes the multilinear extension of the wiring weights.** In
    characteristic two and at `n = bitVars`, replaying `recordWeight w n` gives the multilinear
    extension at `ρ` of `Spine.Wiring.wiringWeight (decode w).constraints r`. Hypotheses: as
    `record_eval`, `Char2 F`, and `n = bitVars` (the caller's point). -/
theorem record_mle (h2 : Char2 F) {I : Interp F} {x : List F} (hI : AtPoint I x) (w : UInt64 → UInt64)
    (hw : WordsOk w) (hok : (decode w).ok) (n : UInt64) (hn : n.toNat = (decode w).bitVars) :
    (replay I (recordWeight w n).1).getD (recordWeight w n).2 CommRingOps.zero =
      mle (Dsig.Spine.Wiring.wiringWeight (decode w).constraints (vec x 0 (muOf (TreeOf w))))
        (vec x (muOf (TreeOf w)) n) := by
  have hH := evalHom hI w
  obtain ⟨⟨tl, e1, -, e3⟩, -⟩ := evalAt_mle (env := envAt x w) hw hok h2 [] n (by simp) hn
  rw [← muOf_hom hH] at e1 e3
  have e2 := evalAt_hom hH false #[] (muOf (TreeOf w)) n
  simp only [Array.toList_empty, List.map_nil] at e2
  refine (linearize_getD I _ _).trans ((top_hom hH _).trans ?_)
  show top (H := Model (envAt x w))
    ((evalAt (H := TreeOf w) false #[] (muOf (TreeOf w)) n).toList.map (Tree.eval I)) = _
  rw [e2, e1]
  exact e3

#assert_std_axioms evalAt_hom record_eval record_mle

/-! ## Example: `WiringSpec.exampleKey`

Three equal pairs, one word copy and a strided copy of four 64-bit runs, `bitVars = 12`. -/

/-- `exampleKey`'s words. -/
def exampleWords : List UInt64 :=
  [12, 3, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 3, 4, 5, 6, 1, 2, 0, 64, 1024, 64, 4, 64]

def exampleW (i : UInt64) : UInt64 := exampleWords.getD i.toNat 0

#guard decide (WordsOk exampleW)
#guard (decode exampleW).bitVars == exampleKey.bitVars && (decode exampleW).equal == exampleKey.equal
#guard muOf (TreeOf exampleW) == 9

/-- Steps, products and sums of a program. -/
def counts (p : Array Step) : Nat × Nat × Nat :=
  (p.size, (p.filter fun s => match s with | .op .mul .. => true | _ => false).size,
    (p.filter fun s => match s with | .op .add .. => true | _ => false).size)

/- `exampleKey`'s `W~` at its 12 table coordinates: 510 steps, of which 387 products, 101 sums and
   22 inputs (21 coordinates and the constant one). -/
#guard counts (recordWeight exampleW 12).1 == (510, 387, 101)

end Dsig.Verifier.WiringCRecord

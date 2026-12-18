import Dsig.Verifier.WordRowsCDyn
import Dsig.Verifier.WordRowsCEvalC
import Dsig.Verifier.WordRowsCRecord

/-! # The compiled word-row receiver at the model: its verdict

`Dsig.Verifier.WordRowsC.receive` is what `dsig-slab` runs for `WordAndCo` and `SimdWordAndCo`
after their headers (`word_rows_lean::receive`, called by their `verify_in`). It reads its three public weights
through the `Focus` instance: the compiled `rowDotAt`, `constAt` and `weightAt` with `coord`,
`eq`, `addEqMul` and `strideSum` reading shifted coordinates of the run's point. Here, at the
model of `Dsig.Verifier.WordRowsCDyn`:

* `focusEnv`, `focus_hom`: the `Focus` instance over the model is a map of instances
  (`WordRowsCRecord.Hom`) onto `WordRowsCSound.instModel` at the focused point `focusPt`, whose
  strided sum is the `Focus` instance's own (`WordRowsCSound.Env.ss_ok` holds of it: in the
  piece-aligned branch by `WiringCSound.strideSum_eq` at shifted bases, in the other by the
  sum's definition), so the weight theorems (`WordRowsCEval.rowDotAt_eq`,
  `WordRowsCEvalC.constAt_eq`, `WordRowsCEvalW.weightAt_eq`) apply to what the receiver runs;
* `focus_frame`: the weights leave the transcript position and the verdict as they were;
* `rowStage`, `constStage`, `weightStage`: the three weights inside `receive` append tails
  (bounded for the row weight and the constant offset) whose last entries are the
  specification's `WordSys.rowDot`, `constSum` and `weight` at the run's challenges;
* `receive_model`: the verdict: an accepting run passes the two final checks (`outerCheck`,
  `innerCheck`) at the specification's values of the decoded word system, with no hypothesis on
  lengths (the code refuses a scratch list of `2 ^ 58` entries after the step weight), and a run
  within `2 ^ 58` entries that passes them accepts.
-/

namespace Dsig.Verifier.WordRowsCRun

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit top roundNext
open Dsig.Verifier.WordRowsCDyn
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.WiringCSound (vec vec_length u_ofNat)

set_option autoImplicit false

/-! ## `eq` reads its index modulo `2 ^ length` -/

section eqmod

variable {F : Type} [LawfulCommRing F]

theorem eqVec_mod : ∀ (z : List F) (idx : Nat), eqVec z idx = eqVec z (idx % 2 ^ z.length)
  | [], _ => rfl
  | z :: zs, idx => by
    simp only [eqVec, List.length_cons]
    have h1 : idx % 2 ^ (zs.length + 1) % 2 = idx % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have h2 : idx % 2 ^ (zs.length + 1) / 2 = idx / 2 % 2 ^ zs.length := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    simp only [h1, h2]
    rw [← eqVec_mod zs (idx / 2)]

/-- An index computed in `UInt64` reads `eq` of at most 64 coordinates as the exact sum does. -/
theorem eqVec_u64 (z : List F) (hz : z.length ≤ 64) (a c : UInt64) (k : Nat) (hk : k < 2 ^ 64) :
    eqVec z (a + UInt64.ofNat k * c).toNat = eqVec z (a.toNat + k * c.toNat) := by
  rw [eqVec_mod z, eqVec_mod z (a.toNat + k * c.toNat)]
  congr 1
  have hd : 2 ^ z.length ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hz
  rw [UInt64.toNat_add, UInt64.toNat_mul, u_ofNat hk, Nat.mod_mod_of_dvd _ hd,
    Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]

end eqmod

/-! ## The focused point -/

section focus

variable {F : Type} [LawfulField F] (env : Env F) (a1 n1 a2 n2 g ns : UInt64)

/-- The point a weight reads inside `receive`: coordinate `i < n2 + ns` is `focusCoord i` at the
model (the run's coordinates from `a1` below `n1`, from `a2` below `n2`, then the side weights
`1, γ, γ²`). -/
noncomputable def focusPt : List F :=
  (List.range (n2.toNat + ns.toNat)).map fun i =>
    (focusCoord (H := Model env) a1 n1 a2 n2 g ns (UInt64.ofNat i) : F)

variable {a1 n1 a2 n2 g ns}

theorem focusPt_getD (h12 : n1 ≤ n2) (i : UInt64) :
    (focusPt env a1 n1 a2 n2 g ns).getD i.toNat zero = (focusCoord (H := Model env) a1 n1 a2 n2 g ns i : F) := by
  unfold focusPt
  by_cases hi : i.toNat < n2.toNat + ns.toNat
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [UInt64.ofNat_toNat]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have h12' := UInt64.le_iff_toNat_le.1 h12
    unfold focusCoord
    have e1 : ¬ i < n1 := fun h => hi (by have := UInt64.lt_iff_toNat_lt.1 h; omega)
    have e2 : ¬ i < n2 := fun h => hi (by have := UInt64.lt_iff_toNat_lt.1 h; omega)
    have e3 : ¬ i - n2 < ns := fun h => hi (by
      have := UInt64.lt_iff_toNat_lt.1 h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        have := mt UInt64.lt_iff_toNat_lt.2 e2; omega))] at this
      omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false e1), ite_eq_right_of_eq_false _ _ (eq_false e2), ite_eq_right_of_eq_false _ _ (eq_false e3)]
    rfl

theorem vec_low (h12 : n1 ≤ n2) (b n : UInt64)
    (hl : inLow n1 b n = true) : vec env.ch (a1 + b) n = vec (focusPt env a1 n1 a2 n2 g ns) b n := by
  simp only [inLow, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hn1, hb⟩ := hl
  have hn1' := UInt64.le_iff_toNat_le.1 hn1
  have hb' := UInt64.le_iff_toNat_le.1 hb
  rw [UInt64.toNat_sub_of_le _ _ hn1] at hb'
  unfold vec
  apply List.map_congr_left
  intro u hu
  have hu' : u < n.toNat := List.mem_range.1 hu
  have hbu : (b + UInt64.ofNat u).toNat = b.toNat + u := by
    rw [UInt64.toNat_add, u_ofNat (by have := n.toNat_lt; omega)]
    exact Nat.mod_eq_of_lt (by have := n1.toNat_lt; omega)
  rw [focusPt_getD env h12]
  unfold focusCoord
  rw [ite_eq_left_of_eq_true _ _ (eq_true (UInt64.lt_iff_toNat_lt.2 (by omega)))]
  show _ = env.ch.getD (a1 + (b + UInt64.ofNat u)).toNat zero
  rw [UInt64.add_assoc]

theorem vec_high (h12 : n1 ≤ n2) (b n : UInt64)
    (hh : inHigh n1 n2 b n = true) : vec env.ch (a2 + (b - n1)) n = vec (focusPt env a1 n1 a2 n2 g ns) b n := by
  simp only [inHigh, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨hb1, hb2⟩, hn2⟩ := hh
  have hb1' := UInt64.le_iff_toNat_le.1 hb1
  have hb2' := UInt64.le_iff_toNat_le.1 hb2
  have hn2' := UInt64.le_iff_toNat_le.1 hn2
  rw [UInt64.toNat_sub_of_le _ _ hb2] at hn2'
  unfold vec
  apply List.map_congr_left
  intro u hu
  have hu' : u < n.toNat := List.mem_range.1 hu
  have hbu : (b + UInt64.ofNat u).toNat = b.toNat + u := by
    rw [UInt64.toNat_add, u_ofNat (by have := n.toNat_lt; omega)]
    exact Nat.mod_eq_of_lt (by have := n2.toNat_lt; omega)
  rw [focusPt_getD env h12]
  unfold focusCoord
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (UInt64.lt_iff_toNat_lt.2 (by omega)))]
  show _ = env.ch.getD (a2 + (b + UInt64.ofNat u - n1)).toNat zero
  congr 2
  apply UInt64.toNat_inj.1
  have hs1 : (b - n1).toNat = b.toNat - n1.toNat := UInt64.toNat_sub_of_le _ _ hb1
  have hs2 : (b + UInt64.ofNat u - n1).toNat = b.toNat + u - n1.toNat :=
    by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hbu]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hs1, hs2, u_ofNat (by have := n.toNat_lt; omega)]
  omega

theorem bit_div (i U : UInt64) :
    WordRowsC.bit i U = decide (i.toNat / 2 ^ U.toNat % 2 = 1) := by
  by_cases hU : U.toNat < 64
  · rw [WordRowsCSound.bit_toNat i U hU, Nat.testBit_eq_decide_div_mod_eq]
  · have hb : WordRowsC.bit i U = false := by
      unfold WordRowsC.bit
      have : ¬ U < 64 := fun h => hU (UInt64.lt_iff_toNat_lt.1 h)
      simp [this]
    rw [hb, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le i.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

theorem focusProd_eq (h12 : n1 ≤ n2) (b n i : UInt64) :
    ∀ (k : Nat) (U : UInt64) (acc : F), U.toNat + k = n.toNat →
      (focusProd (H := Model env) a1 n1 a2 n2 g ns b n i U acc : F) =
        mul acc (eqVec ((vec (focusPt env a1 n1 a2 n2 g ns) b n).drop U.toNat) (i.toNat / 2 ^ U.toNat))
  | 0, U, acc, hk => by
    rw [focusProd, dite_eq_right_of_eq_false (eq_false (fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega))]
    rw [List.drop_eq_nil_of_le (by rw [vec_length]; omega)]
    exact (mul_one _).symm
  | k + 1, U, acc, hk => by
    have hU : U < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hU1 : (U + 1).toNat = U.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have := n.toNat_lt; simp; omega)
    rw [focusProd, dite_eq_left_of_eq_true (eq_true hU), focusProd_eq h12 b n i k (U + 1) _ (by omega), hU1]
    have hlen : U.toNat < (vec (focusPt env a1 n1 a2 n2 g ns) b n).length := by rw [vec_length]; omega
    rw [List.drop_eq_getElem_cons hlen]
    simp only [eqVec]
    have hz : (vec (focusPt env a1 n1 a2 n2 g ns) b n)[U.toNat] =
        (focusCoord (H := Model env) a1 n1 a2 n2 g ns (b + U) : F) := by
      simp only [vec, List.getElem_map, List.getElem_range, UInt64.ofNat_toNat]
      exact focusPt_getD env h12 _
    rw [hz, bit_div, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    show mul (mul acc (if decide _ = true then _ else add one _)) _ = _
    rw [mul_assoc]
    congr 2
    by_cases h : i.toNat / 2 ^ U.toNat % 2 = 1 <;> simp [h]

theorem focusEq_eq (h12 : n1 ≤ n2) (b n i : UInt64) :
    (focusEq (H := Model env) a1 n1 a2 n2 g ns b n i : F) = eqVec (vec (focusPt env a1 n1 a2 n2 g ns) b n) i.toNat := by
  unfold focusEq
  split
  · next hl => show eqVec (vec env.ch (a1 + b) n) i.toNat = _; rw [vec_low env h12 b n hl]
  · split
    · next hh => show eqVec (vec env.ch (a2 + (b - n1)) n) i.toNat = _; rw [vec_high env h12 b n hh]
    · rw [show (WordRowsC.one : Model env) = (one : F) from rfl,
        focusProd_eq env h12 b n i n.toNat 0 one (by simp)]
      simp [one_mul]

theorem focusAddEqMul_eq (h12 : n1 ≤ n2) (a h : F) (b n i : UInt64) :
    (focusAddEqMul (H := Model env) a1 n1 a2 n2 g ns a h b n i : F) =
      add a (mul h (eqVec (vec (focusPt env a1 n1 a2 n2 g ns) b n) i.toNat)) := by
  unfold focusAddEqMul
  split
  · next hl => show add a (mul h (eqVec (vec env.ch (a1 + b) n) i.toNat)) = _; rw [vec_low env h12 b n hl]
  · split
    · next hh => show add a (mul h (eqVec (vec env.ch (a2 + (b - n1)) n) i.toNat)) = _
                 rw [vec_high env h12 b n hh]
    · show add a (mul h (focusProd (H := Model env) a1 n1 a2 n2 g ns b n i 0 (one : F) : F)) = _
      rw [focusProd_eq env h12 b n i n.toNat 0 one (by simp)]
      simp [one_mul]

/-- The evaluator's model (`WordRowsCSound`) at the receiver's point with the compiled strided
sum: the same operations as `WordRowsCDyn.model` on the scratch list. -/
noncomputable abbrev plainEnv : WordRowsCSound.Env F := WordRowsCSound.Env.plain env.wenv

theorem sum_model (n : UInt64) (f : UInt64 → Model env) :
    (WordRowsC.sum n f : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) n.toNat :=
  WordRowsCSound.sum_eq (env := plainEnv env) n f

theorem mulz_model (a b : Model env) : (mulz a b : Model env) = (mul (a : F) b : F) :=
  WordRowsCSound.mulz_def (env := plainEnv env) a b

/-- The evaluator's environment at the focused point: the strided sum is the `Focus` instance's,
on the scratch list. -/
noncomputable def focusEnv (a1 n1 a2 n2 g ns : UInt64) (h12 : n1 ≤ n2) : WordRowsCSound.Env F where
  x := focusPt env a1 n1 a2 n2 g ns
  w := env.w
  isZ := env.isZ
  isZ_ok := env.isZ_ok
  ss t zb K wb n base stride count :=
    (focusStrideSum (H := Model env) a1 n1 a2 n2 g ns (⟨t, 0, true⟩ : St F) zb K wb n base stride count).s
  ss_ok t zb K wb n base stride count := by
    unfold focusStrideSum
    by_cases hc : (inLow n1 zb K && inHigh n1 n2 wb n) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      obtain ⟨tl, e1, l1, v1⟩ := (plainEnv env).ss_ok t (a1 + zb) K (a2 + (wb - n1)) n base stride count
      refine ⟨tl, e1, l1, fun ht hn' => ?_⟩
      rw [v1 ht hn']
      rw [Bool.and_eq_true] at hc
      show WiringSums.strideSum (vec env.ch (a1 + zb) K) (vec env.ch (a2 + (wb - n1)) n) _ _ _ = _
      rw [vec_low env h12 zb K hc.1, vec_high env h12 wb n hc.2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine ⟨[_], rfl, by simp, fun _ hn' => ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_singleton]
      rw [sum_model]
      unfold WiringSums.strideSum
      apply sumTo_congr
      intro k hk
      have hk64 : k < 2 ^ 64 := Nat.lt_of_lt_of_le hk (Nat.le_of_lt count.toNat_lt)
      rw [mulz_model, focusEq_eq env h12, focusEq_eq env h12, u_ofNat hk64,
        eqVec_u64 _ (by rw [vec_length]; exact hn') _ _ _ hk64, mul_comm]

/-- **The `Focus` instance at the model is the evaluator's model at the focused point**: a map
of instances (identity on values, the scratch list on states). Hypothesis: `h12` (the focus's
own shape, true of the three focuses `receive` uses). -/
theorem focus_hom (h12 : n1 ≤ n2) :
    WordRowsCRecord.Hom (H₁ := Focus (Model env) a1 n1 a2 n2 g ns) (T₁ := St F)
      (H₂ := WordRowsCSound.Model (focusEnv env a1 n1 a2 n2 g ns h12)) (T₂ := List F) (fun x => x) St.s where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord i := (focusPt_getD env h12 i).symm
  eq b n i := focusEq_eq env h12 b n i
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul a h b n i := focusAddEqMul_eq env h12 a h b n i
  strideSum t zb K wb n base stride count := by
    show (focusStrideSum (H := Model env) a1 n1 a2 n2 g ns t zb K wb n base stride count).s =
      (focusStrideSum (H := Model env) a1 n1 a2 n2 g ns (⟨t.s, 0, true⟩ : St F) zb K wb n base stride count).s
    unfold focusStrideSum
    split <;> rfl

/-- **The weights keep the transcript position and the verdict**: replacing both in every state
is a map of the `Focus` instance to itself. -/
theorem focus_frame (d : Nat) (ok : Bool) :
    WordRowsCRecord.Hom (H₁ := Focus (Model env) a1 n1 a2 n2 g ns) (T₁ := St F)
      (H₂ := Focus (Model env) a1 n1 a2 n2 g ns) (T₂ := St F) (fun x => x)
      (fun t => { t with d := d, ok := ok }) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul _ _ _ _ _ := rfl
  strideSum t zb K wb n base stride count := by
    unfold Ops.strideSum instFocus focusStrideSum
    dsimp only
    split <;> rfl

omit [LawfulField F] in
/-- A state map that fixes `t` and commutes with a step fixes the step's result's position and
verdict. -/
theorem frame_of {X : St F} {t : St F}
    (h : { X with d := t.d, ok := t.ok } = X) : X.d = t.d ∧ X.ok = t.ok := by
  constructor
  · have := congrArg St.d h; exact this.symm
  · have := congrArg St.ok h; exact this.symm

end focus

/-! ## What reads only the words -/

section words

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] (hw : ∀ i, Ops.word H₁ i = Ops.word H₂ i)
include hw

theorem itemVars_words (j : UInt64) : itemVars H₁ j = itemVars H₂ j := by
  simp only [itemVars, rd, hw] <;> rfl

theorem sizeFrom_words (nI j acc : UInt64) : sizeFrom H₁ nI j acc = sizeFrom H₂ nI j acc := by
  conv => lhs; rw [sizeFrom]
  conv => rhs; rw [sizeFrom]
  by_cases h : j < nI
  · simp only [h, ↓reduceDIte, itemVars_words hw, sizeFrom_words nI (j + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- The row variables read only the words. -/
theorem rowVarsOf_words : rowVarsOf H₁ = rowVarsOf H₂ := by
  simp only [rowVarsOf, sizeFrom_words hw, rd, hw] <;> rfl

theorem wordVarsOf_words : wordVarsOf H₁ = wordVarsOf H₂ := by
  simp only [wordVarsOf, rd, hw] <;> rfl

theorem wordsOk_words : wordsOk H₁ = wordsOk H₂ := by
  simp only [wordsOk, tableOk, sideOk, templOk, allBelow, rd, hw] <;> rfl

theorem recvOk_words : recvOk H₁ = recvOk H₂ := by
  simp only [recvOk, lanesOf, rd, hw, wordsOk_words hw, rowVarsOf_words hw, wordVarsOf_words hw] <;> rfl

end words

/-! ## The receiver's model is the evaluator's model at its point -/

section dyn

variable {F : Type} [LawfulField F] (env : Env F)

/-- The receiver's model, on the evaluator's operations, is `WordRowsCSound.instModel` at the
challenges with the compiled strided sum: identity on values, the scratch list on states. -/
theorem dynHom : WordRowsCRecord.Hom (H₁ := Model env) (T₁ := St F)
    (H₂ := WordRowsCSound.Model (plainEnv env)) (T₂ := List F) (fun x => x) St.s where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul _ _ _ _ _ := rfl
  strideSum _ _ _ _ _ _ _ _ := rfl

end dyn

/-! ## The three focused points -/

section points

variable {F : Type} [LawfulField F] (env : Env F)

/-- The challenges `a .. a + m` (zero past the list). -/
def seg (ch : List F) (a m : Nat) : List F := (List.range m).map fun i => ch.getD (a + i) zero

theorem seg_length (ch : List F) (a m : Nat) : (seg ch a m).length = m := by simp [seg]

theorem seg_add (ch : List F) (a m k : Nat) : seg ch a (m + k) = seg ch a m ++ seg ch (a + m) k := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

/-- The side weights `1, γ, γ²`. -/
def sidesOf (γ : F) : List F := [one, γ, mul γ γ]

theorem focusPt_split {a1 n1 a2 n2 g ns : UInt64} (h12 : n1 ≤ n2) (h1 : a1.toNat + n1.toNat < 2 ^ 64)
    (h2 : a2.toNat + (n2.toNat - n1.toNat) < 2 ^ 64) (hns : ns.toNat ≤ 3) (hn : n2.toNat + ns.toNat < 2 ^ 64) :
    focusPt env a1 n1 a2 n2 g ns = seg env.ch a1.toNat n1.toNat ++ seg env.ch a2.toNat (n2.toNat - n1.toNat) ++
      (sidesOf (env.ch.getD g.toNat zero)).take ns.toNat := by
  have h12' := UInt64.le_iff_toNat_le.1 h12
  apply List.ext_getElem
  · simp [focusPt, seg, sidesOf]; omega
  · intro i hi _
    have hl : (focusPt env a1 n1 a2 n2 g ns).length = n2.toNat + ns.toNat := by simp [focusPt]
    rw [hl] at hi
    have hi64 : i < 2 ^ 64 := by omega
    have hiu : (UInt64.ofNat i).toNat = i := u_ofNat hi64
    simp only [focusPt, List.getElem_map, List.getElem_range]
    unfold focusCoord
    by_cases c1 : i < n1.toNat
    · rw [if_pos (UInt64.lt_iff_toNat_lt.2 (by rw [hiu]; exact c1))]
      rw [List.getElem_append_left (by simp [seg_length]; omega),
        List.getElem_append_left (by simp [seg_length]; omega)]
      simp only [seg, List.getElem_map, List.getElem_range]
      show env.ch.getD (a1 + UInt64.ofNat i).toNat zero = _
      rw [UInt64.toNat_add, hiu, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg (fun h => c1 (by have := UInt64.lt_iff_toNat_lt.1 h; rwa [hiu] at this))]
      by_cases c2 : i < n2.toNat
      · rw [if_pos (UInt64.lt_iff_toNat_lt.2 (by rw [hiu]; exact c2))]
        rw [List.getElem_append_left (by simp [seg_length]; omega),
          List.getElem_append_right (by simp [seg_length]; omega)]
        simp only [seg, List.getElem_map, List.getElem_range]
        show env.ch.getD (a2 + (UInt64.ofNat i - n1)).toNat zero = _
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hiu]; omega)), hiu,
          Nat.mod_eq_of_lt (by omega)]
        simp only [List.length_map, List.length_range]
      · rw [if_neg (fun h => c2 (by have := UInt64.lt_iff_toNat_lt.1 h; rwa [hiu] at this))]
        have hk : (UInt64.ofNat i - n2).toNat = i - n2.toNat :=
          by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hiu]; omega)), hiu]
        have hkn : i - n2.toNat < ns.toNat := by omega
        rw [if_pos (UInt64.lt_iff_toNat_lt.2 (by rw [hk]; exact hkn))]
        rw [List.getElem_append_right (by simp [seg_length]; omega)]
        simp only [seg_length, List.length_append, List.getElem_take]
        have e : i - (n1.toNat + (n2.toNat - n1.toNat)) = i - n2.toNat := by omega
        simp only [e]
        have hk3 : i - n2.toNat < 3 := by omega
        have b0 : (UInt64.ofNat i - n2 == 0) = (i - n2.toNat == 0) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, hk]; rfl
        have b1 : (UInt64.ofNat i - n2 == 1) = (i - n2.toNat == 1) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, hk]; rfl
        rw [b0, b1]
        obtain h | h | h : i - n2.toNat = 0 ∨ i - n2.toNat = 1 ∨ i - n2.toNat = 2 := by omega
        all_goals simp only [h, sidesOf, List.getElem_cons_zero, List.getElem_cons_succ]; rfl

end points

/-! ## The verdict -/

section run

variable {F : Type} [LawfulField F] (env : Env F)

open Dsig.Verifier.WordRowsCWords (decode WordsOk)
open Dsig.Spine.IntMulSound (scRunC)

/-- `n = 6 + rv`, the row coordinates of one lane. -/
def nOut : Nat := 6 + (decode env.w).rowVars

/-- The lane variables (word `7`, `WordRowsC.lanesOf`). -/
def lanes : Nat := (env.w 7).toNat

/-- `N = n + lv`, the outer variables. -/
def nAll : Nat := nOut env + lanes env

/-- `6 + wv`, the inner variables. -/
def nIn : Nat := 6 + (decode env.w).wordVars

/-- The outer rounds' messages: the three node values the strategy sends after `τ` and the
outer challenges so far. -/
noncomputable def Qo (pref : List F) : List F :=
  (List.range 3).map fun i => (env.P (env.ch.take (nAll env + pref.length)) 0).getD i zero

/-- The finals `A, B, C` the strategy sends after the outer rounds. -/
noncomputable def fin (k : Nat) : F := (env.P (env.ch.take (2 * nAll env)) 1).getD k zero

/-- `γ`. -/
def gam : F := env.ch.getD (2 * nAll env) zero

/-- The inner rounds' messages. -/
noncomputable def Qi (pref : List F) : List F := env.P (env.ch.take (2 * nAll env + 1 + pref.length)) 2

/-- The segment's value the strategy sends last. -/
noncomputable def val : F := (env.P (env.ch.take (2 * nAll env + 1 + nIn env)) 3).getD 0 zero

/-- `Π_{u < 6} (1 + x_u + y_u)`, `eq` of six coordinates in characteristic two. -/
def eqLow (x y : List F) : F :=
  (List.range 6).foldl (fun acc u => mul acc (add (add one (x.getD u zero)) (y.getD u zero))) one

/-- `Π_{u < k} (1 + x_u + y_u)`, `eq` of `k` coordinates in characteristic two. -/
def eqLanes (x y : List F) (k : Nat) : F :=
  (List.range k).foldl (fun acc u => mul acc (add (add one (x.getD u zero)) (y.getD u zero))) one

/-- The outer final check at the specification's row weight, times `eq(τ_l, r_l)`. -/
def outerCheck : Prop :=
  add (nodeRun (env.nd 2) (Qo env) [] zero (seg env.ch (nAll env) (nAll env)))
    (mul (add (mul (fin env 0) (fin env 1)) (fin env 2))
      (mul (mul (eqLow (seg env.ch 0 6) (seg env.ch (nAll env) 6))
        ((decode env.w).rowDot (seg env.ch 6 (decode env.w).rowVars)
          (seg env.ch (nAll env + 6) (decode env.w).rowVars)))
        (eqLanes (seg env.ch (nOut env) (lanes env)) (seg env.ch (nAll env + nOut env) (lanes env))
          (lanes env)))) = zero

/-- The inner final check: the inner rounds from `A + γ B + γ² C + C(r)` end at
`v · W(r, ρ)`, at the specification's constant offset and step weight. -/
def innerCheck : Prop :=
  add (scRunC (Qi env) 2 []
      (add (add (add (fin env 0) (mul (gam env) (fin env 1))) (mul (mul (gam env) (gam env)) (fin env 2)))
        ((decode env.w).constSum (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))))
      (seg env.ch (2 * nAll env + 1) (nIn env)))
    (mul (val env) ((decode env.w).weight (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))
      (seg env.ch (2 * nAll env + 1) (nIn env)))) = zero

omit [LawfulField F] in
theorem st_eq {X : St F} {s : List F} {d : Nat} {ok : Bool} (hs : X.s = s) (hd : X.d = d) (hok : X.ok = ok) :
    X = ⟨s, d, ok⟩ := by
  cases X; simp_all

theorem topW (e : WordRowsCSound.Env F) (l : List F) (h : l.length < 2 ^ 64) :
    (WordRowsC.top (H := WordRowsCSound.Model e) l : F) = last l := by
  show l.getD (UInt64.ofNat l.length - 1).toNat zero = _
  unfold last
  by_cases h0 : l.length = 0
  · simp [h0]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_ofNat_of_lt' h]; simp; omega)), UInt64.toNat_ofNat_of_lt' h]
    rfl

variable {env}

/-- **The row weight inside `receive`**: it appends a tail whose last entry is
`WordSys.rowDot (τ_i, r_i)` of the decoded system, and keeps position and verdict. -/
theorem rowStage (hw : WordsOk env.w) {rv N : UInt64} (hrvE : rowVarsOf (Model env) = rv)
    (hR : rv.toNat = (decode env.w).rowVars) (hR56 : (decode env.w).rowVars ≤ 56) (hN : N.toNat = nAll env)
    (hNle : nAll env ≤ 126) (t : St F) (ht : t.s.length < 2 ^ 62) :
    ∃ tl, rowDotAt (H := Focus (Model env) 6 rv (N + 6) (2 * rv) 0 0) t rv = ⟨t.s ++ tl, t.d, t.ok⟩ ∧
      tl.length ≤ 2 ^ 41 ∧
      (WordRowsC.top (H := Model env) (⟨t.s ++ tl, t.d, t.ok⟩ : St F) : F) =
        (decode env.w).rowDot (seg env.ch 6 (decode env.w).rowVars)
        (seg env.ch (nAll env + 6) (decode env.w).rowVars) := by
  have h2r : (2 * rv).toNat = 2 * (decode env.w).rowVars := by
    rw [WiringCSound.u_mul (by simp only [UInt64.reduceToNat]; omega)]; simp [hR]
  have h12r : (N + 6).toNat = nAll env + 6 := by
    rw [WiringCSound.u_add (by simp only [UInt64.reduceToNat]; omega)]; simp [hN]
  have hle : 6 + (decode env.w).rowVars ≤ nAll env := Nat.le_add_right _ _
  have h12 : rv ≤ 2 * rv := UInt64.le_iff_toNat_le.2 (by omega)
  have hH := focus_hom env (a1 := 6) (a2 := N + 6) (g := 0) (ns := 0) h12
  have hs := WordRowsCRecord.rowDotAt_hom hH t rv
  have hf := WordRowsCRecord.rowDotAt_hom (focus_frame env (a1 := 6) (n1 := rv) (a2 := N + 6) (n2 := 2 * rv)
    (g := 0) (ns := 0) t.d t.ok) t rv
  obtain ⟨hd, hok⟩ := frame_of (t := t) hf
  have hrv : rowVarsOf (WordRowsCSound.Model (focusEnv env 6 rv (N + 6) (2 * rv) 0 0 h12)) = rv :=
    (rowVarsOf_words (H₁ := WordRowsCSound.Model (focusEnv env 6 rv (N + 6) (2 * rv) 0 0 h12)) (T₁ := List F)
      (H₂ := Model env) (T₂ := St F) (fun _ => rfl)).trans hrvE
  have hx : (focusEnv env 6 rv (N + 6) (2 * rv) 0 0 h12).x =
      seg env.ch 6 (decode env.w).rowVars ++ seg env.ch (nAll env + 6) (decode env.w).rowVars := by
    show focusPt env 6 rv (N + 6) (2 * rv) 0 0 = _
    rw [focusPt_split env h12 (by simp only [UInt64.reduceToNat]; omega) (by rw [h12r, h2r, hR]; omega)
      (by simp) (by simp; omega)]
    simp only [UInt64.reduceToNat, hR, h12r, h2r, List.take_zero, List.append_nil]
    congr 2; omega
  obtain ⟨tl, e1, l1, e2⟩ := WordRowsCEval.rowDotAt_eq (env := focusEnv env 6 rv (N + 6) (2 * rv) 0 0 h12) hw
    (by rw [hrv, hR]; omega) _ _ ⟨hx, seg_length _ _ _, seg_length _ _ _⟩ t.s ht
  rw [hrv] at e1
  exact ⟨tl, st_eq (hs.trans e1) hd hok, l1, e2⟩

/-- **The constant offset inside `receive`**: it appends a tail and keeps position and verdict;
below `2 ^ 62` entries the last entry is `WordSys.constSum` at `r_j ‖ r_i` and the sides `1, γ, γ²`. -/
theorem constStage (h2 : Char2 F) (hw : WordsOk env.w) {rv N : UInt64} (hrvE : rowVarsOf (Model env) = rv)
    (hR : rv.toNat = (decode env.w).rowVars) (hR56 : (decode env.w).rowVars ≤ 56) (hN : N.toNat = nAll env)
    (hNle : nAll env ≤ 126) (t : St F) (ht : t.s.length < 2 ^ 62) :
    ∃ tl, constAt (H := Focus (Model env) N (6 + rv) N (6 + rv) (2 * N) 3) t rv
        = ⟨t.s ++ tl, t.d, t.ok⟩ ∧ tl.length ≤ 2 ^ 48 ∧
      ((t.s ++ tl).length < 2 ^ 62 → (WordRowsC.top (H := Model env) (⟨t.s ++ tl, t.d, t.ok⟩ : St F) : F) =
        (decode env.w).constSum (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))) := by
  have hn : (6 + rv).toNat = nOut env := by
    rw [WiringCSound.u_add (by simp only [UInt64.reduceToNat]; omega)]; simp [hR, nOut]
  have hle : nOut env ≤ nAll env := Nat.le_add_right _ _
  have h2n : (2 * N).toNat = 2 * nAll env := by
    rw [WiringCSound.u_mul (by rw [hN]; simp only [UInt64.reduceToNat]; omega), hN]; rfl
  have h12 : (6 + rv) ≤ (6 + rv) := UInt64.le_refl _
  have hH := focus_hom env (a1 := N) (a2 := N) (g := 2 * N) (ns := 3) h12
  have hs := WordRowsCRecord.constAt_hom hH t rv
  have hf := WordRowsCRecord.constAt_hom (focus_frame env (a1 := N) (n1 := 6 + rv) (a2 := N)
    (n2 := 6 + rv) (g := 2 * N) (ns := 3) t.d t.ok) t rv
  obtain ⟨hd, hok⟩ := frame_of (t := t) hf
  have hrv : rowVarsOf (WordRowsCSound.Model (focusEnv env N (6 + rv) N (6 + rv) (2 * N) 3 h12)) = rv :=
    (rowVarsOf_words (H₁ := WordRowsCSound.Model (focusEnv env N (6 + rv) N (6 + rv) (2 * N) 3 h12))
      (T₁ := List F) (H₂ := Model env) (T₂ := St F) (fun _ => rfl)).trans hrvE
  have hseg : seg env.ch (nAll env) (nOut env) =
      seg env.ch (nAll env) 6 ++ seg env.ch (nAll env + 6) (decode env.w).rowVars := by
    rw [show nOut env = 6 + (decode env.w).rowVars from rfl, seg_add]
  have hx : (focusEnv env N (6 + rv) N (6 + rv) (2 * N) 3 h12).x =
      seg env.ch (nAll env) 6 ++ seg env.ch (nAll env + 6) (decode env.w).rowVars ++ sidesOf (gam env) := by
    show focusPt env N (6 + rv) N (6 + rv) (2 * N) 3 = _
    rw [focusPt_split env h12 (by rw [hn, hN]; omega) (by rw [hn, hN]; omega)
      (by simp) (by rw [hn]; simp only [nOut, UInt64.reduceToNat]; omega)]
    simp only [hn, hN, h2n, Nat.sub_self, UInt64.reduceToNat, ← hseg]
    simp [seg, sidesOf, gam]
  obtain ⟨tl, e1, l1, e2⟩ := WordRowsCEvalC.constAt_eq (env := focusEnv env N (6 + rv) N (6 + rv)
    (2 * N) 3 h12) hw (by rw [hrv, hR]; omega) h2 _ _ _
    ⟨hx, seg_length _ _ _, seg_length _ _ _, by simp [sidesOf]⟩ t.s ht
  rw [hrv] at e1
  refine ⟨tl, st_eq (hs.trans e1) hd hok, l1, fun hl => ?_⟩
  rw [hseg]
  exact e2 hl

/-- **The step weight inside `receive`**: it appends a tail and keeps position and verdict; it
leaves at most `max len 2 ^ 58 + 2 ^ 42` entries (`WordRowsCEvalW.weightAt_grow`); below `2 ^ 58`
entries the last entry is `WordSys.weight` at `r_j ‖ r_i`, `ρ` and the sides `1, γ, γ²`. -/
theorem weightStage (hw : WordsOk env.w) {rv wv N : UInt64} (hrvE : rowVarsOf (Model env) = rv)
    (hR : rv.toNat = (decode env.w).rowVars) (hR56 : (decode env.w).rowVars ≤ 56)
    (hV : wv.toNat = (decode env.w).wordVars) (hV64 : wv.toNat ≤ 64) (hN : N.toNat = nAll env)
    (hNle : nAll env ≤ 126) (t : St F) (ht : t.s.length < 2 ^ 62) :
    ∃ tl, weightAt (H := Focus (Model env) N (6 + rv) (2 * N + 1) (6 + rv + 6 + wv) (2 * N) 3)
          t rv wv = ⟨t.s ++ tl, t.d, t.ok⟩ ∧ (t.s ++ tl).length ≤ max t.s.length (2 ^ 58) + 2 ^ 42 ∧
      ((t.s ++ tl).length < 2 ^ 58 → (WordRowsC.top (H := Model env) (⟨t.s ++ tl, t.d, t.ok⟩ : St F) : F) =
        (decode env.w).weight (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))
          (seg env.ch (2 * nAll env + 1) (nIn env))) := by
  have hn : (6 + rv).toNat = nOut env := by
    rw [WiringCSound.u_add (by simp only [UInt64.reduceToNat]; omega)]; simp [hR, nOut]
  have hle : nOut env ≤ nAll env := Nat.le_add_right _ _
  have h2n : (2 * N).toNat = 2 * nAll env := by
    rw [WiringCSound.u_mul (by rw [hN]; simp only [UInt64.reduceToNat]; omega), hN]; rfl
  have h2n1 : (2 * N + 1).toNat = 2 * nAll env + 1 := by
    rw [WiringCSound.u_add (by rw [h2n]; simp only [UInt64.reduceToNat]; omega), h2n]; rfl
  have h66 : (6 + rv + 6).toNat = nOut env + 6 := by
    rw [WiringCSound.u_add (by rw [hn]; simp only [nOut, UInt64.reduceToNat]; omega), hn]; rfl
  have hn6 : (6 + rv + 6 + wv).toNat = nOut env + nIn env := by
    rw [WiringCSound.u_add (by rw [h66]; simp only [nOut]; omega), h66, hV]; simp only [nIn]; omega
  have h12 : (6 + rv) ≤ (6 + rv + 6 + wv) := UInt64.le_iff_toNat_le.2 (by rw [hn, hn6]; omega)
  have hH := focus_hom env (a1 := N) (a2 := 2 * N + 1) (g := 2 * N) (ns := 3) h12
  have hs := WordRowsCRecord.weightAt_hom hH t rv wv
  have hf := WordRowsCRecord.weightAt_hom (focus_frame env (a1 := N) (n1 := 6 + rv) (a2 := 2 * N + 1)
    (n2 := 6 + rv + 6 + wv) (g := 2 * N) (ns := 3) t.d t.ok) t rv wv
  obtain ⟨hd, hok⟩ := frame_of (t := t) hf
  have hrv : rowVarsOf (WordRowsCSound.Model (focusEnv env N (6 + rv) (2 * N + 1) (6 + rv + 6 + wv)
      (2 * N) 3 h12)) = rv :=
    (rowVarsOf_words (H₁ := WordRowsCSound.Model (focusEnv env N (6 + rv) (2 * N + 1) (6 + rv + 6 + wv)
      (2 * N) 3 h12)) (T₁ := List F) (H₂ := Model env) (T₂ := St F) (fun _ => rfl)).trans hrvE
  have hseg : seg env.ch (nAll env) (nOut env) =
      seg env.ch (nAll env) 6 ++ seg env.ch (nAll env + 6) (decode env.w).rowVars := by
    rw [show nOut env = 6 + (decode env.w).rowVars from rfl, seg_add]
  have hsegρ : seg env.ch (2 * nAll env + 1) (nIn env) =
      seg env.ch (2 * nAll env + 1) 6 ++ seg env.ch (2 * nAll env + 1 + 6) (decode env.w).wordVars := by
    rw [show nIn env = 6 + (decode env.w).wordVars from rfl, seg_add]
  have hx : (focusEnv env N (6 + rv) (2 * N + 1) (6 + rv + 6 + wv) (2 * N) 3 h12).x =
      seg env.ch (nAll env) 6 ++ seg env.ch (nAll env + 6) (decode env.w).rowVars ++
        seg env.ch (2 * nAll env + 1) 6 ++ seg env.ch (2 * nAll env + 1 + 6) (decode env.w).wordVars ++
        sidesOf (gam env) := by
    show focusPt env N (6 + rv) (2 * N + 1) (6 + rv + 6 + wv) (2 * N) 3 = _
    rw [focusPt_split env h12 (by rw [hn, hN]; omega)
      (by rw [h2n1, hn6, hn]; simp only [nOut, nIn]; omega)
      (by simp) (by rw [hn6]; simp only [nOut, nIn, UInt64.reduceToNat]; omega)]
    have e : (6 + rv + 6 + wv).toNat - (6 + rv).toNat = nIn env := by rw [hn6, hn]; omega
    rw [e, h2n1, hn, hN, h2n, hseg, hsegρ]
    simp [sidesOf, gam]
  obtain ⟨tl, e1, e2⟩ := WordRowsCEvalW.weightAt_eq (env := focusEnv env N (6 + rv) (2 * N + 1)
    (6 + rv + 6 + wv) (2 * N) 3 h12) hw (by rw [hrv, hR]; omega) _ _ _ _ _ wv hV64
    ⟨hx, seg_length _ _ _, seg_length _ _ _, seg_length _ _ _, by rw [seg_length, hV], by simp [sidesOf]⟩ t.s ht
  obtain ⟨tl', e1', l1'⟩ := WordRowsCEvalW.weightAt_grow (env := focusEnv env N (6 + rv) (2 * N + 1)
    (6 + rv + 6 + wv) (2 * N) 3 h12) hw t.s _ wv ht
  have etl : tl' = tl := List.append_cancel_left (e1'.symm.trans e1)
  subst etl
  rw [hrv] at e1
  refine ⟨tl', st_eq (hs.trans e1) hd hok, l1', fun hl => ?_⟩
  rw [hseg, hsegρ]
  exact e2 hl

omit [LawfulField F] in
theorem foldl_congr' {α β : Type} (f g : β → α → β) : ∀ (l : List α) (a : β),
    (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h x (by simp) a]
    exact foldl_congr' f g l _ (fun y hy b => h y (by simp [hy]) b)

theorem seg_getD (ch : List F) (a m j : Nat) (hj : j < m) : (seg ch a m).getD j zero = ch.getD (a + j) zero := by
  simp [seg, List.getD_eq_getElem?_getD, hj]

/-- `eqJ b` at the model is `eqLow` of `τ_j` and the six coordinates from `b`. -/
theorem eqJ_model {b : UInt64} {B : Nat} (hb : b.toNat = B) (hB : B + 6 < 2 ^ 64) :
    (eqJ (H := Model env) b : F) = eqLow (seg env.ch 0 6) (seg env.ch B 6) := by
  unfold eqJ eqLow
  rw [WordRowsCSound.loop_eq]
  apply foldl_congr'
  intro k hk acc
  have hk6 : k < 6 := List.mem_range.1 hk
  have hk' : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
  show mul acc (add (add one (env.ch.getD (UInt64.ofNat k).toNat zero)) (env.ch.getD (b + UInt64.ofNat k).toNat zero)) = _
  rw [seg_getD _ _ _ _ hk6, seg_getD _ _ _ _ hk6, hk', WiringCSound.u_add (by rw [hb, hk']; omega), hb, hk']
  simp

/-- `eqRun a b k` at the model is `eqLanes` of the `k` coordinates from `a` and from `b`. -/
theorem eqRun_model {a b k : UInt64} (ha : a.toNat + k.toNat < 2 ^ 64) (hb : b.toNat + k.toNat < 2 ^ 64) :
    (eqRun (H := Model env) a b k : F) =
      eqLanes (seg env.ch a.toNat k.toNat) (seg env.ch b.toNat k.toNat) k.toNat := by
  unfold eqRun eqLanes
  rw [WordRowsCSound.loop_eq]
  apply foldl_congr'
  intro u hu acc
  have hu' : u < k.toNat := List.mem_range.1 hu
  have hu64 : (UInt64.ofNat u).toNat = u := u_ofNat (by have := k.toNat_lt; omega)
  show mul acc (add (add one (env.ch.getD (a + UInt64.ofNat u).toNat zero))
    (env.ch.getD (b + UInt64.ofNat u).toNat zero)) = _
  rw [seg_getD _ _ _ _ hu', seg_getD _ _ _ _ hu', WiringCSound.u_add (by rw [hu64]; omega),
    WiringCSound.u_add (by rw [hu64]; omega), hu64]

theorem get_len (t u : St F) (k : Nat) (c : UInt64) (hc : c.toNat = k) (hlt : t.s.length + k < 2 ^ 64) :
    (Ops.get (H := Model env) u (Ops.len (H := Model env) t + c) : F) = u.s.getD (t.s.length + k) zero := by
  rw [get_def, len_def, WiringCSound.u_add (by rw [u_ofNat (by omega), hc]; omega), u_ofNat (by omega), hc]

theorem get_len0 (t u : St F) (hlt : t.s.length < 2 ^ 64) :
    (Ops.get (H := Model env) u (Ops.len (H := Model env) t) : F) = u.s.getD t.s.length zero := by
  rw [get_def, len_def, u_ofNat hlt]

theorem get_len_pred (t u : St F) (m : List F) (hu : u.s = t.s ++ m) (h0 : 0 < t.s.length)
    (hlt : t.s.length < 2 ^ 64) :
    (Ops.get (H := Model env) u (Ops.len (H := Model env) t - 1) : F) = last t.s := by
  rw [get_def, len_def, WiringCSound.u_sub (by rw [u_ofNat hlt]; simp; omega), u_ofNat hlt, hu,
    WiringCSound.getD_append_left _ _ _ (by simp; omega)]
  rfl

variable (env)

/-- **The compiled word-row receiver's verdict.** At the model, run from an empty scratch list
against the prover strategy `env.P` with the challenges `env.ch` (`τ` the first `N = n + lv`,
`n = 6 + rv`, `lv` the lane variables of word `7`; `r` the next `N`; `γ`; then `ρ` of `6 + wv`),
`WordRowsC.receive` leaves fewer than `2 ^ 59` scratch entries, and it accepts only when (and,
when it leaves at most `2 ^ 58` entries, exactly when)

* the outer rounds from the claim `0` (`nodeRun` at the nodes `0, 1, a, a + 1`, `a = node 2`)
  end at `(A B + C) · eq(τ_j, r_j) · rowDot(τ_i, r_i) · eq(τ_l, r_l)`, `A, B, C` the finals,
  `rowDot` the specification's `WordSys.rowDot` of `decode env.w` and `eq(τ_l, r_l)` over the
  lane coordinates (`eqLanes`, one for `lv = 0`) (`outerCheck`), and
* the inner rounds from `A + γ B + γ² C + constSum(r_j ‖ r_i)` end at `v · weight(r_j ‖ r_i, ρ)`,
  with the specification's `WordSys.constSum` and `WordSys.weight` at the sides `1, γ, γ²`
  (`innerCheck`): one lane's, the lanes being folded at `r_l`.

The scratch bound is the code's own: the step weight's strided sums stop at `2 ^ 58` entries
(`WordRowsC.blockRefs`, `WordRowsCEvalW.weightAt_grow`) and `receive` refuses a run that reaches
them, so the soundness direction has no hypothesis on lengths; the converse needs the run to
stay at `2 ^ 58` entries, which every run the Rust arena finishes does (`Arena`'s scratch is a
`Vec<u64>`). Hypotheses and who discharges them: `h2` (`GF(2^64)` and its extensions have
characteristic two); `hrecv`, `receive`'s own first check (it refuses at once otherwise; it
bounds the lane variables by 64). The prover strategy and the challenges are arbitrary. -/
theorem receive_model (h2 : Char2 F) (hrecv : recvOk (Model env) = true) :
    (receive (H := Model env) (⟨[], 0, true⟩ : St F)).s.length < 2 ^ 59 ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F)).ok = true → outerCheck env ∧ innerCheck env) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F)).s.length ≤ 2 ^ 58 →
      outerCheck env ∧ innerCheck env → (receive (H := Model env) (⟨[], 0, true⟩ : St F)).ok = true) := by
  have hwd : ∀ i, Ops.word (Model env) i = Ops.word (WordRowsCSound.Model (plainEnv env)) i := fun _ => rfl
  have hr := hrecv
  rw [recvOk_words hwd] at hr
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hwo, hrv⟩, hwv⟩, hlv⟩ := hr
  have hw : WordsOk env.w := WordRowsCWords.wordsOk_sound (env := plainEnv env) hwo
  have hrv' : (rowVarsOf (WordRowsCSound.Model (plainEnv env))).toNat < 64 := UInt64.lt_iff_toNat_lt.1 hrv
  obtain ⟨hR, hR56⟩ := WordRowsCEvalW.rv_facts (env := plainEnv env) hw hrv'
  have hV : (wordVarsOf (WordRowsCSound.Model (plainEnv env))).toNat = (decode env.w).wordVars :=
    WordRowsCWords.wordVarsOf_toNat
  have hV64 := UInt64.le_iff_toNat_le.1 hwv
  have hL : (lanesOf (Model env)).toNat = lanes env := rfl
  have hL64 : lanes env ≤ 64 := by rw [← hL]; exact UInt64.le_iff_toNat_le.1 hlv
  rw [← rowVarsOf_words hwd] at hR
  rw [← wordVarsOf_words hwd] at hV hV64
  unfold receive
  simp only [hrecv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize hrvE : rowVarsOf (Model env) = rv at hR ⊢
  generalize hwvE : wordVarsOf (Model env) = wv at hV hV64 ⊢
  generalize hlvE : lanesOf (Model env) = lv at hL ⊢
  generalize hT1 : Ops.push (H := Model env) (drawN (H := Model env) (6 + rv + lv) (⟨[], 0, true⟩ : St F)) WordRowsC.zero = t1
  generalize hT2 : cubicRounds (H := Model env) (RecvOps.inv (T := St F) (Ops.add (Ops.mul (RecvOps.node (T := St F) 2)
    (RecvOps.node (T := St F) 2)) (RecvOps.node (T := St F) 2))) (RecvOps.node (T := St F) 2) (6 + rv + lv) t1 = t2
  generalize hT3 : RecvOps.recv (H := Model env) t2 1 3 = t3
  generalize hT4 : RecvOps.draw (H := Model env) t3 = t4
  generalize hT5 : rowDotAt (H := Focus (Model env) 6 rv (6 + rv + lv + 6) (2 * rv) 0 0) t4 rv = t5
  generalize hT6 : RecvOps.assertZero (H := Model env) t5 (Ops.add (Ops.get t5 (Ops.len (H := Model env) t2 - 1))
    (Ops.mul (Ops.add (Ops.mul (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2))
      (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2 + 1))) (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2 + 2)))
      (Ops.mul (Ops.mul (eqJ (H := Model env) (6 + rv + lv)) (WordRowsC.top (H := Model env) t5))
        (eqRun (H := Model env) (6 + rv) (6 + rv + lv + (6 + rv)) lv)))) = t6
  generalize hT7 : constAt (H := Focus (Model env) (6 + rv + lv) (6 + rv) (6 + rv + lv) (6 + rv) (2 * (6 + rv + lv)) 3) t6 rv = t7
  generalize hT8 : Ops.push (H := Model env) t7 (Ops.add (Ops.add (Ops.add (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2))
    (Ops.mul (WordRowsC.top (H := Model env) t4) (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2 + 1))))
    (Ops.mul (Ops.mul (WordRowsC.top (H := Model env) t4) (WordRowsC.top (H := Model env) t4))
      (Ops.get (H := Model env) t3 (Ops.len (H := Model env) t2 + 2)))) (WordRowsC.top (H := Model env) t7)) = t8
  generalize hT9 : quadRounds (H := Model env) (6 + wv) t8 = t9
  generalize hT10 : RecvOps.recv (H := Model env) t9 3 1 = t10
  generalize hT11 : weightAt (H := Focus (Model env) (6 + rv + lv) (6 + rv) (2 * (6 + rv + lv) + 1) (6 + rv + 6 + wv)
    (2 * (6 + rv + lv)) 3) t10 rv wv = t11
  have hR' : rv.toNat = (decode env.w).rowVars := hR
  simp only [UInt64.reduceToNat] at hV64
  have hn : (6 + rv).toNat = nOut env := by
    rw [WiringCSound.u_add (by simp only [UInt64.reduceToNat]; omega), hR']; rfl
  have hN : (6 + rv + lv).toNat = nAll env := by
    rw [WiringCSound.u_add (by rw [hn, hL]; simp only [nOut]; omega), hn, hL]; rfl
  have hNv : nOut env = 6 + (decode env.w).rowVars := rfl
  have hAv : nAll env = nOut env + lanes env := rfl
  have hIv : nIn env = 6 + (decode env.w).wordVars := rfl
  have hNle : nAll env ≤ 126 := by omega
  have hNn : (6 + rv + lv + (6 + rv)).toNat = nAll env + nOut env := by
    rw [WiringCSound.u_add (by rw [hN, hn]; omega), hN, hn]
  -- τ and the zero claim
  have e1 : t1 = ⟨seg env.ch 0 (nAll env) ++ [zero], nAll env, true⟩ := by
    rw [← hT1, drawN_model (nAll env) _ _ hN]; simp [seg]
  subst e1
  -- the outer rounds
  have hT2' : cubicRounds (H := Model env) (LawfulField.inv (add (mul (env.nd 2) (env.nd 2)) (env.nd 2))) (env.nd 2)
      (6 + rv + lv) ⟨seg env.ch 0 (nAll env) ++ [zero], nAll env, true⟩ = t2 := hT2
  obtain ⟨d2, ok2, l2, ⟨mid2, s2⟩, last2⟩ := cubicRounds_model (env := env) h2 (env.nd 2) (Qo env)
    (seg env.ch (nAll env) (nAll env)) [] ⟨seg env.ch 0 (nAll env) ++ [zero], nAll env, true⟩ (6 + rv + lv)
    (by rw [hN, seg_length]) (by simp [seg_length]; omega)
    (fun j hj => by rw [seg_length] at hj; simp [seg, List.getD_eq_getElem?_getD, hj])
    (fun j hj => by rw [seg_length] at hj; simp [Qo, seg_length, Nat.min_eq_left (Nat.le_of_lt hj)])
  rw [hT2'] at d2 ok2 l2 s2 last2
  simp only [seg_length, List.length_append, List.length_singleton] at d2 l2
  simp only at ok2
  -- the finals and γ
  have e3 : t3 = ⟨t2.s ++ (List.range 3).map (fin env), t2.d, t2.ok⟩ := by
    rw [← hT3, recv_def]; simp [fin, d2, ← Nat.two_mul]
  have e4 : t4 = ⟨t3.s ++ [gam env], t3.d + 1, t3.ok⟩ := by
    rw [← hT4, draw_def, e3]; simp [gam, d2, ← Nat.two_mul]
  have l4 : t4.s.length = 6 * nAll env + 5 := by rw [e4, e3]; simp [l2]; omega
  -- the row weight
  obtain ⟨tl5, e5, l5, v5⟩ := rowStage hw hrvE hR' (by omega) hN hNle t4 (by rw [l4]; omega)
  rw [e5] at hT5
  subst hT5
  -- the outer check's verdict
  have s6 : t6.s = t4.s ++ tl5 ∧ t6.d = t4.d := by rw [← hT6, assertZero_def]; exact ⟨rfl, rfl⟩
  -- the constant offset
  obtain ⟨tl7, e7, l7, v7⟩ := constStage h2 hw hrvE hR' (by omega) hN hNle t6 (by rw [s6.1]; simp [l4]; omega)
  rw [e7] at hT7
  subst hT7
  -- the inner rounds
  have s8 : t8.s = t6.s ++ tl7 ++ [last t8.s] ∧ t8.d = t6.d ∧ t8.ok = t6.ok := by
    rw [← hT8, push_def]; simp [last]
  have hwvN : (6 + wv).toNat = nIn env := by
    rw [WiringCSound.u_add (by simp only [UInt64.reduceToNat]; omega), hV]; rfl
  have d6 : t6.d = 2 * nAll env + 1 := by rw [s6.2, e4, e3, d2]; simp; omega
  have l8 : t8.s.length ≤ 6 * nAll env + 5 + 2 ^ 41 + 2 ^ 48 + 1 := by
    rw [s8.1, s6.1]; simp only [List.length_append, List.length_singleton, l4]; omega
  obtain ⟨d9, ok9, l9, ⟨mid9, s9⟩, last9⟩ := quadRounds_model (env := env) h2 (Qi env)
    (seg env.ch (2 * nAll env + 1) (nIn env)) [] t8 (6 + wv) (by rw [hwvN, seg_length])
    (by rw [seg_length]; simp only [nIn] at l8 ⊢; omega)
    (fun j hj => by rw [seg_length] at hj; rw [seg_getD _ _ _ _ hj, s8.2.1, d6])
    (fun j hj => by rw [seg_length] at hj; simp [Qi, s8.2.1, d6, seg_length, Nat.min_eq_left (Nat.le_of_lt hj)])
  rw [hT9] at d9 ok9 l9 s9 last9
  rw [seg_length] at d9 l9
  -- the value
  have e10 : t10 = ⟨t9.s ++ [val env], t9.d, t9.ok⟩ := by
    rw [← hT10, recv_def]; simp [val, d9, s8.2.1, d6]
  -- the step weight
  obtain ⟨tl11, e11, l11, v11⟩ := weightStage hw hrvE hR' (by omega) hV hV64 hN hNle t10
    (by rw [e10]; simp [l9]; simp only [nIn] at l8 ⊢; omega)
  rw [e11] at hT11
  subst hT11
  subst e10
  have l2' : t2.s.length = 6 * nAll env + 1 := by omega
  have s3 : t3.s = t2.s ++ (List.range 3).map (fin env) := by rw [e3]
  have s4 : t4.s = t2.s ++ ((List.range 3).map (fin env) ++ [gam env]) := by rw [e4, s3]; simp
  have l10 : (t9.s ++ [val env]).length < 2 ^ 52 := by
    simp [l9]; simp only [nIn] at l8 ⊢; omega
  dsimp only at l11
  simp only [List.length_append, List.length_singleton] at l11 l10
  have hA : t9.s.length + 1 + tl11.length + 1 < 2 ^ 59 := by
    have hm : max (t9.s.length + 1) (2 ^ 58) = 2 ^ 58 := Nat.max_eq_right (by omega)
    rw [hm] at l11
    exact Nat.lt_of_le_of_lt (Nat.succ_le_succ l11) (by decide)
  -- the scratch list's length, and the guard after the step weight
  split
  rotate_left
  · next hg =>
    have hG : 2 ^ 58 ≤ (t9.s ++ [val env] ++ tl11).length := by
      rw [len_def, WordRowsCEvalW.ofNat_lt_pow58 _ (by simp only [List.length_append, List.length_singleton]; omega)] at hg
      simp only [List.length_append, List.length_singleton] at hg ⊢
      exact Nat.le_of_not_lt hg
    simp only [push_def, assertZero_def, Bool.and_eq_true, isZeroB_iff, List.length_append,
      List.length_singleton] at hG ⊢
    exact ⟨hA, fun h => absurd h.2 (fun e => LawfulIntegralDomain.zero_ne_one e.symm),
      fun hle => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hG) hle) (Nat.lt_irrefl _)⟩
  next hg =>
  have hfit' : (t9.s ++ [val env] ++ tl11).length < 2 ^ 58 := by
    rwa [len_def, WordRowsCEvalW.ofNat_lt_pow58 _ (by simp only [List.length_append, List.length_singleton]; omega)] at hg
  refine ⟨by simp only [push_def, assertZero_def, List.length_append, List.length_singleton]; exact hA, ?_⟩
  refine (fun (hiff : _ ↔ _) => ⟨hiff.1, fun _ => hiff.2⟩) ?_
  -- the verdicts
  have hok6 := congrArg St.ok hT6
  rw [assertZero_def] at hok6
  simp only at hok6
  have hok4 : t4.ok = true := by rw [e4, e3]; exact ok2
  rw [hok4, Bool.true_and] at hok6
  simp only [push_def, assertZero_def, ok9, s8.2.2, ← hok6, Bool.and_eq_true, isZeroB_iff]
  -- the values
  have hfA : ∀ k, k < 3 → t3.s.getD (t2.s.length + k) zero = fin env k := by
    intro k hk; rw [s3, WiringCSound.getD_append_right, List.getD_eq_getElem?_getD]; simp [hk]
  have hfA0 : t3.s.getD t2.s.length zero = fin env 0 := by simpa using hfA 0 (by omega)
  rw [hok4] at v5
  have hγ : (WordRowsC.top (H := Model env) t4 : F) = gam env := by
    rw [top_model _ (by rw [l4]; omega), s4]; simp [last]
  have hlast2 : last t2.s = nodeRun (env.nd 2) (Qo env) [] zero (seg env.ch (nAll env) (nAll env)) := by
    rw [last2, last_snoc]
  rw [get_len_pred t2 _ (((List.range 3).map (fin env) ++ [gam env]) ++ tl5) (by simp [s4]) (by omega) (by omega),
    get_len0 t2 t3 (by omega), get_len t2 t3 1 1 rfl (by omega), get_len t2 t3 2 2 rfl (by omega),
    hfA0, hfA 1 (by omega), hfA 2 (by omega), hlast2, eqJ_model hN (by omega),
    eqRun_model (by rw [hn, hL]; omega) (by rw [hNn, hL]; omega), hn, hL, hNn, v5]
  have l9' : t9.s.length < 2 ^ 62 := by omega
  have v11' : ∀ ok, (WordRowsC.top (H := Model env) (⟨t9.s ++ [val env] ++ tl11, t9.d, ok⟩ : St F) : F) =
      (decode env.w).weight (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))
        (seg env.ch (2 * nAll env + 1) (nIn env)) := fun _ => v11 (by simpa using hfit')
  rw [get_len_pred t9 _ ([val env] ++ tl11) (by simp) (by omega) (by omega),
    get_len0 t9 _ (by omega), v11']
  have hv : (t9.s ++ [val env]).getD t9.s.length zero = val env := by simp [List.getD_eq_getElem?_getD]
  dsimp only
  rw [hv]
  have hlast8 : last t8.s = add (add (add (fin env 0) (mul (gam env) (fin env 1))) (mul (mul (gam env) (gam env)) (fin env 2)))
      ((decode env.w).constSum (sidesOf (gam env)) (seg env.ch (nAll env) (nOut env))) := by
    rw [← hT8, push_def]
    simp only [last_snoc]
    rw [get_len0 t2 t3 (by omega), get_len t2 t3 1 1 rfl (by omega), get_len t2 t3 2 2 rfl (by omega),
      hfA0, hfA 1 (by omega), hfA 2 (by omega), hγ, v7 (by simp [s6.1, l4]; omega)]
    rfl
  rw [last9, hlast8]
  simp [outerCheck, innerCheck]


end run

#assert_std_axioms eqVec_mod eqVec_u64 focusPt_getD vec_low vec_high focusProd_eq focusEq_eq focusAddEqMul_eq rowVarsOf_words recvOk_words dynHom focusPt_split rowStage constStage weightStage eqJ_model eqRun_model receive_model
  focus_hom focus_frame

end Dsig.Verifier.WordRowsCRun

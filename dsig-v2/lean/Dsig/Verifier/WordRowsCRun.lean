import Dsig.Verifier.WordRowsCDyn
import Dsig.Verifier.WordRowsCEvalC
import Dsig.Verifier.WordRowsCRecord

/-! # The compiled word-row receiver at the model: its verdict

`Dsig.Verifier.WordRowsC.receive` is what `dsig-slab` runs for `WordAndCo` after its header
(`word_rows_lean::receive`, called by `WordAndCo::verify_in`). It reads its three public weights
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
* `receive_model`: the verdict, as an equivalence with the two final checks at the
  specification's values of the decoded word system.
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

#assert_std_axioms eqVec_mod eqVec_u64 focusPt_getD vec_low vec_high focusProd_eq focusEq_eq focusAddEqMul_eq
  focus_hom focus_frame

end Dsig.Verifier.WordRowsCRun

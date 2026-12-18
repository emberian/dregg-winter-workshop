import Dsig.Verifier.WordRowsCWords
import Dsig.Verifier.WordRowsBlocks

/-! # The compiled word rows compute the specification's values

`Dsig.Verifier.WordRowsC` at the model instance (`WordRowsCSound.instModel`: a field and a
list for the scratch), over the words `w` of a statement: what its entry points push is the value
`Dsig.Verifier.WordRowsSpec` defines for the word system `decode w`.

* `rowDotAt_eq`: `rowDotAt` pushes `WordSys.rowDot τ_i r_i`, the outer zero-check's row weight,
  at the point `τ_i ++ r_i`.

Each hypothesis is one the receiver checks: `WordsOk w` the compiled `wordsOk`, `rowVarsOf < 64`
`WordRowsEval::new`, the point's coordinates the evaluator's methods (each refuses a slice of
the wrong length). -/

namespace Dsig.Verifier.WordRowsCEval

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Verifier.WordRowsCWords
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.WiringCWords (ite_eq_left_of ite_eq_right_of_not)

theorem getD_lt {α : Type} (l : List α) (d : α) (k : Nat) (h : k < l.length) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-! ## Coordinates -/

theorem vec_eq (x : List F) (b n : UInt64) (h : b.toNat + n.toNat < 2 ^ 64) :
    vec x b n = (x.drop b.toNat).take n.toNat ++ List.replicate (n.toNat - (x.length - b.toNat)) zero := by
  apply List.ext_getElem
  · simp [vec_length]; omega
  · intro k h1 h2
    rw [WiringCSound.vec_getElem]
    have hk : k < n.toNat := by rw [vec_length] at h1; exact h1
    have hbk : (b + UInt64.ofNat k).toNat = b.toNat + k := by
      rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
    rw [hbk, List.getElem_append]
    split
    · rename_i hl
      simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD]
      simp at hl
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    · rename_i hl
      simp at hl
      simp only [List.getElem_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl

/-- Coordinates inside the point are a slice of it. -/
theorem vec_slice (x : List F) (b n : UInt64) (h : b.toNat + n.toNat ≤ x.length) (h64 : x.length < 2 ^ 64) :
    vec x b n = (x.drop b.toNat).take n.toNat := by
  rw [vec_eq x b n (by omega)]
  simp [show n.toNat - (x.length - b.toNat) = 0 by omega]

/-! ## The inner-product prefix -/

/-- **The compiled `innerRun` from bit `k` with the specification's state at `k` ends at
`eqInnerPrefix`'s choice.** -/
theorem innerRun_eq (ab bb n count : UInt64) (hn : n.toNat < 64) :
    ∀ k : Nat, k ≤ n.toNat →
      (WordRowsC.innerRun (H := Model env) ab bb n count (UInt64.ofNat k)
        (WordRowsSpec.innerRun (vec env.x ab n) (vec env.x bb n) count.toNat k).1
        (WordRowsSpec.innerRun (vec env.x ab n) (vec env.x bb n) count.toNat k).2 : F) =
      if count.toNat = 2 ^ n.toNat then (WordRowsSpec.innerRun (vec env.x ab n) (vec env.x bb n) count.toNat n.toNat).2
      else (WordRowsSpec.innerRun (vec env.x ab n) (vec env.x bb n) count.toNat n.toNat).1 := by
  intro k hk
  induction h : n.toNat - k generalizing k with
  | zero =>
    have hkn : k = n.toNat := by omega
    subst hkn
    have hk' : ¬ UInt64.ofNat n.toNat < n := by rw [UInt64.ofNat_toNat]; exact UInt64.lt_irrefl n
    rw [WordRowsC.innerRun, dite_eq_right hk']
    have hp : (pow2 n).toNat = 2 ^ n.toNat := pow2_toNat n hn
    by_cases hc : count.toNat = 2 ^ n.toNat
    · rw [ite_eq_left_of (by rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hc, hp])), ite_eq_left_of hc]
    · rw [ite_eq_right_of_not (by rw [beq_iff_eq]; intro e; apply hc; rw [e, hp]), ite_eq_right_of_not hc]
  | succ m ih =>
    have hkn : k < n.toNat := by omega
    have hx : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
    have hlt : UInt64.ofNat k < n := UInt64.lt_iff_toNat_lt.2 (by rw [hx]; exact hkn)
    rw [WordRowsC.innerRun, dite_eq_left hlt]
    dsimp only
    have hs : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
      apply UInt64.toNat_inj.mp; rw [u_add (by rw [hx]; simp; omega), hx, u_ofNat (by omega)]; rfl
    rw [hs, ← ih (k + 1) (by omega) (by omega)]
    have ha : (vec env.x ab n).getD k zero = env.x.getD (ab + UInt64.ofNat k).toNat zero := by
      rw [getD_lt _ _ _ (by rw [vec_length]; exact hkn), WiringCSound.vec_getElem]
    have hb : (vec env.x bb n).getD k zero = env.x.getD (bb + UInt64.ofNat k).toNat zero := by
      rw [getD_lt _ _ _ (by rw [vec_length]; exact hkn), WiringCSound.vec_getElem]
    have hbit : bit count (UInt64.ofNat k) = count.toNat.testBit k := bit_eq count k (by omega)
    simp only [WordRowsSpec.innerRun, ha, hb, hbit]
    congr 1 <;> (try split) <;> rfl

theorem innerPrefix_eq (ab bb n count : UInt64) (hn : n.toNat < 64) :
    (WordRowsC.innerPrefix (H := Model env) ab bb n count : F) =
      eqInnerPrefix (vec env.x ab n) (vec env.x bb n) count.toNat := by
  have := innerRun_eq (env := env) ab bb n count hn 0 (Nat.zero_le _)
  unfold WordRowsC.innerPrefix eqInnerPrefix
  rw [vec_length]
  exact this

/-! ## The row weight -/

theorem sizeSum_mem (it : Item) : ∀ l : List Item, it ∈ l → 2 ^ it.vars ≤ sizeSum l
  | [], h => absurd h (by simp)
  | a :: l, h => by
    simp only [sizeSum]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact Nat.le_trans (sizeSum_mem it l h) (Nat.le_add_left _ _)

/-! ## A template's rows, code by code

`WordRowsCWords.decode` reads side `s` of a template's row `t` as the entries of that row and side,
code by code (`templSideAt`). A sum over the rows weighted by row and side is then the same sum
over the entries, code by code (`templ_rows_sum`): what lets the compiled code evaluate each code's
coefficient by one pass over that code's entries. -/

section templates

open Dsig.Compiler.UniformRowBlockSound (sumTo_unique)
open Dsig.Piop.Twist (sumTo sumTo_add sumTo_congr sumTo_eq_zero)

theorem sumList_zeros {α : Type} (l : List α) : sumList (l.map fun _ => (zero : F)) = zero := by
  induction l with
  | nil => rfl
  | cons a l ih => show add zero (sumList (l.map fun _ => (zero : F))) = zero; rw [ih, zero_add]

theorem sumList_sel_cons (t s : Nat) (x : Nat × Nat × Nat × Nat) (L : List (Nat × Nat × Nat × Nat))
    (f : Nat × Nat → F) :
    sumList (((x :: L).filterMap (selAt t s)).map f) =
      add (if x.2.1 = t ∧ x.2.2.1 = s then f (x.1, x.2.2.2) else zero)
        (sumList ((L.filterMap (selAt t s)).map f)) := by
  by_cases h : x.2.1 = t ∧ x.2.2.1 = s
  · have hs : selAt t s x = some (x.1, x.2.2.2) := by unfold selAt; rw [ite_eq_left_of h]
    rw [List.filterMap_cons_some hs, ite_eq_left_of h]; rfl
  · have hs : selAt t s x = none := by unfold selAt; rw [ite_eq_right_of_not h]
    rw [List.filterMap_cons_none hs, ite_eq_right_of_not h, zero_add]

/-- **A sum over rows and sides of the terms the entries give is the sum over the entries.** -/
theorem entries_sum (rT sides : List F) (f : Nat × Nat → F) (n : Nat) :
    ∀ (L : List (Nat × Nat × Nat × Nat)), (∀ x ∈ L, x.2.1 < n ∧ x.2.2.1 < 3) →
    sumTo (fun t => mul (eqVec rT t) (sumTo (fun s => mul (sideW sides s)
        (sumList ((L.filterMap (selAt t s)).map f))) 3)) n =
      sumList (L.map fun x => mul (eqVec rT x.2.1) (mul (sideW sides x.2.2.1) (f (x.1, x.2.2.2))))
  | [], _ => by
    refine sumTo_eq_zero n fun t _ => ?_
    rw [show sumTo (fun s => mul (sideW sides s) (sumList (((([] : List (Nat × Nat × Nat × Nat)).filterMap
      (selAt t s))).map f))) 3 = zero from sumTo_eq_zero 3 fun s _ => mul_zero _, mul_zero]
  | x :: L, hL => by
    have ih := entries_sum rT sides f n L fun y hy => hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨hr, hs⟩ := hL x List.mem_cons_self
    simp only [sumList_sel_cons, left_distrib]
    rw [sumTo_congr n (fun t _ => by rw [sumTo_add, left_distrib]), sumTo_add, ih, List.map_cons]
    show _ = add _ _
    congr 1
    rw [sumTo_unique _ n x.2.1 hr, sumTo_unique _ 3 x.2.2.1 hs, ite_eq_left_of (show x.2.1 = x.2.1 ∧ x.2.2.1 = x.2.2.1 from ⟨rfl, rfl⟩)]
    · intro s _ hs'
      rw [ite_eq_right_of_not (fun h => hs' h.2.symm), mul_zero]
    · intro t _ ht
      rw [sumTo_eq_zero 3 fun s _ => by rw [ite_eq_right_of_not (fun h => ht h.1.symm), mul_zero], mul_zero]

/-- The entries of a template `TemplOk` admits lie in its rows and sides. -/
theorem templOk_entries {w : UInt64 → UInt64} {nOps N a n : Nat} (h : TemplOk w nOps N a n) :
    ∀ c < N, ∀ e ∈ groupAt w a c, e.1 < n ∧ e.2.1 < 3 := by
  intro c hc e he
  simp only [groupAt, List.mem_map, List.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  have := (h.2.2.2.2.2 c hc).2.2 k hk
  exact ⟨this.1, this.2.1⟩

theorem templAt_length (w : UInt64 → UInt64) (a n N : Nat) : (templAt w a n N).length = n := by
  simp [templAt]

/-- **A template's rows weighted by row and side, read code by code.** -/
theorem templ_rows_sum (w : UInt64 → UInt64) (a n N : Nat)
    (hE : ∀ c < N, ∀ e ∈ groupAt w a c, e.1 < n ∧ e.2.1 < 3) (rT sides : List F) (f : Nat × Nat → F) :
    sumTo (fun t => mul (eqVec rT t) (rowSum sides ((templAt w a n N).getD t {}) f)) n =
      sumTo (fun c => sumList ((groupAt w a c).map fun e =>
        mul (eqVec rT e.1) (mul (sideW sides e.2.1) (f (c, e.2.2))))) N := by
  have hL : ∀ x ∈ templEntries w a N, x.2.1 < n ∧ x.2.2.1 < 3 := by
    intro x hx
    simp only [templEntries, List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨c, hc, e, he, rfl⟩ := hx
    exact hE c hc e he
  have hrow : ∀ t, t < n → rowSum sides ((templAt w a n N).getD t {}) f =
      sumTo (fun s => mul (sideW sides s) (sumList (((templEntries w a N).filterMap (selAt t s)).map f))) 3 := by
    intro t ht
    rw [show (templAt w a n N).getD t {} = templRowAt w a N t by simp [templAt, ht]]
    unfold rowSum
    exact sumTo_congr 3 fun s hs => by
      rw [show (templRowAt w a N t).side s = templSideAt w a N t s by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl]
      rfl
  have hsum : sumTo (fun t => mul (eqVec rT t) (rowSum sides ((templAt w a n N).getD t {}) f)) n =
      sumTo (fun t => mul (eqVec rT t) (sumTo (fun s => mul (sideW sides s)
        (sumList (((templEntries w a N).filterMap (selAt t s)).map f))) 3)) n :=
    sumTo_congr n fun t ht => by rw [hrow t ht]
  rw [hsum, entries_sum rT sides f n _ hL]
  simp only [templEntries, sumList_flatMap, List.map_map, Function.comp_def]
  rw [sumList_range]

end templates

section rowdot

variable (hw : WordsOk env.w) (hrv : (rowVarsOf (Model env)).toNat < 64)
include hw hrv

omit hw hrv in
/-- An item's variables are at most the row variables. -/
theorem vars_le_rowVars (k : Nat) (it : Item) (hk : k < 1 + wd env.w 3)
    (h : itemAt (decode env.w) k = some it) : it.vars ≤ (decode env.w).rowVars := by
  have hm : it ∈ (decode env.w).plan := (List.mergeSort_perm _ _).mem_iff.mpr (by
    rw [items_eq, List.mem_filterMap, decode_blocks_length]; exact ⟨k, List.mem_range.mpr hk, h⟩)
  have h1 := sizeSum_mem it _ hm
  have h2 := le_pow_ceilLog2 (sizeSum (decode env.w).plan)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by unfold WordSys.rowVars; omega)

/-- The point `τ_i ++ r_i`, each of `rowVars` coordinates. -/
def PointDot (τI rI : List F) : Prop :=
  env.x = τI ++ rI ∧ τI.length = (decode env.w).rowVars ∧ rI.length = (decode env.w).rowVars

omit hw hrv in
theorem slice (b n : UInt64) (bn nn : Nat) (hb : b.toNat = bn) (hn : n.toNat = nn) (h : bn + nn ≤ env.x.length)
    (hx : env.x.length < 2 ^ 63) : vec env.x b n = (env.x.drop bn).take nn := by
  rw [vec_slice env.x b n (by omega) (by omega), hb, hn]

omit hw hrv in
theorem ofNat_eq (x : UInt64) (n : Nat) (h : x.toNat = n) : x = UInt64.ofNat n := by
  rw [← h, UInt64.ofNat_toNat]

/-- **Item `j`'s compiled row weight is `WordSys.itemDotAt`** of the item placed at `c`. -/
theorem itemDot_eq (τI rI : List F) (hp : PointDot (env := env) τI rI) (j c : UInt64) (it : Item)
    (hj : j.toNat < 1 + wd env.w 3) (hit : itemAt (decode env.w) j.toNat = some it) :
    (itemDot (H := Model env) (rowVarsOf (Model env)) j c : F) =
      (decode env.w).itemDotAt τI rI ⟨it.kind, it.tv, it.iv, c.toNat⟩ := by
  obtain ⟨hx, hτ, hr⟩ := hp
  obtain ⟨hR, h56, -⟩ := rowVarsOf_eq hw hrv
  have hvr := vars_le_rowVars j.toNat it hj hit
  have hvi := vars_of_some hw hrv j hj it hit
  generalize hRn : (decode env.w).rowVars = R at hR hτ hr hvr
  have hxl : env.x.length = 2 * R := by rw [hx, List.length_append, hτ, hr]; omega
  have hR56 : R ≤ 56 := by rw [← hRn]; exact ceilLog2_le _ _ h56
  have hslice : ∀ (b n : UInt64) (bn nn : Nat), b.toNat = bn → n.toNat = nn → bn + nn ≤ R →
      vec env.x b n = (τI.drop bn).take nn := fun b n bn nn hb hn h => by
    rw [slice b n bn nn hb hn (by omega) (by omega), hx, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  have hslice' : ∀ (b n : UInt64) (bn nn : Nat), b.toNat = R + bn → n.toNat = nn → bn + nn ≤ R →
      vec env.x b n = (rI.drop bn).take nn := fun b n bn nn hb hn h => by
    rw [slice b n (R + bn) nn hb hn (by omega) (by omega), hx, List.drop_append, hτ]
    simp [List.drop_eq_nil_of_le (show τI.length ≤ R + bn by omega), show R + bn - R = bn by omega]
  have hv : ∀ (a b : UInt64), a.toNat = R → b.toNat ≤ R → (a - b).toNat = R - b.toNat :=
    fun a b ha hb => by rw [u_sub (by omega), ha]
  have hpl : ∀ (a b : UInt64), a.toNat = R → b.toNat ≤ R → (a + b).toNat = R + b.toNat :=
    fun a b ha hb => by rw [u_add (by omega), ha]
  have hsh : ∀ (b : UInt64), b.toNat ≤ 56 → (c >>> b).toNat = c.toNat / 2 ^ b.toNat :=
    fun b hb => u_shr c b (by omega)
  unfold itemDot itemAt at *
  by_cases h0 : j = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
    rw [UInt64.toNat_zero, ite_eq_left_of rfl] at hit
    split at hit
    · exact absurd hit (by simp)
    cases hit
    have h2 := rd_toNat (env := env) 2 2 rfl
    have htv : (clog (rd (Model env) 2)).toNat = ceilLog2 (decode env.w).flat.length := by
      rw [clog_toNat, h2, decode_flat_length]
    simp only [WordSys.itemDotAt, Placed.hi, Placed.rT, Placed.vars, Nat.add_zero, mulz_def, mul_def, eq_def]
    generalize hT : ceilLog2 (decode env.w).flat.length = tv at htv hvr
    simp only [Item.vars, Nat.add_zero] at hvr
    rw [hslice _ _ _ _ htv (hv _ _ hR (by omega)) (by omega), hslice' _ _ _ _ (hpl _ _ hR (by omega))
      (hv _ _ hR (by omega)) (by omega), hsh _ (by omega), htv,
      innerPrefix_eq _ _ _ _ (by omega), hslice _ _ 0 tv rfl htv (by omega),
      hslice' _ _ 0 tv (by rw [hR]; rfl) htv (by omega), h2, ← decode_flat_length (w := env.w)]
    simp [List.take_of_length_le, hτ, hr]
  · have hj0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    rw [ite_eq_right_of_not hj0] at hit
    rw [ite_eq_right_of_not (by simpa using h0)]
    have hb : j.toNat - 1 < wd env.w 3 := by omega
    rw [decode_block (w := env.w) _ hb] at hit
    dsimp only at hit
    split at hit
    · exact absurd hit (by simp)
    cases hit
    dsimp only
    have hrec := rec_toNat hw j h0 hj
    have hBk := hw.2.2.2.2.2 (j.toNat - 1) hb
    have hc := rd_toNat (env := env) _ _ hrec
    have ha := rd_toNat (env := env) _ _ (lin _ 4 _ 4 hrec rfl (by have := hw.2.1; have := hw.2.2.2.1; omega))
    have hn := rd_toNat (env := env) _ _ ha
    generalize rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * (j - 1) + 4)) = nU at hn ⊢
    generalize rd (Model env) (rd (Model env) 6 + 5 * (j - 1)) = cU at hc ⊢
    simp only [blockAt, templAt, List.length_map, List.length_range] at hvr ⊢
    have htv : (clog nU).toNat = ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4))) := by
      rw [clog_toNat, hn]
    have hiv : (clog cU).toNat = ceilLog2 (wd env.w (wd env.w 6 + 5 * (j.toNat - 1))) := by rw [clog_toNat, hc]
    generalize ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4))) = tv at htv hvr
    generalize ceilLog2 (wd env.w (wd env.w 6 + 5 * (j.toNat - 1))) = iv at hiv hvr
    simp only [Item.vars] at hvr
    have hvv : (clog nU + clog cU).toNat = tv + iv := by rw [u_add (by omega), htv, hiv]
    simp only [WordSys.itemDotAt, Placed.hi, Placed.rT, Placed.rK, Placed.vars, mulz_def, mul_def, eq_def]
    have hsub : (rowVarsOf (Model env) - (clog nU + clog cU)).toNat = R - (tv + iv) := by
      rw [hv _ _ hR (by rw [hvv]; omega), hvv]
    have hadd : (rowVarsOf (Model env) + (clog nU + clog cU)).toNat = R + (tv + iv) := by
      rw [hpl _ _ hR (by rw [hvv]; omega), hvv]
    have e1 := innerPrefix_eq (env := env) 0 (rowVarsOf (Model env)) (clog nU) nU (by rw [htv]; omega)
    have e2 := innerPrefix_eq (env := env) (clog nU) (rowVarsOf (Model env) + clog nU) (clog cU) cU
      (by rw [hiv]; omega)
    rw [hslice _ _ (tv + iv) (R - (tv + iv)) hvv hsub (by omega),
      hslice' _ _ (tv + iv) (R - (tv + iv)) hadd hsub (by omega), hsh _ (by rw [hvv]; omega), hvv, e1, e2,
      hslice _ _ 0 tv rfl htv (by omega), hslice' _ _ 0 tv (by rw [hR]; rfl) htv (by omega),
      hslice _ _ tv iv htv hiv (by omega), hslice' _ _ tv iv (by rw [hpl (rowVarsOf (Model env)) (clog nU) hR (by rw [htv]; omega), htv]) hiv (by omega),
      hn, hc]
    simp [List.take_of_length_le, hτ, hr, decode_block (w := env.w) _ hb, blockAt, templAt]

/-- **The compiled row weight is `WordSys.rowDot`**: at the point `τ_i ++ r_i` (each of the
decoded system's `rowVars` coordinates), `rowDotAt` extends the scratch list and its last entry is
`(decode w).rowDot τ_i r_i = Σ_{active row p} eq(τ_i, p) · eq(r_i, p)`. Who discharges the
hypotheses: `hw` the compiled `wordsOk`, `hrv` `WordRowsEval::new` (it refuses `rv ≥ 64`), `hp`
`WordRowsEval::row_dot` (it refuses slices of a length other than `rv`, which is `rowVars` by
`rowVarsOf_eq`), `ht` the scratch list the evaluation starts from (empty in the Rust). -/
theorem rowDotAt_eq (τI rI : List F) (hp : PointDot (env := env) τI rI) (t : List F) (ht : t.length < 2 ^ 62) :
    ∃ tl : List F, rowDotAt (H := Model env) t (rowVarsOf (Model env)) = t ++ tl ∧ tl.length ≤ 2 ^ 41 ∧
      (top (H := Model env) (t ++ tl) : F) = (decode env.w).rowDot τI rI := by
  unfold rowDotAt
  have h3 := hw.2.1
  obtain ⟨tl, e1, hl, e2⟩ := walkAll_eq hw hrv t
    (fun t' j c => Ops.push t' (itemDot (H := Model env) (rowVarsOf (Model env)) j c))
    ((decode env.w).itemDotAt τI rI) 1 (2 ^ 63) (by decide) (fun pre j c it hj hit => by
      refine ⟨[(itemDot (H := Model env) (rowVarsOf (Model env)) j c : F)], by simp, by simp, fun hlt => ?_⟩
      rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hlt ⊢; omega),
        itemDot_eq hw hrv τI rI hp j c it hj hit])
  refine ⟨tl, e1, by have := hw.2.1; omega, ?_⟩
  rw [e2 (by simp only [List.length_append]; omega), WordSys.rowDot_eq_items _ _ _ hp.2.1 hp.2.2]

end rowdot

end Dsig.Verifier.WordRowsCEval

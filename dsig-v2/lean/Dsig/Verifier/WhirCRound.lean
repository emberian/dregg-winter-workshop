-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCCoins
import Dsig.Verifier.WhirCSums
import Dsig.Verifier.WhirCFibers
import Dsig.Verifier.WhirCProto
import Dsig.Verifier.WhirCOpen

/-! # One round of the compiled WHIR verifier's checks

`roundCheck_model`: what `roundCheck` establishes and leaves on the scratch list, for a round
whose leaves are opened whole, in the terms of the run the data names (`Dsig.Verifier.WhirCProto`).
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)
variable (E : List F) (Wd : List UInt64)

/-- Every sum-check challenge of the opening, in order. -/
def rAllOf : List F := (List.range (nR words)).flatMap (rsOf words E)

/-- The values round `i`'s opening of `nq` whole leaves holds, as the code reads them: the proof's
base values of round `0` as elements, its extension values later. -/
def openedOf (i nq : Nat) : List F :=
  (List.range (nq * 2 ^ kN words i)).map fun j =>
    pextM W pf (if i = 0 then 6 else 5) (UInt64.ofNat i) (UInt64.ofNat j)

/-- The value the verifier computes for the `j`-th opened fiber of round `i`: `fiberVal` of its
opened values under the round's challenges, at the fiber's index `(qsOf i)[j]`. -/
def fvOf (i j : Nat) : F :=
  fiberVal (rsOf words E i)
    (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) ((qsOf words Wd i).getD j 0)))
    (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) (2 ^ (dN words i - kN words i))))
    (sl (openedOf W words pf i (qsOf words Wd i).length) (j * 2 ^ kN words i) (2 ^ kN words i))
    (if maskN words i = 1 then
      some (betaOf words E i, pextM W pf 5 (UInt64.ofNat i) (UInt64.ofNat j))
    else none)

/-- The points of round `i`'s new constraints: the next word's out-of-domain points and the points
its fibers fold to, each as the powers `(y, y^2, y^4, …)` over the variables left. -/
def ptsOf (i : Nat) : List (List F) :=
  (omegasOf words E i ++ (qsOf words Wd i).map ((paramsW W words claims pf).fiberPoint i)).map
    fun y => Whir.powPoint y (mV words - offN words (i + 1))

/-! ## The layout of the scratch lists -/

theorem rnd_sl_shift {α : Type} (a b : List α) (p n : Nat) : sl (a ++ b) (a.length + p) n = sl b p n := by
  unfold sl
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  congr 2; omega

/-- A run inside the middle one of three lists. -/
theorem rnd_sl_mid {α : Type} (a b c : List α) (p n : Nat) (h : p + n ≤ b.length) :
    sl (a ++ b ++ c) (a.length + p) n = sl b p n := by
  rw [List.append_assoc, rnd_sl_shift, sl_append_left _ _ _ _ h]

/-- An entry inside the middle one of three lists. -/
theorem rnd_getD_mid {α : Type} (a b c : List α) (p : Nat) (z : α) (h : p < b.length) :
    (a ++ b ++ c).getD (a.length + p) z = b.getD p z := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  congr 2; omega

theorem rnd_insertU_length (x : Nat) : ∀ l : List Nat, (Whir.insertU x l).length ≤ l.length + 1
  | [] => by simp [Whir.insertU]
  | y :: ys => by
    have := rnd_insertU_length x ys
    unfold Whir.insertU
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]; omega

theorem rnd_sortDedup_length : ∀ l : List Nat, (Whir.sortDedup l).length ≤ l.length
  | [] => by simp [Whir.sortDedup]
  | x :: l => by
    have h1 := rnd_sortDedup_length l
    have h2 := rnd_insertU_length x (Whir.sortDedup l)
    show (Whir.insertU x (Whir.sortDedup l)).length ≤ _
    rw [List.length_cons]; omega

omit [LawfulField F] [DecidableEq F] in
/-- A round's drawn elements lie inside the opening's. -/
theorem rnd_E_fit (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (i : Nat) (hi : i < nR words) : eb words i + coinsN words i ≤ E.length := by
  have h1 := lay_sum_mono (coinsN words) (i + 1) (nR words) hi
  rw [lay_sum_succ] at h1
  unfold eb cbN; omega

/-- A round's drawn words lie inside the opening's. -/
theorem rnd_W_fit (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (i : Nat) (hi : i < nR words) : wbN words 0 i + (grindsN words + tN words i) ≤ Wd.length := by
  have h1 := lay_sum_mono (fun j => grindsN words + tN words j) (i + 1) (nR words) hi
  rw [lay_sum_succ] at h1
  unfold wbN; omega

theorem rnd_cbN (c i : Nat) : cbN words c i = c + eb words i := by unfold eb cbN; omega

theorem rnd_wbN (c i : Nat) : wbN words c i = c + wbN words 0 i := by unfold wbN; omega

theorem rnd_rAll_length : (rAllOf words E).length = offN words (nR words) := by
  unfold rAllOf offN
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [rsOf]

theorem rnd_fin_length : (finOf W words pf).length = fD words := by simp [finOf]

theorem rnd_zero_iff (i : UInt64) : i = 0 ↔ i.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl

/-- The last entry but one of a token with room whose list ends in `a`, `b` is `a`. -/
theorem rnd_top_two (t : Tok F Dg S) (l : List F) (a b : F) (hs : t.s = l ++ [a, b]) (hcap : t.s.length < cap) :
    toF (top (H := V W words claims pf) t 2) = a := by
  have hc : cap < 2 ^ 33 := by decide
  have h2n : (2 : UInt64).toNat = 2 := rfl
  have hlen : t.s.length = l.length + 2 := by rw [hs]; simp
  have h1 : (UInt64.ofNat t.s.length).toNat = t.s.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have h2 : (UInt64.ofNat t.s.length - 2).toNat = l.length := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1, h2n]; omega)), h1, h2n]
    omega
  show getM t (UInt64.ofNat t.s.length - 2) = a
  unfold getM
  rw [h2, hs]
  simp [List.getD_eq_getElem?_getD]

/-! ## The claim after the sum-check and mask steps -/

/-- The claim `roundCheck` computes from `s0`. -/
def rnd_sig (i cb : UInt64) (t : Tok F Dg S) (s0 : V W words claims pf) : V W words claims pf :=
  let sigma := forN (fun j s =>
    quad s (Ops.pext (H := V W words claims pf) 2 i (2 * j)) (Ops.pext (H := V W words claims pf) 2 i (2 * j + 1))
      (Ops.get (H := V W words claims pf) t (cb + j))) 0 (kOf (V W words claims pf) i) s0
  if maskOf (V W words claims pf) i == 1 then
    Ops.add sigma (Ops.mul (Ops.get (H := V W words claims pf) t (cb + kOf (V W words claims pf) i))
      (Ops.pext (H := V W words claims pf) 3 i 0))
  else sigma

theorem rnd_sig_model (i cb : UInt64) (t : Tok F Dg S) (σ : V W words claims pf) (p : Nat) (hi : i.toNat ≤ 54)
    (hk : kN words i.toNat ≤ 16) (hcb : cb.toNat = p + eb words i.toNat) (hb : cb.toNat < 2 ^ 34)
    (hg : ∀ j, j < kN words i.toNat + maskN words i.toNat →
      t.s.getD (p + (eb words i.toNat + j)) zero = E.getD (eb words i.toNat + j) zero) :
    toF (rnd_sig W words claims pf i cb t σ) = sigmaAfter W words pf E i.toNat (toF σ) := by
  have hkn := kOf_nat W words claims pf i hi
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hfold : toF (forN (fun j s =>
      quad s (Ops.pext (H := V W words claims pf) 2 i (2 * j)) (Ops.pext (H := V W words claims pf) 2 i (2 * j + 1))
        (Ops.get (H := V W words claims pf) t (cb + j))) 0 (kOf (V W words claims pf) i) σ)
      = (scSteps W words pf E i.toNat).foldl (fun s p => Whir.quadStep s p.1 p.2.1 p.2.2) (toF σ) := by
    rw [forN_nat _ (fun j (s : V W words claims pf) => (Whir.quadStep (toF s) (scMsg W pf i.toNat j).1
      (scMsg W pf i.toNat j).2 (E.getD (eb words i.toNat + j) zero) : F)) 0 _ _ (by rw [h0]; omega)]
    · rw [h0, hkn, scSteps, List.foldl_map, List.range_eq_range']
      rfl
    · intro j _ hj s
      rw [h0, hkn] at hj
      have h2 : (2 * j).toNat = 2 * j.toNat := toNat_two_mul _ (by omega)
      have e1 : UInt64.ofNat (2 * j.toNat) = 2 * j := by rw [← h2, fib_ofNat_toNat]
      have e2 : UInt64.ofNat (2 * j.toNat + 1) = 2 * j + 1 := by
        rw [UInt64.ofNat_add, e1, UInt64.ofNat_one]
      have e3 : getM t (cb + j) = E.getD (eb words i.toNat + j.toNat) zero := by
        unfold getM
        rw [toNat_add_lt _ _ (by omega), hcb, Nat.add_assoc]
        exact hg _ (by omega)
      show Whir.quadStep (toF s) (pextM W pf 2 i (2 * j)) (pextM W pf 2 i (2 * j + 1)) (getM t (cb + j)) = _
      rw [e3]
      unfold scMsg
      rw [e1, e2, fib_ofNat_toNat]
  unfold rnd_sig sigmaAfter
  dsimp only
  generalize forN _ 0 (kOf (V W words claims pf) i) σ = v at *
  rw [← hfold]
  by_cases hm : maskN words i.toNat = 1
  · rw [ite_eq_left ((fib_mask W words claims pf i).2 hm), ite_eq_left hm]
    have e3 : getM t (cb + kOf (V W words claims pf) i) = betaOf words E i.toNat := by
      have hm1 := lay_mask_le words i.toNat
      unfold getM betaOf
      rw [toNat_add_lt _ _ (by omega), hkn, hcb, Nat.add_assoc]
      exact hg _ (by omega)
    show add _ (mul (getM t (cb + kOf (V W words claims pf) i)) (pextM W pf 3 i 0)) = _
    rw [e3]
    unfold maskMsg
    rw [fib_ofNat_toNat]
    rfl
  · rw [ite_eq_right (mt (fib_mask W words claims pf i).1 hm), ite_eq_right hm]

/-! ## The proof-of-work word and the fiber indices -/

theorem rnd_pw (i : Nat) (x : UInt64) (hx : grindsN words = 1 → x = Wd.getD (wbN words 0 i) 0)
    (hg : ¬ ((words.getD 7 0 != 0 && x &&& (((1 : UInt64) <<< words.getD 7 0) - 1) != 0) = true)) :
    pwOf words Wd i = 0 := by
  unfold pwOf grN wd
  rw [fib_ofNat_toNat]
  by_cases h : words.getD 7 0 = 0
  · have hg0 : grindsN words = 0 := ite_eq_left h
    rw [hg0]; rfl
  · have hg1 : grindsN words = 1 := ite_eq_right h
    rw [ite_eq_left hg1, ← hx hg1]
    have h1 : (words.getD 7 0 != 0) = true := bne_iff_ne.2 h
    rw [h1, Bool.true_and, bne_iff_ne] at hg
    have h2 := Decidable.not_not.1 hg
    rw [h2]; rfl

/-- **The fiber indices.** What the sort of the round's drawn words and the removal of repeats
leave, when they end live: the round's `qsOf`, last on the word list. -/
theorem rnd_queries (hw : wordsOk (V W words claims pf) = true) (i wb : UInt64) (t t1 t2 : Tok F Dg S)
    (wpre ys : List UInt64)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hws : t.ws = wpre ++ Wd ++ ys) (hwcap : t.ws.length < cap) (hi : i.toNat < nR words)
    (hwb : wb.toNat = wpre.length + wbN words 0 i.toNat)
    (ht1 : t1 = queriesC (H := V W words claims pf) i (wb + grinds (V W words claims pf)) t)
    (ht2 : t2 = dedupGo (H := V W words claims pf) t1
      (Ops.lenW (H := V W words claims pf) t1 - tOf (V W words claims pf) i) (tOf (V W words claims pf) i) t1)
    (hl : t2.err = 0) :
    t2.s = t.s ∧ (∃ ys2, t2.ws = t.ws ++ ys2) ∧ t2.ws.length < cap
      ∧ (t.ds.length = t.ws.length → t2.ds.length = t2.ws.length)
      ∧ (Ops.lenW (H := V W words claims pf) t1).toNat
          + (Ops.lenW (H := V W words claims pf) t2 - Ops.lenW (H := V W words claims pf) t1).toNat = t2.ws.length
      ∧ (Ops.lenW (H := V W words claims pf) t2 - Ops.lenW (H := V W words claims pf) t1).toNat
          = (qsOf words Wd i.toNat).length
      ∧ (qsOf words Wd i.toNat).length ≤ 1048575
      ∧ ∀ j, j < (qsOf words Wd i.toNat).length →
          (t2.ws.getD ((Ops.lenW (H := V W words claims pf) t1).toNat + j) 0).toNat
            = (qsOf words Wd i.toNat).getD j 0 := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  have ht := (hk _ hi).2.2.2.1
  have hfit := rnd_W_fit words Wd hWd _ hi
  have htn := tOf_nat W words claims pf i (by omega)
  have hgn := grinds_nat W words claims pf
  have hlen : t.ws.length = wpre.length + Wd.length + ys.length := by
    rw [hws]; simp only [List.length_append]
  have hraw : (wb + grinds (V W words claims pf)).toNat = wpre.length + wbN words 0 i.toNat + grindsN words := by
    rw [toNat_add_lt _ _ (by omega), hwb, hgn]
  rw [queriesC_eq] at ht1
  subst ht1
  subst ht2
  obtain ⟨p1, R, zp, zr, h1, h2, hR⟩ := queries_model W words claims pf _ _ _ t (by omega) hl
  have hRq : R.map (·.toNat) = qsOf words Wd i.toNat := by
    rw [hR]
    unfold qsOf rawQs
    rw [htn]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.1 hj
    have hd : dOf (V W words claims pf) i = UInt64.ofNat (dN words i.toNat) := by
      rw [← dOf_nat W words claims pf i (by omega), fib_ofNat_toNat]
    have hkk : kOf (V W words claims pf) i = UInt64.ofNat (kN words i.toNat) := by
      rw [← kOf_nat W words claims pf i (by omega), fib_ofNat_toNat]
    rw [hraw, hws, show wpre.length + wbN words 0 i.toNat + grindsN words + j
      = wpre.length + (wbN words 0 i.toNat + grindsN words + j) by omega,
      rnd_getD_mid _ _ _ _ _ (by omega), hd, hkk]
    rfl
  generalize queriesTok W words claims pf (tOf (V W words claims pf) i)
    (((1 : UInt64) <<< (dOf (V W words claims pf) i - kOf (V W words claims pf) i)) - 1)
    (wb + grinds (V W words claims pf)) t = t1 at *
  generalize dedupGo (H := V W words claims pf) t1 _ _ t1 = t2 at *
  have hL : R.length = (qsOf words Wd i.toNat).length := by rw [← hRq, List.length_map]
  have hQ : (qsOf words Wd i.toNat).length ≤ tN words i.toNat := by
    refine Nat.le_trans (rnd_sortDedup_length _) ?_
    simp [rawQs]
  have c1 : t1.ws.length < cap := by
    rcases h1.cap with h | h
    · exact h
    · rw [h1.ws, h]; simpa using hwcap
  have c2 : t2.ws.length < cap := by
    rcases h2.cap with h | h
    · exact h
    · rw [h2.ws, h]; simpa using c1
  have l2 : t2.ws.length = t1.ws.length + R.length := by rw [h2.ws]; simp
  have n1 : (Ops.lenW (H := V W words claims pf) t1).toNat = t1.ws.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have n2 : (Ops.lenW (H := V W words claims pf) t2).toNat = t2.ws.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have n3 : (Ops.lenW (H := V W words claims pf) t2 - Ops.lenW (H := V W words claims pf) t1).toNat = R.length := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), n1, n2]; omega
  refine ⟨h2.s.trans h1.s, ⟨p1 ++ R, by rw [h2.ws, h1.ws, List.append_assoc]⟩, c2,
    fun hd => h2.dsLen (h1.dsLen hd), by omega, by omega, by omega,
    fun j hj => ?_⟩
  have e : t2.ws.getD (t1.ws.length + j) 0 = R.getD j 0 := by
    have := rnd_getD_mid t1.ws R [] j 0 (by omega)
    rwa [List.append_nil, ← h2.ws] at this
  rw [n1, e, ← hRq, getD_lt _ _ _ (by omega), getD_lt _ _ _ (by rw [List.length_map]; omega), List.getElem_map]

/-! ## The opening -/

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
/-- Push every value of a successful callback in order. Each individual push, including
the last, was within capacity. -/
theorem callback_pushes (vs : List F) (t : Tok F Dg S) (hl : (vs.foldl pushM t).err = 0) :
    Pushed t (vs.foldl pushM t) vs ∧ t.err = 0 ∧ (vs ≠ [] → t.s.length + vs.length < cap) := by
  induction vs generalizing t with
  | nil => exact ⟨Pushed.refl _, hl, fun h => absurd rfl h⟩
  | cons v vs ih =>
    rw [List.foldl_cons] at hl ⊢
    obtain ⟨hp, hlp, hcap⟩ := ih (pushM t v) hl
    obtain ⟨hp1, h0, hc1⟩ := pushM_pushed hlp
    refine ⟨hp1.trans hp, h0, fun _ => ?_⟩
    have hlen : (pushM t v).s.length = t.s.length + 1 := by rw [hp1.s]; simp
    rw [List.length_cons]
    by_cases hn : vs = []
    · rw [hn, List.length_nil]; omega
    · have := hcap hn; omega

/-- On the caller branch, success requires an actual successful invocation with the right
length, and exactly its returned values are appended. No other token field changes. -/
theorem rnd_open_custom (i cb qb nq : UInt64) (t : Tok F Dg S)
    (h : custom (V W words claims pf) i = true)
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    t.err = 0 ∧ qb.toNat + nq.toNat ≤ t.ws.length ∧
      cb.toNat + (words.getD 9 0).toNat + (if words.getD 1 0 = 1 then 1 else 0) ≤ t.s.length ∧
      ∃ vs, invokeRound0 W words t qb nq cb = .ok vs ∧ vs.length = nq.toNat ∧
        Pushed t (openCheck (H := V W words claims pf) i cb qb nq t) vs ∧
        (vs ≠ [] → t.s.length + vs.length < cap) := by
  unfold openCheck at hl ⊢
  rw [ite_eq_left h] at hl ⊢
  change (round0M W words t qb nq cb).err = 0 at hl
  change _ ∧ _ ∧ _ ∧ ∃ vs, _ ∧ _ ∧ Pushed t (round0M W words t qb nq cb) vs ∧ _
  unfold round0M at hl ⊢
  split at hl
  case isFalse h0 => exact absurd hl h0
  case isTrue h0 =>
    rw [ite_eq_left h0]
    by_cases hb : qb.toNat + nq.toNat ≤ t.ws.length ∧
        cb.toNat + (words.getD 9 0).toNat + (if words.getD 1 0 = 1 then 1 else 0) ≤ t.s.length
    · rw [ite_eq_left hb] at hl ⊢
      cases hc : invokeRound0 W words t qb nq cb with
      | error c =>
        rw [hc] at hl
        exact absurd hl (failM_dead _ _)
      | ok vs =>
        rw [hc] at hl
        dsimp only at hl ⊢
        split at hl
        case isFalse => exact absurd hl (failM_dead _ _)
        case isTrue hn =>
          rw [ite_eq_left hn]
          obtain ⟨hp, _, hcap⟩ := callback_pushes vs t hl
          exact ⟨h0, hb.1, hb.2, vs, rfl, hn, hp, hcap⟩
    · rw [ite_eq_right hb] at hl
      exact absurd hl (failM_dead _ _)

/-- A one-query callback can return a live token, including in hiding mode. The result
depends on the exact arguments at nonzero offsets. Dropping the single fold is refused. -/
#tooth custom_open_live_and_short : ∀ (tr : S) (r β v : F),
    let w : List UInt64 := [1, 1, 1, 0, 1, 0, 1, 0, 4, 1, 3, 1, 0]
    let t : Tok F Dg S := ⟨tr, [], [v, r, β], [9, 3], [W.noDg, W.noDg], 0⟩
    let ok := { W with round0 := fun qs rs b =>
      if qs = [3] ∧ rs = [r] ∧ b = some β then .ok [v] else .error eShape }
    let short := { W with round0 := fun _ _ _ => .ok [] }
    openCheck (H := V ok w claims pf) 0 1 1 1 t = { t with s := [v, r, β, v] } ∧
    (openCheck (H := V short w claims pf) 0 1 1 1 t).err ≠ 0 := by
  intro tr r β v w t ok short
  have h : custom (V ok w claims pf) 0 = true := by
    change ((0 : UInt64) == 0 && (4 : UInt64) &&& 4 == 4) = true
    decide +kernel
  have h' : custom (V short w claims pf) 0 = true := h
  unfold openCheck
  rw [ite_eq_left h, ite_eq_left h']
  change round0M ok w t 1 1 1 = _ ∧ (round0M short w t 1 1 1).err ≠ 0
  have hc : invokeRound0 ok w t 1 1 1 = .ok [v] := by
    change (if ([3] : List Nat) = [3] ∧ [r] = [r] ∧ some β = some β then
      Except.ok [v] else .error eShape) = _
    exact ite_eq_left ⟨rfl, rfl, rfl⟩
  unfold round0M
  rw [hc]
  exact ⟨rfl, show (2 : UInt64) ≠ 0 from by decide⟩

/-- An opening that ends live started live. -/
theorem rnd_open_live (i cb qb nq : UInt64) (t : Tok F Dg S)
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) : t.err = 0 := by
  by_cases h : custom (V W words claims pf) i = true
  · exact (rnd_open_custom W words claims pf i cb qb nq t h hl).1
  unfold openCheck at hl
  rw [ite_eq_right h] at hl
  split at hl
  · obtain ⟨ys2, zs2, h3⟩ := rootCheck_frame W words claims pf _ _ _ _ _ hl
    exact forN_live _ (fun _ _ h => (pushM_live h).1) _ _ _
      (forN_live _ (fun _ _ h => (pushDM_live h).1) _ _ _ h3.live)
  · exact absurd hl (failM_dead _ _)

/-- An opening that ends live on a token with room for words ends with room for words. -/
theorem rnd_open_cap (i cb qb nq : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false)
    (hc : t.ws.length < cap) (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    (openCheck (H := V W words claims pf) i cb qb nq t).ws.length < cap := by
  unfold openCheck at hl ⊢
  rw [hnc] at hl ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
  by_cases hs : openShapeOk (V W words claims pf) i nq = true
  · rw [ite_eq_left hs] at hl ⊢
    obtain ⟨ys2, zs2, h3⟩ := rootCheck_frame W words claims pf _ _ _ _ _ hl
    obtain ⟨ys1, zs1, h2⟩ := fib_forN_pushD
      (fun j t' => Ops.getW (H := V W words claims pf) t' (qb + j)) _ _ (fun _ _ => rfl) _ _ _ h3.live
    obtain ⟨h1, _⟩ := forN_pushed (fun j => pextM W pf (if i == 0 then 6 else 5) i j) _
      (fun _ _ => rfl) _ _ _ h2.live
    have h23 := h2.trans h3
    rcases h23.cap with h | h
    · exact h
    · rw [h23.ws, h, List.append_nil]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.length h1.ws)) hc
  · rw [ite_eq_right hs] at hl
    exact absurd hl (failM_dead _ _)

/-- A built-in opening appends the raw values and preserves the old word and digest lists. -/
theorem rnd_open (i cb qb nq : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false)
    (hi : i.toNat ≤ 54) (hk : kN words i.toNat ≤ 16)
    (hnq : nq.toNat ≤ 1048575) (hqb : qb.toNat + nq.toNat ≤ t.ws.length) (hc : t.ws.length < cap)
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    (openCheck (H := V W words claims pf) i cb qb nq t).s = t.s ++ openedOf W words pf i.toNat nq.toNat
      ∧ (∃ ys zs, (openCheck (H := V W words claims pf) i cb qb nq t).ws = t.ws ++ ys
          ∧ (openCheck (H := V W words claims pf) i cb qb nq t).ds = t.ds ++ zs ∧ ys.length = zs.length)
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).ws.length < cap := by
  obtain ⟨_, _, hs, ⟨ys, zs, hws, hds, hyz⟩, _, _⟩ :=
    openCheck_model W words claims pf i cb qb nq t hnc hi hk hnq hqb hl
  refine ⟨?_, ⟨ys, zs, hws, hds, hyz⟩, rnd_open_cap W words claims pf i cb qb nq t hnc hc hl⟩
  rw [hs]
  unfold openedOf
  rw [fib_ofNat_toNat]
  simp only [rnd_zero_iff i]

/-- The callback on the round's replayed inputs. Only round zero can select this branch. -/
def callbackOf (i : Nat) : Except UInt64 (List F) :=
  W.round0 (qsOf words Wd i) (rsOf words E i)
    (if maskN words i = 1 then some (betaOf words E i) else none)

/-- A successful invocation on precisely these queries and coins. -/
def CallbackSeen (i : Nat) : Prop :=
  ∃ vs, callbackOf W words E Wd i = .ok vs ∧ vs.length = (qsOf words Wd i).length

/-- The word opening checks either produced the caller's folded values on the replay coins
or authenticated the ordinary leaf hashes against the root. -/
def OpenEvidence (i : Nat) : Prop :=
  if custom (V W words claims pf) (UInt64.ofNat i) then CallbackSeen W words E Wd i
  else OpenBindsAt W words pf (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0) (qsOf words Wd i).length

def returnedFolds (i : Nat) : List F :=
  match callbackOf W words E Wd i with
  | .ok vs => vs
  | .error _ => []

def storedOpening (i : UInt64) : List F :=
  if custom (V W words claims pf) i then returnedFolds W words E Wd i.toNat
  else openedOf W words pf i.toNat (qsOf words Wd i.toNat).length

def checkedFiber (i j : Nat) : F :=
  if custom (V W words claims pf) (UInt64.ofNat i) then (returnedFolds W words E Wd i).getD j zero
  else fvOf W words claims pf E Wd i j

/-- Read the sum-check coins and optional beta from the replay in the actual token.
The query slice is exactly the sorted, deduplicated list. -/
theorem callback_replay (i cb qb nq : UInt64) (t : Tok F Dg S) (pre rest : List F)
    (hc : custom (V W words claims pf) i = true)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : t.s = pre ++ E ++ rest) (hi : i.toNat < nR words)
    (hcb : cb.toNat = pre.length + eb words i.toNat)
    (hnq : nq.toNat = (qsOf words Wd i.toNat).length)
    (hq : ∀ j, j < (qsOf words Wd i.toNat).length →
      (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0) :
    invokeRound0 W words t qb nq cb = callbackOf W words E Wd i.toNat := by
  have hi0 : i = 0 := by
    simp only [custom, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  subst i
  simp only [show (0 : UInt64).toNat = 0 from rfl] at hi hnq hq hcb ⊢
  have hfit := rnd_E_fit words E hE _ hi
  unfold coinsN at hfit
  have hmap : ((List.range nq.toNat).map fun j => (t.ws.getD (qb.toNat + j) 0).toNat) = qsOf words Wd 0 := by
    apply List.ext_getElem
    · simpa using hnq
    · intro j _ hj
      simp only [List.getElem_map, List.getElem_range]
      rw [hq j hj, getD_lt _ _ _ hj]
  have hmask : words.getD 1 0 = 1 ↔ maskN words 0 = 1 := by
    simp [maskN]
  unfold invokeRound0 callbackOf
  dsimp only
  rw [hmap, show (words.getD 9 0).toNat = kN words 0 from rfl, hcb, hs]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [Nat.add_assoc, rnd_getD_mid _ _ _ _ _ (by omega)]
  · by_cases hm : words.getD 1 0 = 1
    · have hm' := hmask.mp hm
      rw [ite_eq_left hm, ite_eq_left hm', Nat.add_assoc, rnd_getD_mid _ _ _ _ _ (by omega)]
      rfl
    · rw [ite_eq_right hm, ite_eq_right (mt hmask.mpr hm)]

/-- The opening's exact storage footprint and the caller result on the replayed inputs. -/
theorem rnd_stored (i cb qb nq : UInt64) (t : Tok F Dg S) (pre rest : List F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : t.s = pre ++ E ++ rest) (hi : i.toNat < nR words)
    (hcb : cb.toNat = pre.length + eb words i.toNat)
    (hi54 : i.toNat ≤ 54) (hk : kN words i.toNat ≤ 16)
    (hnq : nq.toNat = (qsOf words Wd i.toNat).length) (hq5 : (qsOf words Wd i.toNat).length ≤ 1048575)
    (hq : ∀ j, j < (qsOf words Wd i.toNat).length →
      (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0)
    (hqb : qb.toNat + nq.toNat ≤ t.ws.length) (hc : t.ws.length < cap)
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    (custom (V W words claims pf) i = true → CallbackSeen W words E Wd i.toNat)
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).s = t.s ++ storedOpening W words claims pf E Wd i
      ∧ (storedOpening W words claims pf E Wd i).length =
          (qsOf words Wd i.toNat).length * fiberWidth W words claims pf i
      ∧ (∃ ys zs, (openCheck (H := V W words claims pf) i cb qb nq t).ws = t.ws ++ ys
          ∧ (openCheck (H := V W words claims pf) i cb qb nq t).ds = t.ds ++ zs ∧ ys.length = zs.length)
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).ws.length < cap := by
  unfold storedOpening fiberWidth
  by_cases h : custom (V W words claims pf) i = true
  · obtain ⟨_, _, _, vs, hv, hvn, hp, _⟩ := rnd_open_custom W words claims pf i cb qb nq t h hl
    rw [callback_replay W words claims pf E Wd i cb qb nq t pre rest h hE hs hi hcb hnq hq] at hv
    rw [ite_eq_left h, ite_eq_left h, Nat.mul_one, returnedFolds, hv]
    refine ⟨fun _ => ⟨vs, hv, hvn.trans hnq⟩, hp.s, hvn.trans hnq, ⟨[], [], ?_, ?_, rfl⟩, ?_⟩
    · rw [hp.ws, List.append_nil]
    · rw [hp.ds, List.append_nil]
    · rw [hp.ws]; exact hc
  · obtain ⟨hs3, hf⟩ := rnd_open W words claims pf i cb qb nq t (by simpa using h) hi54 hk (by omega) hqb hc hl
    rw [ite_eq_right h, ite_eq_right h, ← hnq]
    exact ⟨fun h' => absurd h' h, hs3, by simp [openedOf], hf⟩

theorem rnd_genF (i : UInt64) (hi : i.toNat ≤ 54) :
    genF W words claims pf i = genN W words claims pf (dN words i.toNat) := by
  unfold genF genN
  rw [← dOf_nat W words claims pf i hi, fib_ofNat_toNat]

/-- The point of a fiber is the protocol's. -/
theorem rnd_fiberPt (hW : EmbHom W) (hw : wordsOk (V W words claims pf) = true) (i q : UInt64)
    (hi : i.toNat < nR words) :
    toF (fiberPt (H := V W words claims pf) i q) = (paramsW W words claims pf).fiberPoint i.toNat q.toNat := by
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨_, k2, k3, _, _⟩ := hk _ hi
  rw [fiberPt_model W words claims pf hW i q (by omega) k2 k3, rnd_genF W words claims pf i (by omega)]
  unfold Whir.Params.fiberPoint
  rw [paramsW_rd W words claims pf _ hi]

/-- **The value of an opened fiber** on a list that holds the opening's drawn elements after `pre`
and the opened values after `s`. -/
theorem rnd_fv (hw : wordsOk (V W words claims pf) = true) (i q : UInt64) (j : Nat) (pre rest s : List F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : s = pre ++ E ++ rest) (hi : i.toNat < nR words) (hj : j < (qsOf words Wd i.toNat).length)
    (hq : q.toNat = (qsOf words Wd i.toNat).getD j 0) :
    fiberValAt W words claims pf (s ++ openedOf W words pf i.toNat (qsOf words Wd i.toNat).length) i
        (pre.length + eb words i.toNat) s.length j q
      = fvOf W words claims pf E Wd i.toNat j := by
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, _, _⟩ := wordsOk_nat W words claims pf hw
  have hfit := rnd_E_fit words E hE _ hi
  have hfit' : eb words i.toNat + (kN words i.toNat + maskN words i.toNat) ≤ E.length := by
    unfold coinsN at hfit; omega
  have hO : (openedOf W words pf i.toNat (qsOf words Wd i.toNat).length).length
      = (qsOf words Wd i.toNat).length * 2 ^ kN words i.toNat := by simp [openedOf]
  have hj2 := Nat.mul_le_mul_right (2 ^ kN words i.toNat) (show j + 1 ≤ (qsOf words Wd i.toNat).length from hj)
  rw [Nat.add_mul, Nat.one_mul] at hj2
  unfold fiberValAt fvOf
  rw [rnd_sl_shift, rnd_genF W words claims pf i (by omega), hq, hs, List.append_assoc (pre ++ E),
    rnd_sl_mid _ _ _ _ _ (by omega), fib_ofNat_toNat]
  have e1 : rsOf words E i.toNat = sl E (eb words i.toNat) (kN words i.toNat) :=
    lay_map_getD_sl _ _ _ _ (by omega)
  rw [e1]
  by_cases hm : maskN words i.toNat = 1
  · rw [ite_eq_left hm, ite_eq_left hm, Nat.add_assoc, rnd_getD_mid _ _ _ _ _ (by omega)]
    rfl
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- A fiber read after either opening branch is exactly its value on the replay. -/
theorem rnd_read (hw : wordsOk (V W words claims pf) = true) (i q : UInt64) (j : Nat) (pre rest s : List F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : s = pre ++ E ++ rest) (hi : i.toNat < nR words) (hj : j < (qsOf words Wd i.toNat).length)
    (hq : q.toNat = (qsOf words Wd i.toNat).getD j 0) :
    readFiber W words claims pf (s ++ storedOpening W words claims pf E Wd i) i
        (pre.length + eb words i.toNat) s.length j q
      = checkedFiber W words claims pf E Wd i.toNat j := by
  unfold readFiber storedOpening checkedFiber
  rw [fib_ofNat_toNat]
  by_cases h : custom (V W words claims pf) i = true
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  · simp only [h]
    exact rnd_fv W words claims pf E Wd hw i q j pre rest s hE hs hi hj hq

/-! ## The rounds before the last -/

/-- A branch on a refused token, when it ends live, went on from a live one. -/
theorem rnd_dead (t u : Tok F Dg S)
    (hl : (if dead (H := V W words claims pf) t then t else u).err = 0) :
    t.err = 0 ∧ (if dead (H := V W words claims pf) t then t else u) = u := by
  by_cases h : dead (H := V W words claims pf) t = true
  · rw [ite_eq_left h] at hl
    have h1 : (t.err != 0) = true := h
    rw [hl] at h1
    exact absurd h1 (by decide)
  · have h1 : ¬ (t.err != 0) = true := h
    exact ⟨by simpa using h1, ite_eq_right h⟩

/-- `shiftTerms`, when it ends live, started with room. -/
theorem rnd_shift_cap (ra fb i cb qb nq ob off : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S)
    (hl : (shiftTerms (H := V W words claims pf) ra fb i cb qb nq ob off sigma wacc t).err = 0) :
    t.s.length < cap := by
  unfold shiftTerms at hl
  dsimp only at hl
  have hlv2 := forN_live _ (fun _ _ h => sums_fiberValue_live W words claims pf _ _ _ _ _ _
    (pushPow_pushed W words claims pf _ _ _
      (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ h)).1).2) _ _ _ hl
  have hlv1 := forN_live _ (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _ _ hlv2
  have := (pushM_live (pushM_live (pushM_live hlv1).1).1).2.1
  omega

/-- `shiftTerms`, when it ends live, ends with room. -/
theorem rnd_shift_cap' (ra fb i cb qb nq ob off : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S)
    (hl : (shiftTerms (H := V W words claims pf) ra fb i cb qb nq ob off sigma wacc t).err = 0) :
    (shiftTerms (H := V W words claims pf) ra fb i cb qb nq ob off sigma wacc t).s.length < cap := by
  unfold shiftTerms at hl ⊢
  dsimp only at hl ⊢
  refine sums_forN (fun _ t' => t'.s.length < cap) _ (fun _ _ h => sums_fiberValue_live W words claims pf _ _ _ _ _ _
    (pushPow_pushed W words claims pf _ _ _
      (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ h)).1).2) _ _
    (fun h2 => ?_) (fun _ _ _ _ h => (pushM_pushed h).2.2) hl
  exact sums_forN (fun _ t' => t'.s.length < cap) _
    (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _
    (fun h1 => (pushM_pushed h1).2.2) (fun _ _ _ _ h => (pushM_pushed h).2.2) h2

theorem rnd_map_getD {α β : Type} (f : α → β) (l : List α) (z : α) :
    (List.range l.length).map (fun j => f (l.getD j z)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, getD_lt _ _ _ (by simpa using h2)]

/-- **A round before the last, from its fiber indices on**: when the opening and the shift
constraints end live, the claim and the weights' sum have the round's new constraints added. -/
theorem rnd_next (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true)
    (ra fb i cb qb nq : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S) (pre rest : List F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ rest)
    (hcb : cb.toNat = pre.length + eb words i.toNat)
    (hra : ra.toNat = pre.length + E.length)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (hi : i.toNat + 1 < nR words)
    (hqb : qb.toNat + nq.toNat = t.ws.length) (hwc : t.ws.length < cap)
    (hnq : nq.toNat = (qsOf words Wd i.toNat).length) (hq5 : (qsOf words Wd i.toNat).length ≤ 1048575)
    (hq : ∀ j, j < (qsOf words Wd i.toNat).length →
      (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0)
    (hlo : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0)
    (hl : (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
      (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).err = 0) :
    ∃ (xs2 : List F) (ys2 : List UInt64),
      (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).s
        = t.s ++ xs2 ++ [
          add (toF sigma) (Whir.combine (gammaOf words E i.toNat) (gammaOf words E i.toNat)
            (oodAnsOf W words pf i.toNat
              ++ (List.range (qsOf words Wd i.toNat).length).map (checkedFiber W words claims pf E Wd i.toNat))),
          add (toF wacc) (Whir.wsum (fV words)
            (Whir.mkTerms (gammaOf words E i.toNat) (gammaOf words E i.toNat) (offN words (i.toNat + 1))
              (ptsOf W words claims pf E Wd i.toNat))
            (rAllOf words E) (finOf W words pf))]
      ∧ (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).ws
        = t.ws ++ ys2
      ∧ (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).ws.length < cap
      ∧ (t.ds.length = t.ws.length →
        (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
          (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).ds.length
        = (shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
          (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)).ws.length) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨_, hr, _, hm64, _, _, _, _, _, _, hk, hsum⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, k2, k3, _, _⟩ := hk i.toNat (by omega)
  have hi54 : i.toNat ≤ 54 := by omega
  obtain ⟨_, hs3, hOl, ⟨ys, zs3, hws3, hds3, hyz3⟩, hwc3⟩ :=
    rnd_stored W words claims pf E Wd i cb qb nq t pre (rAllOf words E ++ finOf W words pf ++ rest)
      hE (by rw [hs]; simp only [List.append_assoc]) (by omega) hcb hi54 k1 hnq hq5 hq (by omega) hwc hlo
  have hcap3 := rnd_shift_cap W words claims pf _ _ _ _ _ _ _ _ _ _ _ hl
  generalize openCheck (H := V W words claims pf) i cb qb nq t = t3 at *
  have hls : t.s.length ≤ t3.s.length := by rw [hs3, List.length_append]; omega
  have hob : (Ops.len (H := V W words claims pf) t).toNat = t.s.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  generalize Ops.len (H := V W words claims pf) t = ob at *
  have hfit := rnd_E_fit words E hE i.toNat (by omega)
  unfold coinsN at hfit
  rw [ite_eq_left hi] at hfit
  have hRl := rnd_rAll_length words E
  have hFl := rnd_fin_length W words pf
  have hlen : t.s.length = pre.length + E.length + (rAllOf words E).length + (finOf W words pf).length + rest.length := by
    rw [hs]; simp only [List.length_append]
  have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
  have hoff := offOf_nat W words claims pf hw (i + 1) (by omega)
  rw [hi1] at hoff
  have hmono : offN words (i.toNat + 1) ≤ offN words (nR words) := lay_sum_mono (kN words) _ _ (by omega)
  have hl3 : t3.s.length = t.s.length + (qsOf words Wd i.toNat).length * fiberWidth W words claims pf i := by
    rw [hs3, List.length_append, hOl]
  obtain ⟨xs, hp, _⟩ := shiftTerms_model W words claims pf (by omega) hm64 ra fb i cb qb nq ob
    (offOf (V W words claims pf) (i + 1)) (toF sigma) (toF wacc) t3 (checkedFiber W words claims pf E Wd i.toNat) hi54
    (by omega) (by omega) (by omega) (by omega) (by rw [hws3, List.length_append]; omega) (by omega)
    (fun j t0 xs hj hx hlf => by
      have hjn : (UInt64.ofNat j).toNat = j := sums_ofNat j (by omega)
      have hj2 := Nat.mul_le_mul_right (fiberWidth W words claims pf i) (show j + 1 ≤ (qsOf words Wd i.toNat).length by omega)
      have hl0 : t3.s.length ≤ t0.s.length := by rw [hx.s, List.length_append]; omega
      obtain ⟨⟨zs, hz⟩, _, _, _⟩ := readFiber_model W words claims pf hW i cb ob (UInt64.ofNat j) _ t0 hi54
        k1 k2 k3 (by omega) (by rw [hjn]; omega) hlf
      refine ⟨zs, ?_⟩
      have hqj : (Ops.getW (H := V W words claims pf) t0 (qb + UInt64.ofNat j)).toNat
          = (qsOf words Wd i.toNat).getD j 0 := by
        rw [← hq j (by omega)]
        show (t0.ws.getD (qb + UInt64.ofNat j).toNat 0).toNat = _
        rw [hx.ws, hws3, toNat_add_lt _ _ (by rw [hjn]; omega), hjn, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      have hv := rnd_read W words claims pf E Wd hw i _ j pre (rAllOf words E ++ finOf W words pf ++ rest) t.s hE
        (by rw [hs]; simp only [List.append_assoc]) (by omega) (by omega) hqj
      rw [hjn, hx.s, readFiber_append W words claims pf _ _ _ _ _ _ _ (by omega) (by omega), hs3, hcb, hob, hv]
        at hz
      exact hz) hl
  refine ⟨storedOpening W words claims pf E Wd i ++ xs, ys, ?_, hp.ws.trans hws3,
    Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.length hp.ws)) hwc3, fun hd => by
      have h1 := congrArg List.length hp.ds
      have h2 := congrArg List.length hp.ws
      rw [hds3, List.length_append] at h1
      rw [hws3, List.length_append] at h2
      have h3 : t.ds.length + zs3.length = t.ws.length + ys.length := by omega
      exact h1.trans (h3.trans h2.symm)⟩
  have hT1 : t3.s = pre ++ E ++ (rAllOf words E ++ (finOf W words pf ++ (rest
      ++ storedOpening W words claims pf E Wd i))) := by
    rw [hs3, hs]; simp only [List.append_assoc]
  have e1 : sl t3.s ra.toNat (mV words - fV words) = rAllOf words E := by
    rw [hT1, ← List.append_assoc]
    exact sl_mid _ _ _ _ _ (by rw [hra, List.length_append]) (by omega)
  have e2 : sl t3.s fb.toNat (fD words) = finOf W words pf := by
    rw [hT1, ← List.append_assoc, ← List.append_assoc]
    exact sl_mid _ _ _ _ _ (by rw [hfb, List.length_append, List.length_append]) (by omega)
  have e3 : t3.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero
      = gammaOf words E i.toNat := by
    rw [hT1, hcb, show pre.length + eb words i.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat
      = pre.length + (eb words i.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) by omega,
      rnd_getD_mid _ _ _ _ _ (by omega)]
    rfl
  have e4 : sl t3.s (cb.toNat + kN words i.toNat + maskN words i.toNat) (sN words i.toNat)
      = omegasOf words E i.toNat := by
    rw [hT1, hcb, show pre.length + eb words i.toNat + kN words i.toNat + maskN words i.toNat
      = pre.length + (eb words i.toNat + kN words i.toNat + maskN words i.toNat) by omega,
      rnd_sl_mid _ _ _ _ _ (by omega)]
    exact (lay_map_getD_sl _ _ _ _ (by omega)).symm
  have e5 : (List.range nq.toNat).map (fun j =>
        toF (fiberPt (H := V W words claims pf) i (t3.ws.getD (qb.toNat + j) 0)))
      = (qsOf words Wd i.toNat).map ((paramsW W words claims pf).fiberPoint i.toNat) := by
    rw [hnq, ← rnd_map_getD ((paramsW W words claims pf).fiberPoint i.toNat) (qsOf words Wd i.toNat) 0]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.1 hj
    rw [rnd_fiberPt W words claims pf hW hw i _ (by omega), ← hq j hj', hws3, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  have hps := hp.s
  rw [e1, e2, e3, e4, e5, hoff, hs3, hnq] at hps
  refine hps.trans ?_
  unfold oodAnsOf ptsOf
  rw [fib_ofNat_toNat]
  simp only [List.append_assoc]

/-! ## The last round -/

/-- `finalFolds`, when it ends live with room, started with room. -/
theorem rnd_finalFolds_cap (fb i cb qb nq ob : UInt64) (t : Tok F Dg S)
    (hl : (finalFolds (H := V W words claims pf) fb i cb qb nq ob t).err = 0)
    (hcap : (finalFolds (H := V W words claims pf) fb i cb qb nq ob t).s.length < cap) :
    t.s.length < cap := by
  unfold finalFolds at hl hcap
  by_cases hn : 0 < nq
  · rw [forN] at hl
    simp only [hn, ↓reduceDIte] at hl
    have h1 := forN_live _ (fun j t h => by
      split at h
      · exact h
      · rename_i hd
        have h1 : ¬ (t.err != 0) = true := hd
        simpa using h1) _ _ _ hl
    obtain ⟨_, h2⟩ := rnd_dead W words claims pf _ _ h1
    rw [h2] at h1
    split at h1
    · unfold fiberValue at h1
      by_cases h : custom (V W words claims pf) i = true
      · rw [ite_eq_left h] at h1
        have := (pushM_live h1).2.1
        omega
      rw [ite_eq_right h] at h1
      split at h1
      · exact (foldGo_live W words claims pf _ _ _ _ _ _ _ _ (pushM_live h1).1).2
      · exact (foldGo_live W words claims pf _ _ _ _ _ _ _ _ h1).2
    · exact absurd h1 (failM_dead _ _)
  · rw [forN_zero _ _ _ _ (by
      have h' := fun h' => hn (UInt64.lt_iff_toNat_lt.2 h')
      simpa using h')] at hcap
    exact hcap

/-- **The last round, from its fiber indices on**: when the opening, the fibers' checks and the two
pushes end live, the claim and the weights' sum are last, and every fiber's value is the final
polynomial at its point. -/
theorem rnd_last (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true)
    (fb i cb qb nq : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S) (pre rest : List F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hs : t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ rest)
    (hcb : cb.toNat = pre.length + eb words i.toNat)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (hi : i.toNat < nR words)
    (hqb : qb.toNat + nq.toNat = t.ws.length) (hwc : t.ws.length < cap)
    (hnq : nq.toNat = (qsOf words Wd i.toNat).length) (hq5 : (qsOf words Wd i.toNat).length ≤ 1048575)
    (hq : ∀ j, j < (qsOf words Wd i.toNat).length →
      (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0)
    (hlo : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0)
    (hl : (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
      (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).err = 0) :
    (∃ (xs2 : List F) (ys2 : List UInt64),
      (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).s
        = t.s ++ xs2 ++ [toF sigma, toF wacc]
      ∧ (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).ws = t.ws ++ ys2
      ∧ (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
        (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).ws.length < cap)
      ∧ (∀ j, j < (qsOf words Wd i.toNat).length →
          checkedFiber W words claims pf E Wd i.toNat j
            = UniPoly.evalCoeffs (finOf W words pf)
                ((paramsW W words claims pf).fiberPoint i.toNat ((qsOf words Wd i.toNat).getD j 0)))
      ∧ (t.ds.length = t.ws.length →
        (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
          (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).ds.length
        = (pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq (Ops.len (H := V W words claims pf) t)
          (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma)) (toF wacc)).ws.length) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, k2, k3, _, _⟩ := hk i.toNat hi
  have hi54 : i.toNat ≤ 54 := by omega
  obtain ⟨_, hs3, hOl, ⟨ys, zs3, hws3, hds3, hyz3⟩, hwc3⟩ :=
    rnd_stored W words claims pf E Wd i cb qb nq t pre (rAllOf words E ++ finOf W words pf ++ rest)
      hE (by rw [hs]; simp only [List.append_assoc]) (by omega) hcb hi54 k1 hnq hq5 hq (by omega) hwc hlo
  generalize openCheck (H := V W words claims pf) i cb qb nq t = t3 at *
  obtain ⟨hp2, hl1, _⟩ := pushM_pushed hl
  obtain ⟨hp1, hl0, _⟩ := pushM_pushed hl1
  have hroom := (pushM_live hl1).2.1
  have hcap3 := rnd_finalFolds_cap W words claims pf _ _ _ _ _ _ _ hl0 (by omega)
  have hls : t.s.length ≤ t3.s.length := by rw [hs3, List.length_append]; omega
  have hob : (Ops.len (H := V W words claims pf) t).toNat = t.s.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  generalize Ops.len (H := V W words claims pf) t = ob at *
  have hfit := rnd_E_fit words E hE i.toNat hi
  unfold coinsN at hfit
  have hFl := rnd_fin_length W words pf
  have hlen : t.s.length = pre.length + E.length + (rAllOf words E).length + (finOf W words pf).length + rest.length := by
    rw [hs]; simp only [List.length_append]
  have hl3 : t3.s.length = t.s.length + (qsOf words Wd i.toNat).length * fiberWidth W words claims pf i := by
    rw [hs3, List.length_append, hOl]
  obtain ⟨⟨xs, hp⟩, _, hall⟩ := finalFolds_model W words claims pf hW fb i cb qb nq ob t3 hi54 k1 k2 k3
    (by omega) (by rw [hnq]; omega) (by omega) (by rw [hws3, List.length_append]; omega) hwc3 hl0
  refine ⟨⟨storedOpening W words claims pf E Wd i ++ xs, ys, ?_, ?_, ?_⟩, fun j hj => ?_, fun hd => by
    rw [hp2.ds, hp1.ds, hp.ds, hds3, hp2.ws, hp1.ws, hp.ws, hws3]; simp only [List.length_append]; omega⟩
  · rw [hp2.s, hp1.s, hp.s, hs3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [hp2.ws, hp1.ws, hp.ws, hws3]
  · rw [hp2.ws, hp1.ws, hp.ws]; exact hwc3
  · have h := hall j (by omega)
    have hw3 : t3.ws.getD (qb.toNat + j) 0 = t.ws.getD (qb.toNat + j) 0 := by
      rw [hws3, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    have e2 : sl t3.s fb.toNat (fD words) = finOf W words pf := by
      rw [hs3, hs, List.append_assoc]
      exact sl_mid _ _ _ _ _ (by rw [hfb]; simp only [List.length_append]) (by omega)
    rw [hw3, rnd_fiberPt W words claims pf hW hw i _ hi, hq j hj, e2, hs3, hcb, hob,
      rnd_read W words claims pf E Wd hw i _ j pre (rAllOf words E ++ finOf W words pf ++ rest) t.s hE
        (by rw [hs]; simp only [List.append_assoc]) hi hj (hq j hj)] at h
    exact h

/-! ## The round -/

/-- `roundCheck` from the fiber indices on. -/
def rnd_tail (ra fb i cb qb nq : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S) : Tok F Dg S :=
  if i + 1 < nRounds (V W words claims pf) then
    if dead (H := V W words claims pf) (openCheck (H := V W words claims pf) i cb qb nq t) then
      openCheck (H := V W words claims pf) i cb qb nq t
    else shiftTerms (H := V W words claims pf) ra fb i cb qb nq (Ops.len (H := V W words claims pf) t)
      (offOf (V W words claims pf) (i + 1)) sigma wacc (openCheck (H := V W words claims pf) i cb qb nq t)
  else if i == 0 || !compressed (V W words claims pf) then
    if dead (H := V W words claims pf) (openCheck (H := V W words claims pf) i cb qb nq t) then
      openCheck (H := V W words claims pf) i cb qb nq t
    else
      if dead (H := V W words claims pf) (finalFolds (H := V W words claims pf) fb i cb qb nq
          (Ops.len (H := V W words claims pf) t) (openCheck (H := V W words claims pf) i cb qb nq t)) then
        finalFolds (H := V W words claims pf) fb i cb qb nq
          (Ops.len (H := V W words claims pf) t) (openCheck (H := V W words claims pf) i cb qb nq t)
      else pushM (pushM (finalFolds (H := V W words claims pf) fb i cb qb nq
          (Ops.len (H := V W words claims pf) t) (openCheck (H := V W words claims pf) i cb qb nq t)) (toF sigma))
        (toF wacc)
  else
    if dead (H := V W words claims pf) (cmpCheck (H := V W words claims pf) fb i cb qb nq t) then
      cmpCheck (H := V W words claims pf) fb i cb qb nq t
    else pushM (pushM (cmpCheck (H := V W words claims pf) fb i cb qb nq t) (toF sigma)) (toF wacc)

/-- The token after a round's fiber indices are sorted, and after their repeats are removed. -/
def rnd_t1 (w0 i : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  queriesC (H := V W words claims pf) i (wbOf (V W words claims pf) w0 i + grinds (V W words claims pf)) t
def rnd_t2 (w0 i : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  dedupGo (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t)
    (Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t) - tOf (V W words claims pf) i)
    (tOf (V W words claims pf) i) (rnd_t1 W words claims pf w0 i t)

/-- A round that ends live has its shape and its proof of work, and is `rnd_tail` on the token with
its fiber indices. -/
theorem rnd_unfold (c0 w0 ra fb i : UInt64) (t : Tok F Dg S)
    (hl : (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).err = 0) :
    roundShapeOk (V W words claims pf) i = true
      ∧ ¬ ((words.getD 7 0 != 0 && t.ws.getD (wbOf (V W words claims pf) w0 i).toNat 0
        &&& (((1 : UInt64) <<< words.getD 7 0) - 1) != 0) = true)
      ∧ roundCheck (H := V W words claims pf) c0 w0 ra fb i t
        = rnd_tail W words claims pf ra fb i (cbOf (V W words claims pf) c0 i)
            (Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t))
            (Ops.lenW (H := V W words claims pf) (rnd_t2 W words claims pf w0 i t)
              - Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t))
            (rnd_sig W words claims pf i (cbOf (V W words claims pf) c0 i) t (top (H := V W words claims pf) t 2))
            (top (H := V W words claims pf) t 1) (rnd_t2 W words claims pf w0 i t) := by
  unfold roundCheck at hl ⊢
  by_cases h1 : (!roundShapeOk (V W words claims pf) i) = true
  · rw [ite_eq_left h1] at hl
    exact absurd hl (failM_dead _ _)
  · rw [ite_eq_right h1] at hl ⊢
    dsimp only at hl ⊢
    by_cases h2 : (words.getD 7 0 != 0 && t.ws.getD (wbOf (V W words claims pf) w0 i).toNat 0
        &&& (((1 : UInt64) <<< words.getD 7 0) - 1) != 0) = true
    · exact absurd ((congrArg Tok.err (ite_eq_left h2)).symm.trans hl) (failM_dead _ _)
    · exact ⟨by simpa using h1, h2, ite_eq_right h2⟩

/-- **`roundCheck_model`, with binding.** Both lists keep all old entries, including the old
claim and weights. The last two scratch entries are fresh. -/
theorem rnd_roundCheck (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true)
    (c0 w0 ra fb i : UInt64) (t : Tok F Dg S) (pre xs : List F) (wpre ys : List UInt64) (σ wacc : F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hs : t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc])
    (hws : t.ws = wpre ++ Wd ++ ys) (hwcap : t.ws.length < cap)
    (hc0 : c0.toNat = pre.length) (hw0 : w0.toNat = wpre.length)
    (hra : ra.toNat = pre.length + E.length)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (hi : i.toNat < nR words)
    (hwhole : i.toNat + 1 < nR words ∨ i = 0 ∨ compressed (V W words claims pf) = false)
    (hl : (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).err = 0) :
    roundShapeOk (V W words claims pf) i = true ∧ pwOf words Wd i.toNat = 0
      ∧ (t.ds.length = t.ws.length →
          OpenEvidence W words claims pf E Wd i.toNat
          ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ds.length
            = (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws.length)
      ∧ ∃ (xs' : List F) (σ' w' : F) (ys' : List UInt64),
        (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s
            = t.s ++ xs' ++ [σ', w']
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws = t.ws ++ ys'
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws.length < cap
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s.length < cap
        ∧ (if i.toNat + 1 < nR words then
            σ' = add (sigmaAfter W words pf E i.toNat σ)
                (Whir.combine (gammaOf words E i.toNat) (gammaOf words E i.toNat)
                  (oodAnsOf W words pf i.toNat
                    ++ (List.range (qsOf words Wd i.toNat).length).map (checkedFiber W words claims pf E Wd i.toNat)))
              ∧ w' = add wacc
                (Whir.wsum (fV words)
                  (Whir.mkTerms (gammaOf words E i.toNat) (gammaOf words E i.toNat) (offN words (i.toNat + 1))
                    (ptsOf W words claims pf E Wd i.toNat))
                  (rAllOf words E) (finOf W words pf))
          else
            σ' = sigmaAfter W words pf E i.toNat σ ∧ w' = wacc
              ∧ ∀ j, j < (qsOf words Wd i.toNat).length →
                  checkedFiber W words claims pf E Wd i.toNat j
                    = UniPoly.evalCoeffs (finOf W words pf)
                        ((paramsW W words claims pf).fiberPoint i.toNat ((qsOf words Wd i.toNat).getD j 0))) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨hshape, hpw, he⟩ := rnd_unfold W words claims pf c0 w0 ra fb i t hl
  rw [he] at hl ⊢
  clear he
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, k2, k3, _, _⟩ := hk i.toNat hi
  have hi54 : i.toNat ≤ 54 := by omega
  have hnext := lay_next W words claims pf i hi54
  have hfitE := rnd_E_fit words E hE i.toNat hi
  have hfitW := rnd_W_fit words Wd hWd i.toNat hi
  have hwl : t.ws.length = wpre.length + Wd.length + ys.length := by
    rw [hws]; simp only [List.length_append]
  have hsl : t.s.length = pre.length + E.length + (rAllOf words E).length + (finOf W words pf).length + xs.length + 2 := by
    rw [hs]; simp only [List.length_append, List.length_cons, List.length_nil]
  have hwb : (wbOf (V W words claims pf) w0 i).toNat = wpre.length + wbN words 0 i.toNat := by
    rw [wbOf_nat W words claims pf hw w0 i (by omega) (by omega), hw0, rnd_wbN]
  have hpw0 : pwOf words Wd i.toNat = 0 := by
    refine rnd_pw words Wd i.toNat _ (fun hg1 => ?_) hpw
    rw [hwb, hws, rnd_getD_mid _ _ _ _ _ (by omega)]
  have hwhole' : ¬ i.toNat + 1 < nR words → (i == 0 || !compressed (V W words claims pf)) = true := by
    intro h
    rcases hwhole with h' | h' | h'
    · exact absurd h' h
    · rw [h']; rfl
    · rw [h', Bool.or_eq_true]; exact Or.inr rfl
  -- the opening ends live, so the fiber indices do
  have hopen : (openCheck (H := V W words claims pf) i (cbOf (V W words claims pf) c0 i)
      (Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t))
      (Ops.lenW (H := V W words claims pf) (rnd_t2 W words claims pf w0 i t)
        - Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t))
      (rnd_t2 W words claims pf w0 i t)).err = 0 := by
    unfold rnd_tail at hl
    by_cases h : i.toNat + 1 < nR words
    · rw [ite_eq_left (hnext.2 h)] at hl
      exact (rnd_dead W words claims pf _ _ hl).1
    · rw [ite_eq_right (mt hnext.1 h), ite_eq_left (hwhole' h)] at hl
      exact (rnd_dead W words claims pf _ _ hl).1
  have hl2 := rnd_open_live W words claims pf _ _ _ _ _ hopen
  obtain ⟨hs2, ⟨ys2, hws2⟩, hwc2, hda2, hqb, hnq, hq5, hq⟩ := rnd_queries W words claims pf Wd hw i _ t
    (rnd_t1 W words claims pf w0 i t) (rnd_t2 W words claims pf w0 i t) wpre ys hWd hws hwcap hi hwb rfl rfl hl2
  generalize rnd_t2 W words claims pf w0 i t = t2 at *
  generalize Ops.lenW (H := V W words claims pf) t2 - Ops.lenW (H := V W words claims pf)
    (rnd_t1 W words claims pf w0 i t) = nq at *
  generalize Ops.lenW (H := V W words claims pf) (rnd_t1 W words claims pf w0 i t) = qb at *
  have hsgrow : ∃ more, (openCheck (H := V W words claims pf) i (cbOf (V W words claims pf) c0 i)
      qb nq t2).s = t2.s ++ more := by
    by_cases h : custom (V W words claims pf) i = true
    · obtain ⟨_, _, _, vs, _, _, hp, _⟩ := rnd_open_custom W words claims pf i _ qb nq t2 h hopen
      exact ⟨vs, hp.s⟩
    · exact ⟨_, (rnd_open W words claims pf i _ qb nq t2 (by simpa using h) hi54 k1 (by omega) (by omega) hwc2 hopen).1⟩
  obtain ⟨_, hs3⟩ := hsgrow
  -- the scratch list had room
  have hcapt : t.s.length < cap := by
    have hle : t.s.length ≤ (openCheck (H := V W words claims pf) i (cbOf (V W words claims pf) c0 i) qb nq t2).s.length := by
      rw [hs3, hs2, List.length_append]; omega
    refine Nat.lt_of_le_of_lt hle ?_
    unfold rnd_tail at hl
    by_cases h : i.toNat + 1 < nR words
    · rw [ite_eq_left (hnext.2 h)] at hl
      rw [(rnd_dead W words claims pf _ _ hl).2] at hl
      exact rnd_shift_cap W words claims pf _ _ _ _ _ _ _ _ _ _ _ hl
    · rw [ite_eq_right (mt hnext.1 h), ite_eq_left (hwhole' h)] at hl
      rw [(rnd_dead W words claims pf _ _ hl).2] at hl
      obtain ⟨hl0, e⟩ := rnd_dead W words claims pf _ _ hl
      rw [e] at hl
      have := (pushM_live (pushM_live hl).1).2.1
      exact rnd_finalFolds_cap W words claims pf _ _ _ _ _ _ _ hl0 (by omega)
  have hcb : (cbOf (V W words claims pf) c0 i).toNat = pre.length + eb words i.toNat := by
    rw [cbOf_nat W words claims pf hw c0 i (by omega) (by omega), hc0, rnd_cbN]
  generalize cbOf (V W words claims pf) c0 i = cb at *
  have hsa : t.s = pre ++ E ++ (rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc]) := by
    rw [hs]; simp only [List.append_assoc]
  have hsig : toF (rnd_sig W words claims pf i cb t (top (H := V W words claims pf) t 2))
      = sigmaAfter W words pf E i.toNat σ := by
    rw [rnd_sig_model W words claims pf E i cb t _ pre.length hi54 k1 hcb (by omega) (fun j hj => by
      rw [hsa]
      exact rnd_getD_mid _ _ _ _ _ (by unfold coinsN at hfitE; omega)),
      rnd_top_two W words claims pf t _ σ wacc hs hcapt]
  have hwacc : toF (top (H := V W words claims pf) t 1) = wacc :=
    top_one W words claims pf t (pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ]) wacc
      (by rw [hs]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hcapt
  generalize rnd_sig W words claims pf i cb t (top (H := V W words claims pf) t 2) = sg at *
  generalize top (H := V W words claims pf) t 1 = wa at *
  have hs2' : t2.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ (xs ++ [σ, wacc]) := by
    rw [hs2, hs, List.append_assoc]
  have hOB : t.ds.length = t.ws.length →
      OpenEvidence W words claims pf E Wd i.toNat := by
    intro hda
    unfold OpenEvidence
    rw [fib_ofNat_toNat]
    by_cases hcst : custom (V W words claims pf) i = true
    · rw [ite_eq_left hcst]
      exact (rnd_stored W words claims pf E Wd i cb qb nq t2 pre
        (rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc]) hE (hs2.trans hsa) hi hcb hi54 k1
        hnq hq5 hq (by omega) hwc2 hopen).1 hcst
    rw [ite_eq_right hcst]
    have hnc : custom (V W words claims pf) i = false := by simpa using hcst
    have hmap : ((List.range nq.toNat).map fun j => (t2.ws.getD (qb.toNat + j) 0).toNat) = qsOf words Wd i.toNat := by
      apply List.ext_getElem
      · simp [hnq]
      · intro n h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [hq n h2, getD_lt _ _ _ h2]
    have h0 := openCheck_binds W words claims pf i cb qb nq t2 hnc hi54 k1 k2 k3 (by omega) (by omega) hwc2
      (by rw [hs2]; exact hcapt) (hda2 hda) (by rw [hmap]; exact qsOf_strict words Wd _)
      (fun j hj => by
        rw [hq j (by omega), getD_lt _ _ _ (by omega)]
        exact qsOf_lt words Wd _ k2 k3 _ (List.getElem_mem _)) hopen
    rw [hnq] at h0
    exact h0.congr W words pf fun j hj => hq j hj
  refine ⟨hshape, hpw0, ?_⟩
  unfold rnd_tail at hl ⊢
  by_cases h : i.toNat + 1 < nR words
  · rw [ite_eq_left (hnext.2 h)] at hl ⊢
    have e := (rnd_dead W words claims pf _ _ hl).2
    rw [e] at hl ⊢
    clear e
    obtain ⟨xs2, ys3, r1, r2, r4, r5⟩ := rnd_next W words claims pf E Wd hW hw ra fb i cb qb nq sg wa t2 pre _ hE hs2'
      hcb hra hfb h hqb hwc2 hnq hq5 hq hopen hl
    rw [hs2] at r1
    refine ⟨fun hda => ⟨hOB hda, r5 (hda2 hda)⟩, xs2, _, _, ys2 ++ ys3, r1, ?_, r4,
      rnd_shift_cap' W words claims pf _ _ _ _ _ _ _ _ _ _ _ hl, ?_⟩
    · rw [r2, hws2, List.append_assoc]
    · rw [ite_eq_left h, hsig, hwacc]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (mt hnext.1 h), ite_eq_left (hwhole' h)] at hl ⊢
    have e := (rnd_dead W words claims pf _ _ hl).2
    rw [e] at hl ⊢
    clear e
    have e := (rnd_dead W words claims pf _ _ hl).2
    rw [e] at hl ⊢
    clear e
    obtain ⟨⟨xs2, ys3, r1, r2, r4⟩, r3, r5⟩ := rnd_last W words claims pf E Wd hW hw fb i cb qb nq sg wa t2 pre _ hE hs2'
      hcb hfb hi hqb hwc2 hnq hq5 hq hopen hl
    rw [hs2] at r1
    refine ⟨fun hda => ⟨hOB hda, r5 (hda2 hda)⟩, xs2, _, _, ys2 ++ ys3, r1, ?_, r4,
      (pushM_pushed hl).2.2, ?_⟩
    · rw [r2, hws2, List.append_assoc]
    · rw [ite_eq_right h]
      exact ⟨hsig, hwacc, r3⟩

/-- **One round's checks.** The token `t` holds, after `pre`, the opening's drawn elements `E`,
every sum-check challenge again, the final coefficients, and ends with the claim `σ` and the
weights' sum `wacc`; its word list holds the drawn words `Wd` after `wpre`. When `roundCheck` of a
round whose leaves are opened whole ends live: the shape check passed, the
proof-of-work word's low bits are zero, the lists only grew, and the scratch list ends with the new
claim and weights' sum. Before the last round those are the round's sum-check and mask steps
followed by the combination of the next word's out-of-domain answers and the opened fibers'
values, and the old sum plus the weighted sum of the new constraints' terms; in the last round the
claim after the sum-check and mask steps and the old sum, and every opened fiber's value is the
final polynomial at the fiber's point. -/
theorem roundCheck_model (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true)
    (c0 w0 ra fb i : UInt64) (t : Tok F Dg S) (pre xs : List F) (wpre ys : List UInt64) (σ wacc : F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hs : t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc])
    (hws : t.ws = wpre ++ Wd ++ ys) (hwcap : t.ws.length < cap)
    (hc0 : c0.toNat = pre.length) (hw0 : w0.toNat = wpre.length)
    (hra : ra.toNat = pre.length + E.length)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (hi : i.toNat < nR words)
    (hwhole : i.toNat + 1 < nR words ∨ i = 0 ∨ compressed (V W words claims pf) = false)
    (hl : (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).err = 0) :
    roundShapeOk (V W words claims pf) i = true ∧ pwOf words Wd i.toNat = 0
      ∧ ∃ (xs' : List F) (σ' w' : F) (ys' : List UInt64),
        (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s
            = t.s ++ xs' ++ [σ', w']
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws = t.ws ++ ys'
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws.length < cap
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s.length < cap
        ∧ (if i.toNat + 1 < nR words then
            σ' = add (sigmaAfter W words pf E i.toNat σ)
                (Whir.combine (gammaOf words E i.toNat) (gammaOf words E i.toNat)
                  (oodAnsOf W words pf i.toNat
                    ++ (List.range (qsOf words Wd i.toNat).length).map (checkedFiber W words claims pf E Wd i.toNat)))
              ∧ w' = add wacc
                (Whir.wsum (fV words)
                  (Whir.mkTerms (gammaOf words E i.toNat) (gammaOf words E i.toNat) (offN words (i.toNat + 1))
                    (ptsOf W words claims pf E Wd i.toNat))
                  (rAllOf words E) (finOf W words pf))
          else
            σ' = sigmaAfter W words pf E i.toNat σ ∧ w' = wacc
              ∧ ∀ j, j < (qsOf words Wd i.toNat).length →
                  checkedFiber W words claims pf E Wd i.toNat j
                    = UniPoly.evalCoeffs (finOf W words pf)
                        ((paramsW W words claims pf).fiberPoint i.toNat ((qsOf words Wd i.toNat).getD j 0))) := by
  obtain ⟨h1, h2, _, hframe⟩ := rnd_roundCheck W words claims pf E Wd hW hw c0 w0 ra fb i t
    pre xs wpre ys σ wacc hE hWd hs hws hwcap hc0 hw0 hra hfb hi hwhole hl
  exact ⟨h1, h2, hframe⟩

end model

#assert_std_axioms callback_pushes rnd_open_custom custom_open_live_and_short callback_replay rnd_stored rnd_read
#assert_std_axioms roundCheck_model rnd_roundCheck rnd_unfold

end Dsig.Verifier.WhirCModel

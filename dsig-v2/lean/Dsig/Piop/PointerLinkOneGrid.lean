-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkOneTrue
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.PointerLinkOneGrid` — the two defects of the coins, as functions of the challenges

The first stage of `Dsig.Piop.PointerLinkOneSound` tests two functions of the challenges on grids
(`Dsig.Spine.IntMulSound.gridRed`), in the order `verify_in` draws them:

* `FL`, the lookup defect `Σ_j a(j) M(j) - rv` over `τ_b, γ, τ, μ` (degree `C` in the one coin whose
  powers are `γ`, `1` in the others), taken when every port's chunks are one-hot (`AllOneHot`), on a
  grid that holds `0, 1` and tells tuples of `K` values apart by their combination (`Separates`);
* `FO`, the batched mirror defect `O(τ, α, r)` over the coins and the index point (degree `1` in
  `τ` and `α`, `2` in `r`), on the grid `{0, 1, g}`.

`pd_FL`, `pd_FO`: their per-variable degrees. `bad_witness`: if the relation fails, one of them is
nonzero at a point of its grid: a chunk that is not one-hot gives a point of `FO`
(`PointerLink.mirror_witness`), and otherwise a misread port gives a point of `FL`, Boolean but for
the coin of `γ` (`PointerLinkSound.wordBits_differ`, `PointerLinkPowers.exists_separating`).
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (PolyDegs)

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables)

/-- Every port's chunks are one-hot. -/
def AllOneHot : Prop :=
  ∀ x, x < 2 ^ L.n → x % 2 ^ L.pv < L.P → ∀ i, i < L.d → OneHot (chunkF (R := R) L T i x) (L.wd i)

def τbU (u : List R) : List R := u.take 6
def γU (u : List R) : List R := pows (u.getD 6 zero) L.K
def τU (u : List R) : List R := seg u L.oτ L.n
def μU (u : List R) : R := u.getD L.oμ zero
def αU (u : List R) : List R := seg u L.oα L.d
def rU (u : List R) : List R := seg u L.c1 L.w

open Classical in
/-- The lookup defect at the coins, when every port's chunks are one-hot (zero otherwise). -/
noncomputable def FL (u : List R) : R :=
  if AllOneHot (R := R) L T then
    sub (sumTo (fun j => mul (aTab L T (τU L u) (μU L u) j) (mTab L T (τbU u) (γU L u) j)) (2 ^ L.w))
      (Rof L T (τbU u) (γU L u) (τU L u) (μU L u))
  else zero

/-- The batched mirror defect at the coins and the index point. -/
def FO (u : List R) : R := Oof L T (τU L u) (αU L u) (rU L u)

/-- `C` on the coin of `γ`, `1` on `τ_b, τ, μ`, `0` on `α` and after. -/
def degL (i : Nat) : Nat := if i = 6 then L.C else if i < L.oα then 1 else 0

/-- `1` on `τ` and `α`, `2` on the index point, `0` elsewhere. -/
def degO (i : Nat) : Nat :=
  if L.oτ ≤ i ∧ i < L.oμ then 1 else if L.oα ≤ i ∧ i < L.c1 then 1 else if L.c1 ≤ i then 2 else 0

/-! ## Per-variable degrees -/

section Degrees

open Dsig.Spine.IntMulSound (pd_const pd_mono pd_add pd_sub pd_mul pd_sumTo pd_congr pd_seg pd_coord)

/-- `eq(τ, x)` is affine in each coordinate of `τ`. -/
theorem polyDeg_eqTab_section : ∀ (pref suf : List R) (x : Nat), PolyDeg (fun r => eqTab (pref ++ r :: suf) x) 1
  | [], suf, x => by
    show PolyDeg (fun r => mul (if x % 2 = 1 then r else sub one r) (eqTab suf (x / 2))) 1
    by_cases h : x % 2 = 1
    · simp only [h, ite_true]
      exact polyDeg_mul (d := 1) (e := 0) polyDeg_id (polyDeg_const _ 0)
    · simp only [h, ite_false]
      exact polyDeg_mul (d := 1) (e := 0) (polyDeg_sub (polyDeg_const one 1) polyDeg_id) (polyDeg_const _ 0)
  | p :: pref, suf, x => by
    show PolyDeg (fun r => mul (if x % 2 = 1 then p else sub one p) (eqTab (pref ++ r :: suf) (x / 2))) 1
    exact polyDeg_mul (d := 0) (e := 1) (polyDeg_const _ 0) (polyDeg_eqTab_section pref suf (x / 2))

/-- A function of a slice whose every section has degree `e`. -/
theorem pd_segc (G : List R → R) (e : Nat) (hG : ∀ pref suf : List R, PolyDeg (fun r => G (pref ++ r :: suf)) e)
    (a b : Nat) : PolyDegs (fun u => G (seg u a b)) (fun i => if a ≤ i ∧ i < a + b then e else 0) :=
  pd_seg G (fun _ => e) hG a b

theorem seg_getD (u : List R) (a b c : Nat) (hc : c < b) : (seg u a b).getD c zero = u.getD (a + c) zero := by
  unfold seg
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp [hc]

/-- Chunk `i`'s slice of the index point is a slice of the challenges. -/
theorem sl_rU (u : List R) (i : Nat) (hi : i < L.d) : sl L (rU L u) i = seg u (L.c1 + L.sh i) (L.wd i) := by
  have h := sh_wd_le L i hi
  unfold sl rU seg
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem pd_FO : PolyDegs (FO (R := R) L T) (degO L) := by
  have e1 : L.oμ = L.oτ + L.n := rfl
  have e2 : L.oα = L.oμ + 1 := rfl
  have e3 : L.c1 = L.oα + L.d := rfl
  have hin : ∀ x : Nat, PolyDegs (fun u : List R => sumTo (fun i => mul ((αU L u).getD i zero)
      (sub (mul (chE L T (rU L u) i x) (miE L T (rU L u) i x))
        (mul (realRow L.pv L.P x) (piW (sl L (rU L u) i))))) L.d)
      (fun j => (if L.oα ≤ j ∧ j < L.c1 then 1 else 0) + (if L.c1 ≤ j then 2 else 0)) := by
    intro x
    apply pd_sumTo
    intro i hi
    have hsl : ∀ u : List R, sl L (rU L u) i = seg u (L.c1 + L.sh i) (L.wd i) := fun u => sl_rU L u i hi
    have hα : PolyDegs (fun u : List R => (αU L u).getD i zero) (fun j => if L.oα ≤ j ∧ j < L.c1 then 1 else 0) :=
      pd_mono (pd_congr (fun u => (seg_getD u L.oα L.d i hi).symm) (pd_coord (L.oα + i)))
        (fun j => by (repeat' split) <;> omega)
    have hch : PolyDegs (fun u : List R => chE L T (rU L u) i x)
        (fun j => if L.c1 + L.sh i ≤ j ∧ j < L.c1 + L.sh i + L.wd i then 1 else 0) :=
      pd_congr (fun u => by unfold chE; rw [hsl])
        (pd_segc (fun s => mle (chunkF L T i x) s) 1 (fun pref suf => polyDeg_mle_section _ pref suf) _ _)
    have hmi : PolyDegs (fun u : List R => miE L T (rU L u) i x)
        (fun j => if L.c1 + L.sh i ≤ j ∧ j < L.c1 + L.sh i + L.wd i then 1 else 0) :=
      pd_congr (fun u => by unfold miE; rw [hsl])
        (pd_segc (fun s => mle (chunkF L T i x) (mirrorPt s)) 1
          (fun pref suf => polyDeg_mle_mirror_section _ pref suf) _ _)
    have hpi : PolyDegs (fun u : List R => mul (realRow L.pv L.P x) (piW (sl L (rU L u) i)))
        (fun j => 0 + if L.c1 + L.sh i ≤ j ∧ j < L.c1 + L.sh i + L.wd i then 2 else 0) :=
      pd_mul (pd_const _ _) (pd_congr (fun u => by rw [hsl])
        (pd_segc (fun s => piW s) 2 (fun pref suf => polyDeg_piW_section pref suf) _ _))
    have hdef := pd_sub (pd_mono (pd_mul hch hmi) (d' := fun j => if L.c1 ≤ j then 2 else 0)
      (fun j => by (repeat' split) <;> omega))
      (pd_mono hpi (fun j => by (repeat' split) <;> omega))
    exact pd_mul hα hdef
  have hout := pd_sumTo (F := fun (x : Nat) (u : List R) => mul (eqTab (τU L u) x) (sumTo (fun i => mul ((αU L u).getD i zero)
      (sub (mul (chE L T (rU L u) i x) (miE L T (rU L u) i x))
        (mul (realRow L.pv L.P x) (piW (sl L (rU L u) i))))) L.d)) (2 ^ L.n)
    (fun x _ => pd_mul (pd_segc (fun s => eqTab s x) 1 (fun pref suf => polyDeg_eqTab_section pref suf x) L.oτ L.n)
      (hin x))
  refine pd_mono (pd_congr (fun u => rfl) hout) (fun j => ?_)
  unfold degO
  (repeat' split) <;> omega

/-- `linComb` as a sum over the values, whatever the number of scalars. -/
theorem linComb_eq_sumTo' : ∀ (xs gs : List R) (a : R),
    linComb a xs gs = add a (sumTo (fun c => mul (gs.getD c zero) (xs.getD c zero)) xs.length)
  | [], _, a => by cases ‹List R› <;> simp [linComb, sumTo, add_zero]
  | x :: xs, [], a => by
    rw [sumTo_eq_zero _ (fun c _ => by simp only [List.getD_nil]; exact LawfulCommRing.zero_mul _), add_zero]
    rfl
  | x :: xs, g :: gs, a => by
    show linComb (add a (mul g x)) xs gs = _
    rw [linComb_eq_sumTo' xs gs _, List.length_cons, sumTo_succ_left']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [add_assoc]

/-- A power of a challenge. -/
theorem pd_pows (a : Nat) : ∀ (K c : Nat), PolyDegs (fun u : List R => (pows (u.getD a zero) K).getD c zero)
    (fun i => if i = a then c else 0)
  | 0, _ => pd_const _ _
  | _ + 1, 0 => pd_const _ _
  | K + 1, c + 1 => pd_congr (fun u => (getD_pows_succ _ K c).symm)
      (pd_mono (pd_mul (pd_coord a) (pd_pows a K c)) (fun i => by split <;> omega))

/-- A combination of functions of the challenges by the powers of a challenge. -/
theorem pd_linComb_pows {β : Type} (l : List β) (F : β → List R → R) (dF : Nat → Nat)
    (hF : ∀ b, b ∈ l → PolyDegs (F b) dF) (a K : Nat) :
    PolyDegs (fun u => linComb zero (l.map (fun b => F b u)) (pows (u.getD a zero) K))
      (fun i => (if i = a then l.length - 1 else 0) + dF i) := by
  refine pd_congr (fun u => (linComb_eq_sumTo' _ _ _).symm) ?_
  refine pd_add (pd_const _ _) ?_
  simp only [List.length_map]
  refine pd_sumTo _ (fun c hc => ?_)
  refine pd_congr (fun u => ?_) (pd_mono (pd_mul (pd_pows a K c) (hF (l[c]'hc) (List.getElem_mem hc)))
    (fun i => by split <;> omega))
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc]
  rfl

theorem τbU_seg (u : List R) : τbU u = seg u 0 6 := by
  unfold τbU seg; rw [List.drop_zero]

theorem pd_compress (b : Nat) :
    PolyDegs (fun u : List R => compress (τbU u) b) (fun i => if i < 6 then 1 else 0) :=
  pd_mono (pd_congr (fun u => by rw [τbU_seg]; rfl)
    (pd_segc (fun s => mle (wordBits b) s) 1 (fun pref suf => polyDeg_mle_section _ pref suf) 0 6))
    (fun i => by (repeat' split) <;> omega)

theorem entryTuple_length (j : Nat) : (entryTuple L T j).length = L.K := by
  unfold entryTuple Shape.K
  split <;> simp [Shape.C]

theorem pd_mTab (j : Nat) :
    PolyDegs (fun u : List R => mTab L T (τbU u) (γU L u) j)
      (fun i => (if i = 6 then L.C else 0) + if i < 6 then 1 else 0) := by
  have h := pd_linComb_pows (R := R) (entryTuple L T j) (fun b u => compress (τbU u) b) _ (fun _ _ => pd_compress _) 6 L.K
  rw [entryTuple_length] at h
  exact h

theorem pd_vRow (x : Nat) :
    PolyDegs (fun u : List R => vRow L T (τbU u) (γU L u) x)
      (fun i => (if i = 6 then L.C else 0) + if i < 6 then 1 else 0) := by
  have hco : ∀ c, c ∈ List.range L.K → PolyDegs (fun u : List R => coRow L T (τbU u) c x) (fun i => if i < 6 then 1 else 0) := by
    intro c _
    unfold coRow portRows
    by_cases hx : x % 2 ^ L.pv < L.P
    · simp only [hx, ite_true]
      exact pd_compress _
    · simp only [hx, ite_false]
      exact pd_const _ _
  have h := pd_linComb_pows (List.range L.K) (fun c u => coRow L T (τbU u) c x) _ hco 6 L.K
  rw [List.length_range] at h
  exact h

theorem pd_FL : PolyDegs (FL (R := R) L T) (degL L) := by
  have e0 : L.oτ = 7 := rfl
  have e1 : L.oμ = L.oτ + L.n := rfl
  have e2 : L.oα = L.oμ + 1 := rfl
  by_cases h : AllOneHot (R := R) L T
  · have hA : ∀ j, PolyDegs (fun u : List R => aTab L T (τU L u) (μU L u) j)
        (fun i => if L.oτ ≤ i ∧ i < L.oα then 1 else 0) := fun j => by
      refine pd_congr (fun u => rfl) (pd_sumTo _ (fun x _ => pd_mono (pd_mul
        (pd_segc (fun s => eqTab s x) 1 (fun pref suf => polyDeg_eqTab_section pref suf x) L.oτ L.n)
        (pd_mul (pd_mul (pd_coord L.oμ) (pd_const _ (fun _ => 0))) (pd_const _ (fun _ => 0))))
        (fun i => by (repeat' split) <;> omega)))
    have hR : PolyDegs (fun u : List R => Rof L T (τbU u) (γU L u) (τU L u) (μU L u)) (degL L) := by
      refine pd_congr (fun u => rfl) (pd_sumTo _ (fun x _ => pd_mono (pd_mul
        (pd_segc (fun s => eqTab s x) 1 (fun pref suf => polyDeg_eqTab_section pref suf x) L.oτ L.n)
        (pd_mul (pd_mul (pd_coord L.oμ) (pd_const _ (fun _ => 0))) (pd_vRow L T x)))
        (fun i => by unfold degL; (repeat' split) <;> omega)))
    refine pd_congr (fun u => by unfold FL; rw [ite_eq_left h]) (pd_sub (pd_sumTo _ (fun j _ =>
      pd_mono (pd_mul (hA j) (pd_mTab L T j)) (fun i => by unfold degL; (repeat' split) <;> omega))) hR)
  · exact pd_congr (fun u => by unfold FL; rw [ite_eq_right h]) (pd_const zero _)

end Degrees

/-! ## A false relation is a nonzero grid point -/

section Witness

theorem mem_tuples_of {α : Type} (G : List α) : ∀ l : List α, (∀ a ∈ l, a ∈ G) → l ∈ tuples G l.length
  | [], _ => by simp [tuples]
  | a :: l, h => cons_mem_tuples (h a (by simp)) (mem_tuples_of G l (fun b hb => h b (by simp [hb])))

theorem mem_tuples_append {α : Type} (G : List α) (l₂ : List α) (n₂ : Nat) (h₂ : l₂ ∈ tuples G n₂) :
    ∀ (n₁ : Nat) (l₁ : List α), l₁ ∈ tuples G n₁ → l₁ ++ l₂ ∈ tuples G (n₁ + n₂)
  | 0, l₁, h => by
    have : l₁ = [] := by simpa [tuples] using h
    subst this; simpa using h₂
  | n + 1, l₁, h => by
    obtain ⟨c0, c', rfl, h0, hc'⟩ := mem_tuples_succ h
    rw [Nat.add_right_comm]
    exact cons_mem_tuples h0 (mem_tuples_append G l₂ n₂ h₂ n c' hc')

theorem replicate_mem_tuples {α : Type} (G : List α) (z : α) (hz : z ∈ G) (k : Nat) :
    List.replicate k z ∈ tuples G k := by
  have h := mem_tuples_of G (List.replicate k z) (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hz)
  rwa [List.length_replicate] at h

theorem bits_mem_tuples (G : List R) (h0 : zero ∈ G) (h1 : one ∈ G) (k : Nat) (f : Nat → Bool) :
    (List.range k).map (fun i => (bitVal (f i) : R)) ∈ tuples G k := by
  have h := mem_tuples_of G ((List.range k).map (fun i => (bitVal (f i) : R))) (fun a ha => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    cases f i
    · exact h0
    · exact h1)
  rwa [List.length_map, List.length_range] at h

theorem seg_mid (A B C : List R) (a b : Nat) (ha : A.length = a) (hb : B.length = b) : seg (A ++ B ++ C) a b = B := by
  subst ha hb
  unfold seg
  rw [List.append_assoc, List.drop_left, List.take_left]

theorem getD_mid (A C : List R) (a : Nat) (ha : A.length = a) (x : R) : (A ++ [x] ++ C).getD a zero = x := by
  subst ha
  simp [List.getD_eq_getElem?_getD]

theorem getD_map_lt {α β : Type} (l : List α) (f : α → β) (c : Nat) (hc : c < l.length) (d : β) (d' : α) :
    (l.map f).getD c d = f (l.getD c d') := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, getD_lt _ _ hc]
  rfl

theorem ind_self (a : Nat) : (ind a a : R) = one := by
  unfold ind; rw [decide_eq_true rfl]; rfl

theorem ind_eq {a b : Nat} (h : b = a) : (ind a b : R) = one := by
  subst h; exact ind_self b

theorem ind_ne {a b : Nat} (h : b ≠ a) : (ind a b : R) = zero := by
  unfold ind; rw [decide_eq_false h]; rfl

theorem getD_range_ind (k c0 c : Nat) (hc : c < k) :
    ((List.range k).map (fun c' => (ind c0 c' : R))).getD c zero = ind c0 c := by
  rw [getD_map_lt _ _ c (by simpa using hc) zero 0, getD_lt _ _ (by simpa using hc), List.getElem_range]

theorem bitVal_inj {b b' : Bool} (h : (bitVal b : R) = bitVal b') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h LawfulIntegralDomain.zero_ne_one
  · exact absurd h.symm LawfulIntegralDomain.zero_ne_one
  · rfl

/-- At a Boolean point, `eq(τ, ·)` is the indicator of its index. -/
theorem eqTab_bitsPt (a k y : Nat) (ha : a < 2 ^ k) (hy : y < 2 ^ k) : eqTab (bitsPt a k : List R) y = ind a y := by
  rw [← mle_ind_eqTab _ y (by rw [length_bitsPt]; exact hy), bitsPt_eq, mle_bits, bitIndex_range, Nat.mod_eq_of_lt ha]
  unfold ind
  congr 1
  exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩

theorem compress_bitsPt (b w : Nat) (hb : b < 2 ^ 6) : compress (bitsPt b 6 : List R) w = wordBits w b := by
  unfold compress
  rw [bitsPt_eq, mle_bits, bitIndex_range, Nat.mod_eq_of_lt hb]

theorem combine_lt : ∀ (ws σs : List Nat), σs.length = ws.length →
    (∀ i, i < ws.length → σs.getD i 0 < 2 ^ ws.getD i 0) → combine ws σs < 2 ^ ws.sum
  | [], σs, _, _ => by cases σs <;> simp [combine]
  | _ :: _, [], h, _ => by simp at h
  | w :: ws, s :: σs, h, hb => by
    have h0 := hb 0 (by simp)
    have ih := combine_lt ws σs (by simpa using h) (fun i hi => by simpa using hb (i + 1) (by simp; omega))
    simp only [List.getD_cons_zero] at h0
    show s + 2 ^ w * combine ws σs < 2 ^ (w :: ws).sum
    rw [List.sum_cons, Nat.pow_add]
    have : 2 ^ w * combine ws σs + 2 ^ w ≤ 2 ^ w * 2 ^ ws.sum := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem combine_digit : ∀ (ws σs : List Nat) (i : Nat), σs.length = ws.length →
    (∀ k, k < ws.length → σs.getD k 0 < 2 ^ ws.getD k 0) → i < ws.length →
    combine ws σs / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0 = σs.getD i 0
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => by simp at h
  | w :: ws, s :: σs, 0, _, hb, _ => by
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero] at h0 ⊢
    show (s + 2 ^ w * combine ws σs) / 2 ^ 0 % 2 ^ w = s
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | w :: ws, s :: σs, i + 1, h, hb, hi => by
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ih := combine_digit ws σs i (by simpa using h) (fun k hk => by simpa using hb (k + 1) (by simp; omega))
      (by simpa using hi)
    simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
    show (s + 2 ^ w * combine ws σs) / 2 ^ (w + (ws.take i).sum) % 2 ^ ws.getD i 0 = σs.getD i 0
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h0,
      Nat.zero_add]
    exact ih

/-- **One-hot chunks at a Boolean index** multiply to the indicator of the whole pointer. -/
theorem prodW_ind : ∀ (ws : List Nat) (f : Nat → Nat → R) (σs : List Nat), σs.length = ws.length →
    (∀ i, i < ws.length → σs.getD i 0 < 2 ^ ws.getD i 0 ∧
      ∀ v, v < 2 ^ ws.getD i 0 → f i v = ind (σs.getD i 0) v) →
    ∀ j, j < 2 ^ ws.sum → prodW ws f j = ind (combine ws σs) j
  | [], f, σs, _, _, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this
    cases σs <;> exact (ind_self 0).symm
  | _ :: _, _, [], h, _, _, _ => by simp at h
  | w :: ws, f, s :: σs, h, hone, j, hj => by
    have h0 := hone 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have hj' : j / 2 ^ w < 2 ^ ws.sum := by
      rw [List.sum_cons, Nat.pow_add] at hj
      exact Nat.div_lt_of_lt_mul hj
    have ih := prodW_ind ws (fun i => f (i + 1)) σs (by simpa using h)
      (fun i hi => by simpa using hone (i + 1) (by simp; omega)) (j / 2 ^ w) hj'
    show mul (f 0 (j % 2 ^ w)) (prodW ws (fun i => f (i + 1)) (j / 2 ^ w)) = ind (s + 2 ^ w * combine ws σs) j
    rw [ih, h0.2 _ (Nat.mod_lt _ (Nat.two_pow_pos w))]
    have hjd := Nat.mod_add_div j (2 ^ w)
    have back : j = s + 2 ^ w * combine ws σs → j % 2 ^ w = s ∧ j / 2 ^ w = combine ws σs := fun e => by
      subst e
      exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0.1],
        by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h0.1, Nat.zero_add]⟩
    by_cases h1 : j % 2 ^ w = s
    · by_cases h2 : j / 2 ^ w = combine ws σs
      · rw [ind_eq h1, ind_eq h2, ind_eq (show j = s + 2 ^ w * combine ws σs by rw [← h1, ← h2]; exact hjd.symm)]
        exact mul_one _
      · rw [ind_ne h2, ind_ne (fun e => h2 (back e).2)]
        exact LawfulCommRing.mul_zero _
    · rw [ind_ne h1, ind_ne (fun e => h1 (back e).1)]
      exact LawfulCommRing.zero_mul _

/-- A chunk that is not one-hot: a point of `{0, 1, g}` where the batched mirror defect is the
chunk's mirror defect at the `mirror_witness` point. -/
theorem fo_witness (h2 : Char2 R) (g : R) (hg0 : g ≠ zero) (hg1 : g ≠ one) (hall : ¬ AllOneHot (R := R) L T) :
    ∃ c ∈ tuples [zero, one, g] (L.c1 + L.w), FO (R := R) L T c ≠ zero := by
  obtain ⟨x, hx, hxp, i, hi, hoh⟩ : ∃ x, x < 2 ^ L.n ∧ x % 2 ^ L.pv < L.P ∧ ∃ i, i < L.d ∧
      ¬ OneHot (chunkF (R := R) L T i x) (L.wd i) :=
    Classical.byContradiction fun hno => hall fun x hx hxp i hi =>
      Classical.byContradiction fun hoh => hno ⟨x, hx, hxp, i, hi, hoh⟩
  obtain ⟨s, hs, hsne⟩ := mirror_witness h2 g hg0 hg1 (L.wd i) (chunkF (R := R) L T i x) hoh
  have hsl : s.length = L.wd i := tuples_length _ _ s hs
  have hshw := sh_wd_le L i hi
  have h0 : zero ∈ [zero, one, g] := by simp
  have h1 : one ∈ [zero, one, g] := by simp
  let τ : List R := bitsPt x L.n
  let α : List R := (List.range L.d).map (fun i' => (ind i i' : R))
  let r : List R := List.replicate (L.sh i) zero ++ s ++ List.replicate (L.w - L.sh i - L.wd i) zero
  have hτl : τ.length = L.n := length_bitsPt _ _
  have hαl : α.length = L.d := by simp [α]
  have hrl : r.length = L.w := by simp [r, hsl]; omega
  refine ⟨List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r, ?_, ?_⟩
  · have hr : r ∈ tuples [zero, one, g] L.w := by
      have := mem_tuples_append _ _ _ (replicate_mem_tuples _ zero h0 (L.w - L.sh i - L.wd i)) _ _
        (mem_tuples_append _ s _ hs _ _ (replicate_mem_tuples _ zero h0 (L.sh i)))
      rwa [show L.sh i + L.wd i + (L.w - L.sh i - L.wd i) = L.w by omega] at this
    exact mem_tuples_append _ _ _ hr _ _ (mem_tuples_append _ _ _ (bits_mem_tuples _ h0 h1 L.d _) _ _
      (mem_tuples_append _ _ _ (replicate_mem_tuples _ zero h0 1) _ _
        (mem_tuples_append _ _ _ (bits_mem_tuples _ h0 h1 L.n _) _ _ (replicate_mem_tuples _ zero h0 L.oτ))))
  · have hτ : τU L (List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r) = τ := by
      unfold τU
      rw [show List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r = List.replicate L.oτ zero ++ τ ++ ([zero] ++ α ++ r) by
        simp only [List.append_assoc]]
      exact seg_mid _ _ _ _ _ (by simp) hτl
    have hα : αU L (List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r) = α := by
      unfold αU
      rw [show List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r = (List.replicate L.oτ zero ++ τ ++ [zero]) ++ α ++ r by
        simp only [List.append_assoc]]
      exact seg_mid _ _ _ _ _ (by simp [hτl]; rfl) hαl
    have hr : rU L (List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r) = r := by
      unfold rU
      rw [show List.replicate L.oτ zero ++ τ ++ [zero] ++ α ++ r = (List.replicate L.oτ zero ++ τ ++ [zero] ++ α) ++ r ++ [] by
        simp only [List.append_assoc, List.append_nil]]
      exact seg_mid _ _ _ _ _ (by simp [hτl, hαl]; have : L.c1 = L.oτ + L.n + 1 + L.d := rfl; omega) hrl
    show Oof L T _ _ _ ≠ zero
    rw [hτ, hα, hr]
    unfold Oof
    rw [sumTo_single (k := x) _ hx (fun x' hx' hne => by
      rw [eqTab_bitsPt x L.n x' hx hx', ind_ne hne]; exact LawfulCommRing.zero_mul _),
      eqTab_bitsPt x L.n x hx hx, ind_self, one_mul]
    rw [sumTo_single (k := i) _ hi (fun i' hi' hne => by
      rw [getD_range_ind L.d i i' hi', ind_ne hne]; exact LawfulCommRing.zero_mul _),
      getD_range_ind L.d i i hi, ind_self, one_mul]
    have hsl' : sl L r i = s := by
      show ((List.replicate (L.sh i) zero ++ s ++ List.replicate (L.w - L.sh i - L.wd i) zero).drop (L.sh i)).take
        (L.wd i) = s
      rw [List.append_assoc, List.drop_left' (List.length_replicate ..), List.take_left' hsl]
    have hreal : realRow L.pv L.P x = (one : R) := by
      unfold realRow portRows; rw [ite_eq_left hxp]
    unfold chE miE
    rw [hsl', hreal, one_mul]
    exact hsne

/-- The grid of `FL`: it holds `0` and `1`, and two different lists of at most `K` values have
different combinations by the powers of one of its points. -/
structure Separates (G : List R) (K : Nat) : Prop where
  zero_mem : zero ∈ G
  one_mem : one ∈ G
  sep : ∀ as bs : List R, as.length = bs.length → as.length ≤ K → as ≠ bs → ∃ s ∈ G, Spine.rlc s as ≠ Spine.rlc s bs

/-- `K` distinct values, with `0` and `1`. -/
theorem separates_of (S : List R) (hS : S.Nodup) (K : Nat) (h : K ≤ S.length) : Separates (zero :: one :: S) K where
  zero_mem := by simp
  one_mem := by simp
  sep as bs hl hK hne := by
    obtain ⟨s, hs, hr⟩ := exists_separating S hS as bs hl (Nat.le_trans hK h) hne
    exact ⟨s, by simp [hs], hr⟩

/-- Every chunk one-hot and a misread port: a point, Boolean but for the coin of `γ`, where the
lookup defect is the difference of the two tuples' combinations of one bit a coordinate. -/
theorem fl_witness (G : List R) (hG : Separates G L.K) (hv : L.Valid) (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64)
    (hall : AllOneHot (R := R) L T) (hbad : ¬ Good L T) :
    ∃ c ∈ tuples G L.c1, FL (R := R) L T c ≠ zero := by
  apply Classical.byContradiction
  intro hno
  apply hbad
  intro u hu p hp
  have hP := hv.pvP
  have hp' : p < 2 ^ L.pv := Nat.lt_of_lt_of_le hp hP
  have hx0 : p + 2 ^ L.pv * u < 2 ^ L.n := by
    show _ < 2 ^ (L.pv + L.m)
    rw [Nat.pow_add]
    calc p + 2 ^ L.pv * u < 2 ^ L.pv + 2 ^ L.pv * u := by omega
      _ = 2 ^ L.pv * (u + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ L.pv * 2 ^ L.m := Nat.mul_le_mul_left _ hu
  have hmod : (p + 2 ^ L.pv * u) % 2 ^ L.pv = p := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']
  have hone := hall _ hx0 (by rw [hmod]; exact hp)
  let σs : List Nat := (List.range L.d).map (fun i => if hi : i < L.d then Classical.choose (hone i hi) else 0)
  have hσs : ∀ i, i < L.d → σs.getD i 0 < 2 ^ L.wd i ∧
      ∀ v, v < 2 ^ L.wd i → chunkF (R := R) L T i (p + 2 ^ L.pv * u) v = ind (σs.getD i 0) v := by
    intro i hi
    have e : σs.getD i 0 = Classical.choose (hone i hi) := by
      rw [getD_map_lt _ _ i (by simpa using hi) 0 0, getD_lt _ _ (by simpa using hi), List.getElem_range,
        dite_eq_left hi]
    rw [e]
    exact Classical.choose_spec (hone i hi)
  have hσl : σs.length = L.ws.length := by simp [σs, Shape.d]
  have hσ : combine L.ws σs < 2 ^ L.w := combine_lt _ _ hσl (fun i hi => (hσs i hi).1)
  refine ⟨combine L.ws σs, hσ, fun i hi v hvi => ?_, fun hen => ?_⟩
  · -- the chunk pattern of `σ`
    have hdig := combine_digit L.ws σs i hσl (fun k hk => (hσs k hk).1) hi
    show _ = decide (v = combine L.ws σs / 2 ^ (L.ws.take i).sum % 2 ^ L.ws.getD i 0)
    rw [hdig]
    have hc := (hσs i hi).2 v hvi
    have hal := hv.aligned i hi
    have hle := off_wd_le L hv i hi
    have hoff : 2 ^ L.wd i * (L.off i / 2 ^ L.wd i) = L.off i := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)
    unfold chunkF ind at hc
    rw [hoff, bits_word T.pW _ _ (by omega)] at hc
    unfold wordBits at hc
    unfold ptrWord
    rw [Nat.add_comm (L.off i) v]
    exact bitVal_inj hc
  · -- an enabled port reads its entry
    apply Classical.byContradiction
    intro hne
    have hvl := hv.valLen p hp
    have hlenP : (portTuple L T p u).length = L.K := by
      unfold portTuple Shape.K; simp [hvl]
    have hlenE := entryTuple_length L T (combine L.ws σs)
    obtain ⟨c0, hc0, hcne⟩ : ∃ c0, c0 < L.K ∧
        (entryTuple L T (combine L.ws σs)).getD c0 0 ≠ (portTuple L T p u).getD c0 0 := by
      apply Classical.byContradiction
      intro h
      apply hne
      apply List.ext_getElem (hlenP.trans hlenE.symm)
      intro k h1 h2
      have := Classical.byContradiction (fun hk => h ⟨k, by omega, hk⟩)
      rw [getD_lt _ _ h2, getD_lt _ _ h1] at this
      exact this.symm
    have hE : (entryTuple L T (combine L.ws σs)).getD c0 0 < 2 ^ 64 := by
      have hlt : c0 < (entryTuple L T (combine L.ws σs)).length := by omega
      rw [getD_lt _ _ hlt]
      have hy := List.getElem_mem hlt
      generalize (entryTuple L T (combine L.ws σs))[c0] = y at hy
      unfold entryTuple at hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · split at hy
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact (hT _).1
        · rw [List.eq_of_mem_replicate hy]; exact Nat.two_pow_pos 64
      · have := hv.w32
        exact Nat.lt_of_lt_of_le hσ (Nat.pow_le_pow_right (by decide) (by omega))
    have hPw : (portTuple L T p u).getD c0 0 < 2 ^ 64 := by
      have hlt : c0 < (portTuple L T p u).length := by omega
      rw [getD_lt _ _ hlt]
      have hy := List.getElem_mem hlt
      generalize (portTuple L T p u)[c0] = y at hy
      unfold portTuple at hy
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hy
      rcases hy with ⟨q, _, rfl⟩ | rfl <;> exact (hT _).2
    obtain ⟨b, hb, hbne⟩ := wordBits_differ (R := R) hE hPw hcne
    -- the point: `γ` the powers of a coin that tells the two tuples' bits `b` apart
    let τ : List R := bitsPt (p + 2 ^ L.pv * u) L.n
    let tb : List R := bitsPt b 6
    have hτl : τ.length = L.n := length_bitsPt _ _
    have htbl : tb.length = 6 := length_bitsPt _ _
    have h0 := hG.zero_mem
    have h1 := hG.one_mem
    have hdiff : (entryTuple L T (combine L.ws σs)).map (compress tb) ≠ (portTuple L T p u).map (compress tb) := fun h => by
      apply hbne
      have := congrArg (·.getD c0 zero) h
      rw [getD_map_lt _ _ c0 (by omega) zero 0, getD_map_lt _ _ c0 (by omega) zero 0, compress_bitsPt b _ hb,
        compress_bitsPt b _ hb] at this
      rw [this]
      exact LawfulCommRing.sub_self _
    obtain ⟨s, hs, hsne⟩ := hG.sep _ _ (by rw [List.length_map, List.length_map, hlenE, hlenP])
      (by rw [List.length_map, hlenE]; exact Nat.le_refl _) hdiff
    refine hno ⟨tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero, ?_, ?_⟩
    · exact mem_tuples_append _ _ _ (replicate_mem_tuples _ zero h0 L.d) _ _
        (mem_tuples_append _ [one] 1 (mem_tuples_of _ [one] (by simpa using h1)) _ _
          (mem_tuples_append _ _ _ (bits_mem_tuples _ h0 h1 L.n _) _ _
            (mem_tuples_append _ [s] 1 (mem_tuples_of _ [s] (by simpa using hs)) _ _
              (bits_mem_tuples _ h0 h1 6 _))))
    · have hτb : τbU (tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero) = tb := by
        unfold τbU
        simp only [List.append_assoc]
        exact List.take_left' htbl
      have hγ : γU L (tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero) = pows s L.K := by
        unfold γU
        rw [show tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero = tb ++ [s] ++ (τ ++ [one] ++ List.replicate L.d zero) by
          simp only [List.append_assoc]]
        rw [getD_mid _ _ _ htbl]
      have hτ : τU L (tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero) = τ := by
        unfold τU
        rw [show tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero = (tb ++ [s]) ++ τ ++ ([one] ++ List.replicate L.d zero) by
          simp only [List.append_assoc]]
        exact seg_mid _ _ _ _ _ (by simp [htbl]; rfl) hτl
      have hμ : μU L (tb ++ [s] ++ τ ++ [one] ++ List.replicate L.d zero) = one := by
        unfold μU
        exact getD_mid _ _ _ (by simp [htbl, hτl]; have : L.oμ = 7 + L.n := rfl; omega) _
      have hen' : enRow (R := R) L T (p + 2 ^ L.pv * u) = one := by
        unfold enRow
        rw [portRows_at _ _ _ _ _ hp hP, hen]
        rfl
      have haTab : ∀ j, j < 2 ^ L.w → aTab L T τ one j = ind (combine L.ws σs) j := by
        intro j hj
        unfold aTab
        rw [sumTo_single (k := p + 2 ^ L.pv * u) _ hx0 (fun x hx hne => by
          rw [eqTab_bitsPt _ L.n x hx0 hx, ind_ne hne]; exact LawfulCommRing.zero_mul _),
          eqTab_bitsPt _ L.n _ hx0 hx0, ind_self, one_mul, one_mul, hen', one_mul]
        exact prodW_ind L.ws _ σs hσl (fun i hi => hσs i hi) j hj
      have hRof : Rof L T tb (pows s L.K) τ one = vRow L T tb (pows s L.K) (p + 2 ^ L.pv * u) := by
        unfold Rof
        rw [sumTo_single (k := p + 2 ^ L.pv * u) _ hx0 (fun x hx hne => by
          rw [eqTab_bitsPt _ L.n x hx0 hx, ind_ne hne]; exact LawfulCommRing.zero_mul _),
          eqTab_bitsPt _ L.n _ hx0 hx0, ind_self, one_mul, one_mul, hen', one_mul]
      have hM : mTab L T tb (pows s L.K) (combine L.ws σs) = Spine.rlc s ((entryTuple L T (combine L.ws σs)).map (compress tb)) := by
        unfold mTab coord
        exact linComb_pows s _ _ (by rw [List.length_map, hlenE]; exact Nat.le_refl _)
      have hV : vRow L T tb (pows s L.K) (p + 2 ^ L.pv * u) = Spine.rlc s ((portTuple L T p u).map (compress tb)) := by
        unfold vRow
        rw [linComb_pows s _ _ (by simp)]
        congr 1
        apply List.ext_getElem (by simp [hlenP])
        intro c h1' h2'
        have hc : c < L.K := by simpa using h1'
        rw [List.getElem_map, List.getElem_map, List.getElem_range]
        unfold coRow
        rw [portRows_at _ _ _ _ _ hp hP]
        congr 1
        rw [← getD_lt _ 0 (by omega : c < (portTuple L T p u).length)]
        unfold portTuple Shape.colW
        rw [show (L.valW p).map (fun q => hostWord L T u q) ++ [hostWord L T u (L.addrW p)]
            = (L.valW p ++ [L.addrW p]).map (fun q => hostWord L T u q) by simp,
          getD_map_lt _ _ c (by simp [hvl]; unfold Shape.K at hc; omega) 0 0, List.cons_append,
          Nat.add_comm 1 c, List.getD_cons_succ]
      unfold FL
      rw [ite_eq_left hall, hτb, hγ, hτ, hμ,
        sumTo_single (k := combine L.ws σs) _ hσ (fun j hj hne => by
          rw [haTab j hj, ind_ne hne]; exact LawfulCommRing.zero_mul _),
        haTab _ hσ, ind_self, one_mul, hRof, hM, hV]
      exact fun h => hsne (eq_of_sub_eq_zero h)

/-- **A false relation is a nonzero grid point.** -/
theorem bad_witness (G : List R) (hG : Separates G L.K) (h2 : Char2 R) (hv : L.Valid) (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64)
    (g : R) (hg0 : g ≠ zero) (hg1 : g ≠ one) (hbad : ¬ Good L T) :
    (∃ c ∈ tuples G L.c1, FL (R := R) L T c ≠ zero) ∨
      (∃ c ∈ tuples [zero, one, g] (L.c1 + L.w), FO (R := R) L T c ≠ zero) := by
  by_cases hall : AllOneHot (R := R) L T
  · exact Or.inl (fl_witness L T G hG hv hT hall hbad)
  · exact Or.inr (fo_witness L T h2 g hg0 hg1 hall)

end Witness

#assert_std_axioms pd_FL pd_FO separates_of bad_witness

end One

end Dsig.Piop.PointerLink

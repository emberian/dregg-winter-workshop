-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCLoops
import Dsig.Crypto.WhirProtocol
import Dsig.Tactics.StdAxioms

/-! # The compiled WHIR verifier's kernels at the model are `Dsig.Crypto.Whir`'s

What the pieces of `Dsig.Verifier.WhirC` compute at the model instance
(`Dsig.Verifier.WhirCModel.instModel`), in the terms of the protocol's model
`Dsig.Crypto.WhirProtocol`:

* `quad_model`, `eq1_model`: the sum-check step is `quadStep`, the factor of `eq` is `eq1`.
* `forN_nat`: a loop whose step reads its index as a number is a fold over `List.range'`.
* `pushPow_pushed`: `pushPow y n`, when it ends live, pushed `powPoint y n`.
* `eqProd_model`: the product `termW` takes over the head of a point is `eqEval` of the two
  slices of the scratch list.
* `hornerC_model`: `hornerC` is `UniPoly.evalCoeffs` of the slice of the scratch list.
* `mleLayer_pushed`, `mleGo_pushed`: a layer of `mleGo` pushes `foldC`, and `mleGo`, when it ends
  live, pushed `mleC` of the coefficients at the point, last.
* `termW_pushed`: `termW`, when it ends live, pushed a weight term's value without its
  coefficient, `eqEval` of the point's head and the challenges times `mleC` of the final
  coefficients at its tail, last.

`toF` reads a handle of the model as the element it is.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

/-- `n` entries of `l` from `p`. -/
def sl {α : Type} (l : List α) (p n : Nat) : List α := (l.drop p).take n

theorem sl_zero {α : Type} (l : List α) (p : Nat) : sl l p 0 = [] := by simp [sl]

theorem sl_succ {α : Type} (l : List α) (p n : Nat) (h : p < l.length) :
    sl l p (n + 1) = l[p] :: sl l (p + 1) n := by
  unfold sl
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

theorem getD_lt {α : Type} (l : List α) (p : Nat) (z : α) (h : p < l.length) : l.getD p z = l[p] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem toNat_add_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_one : (1 : UInt64).toNat = 1 := rfl

/-- **A loop whose step reads its index as a number** is a fold over the numbers. -/
theorem forN_nat {α : Type} (f : UInt64 → α → α) (g : Nat → α → α) (i n : UInt64) (a : α)
    (hb : i.toNat + n.toNat < 2 ^ 64)
    (hf : ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < i.toNat + n.toNat → ∀ a, f j a = g j.toNat a) :
    forN f i n a = (List.range' i.toNat n.toNat).foldl (fun a j => g j a) a := by
  generalize hk : n.toNat = k
  induction k generalizing i n a with
  | zero =>
    rw [forN]; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]; rfl
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    have hn1 : (n - 1).toNat = k := by rw [toNat_pred hn]; omega
    rw [forN]; simp only [hn, ↓reduceDIte]
    rw [ih (i + 1) (n - 1) (f i a) (by rw [hi1, hn1]; omega)
      (fun j h1 h2 => hf j (by rw [hi1] at h1; omega) (by rw [hi1, hn1] at h2; omega)) hn1]
    rw [hi1, hf i (Nat.le_refl _) (by omega)]
    rfl

section model

variable {F Dg S : Type}

/-- A loop whose steps keep a refused token refused, when it ends live, started live. -/
theorem forN_live (f : UInt64 → Tok F Dg S → Tok F Dg S) (hf : ∀ j t, (f j t).err = 0 → t.err = 0)
    (i n : UInt64) (t : Tok F Dg S) (hl : (forN f i n t).err = 0) : t.err = 0 := by
  generalize hk : n.toNat = k
  induction k generalizing i n t with
  | zero =>
    rw [forN] at hl; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl; exact hl
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [forN] at hl; simp only [hn, ↓reduceDIte] at hl
    exact hf i t (ih (i + 1) (n - 1) (f i t) hl (by rw [toNat_pred hn]; omega))

/-- A live loop of pushes from a token with room ends with room. -/
theorem forN_push_cap (g : UInt64 → F) (f : UInt64 → Tok F Dg S → Tok F Dg S)
    (hf : ∀ j t, f j t = pushM t (g j)) (i n : UInt64) (t : Tok F Dg S)
    (hl : (forN f i n t).err = 0) (hcap : t.s.length < cap) : (forN f i n t).s.length < cap := by
  generalize hk : n.toNat = k
  cases k with
  | zero =>
    have : forN f i n t = t := by rw [forN]; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]
    rw [this]; exact hcap
  | succ k =>
    rw [forN_snoc f i n t k hk, hf] at hl ⊢
    exact (pushM_pushed hl).2.2

variable [LawfulField F]

/-- The product of `eq1` over two runs of a list, from index `s`. -/
theorem foldl_eq1 (l : List F) (a b : Nat) : ∀ (n s : Nat) (acc : F),
    a + s + n ≤ l.length → b + s + n ≤ l.length →
    (List.range' s n).foldl (fun acc j => mul acc (Whir.eq1 (l.getD (a + j) zero) (l.getD (b + j) zero))) acc
      = mul acc (Whir.eqEval (sl l (a + s) n) (sl l (b + s) n))
  | 0, s, acc, _, _ => by
    rw [sl_zero, sl_zero]
    simp only [List.range'_zero, List.foldl_nil, Whir.eqEval]
    exact (LawfulCommRing.mul_one acc).symm
  | n + 1, s, acc, ha, hb => by
    rw [List.range'_succ, List.foldl_cons, foldl_eq1 l a b n (s + 1) _ (by omega) (by omega)]
    rw [sl_succ l (a + s) n (by omega), sl_succ l (b + s) n (by omega)]
    simp only [Whir.eqEval]
    rw [getD_lt l (a + s) zero (by omega), getD_lt l (b + s) zero (by omega), LawfulCommRing.mul_assoc]
    rfl

/-- Horner's rule from the last coefficient is `evalCoeffs`. -/
theorem foldl_horner (y : F) : ∀ (c : List F) (acc : F),
    c.reverse.foldl (fun acc x => add (mul acc y) x) acc
      = add (UniPoly.evalCoeffs c y) (mul acc (ringPow y c.length))
  | [], acc => by
    simp only [List.reverse_nil, List.foldl_nil, UniPoly.evalCoeffs, List.length_nil, ringPow]
    rw [LawfulCommRing.mul_one, LawfulCommRing.zero_add]
  | x :: c, acc => by
    rw [List.reverse_cons, List.foldl_append, foldl_horner y c acc]
    simp only [List.foldl_cons, List.foldl_nil, UniPoly.evalCoeffs, List.length_cons, ringPow]
    rw [LawfulCommRing.right_distrib, LawfulCommRing.add_comm, ← LawfulCommRing.add_assoc,
      LawfulCommRing.mul_comm (UniPoly.evalCoeffs c y) y, LawfulCommRing.mul_assoc,
      LawfulCommRing.mul_comm (ringPow y c.length) y]

/-- The entries of a run read from its last to its first are the run reversed. -/
theorem map_rev_sl (l : List F) : ∀ (n p : Nat), p + n ≤ l.length →
    (List.range' 0 n).map (fun u => l.getD (p + (n - 1 - u)) zero) = (sl l p n).reverse
  | 0, p, _ => by rw [sl_zero]; rfl
  | n + 1, p, h => by
    rw [List.range'_concat, List.map_append, sl_succ l p n (by omega), List.reverse_cons,
      ← map_rev_sl l n (p + 1) (by omega)]
    congr 1
    · apply List.map_congr_left
      intro u hu
      have hu' : u < n := by have := List.mem_range'_1.1 hu; omega
      show l.getD (p + (n + 1 - 1 - u)) zero = l.getD (p + 1 + (n - 1 - u)) zero
      congr 1; omega
    · show [l.getD (p + (n + 1 - 1 - (0 + 1 * n))) zero] = [l[p]]
      rw [← getD_lt l p zero (by omega)]
      congr 2; omega

theorem getD_snoc {α : Type} (l : List α) (v z : α) : (l ++ [v]).getD l.length z = v := by
  simp [List.getD_eq_getElem?_getD]

theorem sl_length {α : Type} (l : List α) (p n : Nat) (h : p + n ≤ l.length) : (sl l p n).length = n := by
  unfold sl; rw [List.length_take, List.length_drop]; omega

theorem sl_getD {α : Type} (l : List α) (p n i : Nat) (z : α) (hi : i < n) :
    (sl l p n).getD i z = l.getD (p + i) z := by
  unfold sl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp only [hi, ↓reduceIte]

theorem sl_append_left {α : Type} (a b : List α) (p n : Nat) (h : p + n ≤ a.length) :
    sl (a ++ b) p n = sl a p n := by
  unfold sl
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem sl_append_right {α : Type} (a b : List α) : sl (a ++ b) a.length b.length = b := by
  unfold sl; rw [List.drop_left, List.take_length]

/-- `foldC`, entry by entry. -/
theorem foldC_eq_map (p : F) : ∀ (c : List F),
    Whir.foldC p c = (List.range ((c.length + 1) / 2)).map (fun j =>
      if 2 * j + 1 < c.length then add (c.getD (2 * j) zero) (mul p (c.getD (2 * j + 1) zero))
      else c.getD (2 * j) zero)
  | [] => by simp [Whir.foldC]
  | [a] => by simp [Whir.foldC, List.range_succ]
  | a :: b :: rest => by
    have ih := foldC_eq_map p rest
    have hl : ((a :: b :: rest).length + 1) / 2 = (rest.length + 1) / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [hl, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Whir.foldC]
    congr 1
    rw [ih]
    apply List.map_congr_left
    intro j _
    have e1 : 2 * Nat.succ j = 2 * j + 1 + 1 := by omega
    have e2 : 2 * Nat.succ j + 1 = 2 * j + 1 + 1 + 1 := by omega
    simp only [Function.comp, e1, List.getD_cons_succ, List.length_cons]
    by_cases h : 2 * j + 1 < rest.length
    · have h' : 2 * j + 1 + 1 + 1 < rest.length + 1 + 1 := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ (2 * j + 1 + 1 + 1 < rest.length + 1 + 1) := by omega
      simp only [h, h', ↓reduceIte]

theorem foldC_length (p : F) (c : List F) : (Whir.foldC p c).length = (c.length + 1) / 2 := by
  rw [foldC_eq_map]; simp

theorem toNat_two_mul (x : UInt64) (h : 2 * x.toNat < 2 ^ 64) : (2 * x).toNat = 2 * x.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by exact h)]; rfl

theorem toNat_zero_add_ofNat (j : Nat) (h : j < 2 ^ 64) : ((0 : UInt64) + UInt64.ofNat j).toNat = j := by
  rw [toNat_add_lt _ _ (by rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)]; simpa using h),
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)]
  simp

variable [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- A handle of the model as the element it is. -/
def toF {W : World F Dg S} {words : List UInt64} {claims : List (List F × F)} {pf : Proof F Dg}
    (x : V W words claims pf) : F := x

/-- The sum-check step is the protocol's. -/
theorem quad_model (c c0 c2 r : F) :
    quad (H := V W words claims pf) c c0 c2 r = Whir.quadStep c c0 c2 r := rfl

/-- The one-variable factor of `eq` is the protocol's. -/
theorem eq1_model (a b : F) : WhirC.eq1 (H := V W words claims pf) a b = Whir.eq1 a b := rfl

/-- **`pushPow y n`, when it ends live, pushed `powPoint y n` onto a live token.** -/
theorem pushPow_pushed (y : V W words claims pf) (n : UInt64) (t : Tok F Dg S)
    (hl : (pushPow y n t).err = 0) :
    Pushed t (pushPow y n t) (Whir.powPoint (F := F) y n.toNat) ∧ t.err = 0 := by
  generalize hk : n.toNat = k
  induction k generalizing y n t with
  | zero =>
    rw [pushPow] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    exact ⟨Pushed.refl t, hl⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [pushPow] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨hp, h0⟩ := ih (Ops.mul y y) (n - 1) (Ops.push t y) hl (by rw [toNat_pred hn]; omega)
    obtain ⟨hp1, h01, _⟩ := pushM_pushed (t := t) (h := y) h0
    exact ⟨hp1.trans hp, h01⟩

/-- **The product `termW` takes over a point's head is `eqEval`** of the `n` scratch entries from
`a` and from `b`. -/
theorem eqProd_model (t : Tok F Dg S) (a b n : UInt64) (acc : V W words claims pf)
    (ha : a.toNat + n.toNat ≤ t.s.length) (hb : b.toNat + n.toNat ≤ t.s.length) (hcap : t.s.length < cap) :
    forN (fun j (acc : V W words claims pf) => Ops.mul acc (WhirC.eq1 (Ops.get t (a + j)) (Ops.get t (b + j)))) 0 n acc
      = mul (toF acc) (Whir.eqEval (sl t.s a.toNat n.toNat) (sl t.s b.toNat n.toNat)) := by
  have hc : cap < 2 ^ 64 := by decide
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [forN_nat _ (fun j (acc : V W words claims pf) =>
      (mul (toF acc) (Whir.eq1 (t.s.getD (a.toNat + j) zero) (t.s.getD (b.toNat + j) zero)) : F))
    0 n acc (by rw [h0]; have := n.toNat_lt; omega)]
  · rw [h0]
    exact foldl_eq1 t.s a.toNat b.toNat n.toNat 0 acc (by omega) (by omega)
  · intro j _ hj acc
    rw [h0] at hj
    show mul (toF acc) (Whir.eq1 (getM t (a + j)) (getM t (b + j))) = _
    unfold getM
    rw [toNat_add_lt a j (by omega), toNat_add_lt b j (by omega)]

/-- **`hornerC` is `evalCoeffs`** of the `n` scratch entries from `fb`. -/
theorem hornerC_model (t : Tok F Dg S) (fb n : UInt64) (y : V W words claims pf)
    (hfb : fb.toNat + n.toNat ≤ t.s.length) (hcap : t.s.length < cap) :
    toF (hornerC t fb n y) = UniPoly.evalCoeffs (sl t.s fb.toNat n.toNat) (toF y) := by
  have hc : cap < 2 ^ 64 := by decide
  have h0 : (0 : UInt64).toNat = 0 := rfl
  unfold hornerC
  rw [forN_nat _ (fun u (acc : V W words claims pf) =>
      (add (mul (toF acc) (toF y)) (t.s.getD (fb.toNat + (n.toNat - 1 - u)) zero) : F))
    0 n _ (by rw [h0]; have := n.toNat_lt; omega)]
  · rw [h0]
    have hm := List.foldl_map (f := fun u => t.s.getD (fb.toNat + (n.toNat - 1 - u)) zero)
      (g := fun (acc x : F) => add (mul acc (toF y)) x) (l := List.range' 0 n.toNat) (init := (zero : F))
    rw [map_rev_sl t.s n.toNat fb.toNat hfb, foldl_horner] at hm
    have hz : mul (zero : F) (ringPow (toF y) (sl t.s fb.toNat n.toNat).length) = zero :=
      LawfulCommRing.zero_mul _
    rw [hz, LawfulCommRing.add_zero] at hm
    exact hm.symm
  · intro u _ hu acc
    rw [h0] at hu
    have h1 : (1 : UInt64) ≤ n := UInt64.le_iff_toNat_le.2 (by rw [toNat_one]; omega)
    have hn1 : (n - 1).toNat = n.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ h1, toNat_one]
    have hu1 : u ≤ n - 1 := UInt64.le_iff_toNat_le.2 (by rw [hn1]; omega)
    have hsub : (n - 1 - u).toNat = n.toNat - 1 - u.toNat := by rw [UInt64.toNat_sub_of_le _ _ hu1, hn1]
    show add (mul (toF acc) (toF y)) (getM t (fb + (n - 1 - u))) = _
    unfold getM
    rw [toNat_add_lt fb _ (by rw [hsub]; omega), hsub]

/-- **One layer of `mleGo` is `foldC`**: when it ends live, `mleLayer` pushed `foldC p` of the `L`
entries of `t0` from `src` onto a live token. -/
theorem mleLayer_pushed (t0 : Tok F Dg S) (src L : UInt64) (p : V W words claims pf) (t : Tok F Dg S)
    (hsrc : src.toNat + L.toNat ≤ t0.s.length) (hcap0 : t0.s.length < cap)
    (hl : (mleLayer t0 src L p t).err = 0) :
    Pushed t (mleLayer t0 src L p t) (Whir.foldC (toF p) (sl t0.s src.toNat L.toNat)) ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  have hN : ((L + 1) / 2).toNat = (L.toNat + 1) / 2 := by
    rw [UInt64.toNat_div, toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]; rfl
  unfold mleLayer at hl ⊢
  obtain ⟨hp, h0⟩ := forN_pushed
    (fun j => (if 2 * j + 1 < L then add (getM t0 (src + 2 * j)) (mul (toF p) (getM t0 (src + 2 * j + 1)))
      else getM t0 (src + 2 * j) : F))
    _ (fun _ _ => rfl) 0 ((L + 1) / 2) t hl
  refine ⟨?_, h0⟩
  have hlist : (List.range ((L + 1) / 2).toNat).map (fun j =>
        (if 2 * (0 + UInt64.ofNat j) + 1 < L then
          add (getM t0 (src + 2 * (0 + UInt64.ofNat j))) (mul (toF p) (getM t0 (src + 2 * (0 + UInt64.ofNat j) + 1)))
        else getM t0 (src + 2 * (0 + UInt64.ofNat j)) : F))
      = Whir.foldC (toF p) (sl t0.s src.toNat L.toNat) := by
    rw [foldC_eq_map, sl_length _ _ _ hsrc, hN]
    apply List.map_congr_left
    intro j hj
    have hj' : j < (L.toNat + 1) / 2 := List.mem_range.1 hj
    have hjn : ((0 : UInt64) + UInt64.ofNat j).toNat = j := toNat_zero_add_ofNat j (by omega)
    have h2j : (2 * ((0 : UInt64) + UInt64.ofNat j)).toNat = 2 * j := by
      rw [toNat_two_mul _ (by rw [hjn]; omega), hjn]
    have h2j1 : (2 * ((0 : UInt64) + UInt64.ofNat j) + 1).toNat = 2 * j + 1 := by
      rw [toNat_add_lt _ _ (by rw [h2j, toNat_one]; omega), h2j, toNat_one]
    have hcond : (2 * ((0 : UInt64) + UInt64.ofNat j) + 1 < L) ↔ 2 * j + 1 < L.toNat := by
      rw [UInt64.lt_iff_toNat_lt, h2j1]
    have ha : getM t0 (src + 2 * ((0 : UInt64) + UInt64.ofNat j)) = (sl t0.s src.toNat L.toNat).getD (2 * j) zero := by
      unfold getM
      rw [toNat_add_lt _ _ (by rw [h2j]; omega), h2j, sl_getD _ _ _ _ _ (by omega)]
    by_cases hlt : 2 * j + 1 < L.toNat
    · have hb : getM t0 (src + 2 * ((0 : UInt64) + UInt64.ofNat j) + 1)
          = (sl t0.s src.toNat L.toNat).getD (2 * j + 1) zero := by
        unfold getM
        rw [toNat_add_lt _ _ (by rw [toNat_add_lt _ _ (by rw [h2j]; omega), h2j, toNat_one]; omega),
          toNat_add_lt _ _ (by rw [h2j]; omega), h2j, toNat_one, sl_getD _ _ _ _ _ hlt, Nat.add_assoc]
      simp only [hcond.2 hlt, hlt, ↓reduceIte, ha, hb]
    · have hno : ¬ (2 * ((0 : UInt64) + UInt64.ofNat j) + 1 < L) := fun h => hlt (hcond.1 h)
      simp only [hno, hlt, ↓reduceIte, ha]
  rw [hlist] at hp
  exact hp

theorem mleLayer_live (t0 : Tok F Dg S) (src L : UInt64) (p : V W words claims pf) (t : Tok F Dg S)
    (hl : (mleLayer t0 src L p t).err = 0) : t.err = 0 := by
  unfold mleLayer at hl
  exact forN_live _ (fun _ _ h => (pushM_live h).1) _ _ _ hl

theorem mleLayer_cap (t0 : Tok F Dg S) (src L : UInt64) (p : V W words claims pf) (t : Tok F Dg S)
    (hl : (mleLayer t0 src L p t).err = 0) (hcap : t.s.length < cap) :
    (mleLayer t0 src L p t).s.length < cap := by
  unfold mleLayer at hl ⊢
  exact forN_push_cap
    (fun j => (if 2 * j + 1 < L then add (getM t0 (src + 2 * j)) (mul (toF p) (getM t0 (src + 2 * j + 1)))
      else getM t0 (src + 2 * j) : F))
    _ (fun _ _ => rfl) 0 ((L + 1) / 2) t hl hcap

theorem mleGo_live (pb j n src L : UInt64) (t : Tok F Dg S)
    (hl : (mleGo (H := V W words claims pf) pb j n src L t).err = 0) : t.err = 0 := by
  generalize hk : n.toNat = k
  induction k generalizing j n src L t with
  | zero =>
    rw [mleGo] at hl; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl
    exact (pushM_live hl).1
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [mleGo] at hl; simp only [hn, ↓reduceDIte] at hl
    exact mleLayer_live W words claims pf _ _ _ _ _ (ih _ _ _ _ _ hl (by rw [toNat_pred hn]; omega))

/-- **`mleGo` is `mleC`**: when it ends live, it pushed, last, the multilinear polynomial with
the `L` coefficients at `src` at the point of the `n` entries from `pb + j`. -/
theorem mleGo_pushed (pb j n src L : UInt64) (t : Tok F Dg S)
    (hsrc : src.toNat + L.toNat ≤ t.s.length) (hpb : pb.toNat + j.toNat + n.toNat ≤ t.s.length)
    (hcap : t.s.length < cap)
    (hl : (mleGo (H := V W words claims pf) pb j n src L t).err = 0) :
    ∃ xs, Pushed t (mleGo (H := V W words claims pf) pb j n src L t)
        (xs ++ [Whir.mleC (sl t.s src.toNat L.toNat) (sl t.s (pb.toNat + j.toNat) n.toNat)])
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  rw [hk] at hpb
  induction k generalizing j n src L t with
  | zero =>
    rw [mleGo] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    obtain ⟨hp, h0, _⟩ := pushM_pushed hl
    refine ⟨[], ?_, h0⟩
    have hv : (if L == 0 then (zero : F) else getM t src) = Whir.mleC (sl t.s src.toNat L.toNat) (sl t.s (pb.toNat + j.toNat) 0) := by
      rw [sl_zero]
      show _ = (sl t.s src.toNat L.toNat).headD zero
      by_cases hL : L.toNat = 0
      · have hL0 : L = 0 := UInt64.toNat_inj.1 (by rw [hL]; rfl)
        rw [hL0]
        show (zero : F) = (sl t.s src.toNat (0 : UInt64).toNat).headD zero
        have : (0 : UInt64).toNat = 0 := rfl
        rw [this, sl_zero]; rfl
      · have hL0 : ¬ (L = 0) := fun h => hL (by rw [h]; rfl)
        have hbeq : (L == 0) = false := by simpa using hL0
        obtain ⟨m, hm⟩ : ∃ m, L.toNat = m + 1 := ⟨L.toNat - 1, by omega⟩
        rw [hbeq, hm, sl_succ _ _ _ (by omega)]
        show getM t src = _
        unfold getM
        rw [getD_lt _ _ _ (by omega)]; rfl
    rw [List.nil_append, ← hv]
    exact hp
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    have hn1 : (n - 1).toNat = k := by rw [toNat_pred hn]; omega
    rw [mleGo] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    have hl1 := mleGo_live W words claims pf _ _ _ _ _ _ hl
    have hpj : (pb + j).toNat = pb.toNat + j.toNat := toNat_add_lt _ _ (by omega)
    obtain ⟨hp1, h0⟩ := mleLayer_pushed W words claims pf t src L (Ops.get t (pb + j)) t hsrc hcap hl1
    have hcap1 := mleLayer_cap W words claims pf t src L (Ops.get t (pb + j)) t hl1 hcap
    have hlen : (Ops.len (H := V W words claims pf) t).toNat = t.s.length :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hN : ((L + 1) / 2).toNat = (L.toNat + 1) / 2 := by
      rw [UInt64.toNat_div, toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]; rfl
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    have hfl := foldC_length (toF (Ops.get (H := V W words claims pf) t (pb + j))) (sl t.s src.toNat L.toNat)
    rw [sl_length _ _ _ hsrc] at hfl
    obtain ⟨xs, hp2, _⟩ := ih (j + 1) (n - 1) (Ops.len (H := V W words claims pf) t) ((L + 1) / 2) _
      (by rw [hlen, hN, hp1.s, List.length_append, hfl]; omega) hcap1 hl
      (by rw [hj1, hp1.s, List.length_append]; omega) hn1
    refine ⟨Whir.foldC (toF (Ops.get (H := V W words claims pf) t (pb + j))) (sl t.s src.toNat L.toNat) ++ xs, ?_, h0⟩
    have hgoal := hp1.trans hp2
    rw [← List.append_assoc] at hgoal
    have hsl1 : sl (mleLayer t src L (Ops.get (H := V W words claims pf) t (pb + j)) t).s
        (Ops.len (H := V W words claims pf) t).toNat ((L + 1) / 2).toNat
        = Whir.foldC (toF (Ops.get (H := V W words claims pf) t (pb + j))) (sl t.s src.toNat L.toNat) := by
      rw [hlen, hN, hp1.s, ← hfl]; exact sl_append_right _ _
    have hsl2 : sl (mleLayer t src L (Ops.get (H := V W words claims pf) t (pb + j)) t).s
        (pb.toNat + (j + 1).toNat) k = sl t.s (pb.toNat + j.toNat + 1) k := by
      rw [hp1.s, hj1, sl_append_left _ _ _ _ (by omega), Nat.add_assoc]
    rw [hsl1, hsl2] at hgoal
    have hpt : sl t.s (pb.toNat + j.toNat) (k + 1) = toF (Ops.get (H := V W words claims pf) t (pb + j))
        :: sl t.s (pb.toNat + j.toNat + 1) k := by
      rw [sl_succ _ _ _ (by omega)]
      congr 1
      show _ = getM t (pb + j)
      unfold getM
      rw [hpj, getD_lt _ _ _ (by omega)]
    rw [hpt]
    exact hgoal

/-- The last scratch entry of a live token with room whose list ends in `v` is `v`. -/
theorem top_one (t : Tok F Dg S) (l : List F) (v : F) (hs : t.s = l ++ [v]) (hcap : t.s.length < cap) :
    toF (top (H := V W words claims pf) t 1) = v := by
  have hc : cap < 2 ^ 33 := by decide
  have hlen : t.s.length = l.length + 1 := by rw [hs]; simp
  have h1 : (UInt64.ofNat t.s.length).toNat = t.s.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have h2 : (UInt64.ofNat t.s.length - 1).toNat = l.length := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1, toNat_one]; omega)), h1, toNat_one]
    omega
  show getM t (UInt64.ofNat t.s.length - 1) = v
  unfold getM
  rw [h2, hs, getD_snoc]

/-- **`termW` is a weight term's value without its coefficient**: when it ends live it pushed,
last, `eq(head, r[off..]) · P(tail)` for the point at `pb` (its head the `mVars - off - finalVars`
entries from `pb`, its tail the `finalVars` after them), the challenges from `ra + off` and the
`finalDim` coefficients at `fb`. -/
theorem termW_pushed (ra fb off pb : UInt64) (t : Tok F Dg S)
    (hpb : pb.toNat + (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat
      + (finalVars (V W words claims pf)).toNat ≤ t.s.length)
    (hra : ra.toNat + off.toNat
      + (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat ≤ t.s.length)
    (hfb : fb.toNat + (finalDim (V W words claims pf)).toNat ≤ t.s.length)
    (hcap : t.s.length < cap)
    (hl : (termW (H := V W words claims pf) ra fb off pb t).err = 0) :
    ∃ xs, Pushed t (termW (H := V W words claims pf) ra fb off pb t)
        (xs ++ [mul
          (Whir.eqEval
            (sl t.s pb.toNat (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat)
            (sl t.s (ra.toNat + off.toNat)
              (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat))
          (Whir.mleC (sl t.s fb.toNat (finalDim (V W words claims pf)).toNat)
            (sl t.s (pb.toNat + (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat)
              (finalVars (V W words claims pf)).toNat))])
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  unfold termW at hl ⊢
  dsimp only at hl ⊢
  generalize hhd : mVars (V W words claims pf) - off - finalVars (V W words claims pf) = head at *
  obtain ⟨h1, hroom, _⟩ := pushM_live hl
  obtain ⟨hp, _, _⟩ := pushM_pushed hl
  have hph : (pb + head).toNat = pb.toNat + head.toNat := toNat_add_lt _ _ (by omega)
  have hro : (ra + off).toNat = ra.toNat + off.toNat := toNat_add_lt _ _ (by omega)
  have h0' : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨xs, hp1, h0⟩ := mleGo_pushed W words claims pf (pb + head) 0
    (finalVars (V W words claims pf)) fb (finalDim (V W words claims pf)) t hfb
    (by rw [hph, h0']; omega) hcap h1
  rw [hph, h0', Nat.add_zero] at hp1
  have htop := top_one W words claims pf _ _ _ (by rw [hp1.s, ← List.append_assoc]) (by omega)
  have he := eqProd_model W words claims pf t pb (ra + off) head (Ops.one : V W words claims pf)
    (by omega) (by rw [hro]; omega) hcap
  rw [hro] at he
  refine ⟨xs ++ [Whir.mleC (sl t.s fb.toNat (finalDim (V W words claims pf)).toNat)
    (sl t.s (pb.toNat + head.toNat) (finalVars (V W words claims pf)).toNat)], ?_, h0⟩
  have hgoal := hp1.trans hp
  have hval : toF (Ops.mul (H := V W words claims pf)
      (forN (fun j (acc : V W words claims pf) =>
        Ops.mul acc (WhirC.eq1 (Ops.get t (pb + j)) (Ops.get t (ra + off + j)))) 0 head (Ops.one : V W words claims pf))
      (top (H := V W words claims pf)
        (mleGo (H := V W words claims pf) (pb + head) 0 (finalVars (V W words claims pf)) fb (finalDim (V W words claims pf)) t) 1))
      = mul (Whir.eqEval (sl t.s pb.toNat head.toNat) (sl t.s (ra.toNat + off.toNat) head.toNat))
          (Whir.mleC (sl t.s fb.toNat (finalDim (V W words claims pf)).toNat)
            (sl t.s (pb.toNat + head.toNat) (finalVars (V W words claims pf)).toNat)) := by
    show mul (toF (forN _ 0 head (Ops.one : V W words claims pf))) (toF (top (H := V W words claims pf) _ 1)) = _
    rw [he, htop]
    show mul (mul (one : F) _) _ = _
    rw [LawfulCommRing.one_mul]
  rw [← hval]
  exact hgoal

end model

#assert_std_axioms forN_nat quad_model eq1_model pushPow_pushed foldl_eq1 eqProd_model foldl_horner
  map_rev_sl hornerC_model foldC_eq_map forN_live forN_push_cap mleLayer_pushed mleGo_pushed
  termW_pushed

end Dsig.Verifier.WhirCModel

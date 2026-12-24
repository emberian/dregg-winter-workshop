-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCFrame

/-! # The compiled WHIR verifier's fold of an opened fiber is `foldWs`

A word on the `2^d` powers of `w` is opened at a fiber, the `2^k` values at the points `x z^s` for
`x = w^q` and `z = w^(2^(d-k))`; `foldGo` folds them by `k` challenges on the scratch list.

* `foldLeaf1`, `foldLeaf`: one fold of the list of a fiber's values, and its folds by a list of
  challenges.
* `foldLayer_pushed`, `foldGo_model`: a layer of `foldGo` pushes `foldLeaf1`, and `foldGo`, when it
  ends live, pushed last the one value `foldLeaf` leaves.
* `foldLeaf1_fiber`, `foldLeaf_eq_foldWs`: one fold of the fiber of `q` is the fiber of `q` in the
  folded word `foldW`, so `foldLeaf` of a fiber is `Whir.foldWs` at `q`.
* `emb_fsqN`, `emb_fpow`, `emb_gen_pow`: the code's repeated squaring and power are the field's, and
  the generator of `2^d` points to the `2^k` is the generator of `2^(d-k)` points.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- One fold of an opened fiber `l` (of `2 h` values) at `r`: entry `s < h` is
`(a + b)/2 + r (a - b)/(2 x z^s)` for the pair `a = l[s]`, `b = l[s + h]`, with `xi`, `zi` the
inverses of the fiber's first point `x` and of its generator `z`. -/
def foldLeaf1 (r xi zi : F) (l : List F) : List F :=
  (List.range (l.length / 2)).map fun s =>
    add (mul (add (l.getD s zero) (l.getD (s + l.length / 2) zero)) Whir.inv2)
      (mul r (mul (sub (l.getD s zero) (l.getD (s + l.length / 2) zero))
        (mul (mul xi Whir.inv2) (ringPow zi s))))

/-- The folds of an opened fiber by `rs`, squaring the point and the generator after each. -/
def foldLeaf : List F → F → F → List F → List F
  | [], _, _, l => l
  | r :: rs, xi, zi, l => foldLeaf rs (mul xi xi) (mul zi zi) (foldLeaf1 r xi zi l)

/-! ## The code computes `foldLeaf` -/

/-- A layer that ends live with room started live with room. -/
theorem foldLayer_live (t0 : Tok F Dg S) (src half : UInt64) (r : V W words claims pf)
    (scale zinv s n : UInt64) (t : Tok F Dg S)
    (hl : (foldLayer t0 src half r scale zinv s n t).err = 0)
    (hcap : (foldLayer t0 src half r scale zinv s n t).s.length < cap) :
    t.err = 0 ∧ t.s.length < cap := by
  generalize hk : n.toNat = k
  induction k generalizing scale s n t with
  | zero =>
    rw [foldLayer] at hl hcap
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl hcap
    exact ⟨hl, hcap⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [foldLayer] at hl hcap
    simp only [hn, ↓reduceDIte] at hl hcap
    obtain ⟨h1, h2, _⟩ := pushM_live (ih _ _ _ _ hl hcap (by rw [toNat_pred hn]; omega)).1
    exact ⟨h1, by omega⟩

/-- A `foldGo` that ends live started live with room. -/
theorem foldGo_live (rb j n src half xinv zinv : UInt64) (t : Tok F Dg S)
    (hl : (foldGo (H := V W words claims pf) rb j n src half xinv zinv t).err = 0) :
    t.err = 0 ∧ t.s.length < cap := by
  generalize hk : n.toNat = k
  induction k generalizing j n src half xinv zinv t with
  | zero =>
    rw [foldGo] at hl
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl
    obtain ⟨h1, h2, _⟩ := pushM_live hl
    exact ⟨h1, by omega⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [foldGo] at hl
    simp only [hn, ↓reduceDIte] at hl
    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ hl (by rw [toNat_pred hn]; omega)
    exact foldLayer_live W words claims pf _ _ _ _ _ _ _ _ _ h1 h2

/-- **A layer of `foldGo`**: when it ends live, `foldLayer` pushed onto a live token the folds of
the `n` pairs from `s`, the scale multiplied by `zinv` from one to the next. -/
theorem foldLayer_pushed (hW : EmbHom W) (t0 : Tok F Dg S) (src half : UInt64) (r : V W words claims pf)
    (scale zinv s n : UInt64) (t : Tok F Dg S)
    (hsrc : src.toNat + s.toNat + n.toNat + half.toNat ≤ t0.s.length) (hcap0 : t0.s.length < cap)
    (hl : (foldLayer t0 src half r scale zinv s n t).err = 0) :
    Pushed t (foldLayer t0 src half r scale zinv s n t)
        ((List.range n.toNat).map fun i =>
          add (mul (add (t0.s.getD (src.toNat + (s.toNat + i)) zero)
                (t0.s.getD (src.toNat + (s.toNat + i + half.toNat)) zero)) Whir.inv2)
            (mul (toF r) (mul (sub (t0.s.getD (src.toNat + (s.toNat + i)) zero)
                (t0.s.getD (src.toNat + (s.toNat + i + half.toNat)) zero))
              (mul (W.emb scale) (ringPow (W.emb zinv) i)))))
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  rw [hk] at hsrc
  induction k generalizing scale s n t with
  | zero =>
    rw [foldLayer] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    exact ⟨Pushed.refl t, hl⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    have hs1 : (s + 1).toNat = s.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    rw [foldLayer] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨hp, h0⟩ := ih _ (s + 1) (n - 1) _ hl (by rw [hs1]; omega) (by rw [toNat_pred hn]; omega)
    obtain ⟨hp1, h01, _⟩ := pushM_pushed h0
    refine ⟨?_, h01⟩
    have hgoal := hp1.trans hp
    have hss : (src + s).toNat = src.toNat + s.toNat := toNat_add_lt _ _ (by omega)
    have ha : getM t0 (src + s) = t0.s.getD (src.toNat + (s.toNat + 0)) zero := by
      unfold getM; rw [hss, Nat.add_zero]
    have hb : getM t0 (src + s + half) = t0.s.getD (src.toNat + (s.toNat + 0 + half.toNat)) zero := by
      unfold getM
      rw [toNat_add_lt _ _ (by rw [hss]; omega), hss, Nat.add_zero, Nat.add_assoc]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, ← hb]
    have hhead : (Ops.add (H := V W words claims pf)
          (Ops.mulF (Ops.add (Ops.get (H := V W words claims pf) t0 (src + s))
            (Ops.get (H := V W words claims pf) t0 (src + s + half))) inv2W)
          (Ops.mul r (Ops.mulF (Ops.sub (Ops.get (H := V W words claims pf) t0 (src + s))
            (Ops.get (H := V W words claims pf) t0 (src + s + half))) scale)) : V W words claims pf)
        = (add (mul (add (getM t0 (src + s)) (getM t0 (src + s + half))) Whir.inv2)
            (mul (toF r) (mul (sub (getM t0 (src + s)) (getM t0 (src + s + half)))
              (mul (W.emb scale) (ringPow (W.emb zinv) 0)))) : F) := by
      show add (mul _ (W.emb inv2W)) (mul (toF r) (mul _ (W.emb scale))) = _
      rw [hW.inv2]
      simp only [ringPow, LawfulCommRing.mul_one]
      rfl
    have htail : ((List.range k).map fun i =>
          add (mul (add (t0.s.getD (src.toNat + ((s + 1).toNat + i)) zero)
                (t0.s.getD (src.toNat + ((s + 1).toNat + i + half.toNat)) zero)) Whir.inv2)
            (mul (toF r) (mul (sub (t0.s.getD (src.toNat + ((s + 1).toNat + i)) zero)
                (t0.s.getD (src.toNat + ((s + 1).toNat + i + half.toNat)) zero))
              (mul (W.emb (W.fmul scale zinv)) (ringPow (W.emb zinv) i)))))
        = (List.range k).map ((fun i =>
          add (mul (add (t0.s.getD (src.toNat + (s.toNat + i)) zero)
                (t0.s.getD (src.toNat + (s.toNat + i + half.toNat)) zero)) Whir.inv2)
            (mul (toF r) (mul (sub (t0.s.getD (src.toNat + (s.toNat + i)) zero)
                (t0.s.getD (src.toNat + (s.toNat + i + half.toNat)) zero))
              (mul (W.emb scale) (ringPow (W.emb zinv) i))))) ∘ Nat.succ) := by
      apply List.map_congr_left
      intro i _
      have e : s.toNat + 1 + i = s.toNat + Nat.succ i := by omega
      simp only [Function.comp, hs1, e, hW.mul, ringPow, LawfulCommRing.mul_assoc]
    rw [← htail, ← hhead]
    exact hgoal

omit [DecidableEq F] in
theorem foldLeaf1_length (r xi zi : F) (l : List F) : (foldLeaf1 r xi zi l).length = l.length / 2 := by
  simp [foldLeaf1]

/-- **(a) `foldGo` is `foldLeaf`.** When `foldGo` ends live on the `2^n` values at `src` with the
`n` challenges at `rb + j`, it only pushed elements onto a live token, and the one pushed last is
the fold of the values by the challenges, with the embedded inverse point and generator. -/
theorem foldGo_model (hW : EmbHom W) (rb j n src half xinv zinv : UInt64) (t : Tok F Dg S)
    (hl : (foldGo (H := V W words claims pf) rb j n src half xinv zinv t).err = 0)
    (hn : n.toNat ≤ 16) (hhalf : half.toNat = 2 ^ n.toNat / 2)
    (hrb : rb.toNat + j.toNat + n.toNat ≤ t.s.length) (hsrc : src.toNat + 2 ^ n.toNat ≤ t.s.length) :
    ∃ (xs : List F) (v : F),
      Pushed t (foldGo (H := V W words claims pf) rb j n src half xinv zinv t) (xs ++ [v]) ∧ t.err = 0
      ∧ foldLeaf (sl t.s (rb.toNat + j.toNat) n.toNat) (W.emb xinv) (W.emb zinv)
          (sl t.s src.toNat (2 ^ n.toNat)) = [v] := by
  have hc : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  rw [hk] at hn hhalf hrb hsrc
  induction k generalizing j n src half xinv zinv t with
  | zero =>
    rw [foldGo] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    obtain ⟨hp, h0, _⟩ := pushM_pushed hl
    refine ⟨[], getM t src, hp, h0, ?_⟩
    rw [Nat.pow_zero] at hsrc ⊢
    rw [sl_zero, sl_succ _ _ _ (by omega), sl_zero]
    show [t.s[src.toNat]] = [getM t src]
    unfold getM
    rw [getD_lt _ _ _ (by omega)]
  | succ k ih =>
    have hnpos : 0 < n := pos_of_toNat_succ hk
    have hn1 : (n - 1).toNat = k := by rw [toNat_pred hnpos]; omega
    obtain ⟨_, hcap⟩ := foldGo_live W words claims pf _ _ _ _ _ _ _ _ hl
    rw [foldGo] at hl ⊢
    simp only [hnpos, ↓reduceDIte] at hl ⊢
    obtain ⟨hl1, _⟩ := foldGo_live W words claims pf _ _ _ _ _ _ _ _ hl
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hh : half.toNat = 2 ^ k := by rw [hhalf, h2k]; omega
    have hz : (0 : UInt64).toNat = 0 := rfl
    have hpj : (rb + j).toNat = rb.toNat + j.toNat := toNat_add_lt _ _ (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    have hlen : (Ops.len (H := V W words claims pf) t).toNat = t.s.length :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hh1 : (half >>> 1).toNat = 2 ^ k / 2 := by
      rw [UInt64.toNat_shiftRight, hh]; simp [Nat.shiftRight_eq_div_pow]
    obtain ⟨hp1, h0⟩ := foldLayer_pushed W words claims pf hW t src half
      (Ops.get (H := V W words claims pf) t (rb + j)) (W.fmul xinv inv2W) zinv 0 half t
      (by rw [hz, hh]; omega) hcap hl1
    have hll : (sl t.s src.toNat (2 ^ (k + 1))).length / 2 = 2 ^ k := by
      rw [sl_length _ _ _ hsrc, h2k]; omega
    have hlist : ((List.range half.toNat).map fun i =>
          add (mul (add (t.s.getD (src.toNat + ((0 : UInt64).toNat + i)) zero)
                (t.s.getD (src.toNat + ((0 : UInt64).toNat + i + half.toNat)) zero)) Whir.inv2)
            (mul (toF (Ops.get (H := V W words claims pf) t (rb + j)))
              (mul (sub (t.s.getD (src.toNat + ((0 : UInt64).toNat + i)) zero)
                (t.s.getD (src.toNat + ((0 : UInt64).toNat + i + half.toNat)) zero))
              (mul (W.emb (W.fmul xinv inv2W)) (ringPow (W.emb zinv) i)))))
        = foldLeaf1 (toF (Ops.get (H := V W words claims pf) t (rb + j))) (W.emb xinv) (W.emb zinv)
            (sl t.s src.toNat (2 ^ (k + 1))) := by
      unfold foldLeaf1
      rw [hll, hh]
      apply List.map_congr_left
      intro i hi
      have hi' : i < 2 ^ k := List.mem_range.1 hi
      rw [hz, Nat.zero_add, sl_getD _ _ _ _ _ (by omega), sl_getD _ _ _ _ _ (by omega), hW.mul, hW.inv2]
    rw [hlist] at hp1
    change Pushed t (foldLayer t src half (Ops.get (H := V W words claims pf) t (rb + j))
      (Ops.fmul (V W words claims pf) xinv inv2W) zinv 0 half t) _ at hp1
    have hfl := foldLeaf1_length (toF (Ops.get (H := V W words claims pf) t (rb + j))) (W.emb xinv)
      (W.emb zinv) (sl t.s src.toNat (2 ^ (k + 1)))
    rw [hll] at hfl
    have hn' : k ≤ 16 := by omega
    have hrb' : rb.toNat + (j + 1).toNat + k ≤ (foldLayer t src half (Ops.get (H := V W words claims pf) t (rb + j))
        (Ops.fmul (V W words claims pf) xinv inv2W) zinv 0 half t).s.length := by
      rw [hj1, hp1.s, List.length_append]; omega
    have hsrc' : (Ops.len (H := V W words claims pf) t).toNat + 2 ^ k
        ≤ (foldLayer t src half (Ops.get (H := V W words claims pf) t (rb + j))
          (Ops.fmul (V W words claims pf) xinv inv2W) zinv 0 half t).s.length := by
      rw [hlen, hp1.s, List.length_append, hfl]; exact Nat.le_refl _
    obtain ⟨xs, v, hp2, _, hv⟩ := ih (j + 1) (n - 1) (Ops.len (H := V W words claims pf) t) (half >>> 1)
      (W.fmul xinv xinv) (W.fmul zinv zinv) _ hl (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
    refine ⟨foldLeaf1 (toF (Ops.get (H := V W words claims pf) t (rb + j))) (W.emb xinv) (W.emb zinv)
      (sl t.s src.toNat (2 ^ (k + 1))) ++ xs, v, ?_, h0, ?_⟩
    · have hgoal := hp1.trans hp2
      rw [← List.append_assoc] at hgoal
      exact hgoal
    · have hpt : sl t.s (rb.toNat + j.toNat) (k + 1) = toF (Ops.get (H := V W words claims pf) t (rb + j))
          :: sl t.s (rb.toNat + j.toNat + 1) k := by
        rw [sl_succ _ _ _ (by omega)]
        congr 1
        show _ = getM t (rb + j)
        unfold getM
        rw [hpj, getD_lt _ _ _ (by omega)]
      have hsl := sl_append_right t.s (foldLeaf1 (toF (Ops.get (H := V W words claims pf) t (rb + j)))
        (W.emb xinv) (W.emb zinv) (sl t.s src.toNat (2 ^ (k + 1))))
      rw [hfl] at hsl
      rw [hp1.s, hlen, hsl, hj1, sl_append_left _ _ _ _ (by omega), hW.mul, hW.mul, ← Nat.add_assoc] at hv
      rw [hpt]
      exact hv

/-! ## `foldLeaf` of a fiber is `foldWs` -/

omit [DecidableEq F] in
theorem inv_unique {a b : F} (h : mul a b = one) : LawfulField.inv a = b := by
  have ha : a ≠ zero := by
    intro h0
    rw [h0, LawfulCommRing.zero_mul] at h
    exact LawfulIntegralDomain.zero_ne_one h
  exact LawfulIntegralDomain.mul_left_cancel ha ((LawfulField.mul_inv_cancel a ha).trans h.symm)

/-- The inverse of a product, zero included. -/
theorem inv_mul (a b : F) : LawfulField.inv (mul a b) = mul (LawfulField.inv a) (LawfulField.inv b) := by
  by_cases ha : a = zero
  · rw [ha, LawfulCommRing.zero_mul, LawfulField.inv_zero, LawfulCommRing.zero_mul]
  by_cases hb : b = zero
  · rw [hb, LawfulCommRing.mul_zero, LawfulField.inv_zero, LawfulCommRing.mul_zero]
  apply inv_unique
  have e : mul (mul a b) (mul (LawfulField.inv a) (LawfulField.inv b))
      = mul (mul a (LawfulField.inv a)) (mul b (LawfulField.inv b)) := by field_alg
  rw [e, LawfulField.mul_inv_cancel a ha, LawfulField.mul_inv_cancel b hb, LawfulCommRing.one_mul]

/-- The inverse of a power is the power of the inverse. -/
theorem inv_ringPow (x : F) (n : Nat) : LawfulField.inv (ringPow x n) = ringPow (LawfulField.inv x) n := by
  induction n with
  | zero => exact inv_unique (LawfulCommRing.one_mul one)
  | succ n ih => simp only [ringPow]; rw [inv_mul, ih]

omit [LawfulField F] [DecidableEq F] in
theorem getD_map_range (g : Nat → F) (n i : Nat) (z : F) (h : i < n) :
    ((List.range n).map g).getD i z = g i := by
  rw [getD_lt _ _ _ (by simpa using h)]; simp

/-- **One fold of the fiber of `q`** is the fiber of `q` in the folded word. -/
theorem foldLeaf1_fiber (w r : F) (k e q : Nat) (f : Nat → F) :
    foldLeaf1 r (LawfulField.inv (ringPow w q)) (LawfulField.inv (ringPow w (2 ^ e)))
        ((List.range (2 ^ (k + 1))).map fun s => f (q + s * 2 ^ e))
      = (List.range (2 ^ k)).map fun s => Whir.foldW w (2 ^ (k + e)) r f (q + s * 2 ^ e) := by
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hll : ((List.range (2 ^ (k + 1))).map fun s => f (q + s * 2 ^ e)).length / 2 = 2 ^ k := by
    rw [List.length_map, List.length_range, h2k]; omega
  unfold foldLeaf1
  rw [hll]
  apply List.map_congr_left
  intro s hs
  have hs' : s < 2 ^ k := List.mem_range.1 hs
  rw [getD_map_range _ _ _ _ (by omega), getD_map_range _ _ _ _ (by omega)]
  have ej : q + (s + 2 ^ k) * 2 ^ e = q + s * 2 ^ e + 2 ^ (k + e) := by
    rw [Nat.add_mul, Nat.pow_add, Nat.add_assoc]
  have ei : LawfulField.inv (ringPow w (q + s * 2 ^ e))
      = mul (LawfulField.inv (ringPow w q)) (ringPow (LawfulField.inv (ringPow w (2 ^ e))) s) := by
    rw [Whir.ringPow_add, inv_mul, Nat.mul_comm s, Whir.ringPow_mul, inv_ringPow (ringPow w (2 ^ e)) s]
  simp only [Whir.foldW]
  rw [ej, ei]
  generalize f (q + s * 2 ^ e) = a
  generalize f (q + s * 2 ^ e + 2 ^ (k + e)) = b
  generalize LawfulField.inv (ringPow w q) = x
  generalize ringPow (LawfulField.inv (ringPow w (2 ^ e))) s = z
  generalize (Whir.inv2 : F) = i
  field_alg

/-- `foldLeaf` on the fiber of `q` is `foldWs` at `q`, for every `w`: with the inverse of zero zero,
inverses pass through products and powers everywhere. -/
theorem foldLeaf_fiber (q : Nat) : ∀ (rs : List F) (w : F) (d : Nat) (f : Nat → F), rs.length ≤ d →
    foldLeaf rs (LawfulField.inv (ringPow w q)) (LawfulField.inv (ringPow w (2 ^ (d - rs.length))))
      ((List.range (2 ^ rs.length)).map fun s => f (q + s * 2 ^ (d - rs.length)))
      = [Whir.foldWs w d rs f q]
  | [], w, d, f, _ => by simp [foldLeaf, Whir.foldWs, List.range_succ]
  | r :: rs, w, d, f, hd => by
    simp only [List.length_cons] at hd ⊢
    have ih := foldLeaf_fiber q rs (mul w w) (d - 1) (Whir.foldW w (2 ^ (d - 1)) r f) (by omega)
    have e1 : d - 1 - rs.length = d - (rs.length + 1) := by omega
    have e2 : rs.length + (d - (rs.length + 1)) = d - 1 := by omega
    rw [e1, Whir.ringPow_sq, Whir.ringPow_sq, inv_mul, inv_mul] at ih
    simp only [foldLeaf, Whir.foldWs]
    rw [foldLeaf1_fiber, e2]
    exact ih

set_option linter.unusedVariables false in
/-- **(b) `foldLeaf` on a fiber is `foldWs`.** For a generator `w` of order `2^d` in odd
characteristic, the fold of the fiber of `q` (the values of the word `f` at `q + s 2^(d-k)`,
`s < 2^k`) by `k` challenges is the folded word's value at `q`. -/
theorem foldLeaf_eq_foldWs (h2 : (add one one : F) ≠ zero) (w : F) (d k : Nat) (hw : Whir.IsGen w d) (hk : k ≤ d)
    (f : Nat → F) (q : Nat) (rs : List F) (hrs : rs.length = k) :
    foldLeaf rs (LawfulField.inv (ringPow w q)) (LawfulField.inv (ringPow w (2 ^ (d - k))))
      ((List.range (2 ^ k)).map fun s => f (q + s * 2 ^ (d - k))) = [Whir.foldWs w d rs f q] := by
  subst hrs
  exact foldLeaf_fiber q rs w d f hk

/-! ## Generators and powers -/

/-- **(c)** `fsqN x n` is `x^(2^n)`, `fpow x e` is `x^e`, and the domains' generators form a
tower: the generator of `2^d` points to the `2^k` is the generator of `2^(d-k)` points. -/
theorem emb_fsqN (hW : EmbHom W) (x n : UInt64) :
    W.emb (fsqN (V W words claims pf) x n) = ringPow (W.emb x) (2 ^ n.toNat) := by
  generalize hk : n.toNat = k
  induction k generalizing x n with
  | zero =>
    rw [fsqN]
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte, Nat.pow_zero, ringPow, LawfulCommRing.mul_one]
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [fsqN]
    simp only [hn, ↓reduceDIte]
    rw [ih _ (n - 1) (by rw [toNat_pred hn]; omega)]
    show ringPow (W.emb (W.fmul x x)) (2 ^ k) = _
    rw [hW.mul, Whir.ringPow_sq_pow]

/-- Square-and-multiply: `fpowGo x e acc` is `acc x^e`. -/
theorem emb_fpowGo (hW : EmbHom W) (x e acc : UInt64) :
    W.emb (fpowGo (V W words claims pf) x e acc) = mul (W.emb acc) (ringPow (W.emb x) e.toNat) := by
  generalize hk : e.toNat = k
  induction k using Nat.strongRecOn generalizing x e acc with
  | ind k ih =>
    rw [fpowGo]
    by_cases h : 0 < e
    · have hpos : 0 < e.toNat := UInt64.lt_iff_toNat_lt.1 h
      have hsh : (e >>> 1).toNat = k / 2 := by
        rw [UInt64.toNat_shiftRight, hk]; simp [Nat.shiftRight_eq_div_pow]
      have hand : (e &&& 1).toNat = k % 2 := by
        rw [UInt64.toNat_and, hk, toNat_one, Nat.and_one_is_mod]
      simp only [h, ↓reduceDIte]
      rw [ih (k / 2) (by omega) _ (e >>> 1) _ hsh]
      show mul _ (ringPow (W.emb (W.fmul x x)) (k / 2)) = _
      rw [hW.mul, Whir.ringPow_sq, ← Whir.ringPow_add]
      by_cases ho : k % 2 = 1
      · have hb : (e &&& 1 == 1) = true := by
          rw [beq_iff_eq]; exact UInt64.toNat_inj.1 (by rw [hand, ho]; rfl)
        have ek : k = (k / 2 + k / 2) + 1 := by omega
        rw [ite_eq_left hb]
        show mul (W.emb (W.fmul acc x)) _ = _
        rw [hW.mul, LawfulCommRing.mul_assoc]
        conv => rhs; rw [ek]
        rfl
      · have hb : ¬ (e &&& 1 == 1) = true := by
          rw [beq_iff_eq]; intro h1; rw [h1] at hand; exact ho hand.symm
        have ek : k / 2 + k / 2 = k := by omega
        rw [ite_eq_right hb, ek]
    · have h0 : k = 0 := by
        have := mt UInt64.lt_iff_toNat_lt.2 h
        rw [show (0 : UInt64).toNat = 0 from rfl] at this
        omega
      simp only [h, ↓reduceDIte, h0, ringPow, LawfulCommRing.mul_one]

theorem emb_fpow (hW : EmbHom W) (x e : UInt64) :
    W.emb (fpow (V W words claims pf) x e) = ringPow (W.emb x) e.toNat := by
  unfold fpow
  rw [emb_fpowGo W words claims pf hW, hW.one, LawfulCommRing.one_mul]

theorem emb_gen_pow (hW : EmbHom W) (d k : UInt64) (hk : k.toNat ≤ d.toNat) (hd : d.toNat ≤ 54) :
    ringPow (W.emb (gen (V W words claims pf) d)) (2 ^ k.toNat) = W.emb (gen (V W words claims pf) (d - k)) := by
  have h54 : (54 : UInt64).toNat = 54 := rfl
  have hdk : (d - k).toNat = d.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hk)
  have h1 : (54 - d).toNat = 54 - d.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h54]; exact hd)), h54]
  have h2 : (54 - (d - k)).toNat = 54 - d.toNat + k.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h54, hdk]; omega)), h54, hdk]; omega
  unfold gen
  rw [emb_fsqN W words claims pf hW, emb_fsqN W words claims pf hW, ← Whir.ringPow_mul, ← Nat.pow_add, h1, h2]

end model

#assert_std_axioms foldGo_model foldLeaf_eq_foldWs emb_fsqN emb_fpow emb_gen_pow

end Dsig.Verifier.WhirCModel

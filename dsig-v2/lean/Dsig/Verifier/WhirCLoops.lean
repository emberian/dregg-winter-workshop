-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCModel

/-! # Loops of the compiled WHIR verifier at the model instance

* `forN_eq_foldl`, `allN_eq_all`: the code's two loop forms as folds over `List.range`.
* `pushM_live`, `pushDM_live`, `failM_dead`: a push that leaves the token live appended one entry
  to a live token with room; a refusal is never live.
* `Pushed t t' xs`: `t'` is `t` with the elements `xs` appended to the scratch list and nothing
  else changed. `forN_pushed`: a loop whose step pushes one element, when it ends live, pushed its
  elements in order onto a live token.
* `getM_append_left`, `getM_at`: an entry read below a token's length is the list's.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps

theorem toNat_pred {n : UInt64} (h : 0 < n) : (n - 1).toNat = n.toNat - 1 := by
  have h' : 0 < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp

theorem pos_of_toNat_succ {n : UInt64} {k : Nat} (h : n.toNat = k + 1) : 0 < n :=
  UInt64.lt_iff_toNat_lt.2 (by simp; omega)

theorem not_pos_of_toNat_zero {n : UInt64} (h : n.toNat = 0) : ¬ (0 < n) := by
  intro h'
  have := UInt64.lt_iff_toNat_lt.1 h'
  simp at this; omega

theorem add_one_ofNat (i : UInt64) (j : Nat) : i + 1 + UInt64.ofNat j = i + UInt64.ofNat (j + 1) := by
  rw [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_assoc, UInt64.add_comm 1]

/-- **`forN` is a fold over its indices.** -/
theorem forN_eq_foldl {α : Type} (f : UInt64 → α → α) (i n : UInt64) (a : α) :
    forN f i n a = (List.range n.toNat).foldl (fun a j => f (i + UInt64.ofNat j) a) a := by
  generalize hk : n.toNat = k
  induction k generalizing i n a with
  | zero =>
    rw [forN]; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]; rfl
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [forN]; simp only [hn, ↓reduceDIte]
    rw [ih (i + 1) (n - 1) (f i a) (by rw [toNat_pred hn]; omega)]
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have h0 : i + UInt64.ofNat 0 = i := by simp
    rw [h0]
    have hf : (fun a j => f (i + 1 + UInt64.ofNat j) a) = (fun (x : α) (y : Nat) => f (i + UInt64.ofNat (Nat.succ y)) x) := by
      funext a j; rw [add_one_ofNat]
    rw [hf]

/-- `forN` with one more step, the last one outside. -/
theorem forN_snoc {α : Type} (f : UInt64 → α → α) (i n : UInt64) (a : α) (k : Nat) (hk : n.toNat = k + 1) :
    forN f i n a = f (i + UInt64.ofNat k) (forN f i (UInt64.ofNat k) a) := by
  have hk2 : (UInt64.ofNat k).toNat = k :=
    UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)
  rw [forN_eq_foldl, forN_eq_foldl, hk, hk2, List.range_succ, List.foldl_append]
  rfl

/-- **`allN` is `all` over its indices.** -/
theorem allN_eq_all (p : UInt64 → Bool) (i n : UInt64) :
    allN p i n = (List.range n.toNat).all (fun j => p (i + UInt64.ofNat j)) := by
  generalize hk : n.toNat = k
  induction k generalizing i n with
  | zero =>
    rw [allN]; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]; rfl
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [allN]; simp only [hn, ↓reduceDIte]
    rw [ih (i + 1) (n - 1) (by rw [toNat_pred hn]; omega)]
    rw [List.range_succ_eq_map, List.all_cons, List.all_map]
    have h0 : i + UInt64.ofNat 0 = i := by simp
    rw [h0]
    have hf : (fun j => p (i + 1 + UInt64.ofNat j)) = ((fun j => p (i + UInt64.ofNat j)) ∘ Nat.succ) := by
      funext j; simp only [Function.comp]; rw [add_one_ofNat]
    rw [hf]
    cases p i <;> simp

section tok

variable {F Dg S : Type}

theorem eCapacity_ne : eCapacity ≠ 0 := by decide

/-- A push that leaves the token live appended to a live token with room. -/
theorem pushM_live {t : Tok F Dg S} {h : F} (hl : (pushM t h).err = 0) :
    t.err = 0 ∧ t.s.length + 1 < cap ∧ pushM t h = { t with s := t.s ++ [h] } := by
  unfold pushM at hl ⊢
  by_cases h0 : t.err = 0
  · by_cases h1 : t.s.length + 1 < cap
    · simp [h0, h1]
    · simp only [h0, h1, ↓reduceIte] at hl
      exact absurd hl eCapacity_ne
  · simp only [h0, ↓reduceIte] at hl

/-- A word push that leaves the token live appended to a live token with room. -/
theorem pushDM_live {t : Tok F Dg S} {w : UInt64} {d : Dg} (hl : (pushDM t w d).err = 0) :
    t.err = 0 ∧ t.ws.length + 1 < cap ∧ pushDM t w d = { t with ws := t.ws ++ [w], ds := t.ds ++ [d] } := by
  unfold pushDM at hl ⊢
  by_cases h0 : t.err = 0
  · by_cases h1 : t.ws.length + 1 < cap
    · simp [h0, h1]
    · simp only [h0, h1, ↓reduceIte] at hl
      exact absurd hl eCapacity_ne
  · simp only [h0, ↓reduceIte] at hl

/-- A refusal is never live. -/
theorem failM_dead (t : Tok F Dg S) (c : UInt64) : (failM t c).err ≠ 0 := by
  unfold failM
  by_cases h0 : t.err = 0
  · by_cases hc : c = 0
    · simp [h0, hc]
    · simp [h0, hc]
  · simp only [h0, ↓reduceIte]; exact h0

/-- `t'` is `t` with the elements `xs` appended to the scratch list, nothing else changed. -/
structure Pushed (t t' : Tok F Dg S) (xs : List F) : Prop where
  s : t'.s = t.s ++ xs
  ws : t'.ws = t.ws
  ds : t'.ds = t.ds
  tr : t'.tr = t.tr
  msg : t'.msg = t.msg
  err : t'.err = t.err

theorem Pushed.refl (t : Tok F Dg S) : Pushed t t [] :=
  ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩

theorem Pushed.trans {t t' t'' : Tok F Dg S} {xs ys : List F} (h1 : Pushed t t' xs) (h2 : Pushed t' t'' ys) :
    Pushed t t'' (xs ++ ys) :=
  ⟨by rw [h2.s, h1.s, List.append_assoc], h2.ws.trans h1.ws, h2.ds.trans h1.ds, h2.tr.trans h1.tr,
    h2.msg.trans h1.msg, h2.err.trans h1.err⟩

/-- A live push pushed its element. -/
theorem pushM_pushed {t : Tok F Dg S} {h : F} (hl : (pushM t h).err = 0) :
    Pushed t (pushM t h) [h] ∧ t.err = 0 ∧ (pushM t h).s.length < cap := by
  obtain ⟨h0, h1, he⟩ := pushM_live hl
  rw [he]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [h0]⟩, h0, by simp; omega⟩

/-- **A loop of pushes.** When the step at index `j` pushes `g j` and the loop ends live, it
started live and pushed `g i, g (i + 1), …` in order. -/
theorem forN_pushed (g : UInt64 → F) (f : UInt64 → Tok F Dg S → Tok F Dg S)
    (hf : ∀ j t, f j t = pushM t (g j)) (i n : UInt64) (t : Tok F Dg S)
    (hl : (forN f i n t).err = 0) :
    Pushed t (forN f i n t) ((List.range n.toNat).map fun j => g (i + UInt64.ofNat j)) ∧ t.err = 0 := by
  generalize hk : n.toNat = k
  induction k generalizing n with
  | zero =>
    have : forN f i n t = t := by rw [forN]; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]
    rw [this] at hl ⊢
    exact ⟨Pushed.refl t, hl⟩
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)
    rw [forN_snoc f i n t k hk, hf] at hl ⊢
    obtain ⟨hp, h0, _⟩ := pushM_pushed hl
    obtain ⟨hp', h0'⟩ := ih (UInt64.ofNat k) h0 hk2
    refine ⟨?_, h0'⟩
    rw [List.range_succ, List.map_append]
    exact hp'.trans hp

variable [LawfulField F]

/-- An entry below `t`'s length, read after elements were pushed, is `t`'s. -/
theorem getM_pushed {t t' : Tok F Dg S} {xs : List F} (h : Pushed t t' xs) {i : UInt64}
    (hi : i.toNat < t.s.length) : getM t' i = getM t i := by
  unfold getM
  rw [h.s, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Entry `b + j` of a token whose scratch list is short enough for the index not to wrap. -/
theorem getM_add (t : Tok F Dg S) (b : UInt64) (j : Nat) (h : b.toNat + j < 2 ^ 64) :
    getM t (b + UInt64.ofNat j) = t.s.getD (b.toNat + j) zero := by
  unfold getM
  have hj : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [UInt64.toNat_add, hj, Nat.mod_eq_of_lt h]

end tok

end Dsig.Verifier.WhirCModel

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GigacircuitShardRegions
import PanZk.Zkvm.SbpfChipletSound.Statement

/-!
# `PanZk.Zkvm.SbpfChipletSound.SpCommon`: the pieces of the dictionary and the entry regions

Rules of the calculus `GigacircuitSparseRam.Spec` for the helpers of `SbpfZkExec` that the two regions
written in `SP` use: cells read (`spec_readCellsSP`), word comparisons (`spec_neqWordsSP`), disjunctions
(`spec_orAllSP`) and the compression function (`spec_ts12SP`). Field operations say nothing.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.GigacircuitSparseRam
open PanZk.Zkvm.SbpfWordSem (Dig)

set_option autoImplicit false

variable {E : RunEnv}

/-- A loop: each step takes what is known of the elements done, `I done acc`, one element on. -/
theorem spec_forIn {α β : Type} (I : List α → β → Prop) {f : α → β → SP (ForInStep β)}
    (h : ∀ done a acc, Spec E (f a acc) fun r => ∃ acc', r = .yield acc' ∧ (I done acc → I (done ++ [a]) acc')) :
    ∀ (l done : List α) (acc : β), Spec E (forIn l acc f) fun r => I done acc → I (done ++ l) r
  | [], done, acc => by rw [List.forIn_nil, List.append_nil]; exact spec_pure fun h => h
  | a :: l, done, acc => by
    rw [List.forIn_cons]
    refine spec_bind (h done a acc) fun r => ?_
    cases r with
    | done b => exact spec_pure fun ⟨_, h, _⟩ => by cases h
    | yield b =>
      refine spec_mono (spec_forIn I h l (done ++ [a]) b) fun r hr ⟨b', e, hb⟩ hI => ?_
      cases e
      rw [List.append_assoc] at hr
      exact hr (hb hI)

/-- **`readCellsSP`.** Word `m` read is word `m` of the cells from the address, or zero when the reader is
off. -/
theorem spec_readCellsSP (en c n : Nat) : Spec E (readCellsSP en c n) fun ws =>
    ws.length = 2 * n ∧ ∀ m d, m < 2 * n → E.w (ws.getD m d) =
      if (E.w en).getLsbD 0 then cellW E.heap (E.w c) m else 0#64 := by
  unfold readCellsSP
  simp only [bind_pure]
  let I : List Nat → List Nat → Prop := fun done ws => (∀ i, done.getD i i = i) → ws.length = 2 * done.length ∧
    ∀ m d, m < 2 * done.length → E.w (ws.getD m d) = if (E.w en).getLsbD 0 then cellW E.heap (E.w c) m else 0#64
  refine spec_mono (spec_forIn I (fun done k ws => ?_) (List.range n) [] []) fun r h => ?_
  · refine spec_bind (spec_addK _ _) fun p => spec_bind (spec_consRead _ _) fun xy => spec_pure fun h1 h2 =>
      ⟨_, rfl, fun hI hd => ?_⟩
    have hk : k = done.length := by
      have := hd done.length
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some] at this
    obtain ⟨hl, hw⟩ := hI fun i => by
      have := hd i
      rw [List.getD_eq_getElem?_getD] at this ⊢
      by_cases hi : i < done.length
      · rwa [List.getElem?_append_left hi] at this
      · rw [List.getElem?_eq_none (by omega)]; rfl
    subst hk
    refine ⟨by simp [hl]; omega, fun m d hm => ?_⟩
    rw [List.length_append, List.length_singleton] at hm
    rw [List.getD_eq_getElem?_getD]
    by_cases h : m < 2 * done.length
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact hw m d h
    · rw [List.getElem?_append_right (by omega), hl]
      rcases (show m = 2 * done.length ∨ m = 2 * done.length + 1 by omega) with rfl | rfl
      · simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, cellW, Nat.mul_mod_right, ite_true,
          show 2 * done.length / 2 = done.length by omega, h1.1, h2]
      · simp only [show 2 * done.length + 1 - 2 * done.length = 1 by omega, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, cellW, show (2 * done.length + 1) % 2 = 1 by omega,
          show (2 * done.length + 1) / 2 = done.length by omega, h1.2, h2]
        rfl
  · have h := h (fun _ => ⟨rfl, fun m _ hm => absurd hm (by simp)⟩) (fun i => by
      rw [List.nil_append, List.getD_eq_getElem?_getD]
      by_cases hi : i < n
      · rw [List.getElem?_range hi]; rfl
      · rw [List.getElem?_eq_none (by simpa using hi)]; rfl)
    simpa using h

/-- **`neqWordsSP`** is the mask of a word of `xs` that differs from its partner in `ys`. -/
theorem spec_neqWordsSP (xs ys : List Nat) : Spec E (neqWordsSP xs ys) fun b =>
    E.w b = maskOf ((xs.zip ys).any fun p => E.w p.1 != E.w p.2) := by
  unfold neqWordsSP
  simp only [bind_pure]
  refine spec_bind (spec_const _) fun z => ?_
  refine spec_mono (spec_forIn (fun done a => E.w a = maskOf (done.any fun p => E.w p.1 != E.w p.2)) (fun done p acc => ?_)
    (xs.zip ys) [] z) fun r h hz => ?_
  · obtain ⟨x, y⟩ := p
    refine spec_bind (spec_xor _ _) fun d => spec_bind (spec_neZero _) fun t => spec_bind (spec_or _ _) fun a =>
      spec_pure fun h1 h2 h3 => ⟨_, rfl, fun hI => ?_⟩
    rw [h1, h2, h3, hI, maskOf_or_maskOf]
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    congr 2
    rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, ne_eq, BitVec.xor_eq_zero_iff]
  · rw [List.nil_append] at h
    exact h (by rw [hz]; rfl)

/-- The bitwise disjunction of words. -/
def orWords (l : List (BitVec 64)) : BitVec 64 := l.foldl (· ||| ·) 0#64

theorem orWords_snoc (l : List (BitVec 64)) (x : BitVec 64) : orWords (l ++ [x]) = orWords l ||| x := by
  simp [orWords]

private theorem foldl_or_bit (i : Nat) : ∀ (l : List (BitVec 64)) (a : BitVec 64),
    (l.foldl (· ||| ·) a).getLsbD i = (a.getLsbD i || l.any fun x => x.getLsbD i)
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_or_bit i l, BitVec.getLsbD_or, List.any_cons, Bool.or_assoc]

theorem orWords_bit (l : List (BitVec 64)) (i : Nat) : (orWords l).getLsbD i = l.any fun x => x.getLsbD i := by
  unfold orWords; rw [foldl_or_bit]; simp

/-- Where the disjunction has no bit at or above `s`, no word has. -/
theorem orWords_shift {l : List (BitVec 64)} {s : Nat} (h : orWords l >>> s = 0#64) : ∀ x ∈ l, x >>> s = 0#64 := by
  intro x hx
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (fun v : BitVec 64 => v.getLsbD i) h
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, orWords_bit, List.any_eq_false] at this ⊢
  exact Bool.eq_false_iff.2 (this x hx)

/-- **`orAllSP`** is the disjunction of the words. -/
theorem spec_orAllSP (xs : List Nat) : Spec E (orAllSP xs) fun r => E.w r = orWords (xs.map E.w) := by
  unfold orAllSP
  simp only [bind_pure]
  refine spec_bind (spec_const _) fun z => ?_
  refine spec_mono (spec_forIn (fun done a => E.w a = orWords (done.map E.w)) (fun done x acc => ?_) xs [] z) fun r h hz => ?_
  · refine spec_bind (spec_or _ _) fun a => spec_pure fun h1 => ⟨_, rfl, fun hI => ?_⟩
    rw [h1, hI, List.map_append, List.map_cons, List.map_nil, orWords_snoc]
  · rw [List.nil_append] at h
    exact h hz

/-- A trap on a disjunction that did not trap: every disjunct is off. -/
theorem orAll_off {xs : List Nat} {r : Nat} {w : Nat → BitVec 64} (h : w r = orWords (xs.map w))
    (ht : (w r).getLsbD 0 = false) : ∀ x ∈ xs, (w x).getLsbD 0 = false := by
  rw [h, orWords_bit, List.any_eq_false] at ht
  exact fun x hx => Bool.eq_false_iff.2 (ht _ (List.mem_map_of_mem hx))

/-- The digest four value ids hold. -/
def dig4 (w : Nat → BitVec 64) (a b c d : Nat) : Dig := (w a, w b, w c, w d)

/-- **`ts12SP`** is the compression function, on a block hashed in the trace. -/
theorem spec_ts12SP {H : Dig → Dig → Dig} (hH : IsHash H E.sponge) (en a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    Spec E (ts12SP en a0 a1 a2 a3 a4 a5 a6 a7) fun r => ∃ r0 r1 r2 r3, r = [r0, r1, r2, r3] ∧
      ((E.w en).getLsbD 0 = true →
        dig4 E.w r0 r1 r2 r3 = H (dig4 E.w a0 a1 a2 a3) (dig4 E.w a4 a5 a6 a7) ∧
        Queried H E.sponge (dig4 E.w a0 a1 a2 a3, dig4 E.w a4 a5 a6 a7)) := by
  unfold ts12SP
  refine spec_bind (spec_hash64 _ _) fun r => ?_
  obtain ⟨r0, r1, r2, r3⟩ := r
  refine spec_pure fun h => ⟨r0, r1, r2, r3, rfl, fun hen => ?_⟩
  have h : E.sponge (words (dig4 E.w a0 a1 a2 a3) ++ words (dig4 E.w a4 a5 a6 a7) ++ words (dig4 E.w r0 r1 r2 r3)) := h hen
  have e := hH.out _ _ _ h
  refine ⟨e, ?_⟩
  unfold Queried
  rw [← e]
  exact h

theorem any_packExt5SP (en : Nat) (ws : List Nat) : Any E (packExt5SP en ws) := by
  unfold packExt5SP; spec_any

theorem any_ramFactorSbpfSP (a a2 g x v : Nat) : Any E (ramFactorSbpfSP a a2 g x v) := by
  unfold ramFactorSbpfSP; spec_any

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.spec_readCellsSP
  PanZk.Zkvm.SbpfChipletSound.spec_neqWordsSP
  PanZk.Zkvm.SbpfChipletSound.spec_orAllSP
  PanZk.Zkvm.SbpfChipletSound.orWords_shift
  PanZk.Zkvm.SbpfChipletSound.spec_ts12SP

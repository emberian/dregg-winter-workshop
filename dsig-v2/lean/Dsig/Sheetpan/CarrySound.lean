import Dsig.Sheetpan.Carry
import Dsig.Sheetpan.WorkSound

/-!
# `Dsig.Sheetpan.CarrySound`: what a verified leaf's carry piece publishes

`carry_holds`: on every table whose word rows and statement words satisfy `Carry.template` at
parameter words `ps`, each of the 224 carry slots of the statement holds the five words of its
source: a slot of the receivers' segment, or the constant zero or one (`srcWord`).
-/

namespace Dsig.Sheetpan.CarrySound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Carry Dsig.Sheetpan.WorkSound

set_option autoImplicit false

variable (ops : Nat → UInt64 → UInt64)

/-- Word `j` of the source `s` of a carry slot: word `j` of slot `s - 2` of the receivers'
    segment (`seg 0`) when `s ≥ 2`; of the constant one (`1, 0, 0, 0, 0`) when `s = 1`; of the
    constant zero when `s = 0`. -/
def srcWord (seg : Nat → Seg) (s j : Nat) : UInt64 :=
  if 2 ≤ s then seg 0 (8 * (s - 2) + j) else if s = 1 ∧ j = 0 then 1 else 0

theorem P_eval (ps env : List Nat) (i : Nat) : (P i).eval ps env = ps.getD i 0 := by
  simp [P, Ex.eval]

theorem items_eq (ps : List Nat) : (template.piece ps).items =
    [TItem.inst ps [] (.word constT), TItem.inst ps [] (.publish mainPublishT),
     TItem.inst ps [] (.publish constPublishT)] := rfl

theorem src_eval (ps env : List Nat) (v : Nat) :
    (src v).eval ps env = ps.getD (ps.getD 2 0 + env.getD v 0) 0 := by
  simp [src, tab, P, Ex.eval]

theorem mem_when {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat) (c : Ex)
    (body : Many α) {y : β} (hc : c.eval ps env ≠ 0) (h : y ∈ body.eval inst ps env) :
    y ∈ (Many.when c body).eval inst ps env := by
  simp only [Many.eval]; rw [ite_eq_right hc]; exact h

theorem lt_eval (ps env : List Nat) (a b : Ex) (h : a.eval ps env < b.eval ps env) : (Ex.lt a b).eval ps env ≠ 0 := by
  simp only [Ex.eval]; rw [ite_eq_left h]; exact Nat.one_ne_zero

/-- **The carry statement.** For every parameter list `ps` and every table whose word rows and
    statement words satisfy `Carry.template` at `ps`: for each carry slot `i < 224` and each of its
    five words `j`, the statement word at `carryAt + 5 i + j` is word `j` of the slot's source
    `ps[tab + i]` (`srcWord`). `hid` holds for the reading of shift codes (code 0 is the identity:
    `WorkSound.ops_zero` for `CycleWork.ops`); `hW` and `hX` are the checks of
    `StructuredWordCo` and the statement binding on the key that installs the piece. -/
theorem carry_holds (ps : List Nat) (seg : Nat → Seg) (x : Nat → UInt64)
    (hid : ∀ v, ops 0 v = v)
    (hW : (template.piece ps).WordsHold ops seg) (hX : (template.piece ps).Published seg x) :
    ∀ i < width, ∀ j < 5,
      x (ps.getD 1 0 + 5 * i + j) = srcWord seg (ps.getD (ps.getD 2 0 + i) 0) j := by
  have hc := hW (constT.inst ps []) (word_mem (p := template.piece ps) (by rw [items_eq]; simp [TItem.inst]))
  have pm := hX (mainPublishT.inst ps []) (publish_mem (p := template.piece ps)
    (by rw [items_eq]; simp [TItem.inst]))
  have pk := hX (constPublishT.inst ps []) (publish_mem (p := template.piece ps)
    (by rw [items_eq]; simp [TItem.inst]))
  simp only [constT, TWRegion.inst, WRegion.Holds] at hc
  simp only [mainPublishT, constPublishT, TPublish.inst, Publish.Holds] at pm pk
  -- The constant segment: a fixed row holds `k` on each of its lanes.
  have fixed : ∀ (start count k : Nat), fixRow start count k ∈ [fixRow 0 5 0, fixRow 8 1 1, fixRow 9 4 0] →
      ∀ l, start ≤ l → l < start + count → seg 1 l = UInt64.ofNat k := by
    intro start count k hmem l h1 h2
    have hr : TWRow.inst ps [] (fixRow start count k) ∈
        (Many.app (.one (fixRow 0 5 0)) (.app (.one (fixRow 8 1 1)) (.one (fixRow 9 4 0)))).eval
          TWRow.inst ps [] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [Many.eval, List.mem_append, List.mem_singleton]
      rcases hmem with h | h | h <;> rw [h] <;> simp
    have := hc _ hr l h1 h2
    simp only [fixRow, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, Ex.eval,
      UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at this
    have e := congrArg (· ^^^ UInt64.ofNat k) this
    simp only [UInt64.zero_xor] at e
    rw [← e, UInt64.xor_comm, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  have k0 : ∀ j < 5, seg 1 j = 0 := fun j hj => fixed 0 5 0 (by simp) j (Nat.zero_le _) (by omega)
  have k1 : seg 1 8 = 1 := fixed 8 1 1 (by simp) 8 (Nat.le_refl _) (by omega)
  have k1' : ∀ j, 1 ≤ j → j < 5 → seg 1 (8 + j) = 0 := fun j h1 h2 =>
    fixed 9 4 0 (by simp) (8 + j) (by omega) (by omega)
  intro i hi j hj
  generalize hsv : ps.getD (ps.getD 2 0 + i) 0 = sv
  have hs0 : (src 0).eval ps [i] = sv := hsv
  have hs1 : (src 1).eval ps [j, i] = sv := hsv
  have pos : (carryAt + 5 * .var 1 + .var 0).eval ps [j, i] = ps.getD 1 0 + 5 * i + j := rfl
  have inner : ∀ (w : Ex), pairInst ps [j, i] (carryAt + 5 * .var 1 + .var 0, w) ∈
      (Many.range 5 (.one (carryAt + 5 * .var 1 + .var 0, w))).eval pairInst ps [i] :=
    fun w => mem_range pairInst ps [i] 5 _ j hj (mem_one _ _ _ _)
  unfold srcWord
  by_cases h2 : 2 ≤ sv
  · rw [ite_eq_left h2]
    have hm := pm (pairInst ps [j, i] (carryAt + 5 * .var 1 + .var 0, 8 * (src 1 - 2) + .var 0))
      (mem_range pairInst ps [] (.lit width) _ i hi
        (mem_when pairInst ps [i] _ _ (lt_eval ps [i] 1 (src 0) (by rw [hs0]; exact h2)) (inner _)))
    have hw : (8 * (src 1 - 2) + .var 0).eval ps [j, i] = 8 * (sv - 2) + j := by
      show 8 * ((src 1).eval ps [j, i] - 2) + j = _
      rw [hs1]
    simp only [pairInst, pos, hw] at hm
    exact hm
  · rw [ite_eq_right h2]
    have hm := pk (pairInst ps [j, i] (carryAt + 5 * .var 1 + .var 0, 8 * src 1 + .var 0))
      (mem_range pairInst ps [] (.lit width) _ i hi
        (mem_when pairInst ps [i] _ _ (lt_eval ps [i] (src 0) 2 (by rw [hs0]; show sv < 2; omega)) (inner _)))
    have hw : (8 * src 1 + .var 0).eval ps [j, i] = 8 * sv + j := by
      show 8 * (src 1).eval ps [j, i] + j = _
      rw [hs1]
    simp only [pairInst, pos, hw] at hm
    rw [hm]
    rcases (by omega : sv = 0 ∨ sv = 1) with h | h
    · subst h; rw [ite_eq_right (by omega)]; simpa using k0 j hj
    · subst h
      by_cases hj0 : j = 0
      · subst hj0; rw [ite_eq_left ⟨rfl, rfl⟩]; exact k1
      · rw [ite_eq_right (by omega)]; exact k1' j (by omega) hj

#assert_std_axioms mem_when lt_eval carry_holds

end Dsig.Sheetpan.CarrySound

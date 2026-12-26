-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.FormSpec
import PanZk.Bushel.PqQuorumWalletBook

/-!
# A recovered wallet satisfies its own recovery formula

One traversal gives a list of queried blocks. When compared against an encoded
formula, the traversal consumes exactly that prefix and evaluates it. Keeping
both suffixes arbitrary lets each sibling use the preceding child's result.
The count is a word throughout a list. At a threshold it starts at zero and
cannot wrap, because the number of children fits in a word.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Formula Release)
open PanZk.Bushel.GuardedWallet (FormulaFits FormulasFit Policy releasedAt)
open PanZk.Bushel.PqQuorumWallet (formulaBlocks formulasBlocks pq)

set_option autoImplicit false

private def Evaluates (H : Comp) (Q : Asked) (released : Nat → Bool) (el : Word)
    (acc acc' : Dg) (v : Word) : Prop :=
  ∃ bs, ChainIn H Q acc bs ∧ chainFrom H acc bs = acc' ∧
    ∀ (f : Formula) (x y : List Dg), FormulaFits f → bs ++ x = formulaBlocks f ++ y →
      x = y ∧ v = if Formula.eval released el.toNat f then 1#64 else 0#64

private def Counts (H : Comp) (Q : Asked) (released : Nat → Bool) (el : Word)
    (acc acc' : Dg) (n : Nat) (c out : Word) : Prop :=
  ∃ bs, ChainIn H Q acc bs ∧ chainFrom H acc bs = acc' ∧
    ∀ (fs : List Formula) (x y : List Dg), fs.length = n → FormulasFit fs →
      bs ++ x = formulasBlocks fs ++ y →
      x = y ∧ out = c + w64 (Formula.countTrue released el.toNat fs)

variable {mem : Heap} {H : Comp} {Q : Asked} {el r g : Word} {released : Nat → Bool}
    {acc mid acc' b : Dg} {c v out : Word}

private theorem counts_nil : Counts H Q released el acc acc 0 c c := by
  refine ⟨[], trivial, rfl, ?_⟩
  intro fs x y hn _ h
  obtain rfl := List.eq_nil_of_length_eq_zero hn
  exact ⟨h, by simp [Formula.countTrue, w64]⟩

private theorem counts_cons {n : Nat} (h : Evaluates H Q released el acc mid v)
    (t : Counts H Q released el mid acc' n (c + v) out) :
    Counts H Q released el acc acc' (n + 1) c out := by
  obtain ⟨bs, hq, rfl, hh⟩ := h
  obtain ⟨ds, hq', rfl, ht⟩ := t
  refine ⟨bs ++ ds, ChainIn.append.2 ⟨hq, hq'⟩, chainFrom_append .., ?_⟩
  intro fs x y hn hf he
  cases fs with
  | nil => simp at hn
  | cons f fs =>
    simp only [formulasBlocks, List.append_assoc] at he
    obtain ⟨he', hv⟩ := hh f _ _ hf.1 he
    obtain ⟨hxy, hout⟩ := ht fs x y (Nat.succ.inj hn) hf.2 he'
    refine ⟨hxy, ?_⟩
    rw [hout, hv, Formula.countTrue, w64, w64, BitVec.ofNat_add, BitVec.add_assoc]
    split <;> rfl

private theorem count_le (fs : List Formula) :
    Formula.countTrue released el.toNat fs ≤ fs.length := by
  induction fs with
  | nil => exact Nat.le_refl 0
  | cons _ _ ih =>
    rw [Formula.countTrue, List.length_cons]
    split <;> omega

private theorem threshold_eval (hq : Q acc b) (ha : b.a = 2#64)
    (hk : Counts H Q released el (H acc b) acc' b.c.toNat 0#64 out) :
    Evaluates H Q released el acc acc' (if b.b ≤ out then 1#64 else 0#64) := by
  obtain ⟨bs, hq', he, h⟩ := hk
  refine ⟨b :: bs, ⟨hq, hq'⟩, he, ?_⟩
  intro f x y hf eq
  cases f with
  | guardian _ | after _ =>
    simp only [formulaBlocks, List.cons_append, List.cons.injEq] at eq
    simp only [eq.1] at ha
    exact absurd ha (by decide)
  | thr k fs =>
    simp only [formulaBlocks, List.cons_append, List.cons.injEq] at eq
    have hn : fs.length = b.c.toNat := by rw [eq.1]; exact (w64_toNat hf.2.1).symm
    obtain ⟨hxy, hout⟩ := h fs x y hn hf.2.2 eq.2
    refine ⟨hxy, ?_⟩
    have ht : Formula.countTrue released el.toNat fs < 2 ^ 64 := Nat.lt_of_le_of_lt (count_le fs) hf.2.1
    have hb : b.b = w64 k := by rw [eq.1]
    simp only [hb, hout, BitVec.zero_add, BitVec.le_def, w64_toNat hf.1, w64_toNat ht,
      Formula.eval, decide_eq_true_eq]

private theorem trace_evaluates
    (hr : ∀ i : Nat, (if i < g.toNat then (mem (r + w64 i)).1 else 0#64) =
      if released i then 1#64 else 0#64)
    (run : FormRun mem H Q el r g acc acc' v) :
    Evaluates H Q released el acc acc' v := by
  refine FormRun.rec
    (motive_1 := fun a a' x _ => Evaluates H Q released el a a' x)
    (motive_2 := fun a a' n z x _ => Counts H Q released el a a' n.toNat z x)
    ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro a b hq ha
    refine ⟨[b], ⟨hq, trivial⟩, rfl, ?_⟩
    intro f x y hf eq
    cases f with
    | guardian i =>
      simp only [formulaBlocks, List.cons_append, List.nil_append, List.cons.injEq] at eq
      have hb : b.b = w64 i := by rw [eq.1]
      refine ⟨eq.2, ?_⟩
      simp only [hb, BitVec.lt_def, w64_toNat hf, Formula.eval]
      exact hr i
    | after _ | thr _ _ =>
      simp only [formulaBlocks, List.cons_append, List.cons.injEq] at eq
      simp only [eq.1] at ha
      exact absurd ha (by decide)
  · intro a b hq ha
    refine ⟨[b], ⟨hq, trivial⟩, rfl, ?_⟩
    intro f x y hf eq
    cases f with
    | after t =>
      simp only [formulaBlocks, List.cons_append, List.nil_append, List.cons.injEq] at eq
      have hb : b.b = w64 t := by rw [eq.1]
      refine ⟨eq.2, ?_⟩
      simp only [hb, BitVec.le_def, w64_toNat hf, Formula.eval, decide_eq_true_eq]
    | guardian _ | thr _ _ =>
      simp only [formulaBlocks, List.cons_append, List.cons.injEq] at eq
      simp only [eq.1] at ha
      exact absurd ha (by decide)
  · intro a b hq ha hc
    exact threshold_eval hq ha (by rw [hc]; exact counts_nil)
  · intro _ _ _ _ hq ha _ ih
    exact threshold_eval hq ha ih
  · intro _ _ _ _ _ ih
    exact counts_cons ih counts_nil
  · intro _ _ _ n _ _ _ hn _ _ ih it
    have hlen : n.toNat = (n - 1#64).toNat + 1 := by
      have hpos : n.toNat ≠ 0 := fun e => hn (BitVec.toNat_inj.1 e)
      have hle : 1#64 ≤ n := BitVec.le_def.2 (show 1 ≤ n.toNat by omega)
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_one (by decide)]
      omega
    rw [hlen]
    exact counts_cons ih it

/-- The release bits of the guardians, the delay since posting, and a successful
traversal matching the policy digest establish the policy's recovery condition. -/
theorem form_sound {P : Policy} {lane : Nat} {rels : List (Nat × Release)}
    (nb : ¬ Broken H Q) (hp : P.Fits 32)
    (hq : ChainIn H Q Dg.zero (formulaBlocks P.recovery))
    (hr : ∀ i, i < P.guardians.length → (mem (r + w64 i)).1 =
      if releasedAt pq P lane rels i then 1#64 else 0#64)
    (run : FormRun mem H Q el r (w64 P.guardians.length) Dg.zero
      (chain H (formulaBlocks P.recovery)) 1#64) :
    Formula.eval (releasedAt pq P lane rels) el.toNat P.recovery = true := by
  have hr' : ∀ i : Nat,
      (if i < (w64 P.guardians.length).toNat then (mem (r + w64 i)).1 else 0#64) =
        if releasedAt pq P lane rels i then 1#64 else 0#64 := by
    intro i
    rw [w64_toNat hp.1.1]
    split
    · exact hr i (by assumption)
    · simp [releasedAt, List.getElem?_eq_none (show P.guardians.length ≤ i by omega)]
  obtain ⟨bs, hq', he, h⟩ := trace_evaluates hr' run
  have hb := chain_eq nb hq' hq he
  have hv := (h P.recovery [] [] hp.2.2.1 (by rw [hb])).2
  split at hv
  · assumption
  · contradiction

#assert_std_axioms form_sound

end PanZk.Zkvm.WalletBook

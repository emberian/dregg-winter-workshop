-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlabRepeat
import PanZk.Zkvm.WithdrawalScreen

/-!
# Many screened withdrawals in one circuit

`batchCircuit m k` is `2^k` copies of `screenCircuit m` (`SlabRepeat.repeated`), whose public words are each copy's
withdrawal and verdict. The copies' digest words are not public: no row reads them, and the contract that asks for the
proof computes every claim's digest, and the root over them, from the same withdrawals and verdicts
(`Dreggference.Evm.Erc8551Verifier.settleBatchC`). `batchScreen_sound`: every verdict of a satisfied circuit is the model's.
-/

namespace PanZk.Zkvm.WithdrawalScreen
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl PanZk.Zkvm.SlabRepeat
set_option autoImplicit false

/-- A withdrawal and the verdict claimed for it. -/
abbrev Screening := Withdrawal × BitVec 64

def Screening.words (e : Screening) : List (BitVec 64) := e.1.words ++ [e.2]

/-- The public words of a screen without the digest's. -/
def claimWords (m : Model) : List Nat := (screenCircuit m).pubIoWords.drop 4

/-- **`2^k` screens.** -/
def batchCircuit (m : Model) (k : Nat) : SlabCircuit := repeated (screenCircuit m) (claimWords m) k

/-- The words of a trace at the screen's public words: some digest, a withdrawal and a verdict. -/
theorem screen_words (m : Model) (w : Nat → BitVec 64) : ∃ (d : List (BitVec 64)) (e : Screening), d.length = 4 ∧
    (screenCircuit m).pubIoWords.map w = d ++ e.1.words ++ [e.2] ∧ (claimWords m).map w = e.words := by
  have hp := screen_pub m w SlabSt.empty
  simp only [SlabSt.empty, List.reverse_nil, List.map_nil, List.nil_append] at hp
  have hp : (screenCircuit m).pubIoWords.map w = _ := hp
  refine ⟨_, ⟨_, _⟩, by simp, hp, ?_⟩
  rw [claimWords, List.map_drop, hp, List.append_assoc, List.drop_left' (by simp)]; rfl

/-- **Every verdict is the model's.** -/
theorem batchScreen_sound {m : Model} (ok : m.Ok) {k : Nat} {es : List Screening} (hl : es.length = 2 ^ k)
    (small : ∀ e ∈ es, e.1.amount.toNat < 2 ^ 56 ∧ e.1.balance.toNat < 2 ^ 56) {w : Nat → BitVec 64}
    (h : (batchCircuit m k).Sat (es.flatMap Screening.words) w) : ∀ e ∈ es, e.2 = BitVec.ofNat 64 (verdict m e.1) := by
  obtain ⟨hp, hc⟩ := repeated_sat rfl rfl h
  rw [List.flatMap_def] at hp
  have hp := flatten_inj (n := 7) (by decide) (by intro x hx; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; rfl)
    (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, _, _, e⟩ := screen_words m (view w (i * stride (screenCircuit m).numWords))
      rw [e]; rfl) hp
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < 2 ^ k := hl ▸ hi
  have hw : (es[i]).words = (claimWords m).map (view w (i * stride (screenCircuit m).numWords)) := by
    have := congrArg (fun l => l[i]?) hp
    simpa [hi, hi'] using this
  obtain ⟨d, e', hd, h1, h2⟩ := screen_words m (view w (i * stride (screenCircuit m).numWords))
  have hs := hc i hi'
  rw [h1] at hs
  have ee : es[i] = e' := by
    rw [h2] at hw
    simp only [Screening.words, Withdrawal.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hw
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw
    generalize es[i] = q at *
    obtain ⟨⟨⟩, _⟩ := q
    obtain ⟨⟨⟩, _⟩ := e'
    simp_all
  rw [ee]
  have sm := small _ he
  rw [ee] at sm
  exact screen_sound ok hd sm.1 sm.2 hs

/-! ## Teeth -/

/-- **One false verdict spoils the batch**: with "clean" for the drain at any place, no trace exists. -/
#tooth tooth_one_false_verdict : ∀ (k : Nat) (es : List Screening), es.length = 2 ^ k →
    (∀ e ∈ es, e.1.amount.toNat < 2 ^ 56 ∧ e.1.balance.toNat < 2 ^ 56) → (drainOf, 1#64) ∈ es →
    ∀ w, ¬ (batchCircuit policy k).Sat (es.flatMap Screening.words) w :=
  fun _ _ hl small hm _ h => absurd (batchScreen_sound policy_ok hl small h _ hm) (by decide)

/-- The statement is not about nothing: eight withdrawals with these verdicts meet its conditions, and the circuit for
them has 512 words and 512 rows. -/
#tooth tooth_batch_shape : (List.replicate 7 ((ordinary, 1#64) : Screening) ++ [(drainOf, 2#64)]).length = 2 ^ 3 ∧
    (batchCircuit policy 3).numWords = 512 ∧ (batchCircuit policy 3).andRows.length = 512 := by decide +kernel

#assert_std_axioms batchScreen_sound tooth_one_false_verdict tooth_batch_shape

end PanZk.Zkvm.WithdrawalScreen

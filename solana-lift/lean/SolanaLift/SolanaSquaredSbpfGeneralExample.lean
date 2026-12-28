-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAgreement
import SolanaLift.SolanaSquaredSbpfGeneralCounter

/-! A nonempty transaction with two owners, a fee and a marked account. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Examples

open Svm SolanaLift.Refine PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book (Dg Word Comp)
open SolanaLift.SolanaSquared.SbpfEvidence.Witness

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {elf : ByteArray} {rc : RuntimeCertificate env0.features elf}

def address (i : Nat) := if i = 0 then payer0 else counterAddr0
def crossing (k : Dg) : Option Word := if k.a = 2#64 then some 7#64 else none

def counter_reading (h : SbpfFiles.IsCounter rc) :
    ReadsRun (counter h) increment t0 tCharged instr0 address crossing [0,1] where
  entry := counter_entry h
  charged := {
    pays := ⟨payerAcc0 5000000, rfl, by decide, rfl⟩
    rest := by
      intro i ne
      match i with
      | 0 => exact absurd rfl ne
      | 1 | 2 => rfl
      | j + 3 =>
        rw [Array.getElem?_eq_none (by change 3 ≤ j + 3; omega),
            Array.getElem?_eq_none (by change 3 ≤ j + 3; omega)] }
  keys := rfl
  payer := by simp
  distinct := by simp
  covers := by
    intro i a hi _
    match i with
    | 0 => cases hi; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    | 1 => cases hi; exact List.mem_cons_self
    | j + 2 => rw [Array.getElem?_eq_none (by change 2 ≤ j + 2; omega)] at hi; contradiction
  addresses := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  present := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  walk := counter_walk h
  ordinary := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rent := by
    intro i hi came
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd came (by decide)
    · exact Or.inr (Or.inr (Or.inl (show 2575 * (40 + 128) ≤ 5000000 by decide)))

def distinguish : Classifier where
  mint _ data := if data.size = 0 then payer0 else counterAddr0
  mark _ data := if data.size = 0 then none else some 7#64

theorem counter_agrees (h : SbpfFiles.IsCounter rc) (H : Comp) :
    (counter_reading h).Agrees H (distinguish.reader H) := by
  apply ReadsRun.agrees_of_classifier
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;>
    exact ⟨⟨rfl, fun _ _ _ => rfl⟩, ⟨rfl, fun _ _ _ => rfl⟩, rfl⟩

#assert_std_axioms counter_reading counter_agrees

end SolanaLift.SolanaSquared.SbpfGeneral.Examples

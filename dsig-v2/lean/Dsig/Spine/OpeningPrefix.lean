-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.PermutationWorlds

/-!
# The enclosing transcript's share of the permutation budget

`stmtTranscript` starts with the format and empty-context length words.
A full block stays pending until the next absorb. Thus a prefix of `n`
additional words has already caused `(n + 1) / 16` calls at handoff to
`bindStatement`. The pending block is closed by the opening itself.
-/

namespace Dsig.Spine.FiatShamir
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.BinPcsVerify
set_option autoImplicit false

def prefixBlocks (ws : List Nat) : Nat := (ws.length + 1) / blockWords

private theorem absorb_count [Permutation] (ws : List Nat) (d : Duplex)
    (hs : d.squeezing = false) (hp : d.pending.length ≤ 16) (hl : 0 < d.pending.length) :
    ∃ t : Duplex, (Transcript.duplex d).absorbWords ws = .duplex t ∧
      t.squeezing = false ∧ 0 < t.pending.length ∧ t.pending.length ≤ 16 ∧
      16 * t.calls.length + t.pending.length =
        16 * d.calls.length + d.pending.length + ws.length := by
  induction ws generalizing d with
  | nil => exact ⟨d, rfl, hs, hl, hp, rfl⟩
  | cons w ws ih =>
    let e := absorb d (UInt64.ofNat w)
    have next : 0 < e.pending.length ∧ e.pending.length ≤ 16 ∧
        16 * e.calls.length + e.pending.length = 16 * d.calls.length + d.pending.length + 1 := by
      simp only [e, absorb, hs, Bool.false_eq_true, ↓reduceIte, blockWords]
      split <;> simp [Duplex.doCall] <;> omega
    obtain ⟨t, ht, hsq, hlo, hhi, hsize⟩ := ih e (absorb_squeezing _ _) next.2.1 next.1
    exact ⟨t, ht, hsq, hlo, hhi, by rw [List.length_cons]; omega⟩

/-- Exact number of completed calls in the transcript passed to the
statement binder, including the boundary at a full pending block. -/
theorem prefix_calls [Permutation] (ws : List Nat) :
    ∃ t : Duplex, (Transcript.new []).absorbWords ws = .duplex t ∧
      t.calls.length = prefixBlocks ws ∧
      t.pending.length = (ws.length + 1) % 16 + 1 ∧ t.squeezing = false := by
  let d := absorb (absorb init (UInt64.ofNat Transcript.formatWord)) 0
  have count : d.calls.length = 0 := rfl
  have pending : d.pending.length = 2 := rfl
  obtain ⟨t, ht, hs, hlo, hhi, hsize⟩ := absorb_count ws d rfl (by omega) (by omega)
  refine ⟨t, ht, ?_, ?_, hs⟩
  · unfold prefixBlocks blockWords
    omega
  · omega

/-- The 14th extra word fills the first block. The 15th closes it. -/
theorem prefix_boundary :
    prefixBlocks (List.replicate 14 0) = 0 ∧ prefixBlocks (List.replicate 15 0) = 1 := by
  decide

/-- Prefix length is independent of the strategy's own query count. -/
theorem zero_query_prefix (o : Output) (n : Nat) :
    ∃ A : Strategy Output, A.Within 0 ∧
      ∀ p pinv, prefixBlocks (A.run p pinv).1.pre = n := by
  refine ⟨.done { o with pre := List.replicate (16 * n) 0 }, trivial, ?_⟩
  intro p pinv
  simp only [Strategy.run, prefixBlocks, blockWords, List.length_replicate]
  omega

/-- The smallest uniform prefix budget over the same worlds as `permFrac`.
Only the output lengths matter. It can be bounded without enumerating. -/
def prefixBudget (A : Strategy Output) : Nat :=
  (orderings allStates).foldr (fun σ n =>
    max (prefixBlocks (A.run (ofOrdering σ) (ofOrderingInv σ)).1.pre) n) 0

theorem prefixBudget_le_iff (A : Strategy Output) (B : Nat) :
    prefixBudget A ≤ B ↔ ∀ σ ∈ orderings allStates,
      prefixBlocks (A.run (ofOrdering σ) (ofOrderingInv σ)).1.pre ≤ B := by
  unfold prefixBudget
  generalize orderings allStates = ws
  induction ws with
  | nil => simp
  | cons σ ws ih => simp only [List.foldr_cons, Nat.max_le, ih, List.forall_mem_cons]

theorem prefixBudget_done (o : Output) : prefixBudget (.done o) = prefixBlocks o.pre := by
  apply Nat.le_antisymm
  · exact (prefixBudget_le_iff _ _).mpr fun _ _ => Nat.le_refl _
  · exact (prefixBudget_le_iff (.done o) _).mp (Nat.le_refl _) allStates
      (mem_orderings.mpr (List.Perm.refl _))

#assert_std_axioms prefix_calls prefix_boundary zero_query_prefix prefixBudget_le_iff prefixBudget_done
end Dsig.Spine.FiatShamir

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCount
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRows

/-! The two counters are small natural counts. Equating their machine words
covers every logical change, including in the empty-dictionary case. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords len n dict changes : Word}
  {sponge : SpongeRel} {H : Comp} {Q : Asked}

theorem differences_bound (sizes : InputSizes mem p) :
    (differences mem p).length < 2^64 := by
  let n := (keyCount mem (inputMsg mem p)).toNat
  have small : n < 256 := by
    unfold n keyCount
    rw [BitVec.toNat_and, show (255#64).toNat = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have bound : ∀ xs : List Nat, (∀ a ∈ xs, a < n) →
      (xs.flatMap (fun i => differentAt mem p (BitVec.ofNat 64 i))).length ≤ 1050000 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro lt
      have rest := ih fun a ha => lt a (List.mem_cons_of_mem _ ha)
      have hi := lt i List.mem_cons_self
      have l := sizes (BitVec.ofNat 64 i) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi)
      have lim := (cellSpan_value l.1 l.2).2.1
      have few : (differentAt mem p (BitVec.ofNat 64 i)).length ≤ 1050000 := by
        simp only [differentAt, List.length_map]
        exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_range]; exact lim)
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have b := bound (List.range n) fun _ ha => List.mem_range.mp ha
  rw [List.length_range] at b
  exact Nat.lt_of_le_of_lt b (by omega)

/-- The two paths through the guard and counter comparison of runOne. -/
def TouchResult (H : Comp) (Q : Asked) (mem : Heap) (dict base n changes : Word) : Prop :=
  if n = 0#64 then changes = 0#64 else
    ∃ ret, TouchesOk H Q mem 0#64 n ([dict,base] ++ Dg.zero.words ++ [0#64]) ret ∧
      (mem ret).2 = changes

theorem TouchResult.walk (h : TouchResult H Q mem dict base n changes) :
    ∃ k, TouchWalk mem base (dictRowsFrom mem dict 0 n.toNat) k ∧ changes = BitVec.ofNat 64 k := by
  unfold TouchResult at h
  split at h
  · rename_i zero
    subst n changes
    exact ⟨0, .nil, rfl⟩
  · rename_i ne
    obtain ⟨ret, ok, hret⟩ := h
    have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun e => ne (BitVec.eq_of_toNat_eq e)
    have summ : TouchSummary H Q mem base 0 Dg.zero 0#64 ret (dictRowsFrom mem dict 0 n.toNat) :=
      ok pos
    obtain ⟨_, _, k, walk, cnt⟩ := summ
    rw [hret, BitVec.zero_add] at cnt
    exact ⟨k, walk, cnt⟩

structure InputCoverage (mem : Heap) (p base : Word) (rows : List Touched) : Prop where
  order : rows.Pairwise fun a b => a.addr.toNat < b.addr.toNat
  visits : Visits mem p base rows (differences mem p).length
  covers : ∀ c ∈ differences mem p, ∃ t ∈ rows, InputWrite mem p t c

theorem TouchResult.coverage {machine ret : Word}
    (h : TouchResult H Q mem dict base n changes)
    (table : InputTable mem p base end_ lastWords len) (sizes : InputSizes mem p)
    (run : SparseLifted mem sponge machine ret) (hs : IsComp H Q sponge)
    (hd : dict = machine + (mem (machine + 9#64)).2) (hn : n = (mem (machine + 9#64)).1)
    (eq : BitVec.ofNat 64 (differences mem p).length = changes) :
    InputCoverage mem p base (dictRowsFrom mem dict 0 n.toNat) := by
  obtain ⟨k, walk, value⟩ := h.walk
  have order := run.sorted hs hd hn
  have align := dictRows_aligned mem dict 0 n.toNat
  have visits := walk.visits table .head order align (by
    intro t _ _
    rw [table.head]
    exact Nat.zero_le _)
  obtain ⟨_, le, cover⟩ := visits.count table sizes order align
  have bound := differences_bound sizes
  have same := congrArg BitVec.toNat (eq.trans value)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at same
  subst k
  exact ⟨order, visits, cover (Nat.le_refl _)⟩

#assert_std_axioms differences_bound TouchResult.walk TouchResult.coverage

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

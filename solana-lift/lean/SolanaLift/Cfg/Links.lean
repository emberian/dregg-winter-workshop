-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-! Unordered active continuations. The link includes all boundary fields.
Only its step counter is used to exclude disconnected cycles. -/
namespace SolanaLift.Cfg.Links
set_option autoImplicit false

variable {α β : Type}

/-- One receive per active row. The final row disables its send. -/
inductive Chain (src : α → β) (dst : α → Option β) : β → List α → Prop where
  | last {p a} (entry : src a = p) (halt : dst a = none) : Chain src dst p [a]
  | more {p a q tail} (entry : src a = p) (next : dst a = some q)
      (rest : Chain src dst q tail) : Chain src dst p (a :: tail)

variable {src : α → β} {dst : α → Option β} (rank : β → Nat) {root : β} {rows : List α}

/-- After consuming the halt, any remaining row would have a predecessor
at a smaller step, recursively. -/
private theorem closed_empty
    (links : (rows.filterMap dst).Perm (rows.map src))
    (progress : ∀ a ∈ rows, ∀ b, dst a = some b → rank (src a) < rank b) :
    rows = [] := by
  have bound (n : Nat) : ∀ a ∈ rows, n ≤ rank (src a) := by
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro a ha
      have h : src a ∈ rows.filterMap dst := links.symm.subset (List.mem_map.mpr ⟨a, ha, rfl⟩)
      obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp h
      exact Nat.lt_of_le_of_lt (ih x hx) (progress x hx _ eq)
  cases rows with
  | nil => rfl
  | cons a tail => exact absurd (bound (rank (src a) + 1) a List.mem_cons_self) (by omega)

private theorem chain_exists
    (links : (root :: rows.filterMap dst).Perm (rows.map src))
    (progress : ∀ a ∈ rows, ∀ b, dst a = some b → rank (src a) < rank b) :
    ∃ ordered, rows.Perm ordered ∧ Chain src dst root ordered := by
  classical
  suffices ∀ n, rows.length = n → ∃ ordered, rows.Perm ordered ∧ Chain src dst root ordered from
    this _ rfl
  intro n
  induction n generalizing root rows with
  | zero =>
    intro len
    have empty := List.eq_nil_of_length_eq_zero len
    simp [empty] at links
  | succ n ih =>
    intro len
    obtain ⟨a, ha, entry⟩ := List.mem_map.mp (links.subset List.mem_cons_self)
    have pull : rows.Perm (a :: rows.erase a) := List.perm_cons_erase ha
    have perm := ((pull.filterMap dst).symm.cons root).trans (links.trans (pull.map src))
    rw [List.map_cons, entry] at perm
    have rest := List.Perm.cons_inv perm
    have advance : ∀ x ∈ rows.erase a, ∀ b, dst x = some b → rank (src x) < rank b :=
      fun x hx => progress x (List.mem_of_mem_erase hx)
    cases send : dst a with
    | none =>
      rw [List.filterMap_cons_none send] at rest
      rw [closed_empty rank rest advance] at pull
      exact ⟨[a], pull, .last entry send⟩
    | some q =>
      rw [List.filterMap_cons_some send] at rest
      have shorter : (rows.erase a).length = n := by
        simp [List.length_erase_of_mem ha, len]
      obtain ⟨tail, ht, chain⟩ := ih rest advance shorter
      exact ⟨a :: tail, pull.trans (ht.cons a), .more entry send chain⟩

theorem Chain.sorted (chain : Chain src dst root rows)
    (progress : ∀ a ∈ rows, ∀ b, dst a = some b → rank (src a) < rank b) :
    (∀ a ∈ rows, rank root ≤ rank (src a)) ∧
      rows.Pairwise (fun a b => rank (src a) < rank (src b)) := by
  induction chain with
  | last entry _ => simp [entry]
  | @more p a q tail entry send _ ih =>
    obtain ⟨lower, sorted⟩ := ih (fun x hx => progress x (List.mem_cons_of_mem a hx))
    have step := progress a List.mem_cons_self q send
    have later : ∀ x ∈ tail, rank (src a) < rank (src x) :=
      fun x hx => Nat.lt_of_lt_of_le step (lower x hx)
    refine ⟨?_, List.pairwise_cons.mpr ⟨later, sorted⟩⟩
    intro x hx
    rw [← entry]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (later x hx)

/-- A single public root and exact multiset balance recover the unique
execution order when enabled sends advance without counter wraparound.
No uniqueness of PCs, row IDs or incoming links is assumed. -/
theorem extract
    (links : (root :: rows.filterMap dst).Perm (rows.map src))
    (progress : ∀ a ∈ rows, ∀ b, dst a = some b → rank (src a) < rank b) :
    ∃ ordered, rows.Perm ordered ∧ Chain src dst root ordered ∧
      ∀ ys, rows.Perm ys → Chain src dst root ys → ys = ordered := by
  obtain ⟨ordered, hp, hc⟩ := chain_exists rank links progress
  refine ⟨ordered, hp, hc, fun ys hy cy => ?_⟩
  have sy := (Chain.sorted rank cy (fun a ha => progress a (hy.symm.subset ha))).2
  have so := (Chain.sorted rank hc (fun a ha => progress a (hp.symm.subset ha))).2
  refine List.Perm.eq_of_pairwise ?_ sy so (hy.symm.trans hp)
  exact fun _ _ _ _ h k => absurd (Nat.lt_trans h k) (Nat.lt_irrefl _)

#assert_std_axioms Chain.sorted extract
end SolanaLift.Cfg.Links

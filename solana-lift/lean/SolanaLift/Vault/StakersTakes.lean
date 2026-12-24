-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersCertify
import PanZk.Zkvm.Samasika.Certify

/-!
# The certificate that the program takes is the rule's

`Samasika.Certify.Takes` is about a history of moves of stakes. `Speaks` says that the accounts of a vault tell such a history: what each staker weighed when an epoch began, who is convicted, and what is left of the
table. Then a `Certificate` of the program is one that the rule takes (`Certificate.takes`), and so a quorum of the table of that epoch (`Certificate.quorum`).

That the instructions which move stakes keep `Speaks` is not proved: `bond`, `unbond`, `slash` and `share` are not yet compared with `Seats.move`.
-/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault PanZk.Zkvm.Samasika.Certify
open SolanaLift.Vault.Crossing (sf)

set_option autoImplicit false

/-- **The accounts of the vault at `v` tell the history `r`**, for the table of epoch `e`: `num` is the number of the staker with the account at `a`. -/
structure Speaks (S : Runtime) (g : GuestMem) (v p : Nat) (e : UInt64) (r : List (Nat × Move)) (num key : Nat → Nat) : Prop where
  key : ∀ a, IsStaker S g v p a → key (num a) = keyAt g (a + sf sKey)
  gone : ∀ a, IsStaker S g v p a → (isConvicted g a ↔ (last .none r).gone (num a) = true)
  weight : ∀ a, IsStaker S g v p a → ¬ isConvicted g a → (weightAt g a e).toNat = (startOf r e.toNat).weight (num a)
  left : leftOf g v e = (startOf r e.toNat).total - out (startOf r e.toNat).weight e.toNat .none r

section
variable {S : Runtime} {g : GuestMem} {c D l k w N : Nat} {A : Nat → Nat} {e : UInt64} {r : List (Nat × Move)} {num key : Nat → Nat}

/-- Those who signed and are not convicted, by number. -/
noncomputable def signers (g : GuestMem) (A : Nat → Nat) (N : Nat) (num : Nat → Nat) : List Nat := open Classical in
  (((List.range N).map fun j => A (j + 2)).filter fun a => decide (¬ isConvicted g a)).map num

theorem ascending {f : Nat → Nat} (h : ∀ j, j + 1 < N → f j < f (j + 1)) : ∀ {i j : Nat}, i < j → j < N → f i < f j := fun {i j} lt hj => by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases q : i = j
    · subst q; exact h i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (h j hj)

theorem counted (g : GuestMem) (e : UInt64) (l : List Nat) : (l.map (counts g e)).sum = (open Classical in (l.filter fun a => decide (¬ isConvicted g a)).map fun a => (weightAt g a e).toNat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases q : isConvicted g a <;> simp [counts, q]

open Classical in
/-- **What the program takes, the rule takes.** -/
theorem Certificate.takes (z : Certificate S g c A D l k w N e) (s : Speaks S g (A 0) (D + l) e r num key) : Takes key r e.toNat (signers g A N num) := by
  have staker : ∀ a ∈ (List.range N).map fun j => A (j + 2), IsStaker S g (A 0) (D + l) a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact (z.each j (List.mem_range.1 hj)).1
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · unfold signers
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := fun a b => keyAt g (a + sf sKey) < keyAt g (b + sf sKey)) (fun {a b} ha hb lt => ?_) (List.Pairwise.filter _ ?_)
    · rw [s.key a (staker a (List.mem_filter.1 ha).1), s.key b (staker b (List.mem_filter.1 hb).1)]; exact lt
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {i j} _ hj lt => ?_) List.pairwise_lt_range
      exact ascending (f := fun j => keyAt g (A (j + 2) + sf sKey)) z.ascend lt (List.mem_range.1 hj)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    obtain ⟨m, q⟩ := List.mem_filter.1 ha
    have q := of_decide_eq_true q
    exact Bool.eq_false_iff.2 fun h => q ((s.gone a (staker a m)).2 h)
  · have m := z.most
    rw [s.left, show (List.range N).map (fun j => counts g e (A (j + 2))) = ((List.range N).map fun j => A (j + 2)).map (counts g e) by rw [List.map_map]; rfl, counted] at m
    unfold signers
    rw [List.map_map]
    refine Nat.lt_of_lt_of_eq m (congrArg (3 * List.sum ·) (List.map_congr_left fun a ha => ?_))
    obtain ⟨m, q⟩ := List.mem_filter.1 ha
    exact s.weight a (staker a m) (of_decide_eq_true q)

/-- **And that is a quorum** of what is left of the table at the beginning of the epoch. -/
theorem Certificate.quorum (z : Certificate S g c A D l k w N e) (s : Speaks S g (A 0) (D + l) e r num key) {l' : List Nat} (nd : l'.Nodup) (on : ∀ x ∈ r, x.2.of ∈ l') (order : (r.map Prod.fst).Pairwise (· ≤ ·))
    (there : ∀ i ∈ signers g A N num, i ∈ l') : (tableAt nd r on e.toNat).QuorumWithout (last .none r).gone fun i => decide (i ∈ signers g A N num) :=
  takes_is_certified nd r on order e.toNat there (z.takes s)

end
#assert_std_axioms Certificate.takes Certificate.quorum
end SolanaLift.Vault.Stakers

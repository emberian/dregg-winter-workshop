-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12LedgerCircuit
import Dsig.Tooth

/-!
# A verified D12 history with no broken prefix

An auction that consumes a lock and issues no notes leaves the pool empty.
The second attempt to use that lock is refused. Both branches of the ledger's
admission check run, and neither needs a sponge query. This lets us discharge
the entire exceptional alternative of the three ledger theorems.
-/

namespace Dreggference.D12LedgerCircuit.Regression
open D12Ledger PanZk.Pool.Pool5Spend
open PanZk.Pool.PoolSpend (Pool QuadStep StepWF SpongeQuery TraceCollision nodeTag nodeMsg
  not_traceCollision_singleton)
set_option autoImplicit false

/-- A singleton nullifier log can only report a path collision for the slot
encoded by its sole call. -/
private theorem singleton_log (d : Nat) (p : Pool) (leaf : List (BitVec 64)) (j : BitVec 64)
    (len : leaf.length = 4) (clean : ¬ PathsCollide d p leaf j.toNat) :
    RecordedSlot [NfQuery zero4 leaf j zero4] leaf j.toNat ∧
    ¬ Broken d p [NfQuery zero4 leaf j zero4] := by
  refine ⟨⟨zero4, j, zero4, rfl, len, rfl, List.mem_cons_self, rfl⟩, ?_⟩
  rintro (col | ⟨cm, idx, ⟨sk, i, sc, hsk, hcm, _, mem, pos⟩, paths⟩ | ⟨ws, mem, _⟩)
  · exact not_traceCollision_singleton _ col
  · have msg : sk ++ cm ++ [i] ++ sc = zero4 ++ leaf ++ [j] ++ zero4 :=
      congrArg Prod.snd (List.mem_singleton.mp mem)
    obtain ⟨pre, _⟩ := List.append_inj msg (by simp [hsk, hcm, len, zero4])
    obtain ⟨pair, last⟩ := List.append_inj pre (by simp [hsk, hcm, len, zero4])
    obtain ⟨_, same⟩ := List.append_inj pair (by simp [hsk, zero4])
    rw [(List.cons.inj last).1] at pos
    rw [same, ← pos] at paths
    exact clean paths
  · have tags : note5Tag = nf5Tag := congrArg Prod.fst (List.mem_singleton.mp mem)
    exact (by decide : note5Tag ≠ nf5Tag) tags

/-- Record the very index used in the old vacuity argument. Even with that
nullifier in the log, the first index beyond the tree cannot cause a break. -/
#tooth tooth_recording_boundary_is_not_a_break :
    ∀ (d : Nat) (p : Pool), 2 * d < 64 →
      let log := [NfQuery zero4 zero4 (BitVec.ofNat 64 (4 ^ d)) zero4]
      RecordedSlot log zero4 (4 ^ d) ∧ ¬ Broken d p log := by
  intro d p hd log
  have fits : 4 ^ d < 2 ^ 64 := by
    rw [four_pow_eq_two_pow]
    exact Nat.pow_lt_pow_right (by decide) hd
  have index : (BitVec.ofNat 64 (4 ^ d)).toNat = 4 ^ d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have ok := singleton_log d p zero4 (BitVec.ofNat 64 (4 ^ d)) rfl
    (not_pathsCollide_of_ge (Nat.le_of_eq index.symm))
  rw [index] at ok
  exact ok

/-- A real slot at depth one. The path and the tree hash the same four
children, so their two calls have identical messages. -/
#tooth tooth_recorded_leaf_authenticates :
    let leaf := [1#64, 2#64, 3#64, 4#64]
    let p : Pool := fun i => if i = 0 then some leaf else none
    let log := [NfQuery zero4 leaf 0#64 zero4]
    RecordedSlot log leaf 0 ∧ QuadMemberAt 1 (pool5Root 1 p) leaf 0 ∧ ¬ Broken 1 p log := by
  intro leaf p log
  let ps : List QuadStep := [(0, zero4, zero4, zero4)]
  have wf : ∀ s ∈ ps, StepWF s := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨by decide, rfl, rfl, rfl⟩
  have clean : ¬ PathsCollide 1 p leaf 0 := by
    intro paths
    have bad := paths.onPath ps rfl wf rfl rfl
    let q : SpongeQuery := (nodeTag, nodeMsg leaf zero4 zero4 zero4)
    change TraceCollision [q, q] at bad
    exact not_traceCollision_singleton q (bad.mono (by simp))
  obtain ⟨recorded, safe⟩ := singleton_log 1 p leaf 0#64 rfl clean
  exact ⟨recorded, ⟨ps, rfl, wf, rfl, rfl⟩, safe⟩

def settlement : Op := .auction 1 2 [7] []
def history : List Op := [settlement, settlement]

/-- The history changes the ledger on its first step only. -/
#tooth tooth_lock_consumed_once :
    step init settlement = .ok (post init settlement) ∧
    step (post init settlement) settlement = .error 6 ∧
    (run init history).locks = [7] :=
  ⟨rfl, rfl, rfl⟩

/-- No choice of prefix length can supply the exceptional disjunct, including
at the deployed depth. -/
#tooth tooth_no_broken_prefix : ∀ d, ¬ ∃ k, Broken d (pool (([] : List Opening).take k)) [] := by
  rintro d ⟨k, bad⟩
  exact not_broken_nil d _ bad

/-- Use the public implications with actual witnesses to their hypotheses. -/
theorem verified_history :
    AllExact init history ∧
    (∀ a, live (run init history) a = (run init history).vault a) ∧
    (∀ a, live (run init history) a ≤ (run init history).vault a) := by
  have honest : Honest [] zero4 (run init history) [] := by
    refine ⟨rfl, ?_⟩
    simp
  have verified : AllVerified [] pool5Depth zero4 [] init history := by
    exact ⟨trivial, trivial⟩
  have depth : 2 * pool5Depth < 64 := by decide
  have scopeLen : zero4.length = 4 := rfl
  have good := tooth_no_broken_prefix pool5Depth
  exact ⟨(allExact_of_verified depth scopeLen history [] honest verified).resolve_right good,
    (conserved_of_verified depth scopeLen history [] honest verified).resolve_right good,
    (solvent_of_verified depth scopeLen history [] honest verified).resolve_right good⟩

#assert_std_axioms singleton_log tooth_recording_boundary_is_not_a_break
  tooth_recorded_leaf_authenticates tooth_lock_consumed_once tooth_no_broken_prefix verified_history
end Dreggference.D12LedgerCircuit.Regression

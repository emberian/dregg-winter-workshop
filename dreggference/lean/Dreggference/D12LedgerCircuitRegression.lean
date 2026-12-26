-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12LedgerCircuit
import Dsig.Tooth

/-!
# A verified D12 history with no broken prefix

An auction that consumes a lock and issues no notes leaves the pool empty.
The second attempt to use that lock is refused. Both branches of the ledger's
admission check run, and neither needs a sponge query. This lets us discharge
the entire exceptional alternative of the three ledger theorems.

That history holds no note, so `Honest` is about no position in it. The second
part credits one unit in a note with a real opening (`funded_history`): the
premises of the three theorems hold together of a ledger with a live note,
unless that note's own commitment is the reserved zero digest.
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

/-! ## A ledger that holds a real note

The history above appends no position, so `Honest` is about an empty list there. Here one unit
is credited in a note with a real opening. Its commitment is a digest. Were that the reserved
zero digest the credit would be refused, and that is the third exception of `Broken`, for the
note's own call. Otherwise the credit is admitted, the position opens, the append is verified,
and the three theorems speak of a ledger with one live unit.
-/

/-- An ordinary note of one unit of asset 1, under the zero key. -/
def opening : Opening :=
  { key := zero4, guard := zero4, asset := [1#64, 0#64, 0#64, 0#64], amt := 1#64,
    owner := ownerRoot5 (pkPrf5 zero4) zero4, app := zero4, salt := [0#64, 0#64, 0#64] }

/-- That note at position 0 of a pool with the zero scope. -/
def note : Note :=
  ⟨enc opening.cm, enc opening.asset, opening.amt.toNat,
    enc (note5Nullifier opening.key opening.cm (BitVec.ofNat 64 0) zero4)⟩

/-- The four calls its holder made. -/
def log : List SpongeQuery :=
  [(note5Tag, note5Words opening.asset opening.amt opening.owner opening.app opening.salt),
    NfQuery opening.key opening.cm (BitVec.ofNat 64 0) zero4,
    (pk5Tag, opening.key), (own5Tag, pkPrf5 opening.key ++ opening.guard)]

def funding : List Op := [.credit 1 [note]]

private theorem opens_note : Opens log zero4 0 note opening :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self,
    fun _ => ⟨rfl, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
    fun ne => absurd rfl ne⟩

private theorem funded_honest : Honest log zero4 (post init (.credit 1 [note])) [opening] :=
  ⟨rfl, fun j h => match j, h with
    | 0, _ => opens_note
    | j + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)⟩

/-- What the admission of a credit decides on, once the three facts about its notes hold. -/
private theorem credit_verdict {s : State} {asset : Nat} {outs : List Note}
    (same : ∀ o ∈ outs, o.asset = asset) (positive : ∀ o ∈ outs, 0 < o.amount)
    (cms : ∀ o ∈ outs, o.cm ≠ 0) :
    verdict s (.credit asset outs) =
      D12Room.creditCode s.leaves.length capacity outs.length (s.vault asset) (total outs) := by
  have e1 : decide (∀ o ∈ outs, o.asset = asset) = true := decide_eq_true same
  have e2 : decide (∀ o ∈ outs, 0 < o.amount) = true := decide_eq_true positive
  have e3 : decide (∀ o ∈ outs, o.cm ≠ 0) = true := decide_eq_true cms
  show D12Room.admit (facts s (.credit asset outs)) = _
  simp only [facts, D12Room.admit, e1, e2, e3]
  rfl

/-- The credit is admitted when the note's commitment is not the zero digest. -/
private theorem credit_admitted (z : enc opening.cm ≠ 0) :
    step init (.credit 1 [note]) = .ok (post init (.credit 1 [note])) := by
  have v : verdict init (.credit 1 [note]) = 0 := by
    rw [credit_verdict (fun o h => by rw [List.mem_singleton.mp h]; rfl)
      (fun o h => by rw [List.mem_singleton.mp h]; decide)
      (fun o h => by rw [List.mem_singleton.mp h]; exact z)]
    rfl
  unfold step
  simp only [v]
  rfl

private theorem funded_vault : (post init (.credit 1 [note])).vault 1 = 1 := rfl

/- From here on the note is not unfolded: its commitment is a digest, and whoever reduced
`step` on it would compute that digest. What is needed of its fields is in the lemmas above. -/
attribute [local irreducible] note

/-- One admitted append, for any ledger and append. -/
private theorem run_one {s t : State} {op : Op} (h : step s op = .ok t) : run s [op] = t := by
  simp only [run, h]

private theorem verified_one {Q : List SpongeQuery} {d : Nat} {scope : List (BitVec 64)}
    {os : List Opening} {s t : State} {op : Op} (h : step s op = .ok t)
    (v : Verified Q d scope os s op) : AllVerified Q d scope os s [op] := by
  simp only [AllVerified, h]
  exact ⟨v, trivial⟩

private theorem funding_run (z : enc opening.cm ≠ 0) :
    run init funding = post init (.credit 1 [note]) :=
  run_one (credit_admitted z)

private theorem funding_verified (z : enc opening.cm ≠ 0) :
    AllVerified log pool5Depth zero4 [opening] init funding :=
  verified_one (credit_admitted z) trivial

/-- **The three theorems on a ledger with a note in it.** Either the note's own commitment call
gives the reserved zero digest (`Broken`, at the empty prefix), or: the credit is admitted, the
ledger's one position is the opening (`Honest`), the append is verified, it is exact and fresh,
every vault is what unspent notes claim, and the vault of asset 1 holds the unit. -/
theorem funded_history :
    (∃ k, Broken pool5Depth (pool ([opening].take k)) log) ∨
      ((run init funding).leaves = [note] ∧ Honest log zero4 (run init funding) [opening] ∧
        AllVerified log pool5Depth zero4 [opening] init funding ∧ AllExact init funding ∧
        (∀ a, live (run init funding) a = (run init funding).vault a) ∧
        (run init funding).vault 1 = 1) := by
  by_cases z : enc opening.cm = 0
  · have empty : enc PanZk.Pool.PoolSpend.emptyLeaf = 0 := by decide
    exact .inl ⟨0, .inr (.inr ⟨_, List.mem_cons_self,
      enc_inj (hash32Lo_length _ _) (z.trans empty.symm)⟩)⟩
  · have honest : Honest log zero4 (run init funding) [opening] := by
      rw [funding_run z]
      exact funded_honest
    have verified := funding_verified z
    have depth : 2 * pool5Depth < 64 := by decide
    have scopeLen : zero4.length = 4 := rfl
    rcases allExact_of_verified depth scopeLen funding [opening] honest verified with exact | broken
    · rcases conserved_of_verified depth scopeLen funding [opening] honest verified with kept | broken
      · exact .inr ⟨congrArg State.leaves (funding_run z), honest, verified, exact, kept,
          (congrArg (fun s => s.vault 1) (funding_run z)).trans funded_vault⟩
      · exact .inl broken
    · exact .inl broken

/-- A position that no opening accounts for is not `Honest`: the hypothesis is not met by
listing fewer openings than the ledger has positions. -/
#tooth tooth_unopened_position : ¬ Honest log zero4 (post init (.credit 1 [note])) [] := by
  rintro ⟨len, -⟩
  cases len

#assert_std_axioms opens_note funded_honest credit_verdict credit_admitted funded_vault run_one verified_one
  funding_run funding_verified funded_history tooth_unopened_position

#assert_std_axioms singleton_log tooth_recording_boundary_is_not_a_break
  tooth_recorded_leaf_authenticates tooth_lock_consumed_once tooth_no_broken_prefix verified_history
end Dreggference.D12LedgerCircuit.Regression

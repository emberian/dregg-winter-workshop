-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceApplication
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSound

/-! Fix the ordered statement by projecting the account walk of this run.
The remaining backend obligation is acceptance for that statement. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {p next : Word} {claim : Dg} {Curve : Heap → RegionPost}

def JoinedRun.tx (r : JoinedRun H Q mem sponge p claim next) : Dg := headDgOf (r.advice.drop 12)

def JoinedRun.slot (r : JoinedRun H Q mem sponge p claim next) : Word := r.advice.getD 2 0#64

/-- Include the exact transaction chain, the sum checked against the
dictionary walk, and the account enumeration used by the runtime reader. -/
structure JoinedRun.Projection (r : JoinedRun H Q mem sponge p claim next)
    (curve : RegionPost) (rows : List AccountRow) : Prop where
  effects : Effects H Q r.tx r.slot claim (.posted :: rows.flatMap AccountRow.items)
  accounts : AccountSequence H Q mem (ProgramOk mem) curve p r.effects.invoked rows
  keys : ChainIn H Q (txSeed H r.effects.salt) (rows.flatMap AccountRow.keys)
  txEq : r.tx = chainFrom H (txSeed H r.effects.salt) (rows.flatMap AccountRow.keys)
  count : r.changes = w64 (rows.map (AccountRow.changed mem)).sum

theorem JoinedRun.project (r : JoinedRun H Q mem sponge p claim next)
    (accounts : Provides (BookSem sbpfEvidenceBook mem sponge) 31 12
      (AccountOk H Q mem (ProgramOk mem) (Curve mem))) :
    ∃ rows, r.Projection (Curve mem) rows := by
  obtain ⟨result, keys⟩ := r.effects.distinct
  have sorted := keys.use (Provides.restrict provides_distinct (fun _ hc => hc.1)) rfl
  have n : r.n = keyCount mem (inputMsg mem p) := r.parsed.count.trans (congrArg (keyCount mem) r.msg)
  rw [n, r.msg] at sorted
  have pos : 0 < (keyCount mem (inputMsg mem p)).toNat := by
    rw [← n]
    exact Nat.lt_trans (by decide : 0 < 1) r.parsed.lower
  have checked := r.effects.accounts.use (Provides.restrict accounts (fun _ hc => hc.1)) rfl
  obtain ⟨rows, eff, seq, asks, tx, count⟩ :=
    AccountOk.effects (tx0 := txSeed H r.effects.salt) (tx := r.tx) (slot := r.slot)
      checked pos sorted r.effects.claimAsked r.effects.txEq r.effects.balanced
        r.effects.endAsked r.effects.claimEq
  exact ⟨rows, eff, seq, asks, tx, count⟩

/-- The message lookup, sparse run and ordered items all refer to the
same witness. This interface makes no assertion that the backend has
already been proved to implement a particular bank. -/
def AcceptsRows {E : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (curve : Heap → RegionPost) (ev : Dg → Dg → Backend E) : Prop :=
  ∀ (mem : Heap) (inst root : Dg) (p : Word) (claim : Dg) (next : Word)
    (r : JoinedRun H Q mem sponge p claim next) (rows : List AccountRow),
    Deployment H Q mem root → Manifest mem sponge inst →
    Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
    SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret →
    r.Projection (curve mem) rows →
    ∃ proof, (ev inst root).ordered (stOf r.tx r.slot feeW (.posted :: rows.flatMap AccountRow.items)) proof = true

theorem AcceptsRows.reads {E : Type} {ev : Dg → Dg → Backend E}
    (read : AcceptsRows H Q sponge Curve ev)
    (accounts : ∀ mem, Provides (BookSem sbpfEvidenceBook mem sponge) 31 12
      (AccountOk H Q mem (ProgramOk mem) (Curve mem))) :
    ReadsInvocation H Q sponge ev := by
  intro mem inst root p claim next r deployed manifest image sparse
  obtain ⟨rows, projection⟩ := r.project (Curve := Curve) (accounts mem)
  obtain ⟨proof, ok⟩ := read mem inst root p claim next r rows deployed manifest image sparse projection
  exact ⟨_, proof, projection.effects, ok⟩

#assert_std_axioms JoinedRun.project AcceptsRows.reads

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

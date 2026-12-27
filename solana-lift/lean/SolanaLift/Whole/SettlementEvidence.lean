-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckLinks
import SolanaLift.Whole.MovementEvidence

/-!
# Comparing the full vault's queue with a check

The SSQDLNK2 links and the public input are different commitments.
Compare the links first, then use the public digest to identify the
crossings in the shown proof. Both comparisons name the data they use.

This supplies an indexed receipt for one movement. The caller supplies
the decoded record interval and the flow transcript of this check.
`Grants.indexed` quantifies over every shown check for the movement.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.Vault.Settle
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg Port Broken ChainIn chain inBlocks)
open Dsig.Piop

set_option autoImplicit false
variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- The records read in the pre-state give the public input of the check,
or the two link computations exhibit a collision at a specific index.
The final inbox is a natural number on both paths. In particular, equality
of wrapped counters alone does not establish the two length hypotheses. -/
theorem Setup.indexed_from_links {r : Past_} {u v : Port} {c : Check E (Evident M)}
    {records told : List ValueCrossing} {initial final : Dg}
    (nb : ¬ Broken turbo s.asked) (took : s.Took r u v)
    (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v)
    (reads : ∀ j (hj : j < records.length), ∃ back salt,
      s.ReadEntry r.before (u.v.inbox + j) records[j] back salt)
    (range_ : u.v.inbox + records.length = v.v.inbox)
    (count : u.v.inbox + told.length = v.v.inbox)
    (queue : linkChain s.keccak initial u.v.inbox records = final)
    (flow : linkChain s.keccak initial u.v.inbox told = final)
    (computed : ChainIn turbo s.asked Dg.zero (inBlocks told))
    (public_ : chain turbo (inBlocks told) = dgIn c.stmt atIns) :
    LinkCollides s.keccak initial u.v.inbox records told ∨
      s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) ∧ records = c.ins ∧
      ∀ j (hj : j < c.ins.length), ∃ back salt,
        u.v.deposits[u.v.inbox + j]? = some (back, c.ins[j].n.toNat) ∧
        s.ReadEntry r.before (u.v.inbox + j) c.ins[j] back salt := by
  rcases linkChain_eq_or_collide s.keccak initial u.v.inbox records told
      (Nat.add_left_cancel (range_.trans count.symm)) (queue.trans flow.symm) with rfl | conflict
  · exact .inr (s.indexed_crossings nb took sh computed public_ reads)
  · exact .inl conflict

#assert_std_axioms Setup.indexed_from_links
end SolanaLift.SolanaSquared.Whole

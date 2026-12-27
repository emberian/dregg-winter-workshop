-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.Poh
import Dsig.Tactics.StdAxioms

namespace PanZk.Solana.Poh

/-- A replay schedule records the hash count and whether the entry is
a tick. It need not contain the entry hash or the transactions. -/
def replaySchedule (es : List Entry) := es.map fun e => (e.numHashes, e.isTick)

theorem sameShape_of_schedule {e e' : Entry} {es es' : List Entry}
    (eq : replaySchedule (e :: es) = replaySchedule (e' :: es')) :
    SameShape e e' ∧ replaySchedule es = replaySchedule es' := by
  obtain ⟨head, tail⟩ := List.cons.inj eq
  exact ⟨Prod.mk.inj head, tail⟩

theorem shapes_of_schedule : ∀ {es es' : List Entry},
    replaySchedule es = replaySchedule es' → Pointwise SameShape es es'
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp [replaySchedule] at h
  | _ :: _, _ :: _, h =>
    .cons (sameShape_of_schedule h).1 (shapes_of_schedule (sameShape_of_schedule h).2)

#assert_std_axioms sameShape_of_schedule shapes_of_schedule

end PanZk.Solana.Poh

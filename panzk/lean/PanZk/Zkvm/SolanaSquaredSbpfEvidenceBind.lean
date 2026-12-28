-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.BindProof

open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/- Normalize a single bind at a time. Distribute the continuation of a
fragment through the reads, splitting pair results before reducing matches.
All four rules are just the monad laws and congruence for SemM. -/
theorem pushBind {α β : Type} {x : SemM Wire} {m : SemM α}
    {f : α → SemM β} {k : β → SemM Wire}
    (h : x = (m >>= fun a => f a >>= k)) : x = ((m >>= f) >>= k) :=
  h.trans (sem_bind_assoc m f k).symm

theorem pushPure {α : Type} {x : SemM Wire} {a : α} {k : α → SemM Wire}
    (h : x = k a) : x = (pure a >>= k) :=
  h.trans (sem_pure_bind a k).symm

theorem bindEq {α : Type} {m : SemM α} {f g : α → SemM Wire}
    (h : ∀ a, f a = g a) : (m >>= f) = (m >>= g) :=
  congrArg (fun k => m >>= k) (funext h)

theorem pairEq {α β : Type} {m : SemM (α × β)} {f g : α × β → SemM Wire}
    (h : ∀ a b, f (a,b) = g (a,b)) : (m >>= f) = (m >>= g) :=
  bindEq (fun ⟨a,b⟩ => h a b)

/-- Compare the left-hand source with the right-hand sequence of fragments.
Unfold only the source and fragment definitions before calling this tactic.
On a mismatch, leave the first unmatched operation visible. -/
macro "evidence_bind" : tactic => `(tactic| (
  repeat
    first
    | with_reducible refine pushBind ?_
    | with_reducible refine pushPure ?_
    | (with_reducible refine pairEq ?_)
      intro x y
    | (with_reducible refine bindEq ?_)
      intro x
  try rfl))

#assert_std_axioms pushBind pushPure bindEq pairEq

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.BindProof

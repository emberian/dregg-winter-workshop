-- SPDX-License-Identifier: Apache-2.0 OR MIT

/-!
# Bond-direct slashing happens once per `(worker, receipt_digest)`

`SETTLE_BOND_SLASH` (`settle_bond_slash` in
`crates/dreggference-program/src/bond_dispute.rs`) derives the marker account
`[SEED_OPSLASH, worker, receipt_digest]`, refuses with `ReceiptAlreadySlashed`
unless that account is still empty and system-owned, and otherwise creates it
before moving any bond. The set of existing markers is modelled as a list of
statements `S` (a statement is the pair `(worker, receipt_digest)`); a slash
is refused when its statement is already in the list and prepends it otherwise.
-/

namespace Dreggference.BondSlash

set_option autoImplicit false

/-- One `SETTLE_BOND_SLASH`: refused when the marker exists, else the marker is created. -/
def slash {S : Type} [DecidableEq S] (markers : List S) (statement : S) :
    Option (List S) :=
  if statement ∈ markers then none else some (statement :: markers)

/-- Offer slashes in any order; refused ones leave the markers unchanged. -/
def slashAll {S : Type} [DecidableEq S] (markers : List S) : List S → List S
  | [] => markers
  | s :: rest => slashAll ((slash markers s).getD markers) rest

/-- Whatever is offered and however often, no statement is ever slashed twice. -/
theorem slashAll_nodup {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {markers : List S}, markers.Nodup → (slashAll markers offers).Nodup := by
  induction offers with
  | nil => intro _ h; exact h
  | cons s rest ih =>
    intro markers h
    unfold slashAll slash
    by_cases seen : s ∈ markers
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.nodup_cons.mpr ⟨seen, h⟩)

/-- A statement that was slashed is refused from then on. -/
theorem second_slash_refused {S : Type} [DecidableEq S] (markers next : List S)
    (statement : S) (first : slash markers statement = some next) :
    slash next statement = none := by
  unfold slash at first ⊢
  split at first
  · cases first
  · injection first with first
    subst first
    simp

/-- A marker, once created, survives every later slash attempt. -/
theorem slashAll_keeps_markers {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {markers : List S} {statement : S},
      statement ∈ markers → statement ∈ slashAll markers offers := by
  induction offers with
  | nil => intro _ _ h; exact h
  | cons s rest ih =>
    intro markers statement h
    unfold slashAll slash
    by_cases seen : s ∈ markers
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.mem_cons_of_mem s h)

end Dreggference.BondSlash

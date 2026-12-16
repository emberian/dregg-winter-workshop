import Coverage
import Remedy

/-! A remedy proposal remains bound to the independently supplied request
and current heads. Catalog entries are already authorized, not self-grants.
The host fixes the plan as part of the registered request. The string
pin is opaque and this module cannot verify that association. The host
must rerun admission at the serialized action boundary. -/
namespace Live
open RecoveryRights

structure State where
  pins : Coverage.Pins
  context : Context
  balances : List Nat

structure Offer where
  pins : Coverage.Pins
  terms : Remedy.Offer
  deriving Repr

def apply (o : Offer) (p : Plan) (s : State) : Option State :=
  if o.pins == s.pins then
    (Remedy.admit o.terms p s.context s.balances).map fun r =>
      ⟨s.pins, r.context, r.balance⟩
  else none

theorem sound (o : Offer) (p : Plan) (s t : State) (h : apply o p s = some t) :
    o.pins = s.pins ∧ t.pins = s.pins ∧
    runs p t.context (Remedy.funds t.balances) ∧
    t.balances.sum + o.terms.fee = s.balances.sum ∧
    o.terms.ticket ∉ t.context.held := by
  unfold apply at h
  split at h
  · rename_i same
    obtain ⟨r,hr,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    have safe := Remedy.admitted o.terms p s.context s.balances r hr
    exact ⟨by simpa using same, rfl, safe.2.1, safe.1, safe.2.2⟩
  · cases h

theorem changed (o : Offer) (p : Plan) (s : State) (h : o.pins ≠ s.pins) :
    apply o p s = none := by simp [apply,h]

/-- Caller-owned immutable registration. The sender cannot supply a sibling
plan at this boundary. Authentication of the registry is external. -/
def registeredApply (registry : String → Option Plan) (o : Offer) (s : State) : Option State :=
  (registry s.pins.request).bind fun p => apply o p s

theorem registered_sound (registry : String → Option Plan) (o : Offer)
    (s t : State) (h : registeredApply registry o s = some t) :
    ∃ p, registry s.pins.request = some p ∧ o.pins = s.pins ∧
      runs p t.context (Remedy.funds t.balances) := by
  unfold registeredApply at h
  cases hp : registry s.pins.request with
  | none => simp [hp] at h
  | some p =>
    have ha : apply o p s = some t := by simpa [hp] using h
    exact ⟨p,rfl,(sound o p s t ha).1,(sound o p s t ha).2.2.1⟩

def demo (request head : String) : String :=
  let s : State := ⟨⟨request,head⟩,⟨0,[7]⟩,[20,0]⟩
  let o : Offer := ⟨s.pins,Remedy.offer⟩
  let t := apply o Remedy.payable s
  s!"request {request}, heads {head}, proposed {(Remedy.suggest [o.terms] Remedy.payable s.context s.balances).length}; " ++
  s!"hypothetically admissible={(t.isSome)}, sibling={((apply {o with pins := ⟨request++"-sibling",head⟩} Remedy.payable s).isSome)}"

example : (Id.run do
    let s : State := ⟨⟨"r","h"⟩,⟨0,[7]⟩,[20,0]⟩
    let o : Offer := ⟨s.pins,Remedy.offer⟩
    let some t := apply o Remedy.payable s | return false
    return !(apply o Remedy.payable t).isSome) = true := by decide

end Live

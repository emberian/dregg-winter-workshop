-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.R1Session

/-!
Terminal delivery on a managed native R1 leg, scoped to ONE funded leaf,
worker, result, pin and exact final DTIK. Histories are newest first. They
record completed operations, including identical retries. A cut may omit
any later steps. Private directories, immutable matching bytes, sync and
no rollback are premises. This is an ordering specification for successful
operations, not a filesystem model or a proof of Rust refinement.

* private_step/delivery.rs installs the answer then completes publication
  of its pin (also on a matching retry). private_step.rs calls release only
  after both. r1_group commits the terminal image; authorize reopens it
  before the payer syncs authorized. Recovery also verifies the result.
* private_purchase.rs::receive syncs earned before the worker publishes
  credit. Either remote.rs::operate or a cold peer_exit::collect can then
  save the claim. Local proving does not depend on sending an ACK.
  A write to r1_link is distinct from observation by its peer.
* An event concerns this exact leg after its local checks. Network
  authentication, frame parsing, cold proving and funding inclusion are
  external. An ACK here is no substitute for the compact tender's signed
  receipt. Other modes that release before delivery are outside this model.
-/
namespace Dreggference.R1Delivery

open R1Session TabEscrow
set_option autoImplicit false

inductive Event where
  | answer | pinned | selected | authorized
  | earned | credited | sentAck | sawAck
  | providerClaim | buyerClaim | claimAck
  deriving DecidableEq, Repr

open Event

/-- Only immediate local prerequisites. The two successors of credited
can race, and neither owner can infer the other's successful read. -/
def needs : Event → List Event
  | .answer => []
  | .pinned => [answer]
  | .selected => [pinned]
  | .authorized => [selected]
  | .earned => [authorized]
  | .credited => [earned]
  | .sentAck => [credited]
  | .sawAck => [sentAck]
  | .providerClaim => [credited]
  | .buyerClaim => [sawAck, providerClaim]
  | .claimAck => [buyerClaim]

def ordered : List Event → Bool
  | [] => true
  | e :: h => (needs e).all (fun x => decide (x ∈ h)) && ordered h

variable {h : List Event} {x y : Event}

private theorem head_ok (ok : ordered (x :: h) = true) :
    (∀ z ∈ needs x, z ∈ h) ∧ ordered h = true := by
  simpa only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using ok

private theorem prerequisite (ok : ordered h = true) (done : x ∈ h)
    (dep : y ∈ needs x) : y ∈ h := by
  induction h with
  | nil => cases done
  | cons e rest ih =>
    obtain ⟨req, tailOk⟩ := head_ok ok
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp done with eq | old
    · subst x
      exact req y dep
    · exact ih tailOk old

/-- Even for a retransmission, all four commitments precede that specific
receipt. A later installation cannot repair an early release in the trace. -/
theorem terminal_requires_publication (later earlier : List Event)
    (ok : ordered (later ++ earned :: earlier) = true) :
    answer ∈ earlier ∧ pinned ∈ earlier ∧ selected ∈ earlier ∧ authorized ∈ earlier := by
  induction later with
  | cons _ _ ih => exact ih (head_ok ok).2
  | nil =>
    obtain ⟨req, valid⟩ := head_ok (x := earned) (h := earlier) ok
    have a := req authorized (by decide)
    have s := prerequisite valid a (y := selected) (by decide)
    have p := prerequisite valid s (y := pinned) (by decide)
    exact ⟨prerequisite valid p (by decide), p, s, a⟩

/-- A cold envelope retained by the provider implies the actual durable
frame even before the buyer has read anything back. -/
theorem provider_evidence (ok : ordered h = true) (saved : providerClaim ∈ h) :
    earned ∈ h ∧ credited ∈ h := by
  have credit := prerequisite ok saved (y := credited) (by decide)
  exact ⟨prerequisite ok credit (by decide), credit⟩

def buyerView (h : List Event) : List Event :=
  h.filter fun
    | .answer | .pinned | .selected | .authorized | .sawAck | .buyerClaim => true
    | _ => false

private def unsent := [authorized, selected, pinned, answer]
private def lost := providerClaim :: credited :: earned :: unsent

/-- The provider can finish locally from any admitted credit, even if
the sender stopped before writing an ACK. The buyer sees no new event. -/
theorem cold_claim (ok : ordered h = true) (held : credited ∈ h) :
    ordered (providerClaim :: h) = true ∧
    buyerView (providerClaim :: h) = buyerView h ∧ earned ∈ h := by
  exact ⟨by simp [ordered, needs, held, ok], rfl, prerequisite ok held (by decide)⟩

/-- A synchronized outbox with no reply is compatible with both a lost
frame and a provider who already holds the proof. There is no decision
procedure for provider receipt based only on this buyer projection. -/
theorem ambiguous_loss :
    ¬ ∃ knows : List Event → Prop, ∀ t, ordered t = true →
      (knows (buyerView t) ↔ earned ∈ t) := by
  rintro ⟨knows, correct⟩
  have same : buyerView lost = buyerView unsent := rfl
  have ok := (correct lost (by decide)).mpr (by decide)
  rw [same] at ok
  exact (show earned ∉ unsent by decide) ((correct unsent (by decide)).mp ok)

/-- The locked receive path after wire verification. F represents the
whole frame. The exact retry branch finishes the directory sync. None
means refusal with the previous file intact. -/
def receive {F : Type} [DecidableEq F] (tick : F → Nat) (old : Option F) (f : F) :
    Option F :=
  if old = some f then some f
  else if tick f = (old.map tick).getD 0 + 1 ∧ tick f ≤ 4 then some f
  else none

/-- For any stale or same-position candidate, exactly the original bytes
can be acknowledged. No uniqueness or collision assumption on tick. -/
theorem retry_iff {F : Type} [DecidableEq F] (tick : F → Nat) (old f : F)
    (le : tick f ≤ tick old) : receive tick (some old) f = some f ↔ old = f := by
  have ne : tick f ≠ tick old + 1 := by omega
  by_cases same : old = f <;> simp [receive, same, ne]

variable {D : Type} [DecidableEq D] {H : D → D} {base : Nat} {root word : D}

/-- Instantiate the session's delivery predicate from this history. -/
def published (h : List Event) (worker leaf w l : Nat) : Prop :=
  w = worker ∧ l = leaf ∧ answer ∈ h ∧ pinned ∈ h

/-- One terminal frame at the provider gives the entire local-leg split
if its authorized spend lands first. The input checks are distinct from
the PayWord test. No buyer reply, mirrored claim or live buyer is needed.
Even an arbitrary suffix of duplicate or rival settlements adds nothing.
This is conditional on proof access and admission, not eventual inclusion. -/
theorem collect_after_loss {worker leaf k : Nat} {checked : Nat → Nat → Nat → Prop}
    (earlier : List Event) (ok : ordered (earned :: earlier) = true)
    (prior : Prefix checked (published earlier worker leaf) worker leaf base k)
    (last : base + k + 1 = 4)
    (checks : ∀ i : Fin 24, checked worker leaf (24 * (base + k) + i.val))
    (hash : iter H (k + 1) word = root)
    (now : Nat) (tail : List (Attempt D)) :
    transfers H base root none (⟨now, k + 1, word⟩ :: tail) =
      [⟨(k + 1) * 2, (capacity base - (k + 1)) * 2⟩] := by
  obtain ⟨a, p, _⟩ := terminal_requires_publication [] earlier ok
  have work := prior.next ⟨by omega, checks, fun _ => ⟨rfl, rfl, a, p⟩⟩
  have first := collect_earned work (Nat.succ_pos _) hash now
  simp only [transfers, first, closed]

#assert_std_axioms terminal_requires_publication provider_evidence cold_claim ambiguous_loss retry_iff
  collect_after_loss

end Dreggference.R1Delivery

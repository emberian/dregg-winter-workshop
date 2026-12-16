import Core

/-!
Control of a single ETH inference lease. A call to `collect` starts at the
root after each restart. Durable records and fresh bank reads determine the
branch. No program counter or in-flight RPC result is a recovery credential.

An operation is a question at the boundary of the activity. The adapter
retains the actual payloads (voucher, nonce, signed bytes, receipts) per
invocation. False on a test selects the negative arm. An unavailable or
malformed observation must interrupt execution, never answer "absent".
-/
namespace Lease

open Activity

inductive Op where
  -- Files local to this role.
  | finished
  | early
  | earned
  | claim
  | readClaim
  -- Authenticate the deployment, lease and cumulative voucher.
  | pin
  | confirmEarly
  | latest
  | verifyVoucher
  | expiredUnpaid
  | pinsMatch
  -- Decide to close at the earned prefix and durably select one transaction.
  | canSelect
  | capacity
  | estimate
  | margin
  | sign
  | persistClaim
  -- Reconcile that transaction, never replacing its nonce.
  | receipt
  | openForRetry
  | known
  | nonceMatches
  | latestMargin
  | hasWire
  | exactWire
  | restoreWire
  | broadcast
  | wait
  | succeeded
  | paidSafe
  -- Resolve expiry against the safe head and the dedicated signer.
  | safeDeadline
  | unpaidSafe
  | idleNonce
  | revertedSafe
  | nonceEqual
  -- Terminal records.
  | settled
  | orphaned
  | unearned
  | expireUsed
  | expireUnused
  deriving DecidableEq, Repr

/-- Stable names at the adapter boundary. -/
def Op.name : Op → String
  | .finished => "finished"
  | .early => "early"
  | .earned => "earned"
  | .claim => "claim"
  | .readClaim => "readClaim"
  | .pin => "pin"
  | .confirmEarly => "confirmEarly"
  | .latest => "latest"
  | .verifyVoucher => "verifyVoucher"
  | .expiredUnpaid => "expiredUnpaid"
  | .pinsMatch => "pinsMatch"
  | .canSelect => "canSelect"
  | .capacity => "capacity"
  | .estimate => "estimate"
  | .margin => "margin"
  | .sign => "sign"
  | .persistClaim => "persistClaim"
  | .receipt => "receipt"
  | .openForRetry => "openForRetry"
  | .known => "known"
  | .nonceMatches => "nonceMatches"
  | .latestMargin => "latestMargin"
  | .hasWire => "hasWire"
  | .exactWire => "exactWire"
  | .restoreWire => "restoreWire"
  | .broadcast => "broadcast"
  | .wait => "wait"
  | .succeeded => "succeeded"
  | .paidSafe => "paidSafe"
  | .safeDeadline => "safeDeadline"
  | .unpaidSafe => "unpaidSafe"
  | .idleNonce => "idleNonce"
  | .revertedSafe => "revertedSafe"
  | .nonceEqual => "nonceEqual"
  | .settled => "settled"
  | .orphaned => "orphaned"
  | .unearned => "unearned"
  | .expireUsed => "expireUsed"
  | .expireUnused => "expireUnused"

abbrev Process := Program Op

/-- Each operation must succeed before the next is authorized. -/
def requireAll (ops : List Op) (next : Process) : Process :=
  ops.foldr (fun op k => .step op k .refuse) next

/-- A matching successful transaction is not enough until the safe lease
itself reports closure at the chosen tick. -/
def confirm : Process :=
  requireAll [.succeeded, .paidSafe, .settled] .done

/-- Old worker journals retained a hash but not the signed wire. Only
the worker can reconstruct it, with the archived parameters and hash check. -/
inductive Role where
  | worker
  | relay
  deriving DecidableEq, Repr

def obtainWire (role : Role) (next : Process) : Process :=
  match role with
  | .worker => .step .hasWire (.step .exactWire next .refuse) (.step .restoreWire next .refuse)
  | .relay => .step .exactWire next .refuse

/-- Recheck both chain time and local margin after checking the nonce.
A known but unconfirmed transaction may be observed again, never replaced. -/
def reconcile (role : Role) : Process :=
  let poll : Process := .step .receipt confirm .refuse
  let send := requireAll [.broadcast, .wait] poll
  let replay := requireAll [.nonceMatches, .latestMargin] (obtainWire role send)
  .step .receipt confirm
    (requireAll [.openForRetry] (.step .known poll replay))

/-- The irreversible choice. Only a successful journal write can advance
from a fresh signature to the recovery code. -/
def select : Process :=
  requireAll [.canSelect, .capacity, .estimate, .margin, .sign, .persistClaim]
    (reconcile .worker)

/-- Missing, pending and safely reverted are three different observations.
An expired claim keeps its lifetime gas charge even if the nonce was unused. -/
def expire : Process :=
  let unused : Process := .step .expireUnused .done .refuse
  let reverted := requireAll [.revertedSafe, .expireUsed] .done
  let absent := requireAll [.nonceEqual] (.step .known .refuse unused)
  let inspect := requireAll [.readClaim, .idleNonce] (.step .receipt reverted absent)
  requireAll [.safeDeadline, .unpaidSafe] (.step .claim inspect unused)

def settle : Process :=
  let resume := requireAll [.readClaim] (reconcile .worker)
  let live := requireAll [.pinsMatch] (.step .claim resume select)
  requireAll [.verifyVoucher] (.step .expiredUnpaid expire live)

/-- A provisional opening may have been displaced, or reached safety
without earning a tick. Both are distinct from a recorded payment. -/
def worker : Process :=
  let funded : Process := .step .earned settle (.step .unearned .done .refuse)
  let displaced : Process := .step .claim .refuse (.step .orphaned .done .refuse)
  let provisional := requireAll [.pin] (.step .confirmEarly funded displaced)
  let ordinary : Process := .step .earned (requireAll [.pin, .latest] settle) .done
  .step .finished .done (.step .early provisional ordinary)

/-- A separate collector only reconciles an already selected claim.
A refusal leaves any further expiry accounting to the worker. -/
def relay : Process :=
  .step .finished .done
    (requireAll [.claim, .pin, .latest, .verifyVoucher, .pinsMatch, .readClaim]
      (reconcile .relay))

/-! ## What changes when the worker leaves?

Compare the two residuals *after* each has authenticated the same selected
claim. Only the worker probes for a legacy hash-only journal. If the signed
wire survives, that probe is a private stutter. All other operations, their
answers, the terminal verdict and the two hosts' related states must agree.

The relation may include equality of the transaction bytes, RPC history
and nonce while leaving signing keys private. Establishing this relation
and implementing the primitive operations remain host obligations.
-/

namespace Handoff

def common : Op → Bool
  | .receipt | .openForRetry | .known | .nonceMatches | .latestMargin
  | .exactWire | .broadcast | .wait | .succeeded | .paidSafe | .settled => true
  | _ => false

variable {X Y : Type}

structure Hosts (R : X → Y → Prop) (f : X → Op → Bool × X) (g : Y → Op → Bool × Y) : Prop where
  wire : ∀ x y, R x y → (f x .hasWire).1 = true ∧ R (f x .hasWire).2 y
  sync : ∀ x y, R x y → ∀ a, common a = true →
    (f x a).1 = (g y a).1 ∧ R (f x a).2 (g y a).2

abbrev Outcome (S : Type) := List (Op × Bool) × Bool × S

def Agrees (R : X → Y → Prop) (w : Outcome X) (r : Outcome Y) : Prop :=
  w.1.filter (fun e => e.1 != .hasWire) = r.1 ∧ w.2.1 = r.2.1 ∧ R w.2.2 r.2.2

/-- Pair all branches except the unreachable legacy fallback. -/
private inductive Pair : Process → Process → Prop where
  | done : Pair .done .done
  | refuse : Pair .refuse .refuse
  | probe {a b legacy} : Pair a b → Pair (.step .hasWire a legacy) b
  | both {op y₁ y₂ n₁ n₂} : common op = true →
    Pair y₁ y₂ → Pair n₁ n₂ → Pair (.step op y₁ n₁) (.step op y₂ n₂)

private theorem pair_residuals : Pair (reconcile .worker) (reconcile .relay) := by
  simp only [reconcile, obtainWire, confirm, requireAll, List.foldr]
  repeat' first | apply Pair.probe | apply Pair.done | apply Pair.refuse | apply Pair.both | rfl

variable {R : X → Y → Prop} {f : X → Op → Bool × X} {g : Y → Op → Bool × Y}

private theorem Pair.sound {p q} (pair : Pair p q) (host : Hosts R f g)
    {x y} (h : R x y) : Agrees R (run f p x) (run g q y) := by
  induction pair generalizing x y with
  | done => exact ⟨rfl,rfl,h⟩
  | refuse => exact ⟨rfl,rfl,h⟩
  | probe _ ih =>
    obtain ⟨hit, next⟩ := host.wire x y h
    simpa [Agrees, run, hit] using ih next
  | @both op _ _ _ _ allowed _ _ yes no =>
    have showOp : op ≠ .hasWire := by
      rintro rfl
      contradiction
    obtain ⟨branch,next⟩ := host.sync x y h op allowed
    cases e : (g y op).1 with
    | false => simpa [Agrees, run, showOp, branch, e] using no next
    | true => simpa [Agrees, run, showOp, branch, e] using yes next

theorem reconcile_agrees (host : Hosts R f g) {x y} (h : R x y) :
    Agrees R (run f (reconcile .worker) x) (run g (reconcile .relay) y) :=
  pair_residuals.sound host h

/-- Recognize actual entry points of the worker and relay. Replay
of the control decisions is independent of each host's private state. -/
def signed : List (Op × Bool) :=
  [(.finished,false), (.early,false), (.earned,true), (.pin,true), (.latest,true),
   (.verifyVoucher,true), (.expiredUnpaid,false), (.pinsMatch,true), (.claim,false),
   (.canSelect,true), (.capacity,true), (.estimate,true), (.margin,true),
   (.sign,true), (.persistClaim,true)]

def reopened : List (Op × Bool) :=
  [(.finished,false), (.claim,true), (.pin,true), (.latest,true),
   (.verifyVoucher,true), (.pinsMatch,true), (.readClaim,true)]

theorem selected : seek worker signed = some (reconcile .worker) := by decide +kernel
theorem admitted : seek relay reopened = some (reconcile .relay) := by decide +kernel

/-- Locate and execute the rest of a compiled table. A recorded prefix
establishes a control point only. Replay inputs must never be accepted as
an alternative to checking live authority and restoring local state. -/
def continueFrom {Z : Type} (code : Code Op) (log : List (Op × Bool))
    (respond : Z → Op → Bool × Z) (state : Z) :=
  (locate code log).bind fun pc => execFrom respond code.rows code.rows.length pc state

private theorem continued {Z : Type} {p q : Process} {log} (ok : seek p log = some q)
    (respond : Z → Op → Bool × Z) (state : Z) :
    continueFrom (compile p) log respond state = some (run respond q state) := by
  rcases compile_prefix p log with ⟨bad,_⟩ | ⟨next,k,found,hit,sim⟩
  · rw [ok] at bad; contradiction
  · cases Option.some.inj (found.symm.trans ok)
    simp only [continueFrom, hit, Option.bind_some]
    exact sim.correct respond state sim.bound

/-- Both compiled activities implement the same reconciliation behavior
after their respective prefixes, for any synchronized host pair. The
continuation that follows reading an existing claim is covered as well by
choosing the corresponding worker prefix for `w`. -/
theorem compiled_handoff (host : Hosts R f g) {x y} (h : R x y)
    {w r} (hw : seek worker w = some (reconcile .worker))
    (hr : seek relay r = some (reconcile .relay)) :
    ∃ a b, continueFrom (compile worker) w f x = some a ∧
      continueFrom (compile relay) r g y = some b ∧ Agrees R a b :=
  ⟨_, _, continued hw f x, continued hr g y, reconcile_agrees host h⟩

end Handoff
end Lease

import PrivateContinuation
import Hfhss.BonsaiContinuation
import Statement
import Dsig.Tactics.StdAxioms

/-!
# What must survive the cut?

The private reader, the receipt verifier and the public statement reader
observe different things. The first part of this audit specializes the
continuation adequacy criterion to adaptive, authenticated decoding.
The second part pairs the result with the ordinary public lease read.
In particular, a three-tick payment is compatible with recovery of the
96th answer. Recovering that answer does not authorize a fourth tick.
-/
namespace PrivateContinuation
set_option autoImplicit false

open Hfhss.BonsaiContinuation
variable {C S K X Q R V T H L : Type}
  (D : Decoder C S K X Q R V T)
  [DecidableEq Q] [DecidableEq V]

/-- Every successful private continuation is observable, including the
identity of the authenticated answer, not just its plaintext. -/
def observations (p : Pending C K Q) (s : S) (pair : R × Result Q R V T) : Prop :=
  reopen D p s pair.1 = some pair.2

/-- For a retained label from which the full activation can be recovered,
this is the exact remaining obligation on hidden state. Interior steps
need no further information for the projection. At the last projection
the readout after the residual-state update must agree on every pair
of hidden states with that label for which an answer is available. -/
theorem residual_iff (p : Pending C K Q) (label : S → L)
    (input : ∀ s t, label s = label t →
        D.activation p.order p.seq s = D.activation p.order p.seq t) :
    Adequate label (observations D p) ↔
    ∀ s t, label s = label t → ∀ r z, reopen D p s r = some z →
      p.seq = 96 →
      D.finish p.order (D.advance p.order p.seq s z.projection) =
      D.finish p.order (D.advance p.order p.seq t z.projection) := by
  rw [adequate_iff]
  constructor
  · intro transfer s t same r z ok
    exact (cut_iff D (input s t same) ok).mp ((transfer s t same (r,z)).mp ok)
  · intro final s t same pair
    constructor
    · intro ok
      exact (cut_iff D (input s t same) ok).mpr (final s t same _ _ ok)
    · intro ok
      exact (cut_iff D (input t s same.symm) ok).mpr (final t s same.symm _ _ ok)

/-- A retained encrypted request alone is inadequate whenever two input
activations give that same request but need different clear projections.
For example a host may encrypt only quantized integers, while their clear
scale still matters for the output. This theorem requires an actual pair
of such states and makes no assertion about the encoding being noninjective. -/
theorem query_insufficient {p : Pending C K Q} {s t : S} {r : R} {z : Result Q R V T}
    (readable : reopen D p s r = some z)
    (same : D.build p.order p.seq p.secret (D.activation p.order p.seq t) = p.request)
    (different : ideal D p.order p.seq s ≠ ideal D p.order p.seq t) :
    ¬ Adequate (fun x => D.build p.order p.seq p.secret (D.activation p.order p.seq x))
        (observations D p) := by
  intro ok
  have first := (reopen_iff D).mp readable
  have agree := (adequate_iff _ _).mp ok s t (first.1.1.trans same.symm) (r,z)
  have second := (reopen_iff D).mp (agree.mp readable)
  exact different (congrArg Result.projection (first.2.symm.trans second.2))

/-- Even a perfect local token prediction cannot establish whether this
worker's reply was received. The two histories share the *same* complete
private state before receipt. This also applies to any label derived
from that state, whatever its size. -/
theorem receipt_needed (p : Pending C K Q) {s : S} {r : R} {z : Result Q R V T}
    (ok : reopen D p s r = some z) (label : S → L) :
    ¬ Adequate (fun b : S × Option R => label b.1)
        (observe (fun b : S × Option R => b.2.bind (reopen D p b.1))) := by
  intro enough
  have impossible := (observe_iff _ _).mp enough (s,none) (s,some r) rfl
  change none = reopen D p s r at impossible
  rw [ok] at impossible
  contradiction

variable [DecidableEq H] (digest : Pending C K Q → H) (receipt : R → H)

/-- The ordinary lease interface here can only read. The transaction
and channel are supplied independently of the worker response. There
is no term of the interface for sending a projection, issuing a voucher,
or calling collect. The bank authenticates inclusion and canonical state. -/
structure Reader (C H : Type) where
  channel : C → H
  lookup : H → H → Option Statement.Facts

def reconcile (bank : Reader C H) (orderPin answerPin tx : H)
    (claim : Statement.Claim) (p : Pending C K Q) (answer : Option R) :
    Option (Result Q R V T × Statement.Amounts) := do
  let result ← selected D digest receipt orderPin answerPin p answer
  let facts ← bank.lookup (bank.channel p.order) tx
  let bill ← Statement.read claim facts
  return (result, bill)

/-- An untrusted archive can bind to the same owner pin only by matching
the original pending request or providing a collision. Successful reads
use the *actual* payment on the owner's channel. -/
theorem reconcile_exact {bank : Reader C H} {tx : H} {claim : Statement.Claim}
    {orig restored : Pending C K Q} {response : R} {answer : Option R}
    {z : Result Q R V T} {a : Statement.Amounts}
    (ok : reconcile D digest receipt bank (digest orig) (receipt response) tx claim
      restored answer = some (z,a)) :
    (restored ≠ orig ∧ digest restored = digest orig) ∨
    (∃ other, answer = some other ∧ other ≠ response ∧ receipt other = receipt response) ∨
    (restored = orig ∧ answer = some response ∧ z.receipt = response ∧
      recover D digest (digest orig) orig (some response) = some z ∧
      ∃ f, bank.lookup (bank.channel orig.order) tx = some f ∧
        Statement.Exact claim f ∧ a.worker = claim.tick * claim.price ∧
        a.worker + a.returned + a.due = a.deposit) := by
  cases h : selected D digest receipt (digest orig) (receipt response) restored answer with
  | none => simp [reconcile, h] at ok
  | some out =>
    cases k : bank.lookup (bank.channel restored.order) tx with
    | none => simp [reconcile, h, k] at ok
    | some f =>
      cases b : Statement.read claim f with
      | none => simp [reconcile, h, k, b] at ok
      | some bill =>
        simp [reconcile, h, k, b] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rcases selection_exact D digest receipt h with diff|diff|⟨rfl, same, id, recovered⟩
        · exact .inl diff
        · exact .inr (.inl diff)
        · obtain ⟨exactClaim, rfl⟩ := Statement.read_iff.mp b
          exact .inr (.inr ⟨rfl, same, id, recovered, f, k, exactClaim,
            rfl, (Statement.conserves b).2.2⟩)

/-- Recovering after a cut and reading a previously selected payment
are independent judgements. Any number of cold reads of that transaction
return the same authenticated answer and worker amount. A partial refund
may move between `due` and `returned`, so comparing the entire statement
would be too strong. No bank transition is needed in this theorem. -/
theorem same_receipt {first later : Reader C H} {orderPin answerPin tx : H}
    {claim : Statement.Claim} {p : Pending C K Q} {answer : Option R}
    {x y : Result Q R V T} {a b : Statement.Amounts}
    (before : reconcile D digest receipt first orderPin answerPin tx claim p answer =
      some (x,a))
    (after : reconcile D digest receipt later orderPin answerPin tx claim p answer =
      some (y,b)) :
    x = y ∧ a.worker = b.worker ∧
      (a.deposit = b.deposit → a.returned + a.due = b.returned + b.due) := by
  have read (bank : Reader C H) (r : Result Q R V T) (v : Statement.Amounts)
      (ok : reconcile D digest receipt bank orderPin answerPin tx claim p answer =
        some (r,v)) :
      selected D digest receipt orderPin answerPin p answer = some r ∧
      v.worker = claim.tick * claim.price ∧ v.worker + v.returned + v.due = v.deposit := by
    unfold reconcile at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨_,result,_,_,_,bill,rfl,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := Statement.read_iff.mp bill
    exact ⟨result,rfl,(Statement.conserves bill).2.2⟩
  obtain ⟨u,paid,old⟩ := read _ _ _ before
  obtain ⟨v,pay,new⟩ := read _ _ _ after
  exact ⟨Option.some.inj (u.symm.trans v), paid.trans pay.symm, by omega⟩

/-- One ordinary ETH lease before or after the fourth voucher. The exact
same projection and token can be recovered in both cases. The statement
determines the amount and the current distribution of the remainder.
No owner payment credentials, worker or payment RPC occur in the decoder. -/
theorem ordinary_token {bank : Reader C H} {tx : H} {claim : Statement.Claim}
    {f : Statement.Facts} {a : Statement.Amounts}
    {c : C} {s : S} {k : K} {q : Q} {r : R} {v : V}
    (past : Agreed D c 95 s)
    (opened : Opened D c 96 s k q r v)
    (arithmetic : v = ideal D c 96 s)
    (canonical : bank.lookup (bank.channel c) tx = some f)
    (observed : Statement.read claim f = some a) (cap : f.cap = 4)
    (cut : claim.tick = 3 ∨ claim.tick = 4) :
    let p : Pending C K Q := ⟨c,96,k,q⟩
    let z : Result Q R V T := ⟨96,q,r,v,some (D.finish c (D.advance c 96 s v))⟩
    reconcile D digest receipt bank (digest p) (receipt r) tx claim p (some r) =
      some (z,a) ∧
    ((a.worker = 3 * claim.price ∧ a.returned + a.due = claim.price) ∨
      (a.worker = 4 * claim.price ∧ a.returned = 0 ∧ a.due = 0)) := by
  have same := token96 D digest receipt past opened arithmetic
  dsimp only at same ⊢
  refine ⟨by simp only [reconcile, same, Option.bind_eq_bind, Option.bind,
      canonical, observed]; rfl, ?_⟩
  obtain ⟨_,rfl⟩ := Statement.read_iff.mp observed
  rcases cut with h|h <;> cases e : f.refunded <;> simp [Statement.amounts, cap, h, e]

end PrivateContinuation

open PrivateContinuation
#assert_std_axioms reconstruct reopen_iff recover_iff authenticated selection_exact
  same_continuation finish_live token96 cut_iff needs_evidence residual_iff
  same_rebuild detached_reply query_insufficient receipt_needed reconcile_exact
  same_receipt ordinary_token

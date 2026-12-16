import RecoveryRights

/-! A trusted catalog describes remedies already authorized by their issuer.
Search is pure. It does not execute a transfer or authenticate a grant.
A ticket must be unique in the live capability inventory. Every proposed
remedy consumes that ticket, even a zero-value evidence/delegation remedy. -/
namespace Remedy
open RecoveryRights

abbrev Balance := List Nat

def funds (b : Balance) : Funds := fun i => b[i]?.getD 0

def feasible : Plan → Context → Funds → Bool
  | .done, _, _ => true
  | .act a p, c, b => a.allowed c && decide (a.fee + a.floor ≤ b a.role ∧ a.fee + a.debit ≤ b a.role ∧ a.floor ≤ after a b a.role) && feasible p (a.next c) (after a b)
  | .choose p q, c, b => feasible p c b || feasible q c b
  | .every p q, c, b => feasible p c b && feasible q c b

theorem feasible_exact (p : Plan) (c : Context) (b : Funds) :
    feasible p c b = true ↔ runs p c b := by
  induction p generalizing c b <;> simp_all [feasible, runs, affordable, and_assoc]

structure Offer where
  ticket : Nat
  source : Nat
  target : Nat
  amount : Nat
  fee : Nat
  floor : Nat
  delay : Nat
  requires : List Nat := []
  grants : List Nat := []
  deriving Repr, DecidableEq

structure Proposal where
  offer : Offer
  context : Context
  balance : Balance

/-- Transfer and fee are atomic for this model. Distinct roles cannot
alias a purse. All incoming credit is matched by a debit. -/
def move (o : Offer) (b : Balance) : Balance :=
  (b.zipIdx).map fun (n,i) =>
    if i == o.source then n - (o.amount + o.fee)
    else if i == o.target then n + o.amount else n

def next (o : Offer) (c : Context) : Context :=
  ⟨c.slot + o.delay, c.held.filter (· != o.ticket) ++ o.grants⟩

def allowed (o : Offer) (c : Context) (b : Balance) : Bool :=
  c.held.contains o.ticket && !o.grants.contains o.ticket &&
  o.requires.all c.held.contains && decide (o.source < b.length ∧ o.target < b.length ∧
    o.source ≠ o.target ∧ o.amount + o.fee + o.floor ≤ funds b o.source)

def propose (o : Offer) (p : Plan) (c : Context) (b : Balance) : Option Proposal :=
  if allowed o c b && feasible p (next o c) (funds (move o b)) then
    some ⟨o, next o c, move o b⟩
  else none

def candidates (catalog : List Offer) (p : Plan) (c : Context) (b : Balance) : List Proposal :=
  catalog.filterMap fun o => propose o p c b

theorem checked (o : Offer) (p : Plan) (c : Context) (b : Balance) (r : Proposal)
    (h : propose o p c b = some r) :
    allowed o c b = true ∧ r.offer = o ∧ r.context = next o c ∧ r.balance = move o b ∧
      runs p r.context (funds r.balance) := by
  unfold propose at h
  split at h
  · rename_i gate
    cases h
    simp only [Bool.and_eq_true] at gate
    exact ⟨gate.1,rfl,rfl,rfl,(feasible_exact _ _ _).mp gate.2⟩
  · cases h

theorem catalog_bound (catalog : List Offer) (p : Plan) (c : Context) (b : Balance)
    (r : Proposal) (h : r ∈ candidates catalog p c b) :
    r.offer ∈ catalog ∧ runs p r.context (funds r.balance) := by
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp h
  have result := checked o p c b r eq
  exact ⟨result.2.1 ▸ mem,result.2.2.2.2⟩

theorem compiler_agrees (o : Offer) (p : Plan) (c : Context) (b : Balance) :
    (propose o p c b).isSome = true ↔ allowed o c b = true ∧
      ∃ need ∈ compile p (next o c), covers (funds (move o b)) need := by
  simp only [← compile_exact, ← feasible_exact, propose]
  split <;> simp_all

theorem consumed (o : Offer) (c : Context) (b : Balance) (h : allowed o c b = true) :
    o.ticket ∉ (next o c).held := by
  simp only [allowed, Bool.and_eq_true] at h
  have no : o.ticket ∉ o.grants := by simpa using h.1.1.2
  simp [next, no]

theorem no_retry (o : Offer) (c : Context) (b b' : Balance) (h : allowed o c b = true) :
    allowed o (next o c) b' = false := by
  have gone := consumed o c b h
  simp [allowed, gone]

/-- Independent cash accounting, excluding natural subtraction underflow. -/
def accounted (o : Offer) (b : Balance) : Bool :=
  decide ((move o b).sum + o.fee = b.sum)

/-- Both the transfer and its fee must be accounted before this offer may
be admitted by an integration. No externally supplied credit is assumed. -/
def admit (o : Offer) (p : Plan) (c : Context) (b : Balance) : Option Proposal :=
  if accounted o b then propose o p c b else none

theorem admitted (o : Offer) (p : Plan) (c : Context) (b : Balance) (r : Proposal)
    (h : admit o p c b = some r) :
    r.balance.sum + o.fee = b.sum ∧ runs p r.context (funds r.balance) ∧ o.ticket ∉ r.context.held := by
  unfold admit at h
  split at h
  · rename_i eq
    have spec := checked o p c b r h
    exact ⟨by simpa [spec.2.2.2.1, accounted] using eq, spec.2.2.2.2,
      by rw [spec.2.2.1]; exact consumed o c b spec.1⟩
  · cases h

def suggest (catalog : List Offer) (p : Plan) (c : Context) (b : Balance) : List Proposal :=
  catalog.filterMap fun o => admit o p c b

theorem suggestion_safe (catalog : List Offer) (p : Plan) (c : Context) (b : Balance)
    (r : Proposal) (h : r ∈ suggest catalog p c b) :
    r.offer ∈ catalog ∧ r.balance.sum + r.offer.fee = b.sum ∧
      runs p r.context (funds r.balance) ∧ r.offer.ticket ∉ r.context.held := by
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp h
  have a := admitted o p c b r eq
  have proposal : propose o p c b = some r := by
    unfold admit at eq
    split at eq
    · exact eq
    · cases eq
  have same := (checked o p c b r proposal).2.1
  exact ⟨same ▸ mem, by simpa [same] using a⟩

def payable : Plan := .act
  { role := 1, fee := 5, floor := 1, debit := 10, credit := 1,
    needs := [8], loses := [8], deadline := some 10 } .done

def offer : Offer := ⟨7,0,1,15,2,1,1,[],[8]⟩

example : (admit offer payable ⟨0,[7]⟩ [20,0]).isSome = true := by decide
example : (admit offer payable ⟨0,[]⟩ [20,0]).isSome = false := by decide
example : (admit offer payable ⟨9,[7]⟩ [20,0]).isSome = false := by decide
example : (admit offer payable ⟨0,[7]⟩ [17,0]).isSome = false := by decide
example : (admit {offer with grants := [7,8]} payable ⟨0,[7]⟩ [20,0]).isSome = false := by decide

theorem replay_refused (o : Offer) (p : Plan) (c : Context) (b : Balance) (r : Proposal)
    (h : admit o p c b = some r) : admit o p r.context r.balance = none := by
  have gone := (admitted o p c b r h).2.2
  have refused : allowed o r.context r.balance = false := by simp [allowed, gone]
  simp [admit, propose, refused]

example : (suggest [offer] payable ⟨0,[7]⟩ [20,0]).length = 1 := by decide
example : move offer [20,0] = [3,15] := by decide
example : (admit offer payable (next offer ⟨0,[7]⟩) [20,0]).isSome = false := by decide
example : (admit {offer with amount := 14} payable ⟨0,[7]⟩ [20,0]).isSome = false := by decide

-- The same authorized ticket can pay for retaining evidence with zero
-- value moved. Presence of ticket 7 is issuer authorization for label 8.
example : (admit {offer with amount := 0} payable ⟨0,[7]⟩ [20,15]).isSome = true := by decide

def demo : String :=
  s!"funded authorized remedy {(admit offer payable ⟨0,[7]⟩ [20,0]).isSome}, missing ticket {(admit offer payable ⟨0,[]⟩ [20,0]).isSome}, too late {(admit offer payable ⟨9,[7]⟩ [20,0]).isSome}"

end Remedy

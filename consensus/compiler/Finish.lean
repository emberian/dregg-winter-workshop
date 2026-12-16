import Std

/-! A finish proposal for personal::coverage::Pending and FinishGate.
The host selects the expected binding, reads current authority, validates
challenge evidence and checks the actual holder signature. String equality
is no authentication. A returned finish is a proposal to the gate, whose
shared authority lease and immutable publication remain external. -/
namespace Finish

structure Binding where
  request : String
  draft : String
  head : String
  challenge : String
  deriving DecidableEq, Repr

structure Input where
  expected : Binding
  current : Binding
  grantLive : Bool
  challengeChecked : Bool
  replyAvailable : Bool
  replyBinding : Binding
  replyChecked : Bool
  deriving Repr

inductive Refusal where
  | request | draft | head | challenge | grant | evidence | replyBinding | signature
  deriving DecidableEq, Repr

inductive Verdict where
  | blocked (reason : Refusal)
  | requestReply (binding : Binding)
  | finish (binding : Binding)
  deriving DecidableEq, Repr

def evaluate (i : Input) : Verdict :=
  if i.expected.request != i.current.request then .blocked .request
  else if i.expected.draft != i.current.draft then .blocked .draft
  else if i.expected.head != i.current.head then .blocked .head
  else if i.expected.challenge != i.current.challenge then .blocked .challenge
  else if !i.grantLive then .blocked .grant
  else if !i.challengeChecked then .blocked .evidence
  else if !i.replyAvailable then .requestReply i.expected
  else if i.replyBinding != i.expected then .blocked .replyBinding
  else if !i.replyChecked then .blocked .signature
  else .finish i.expected

def Bound (i : Input) : Prop :=
  i.expected = i.current ∧ i.grantLive = true ∧ i.challengeChecked = true

def Admissible (i : Input) : Prop :=
  Bound i ∧ i.replyAvailable = true ∧ i.replyBinding = i.expected ∧ i.replyChecked = true

private theorem binding_eq (a b : Binding) :
    a = b ↔ a.request = b.request ∧ a.draft = b.draft ∧ a.head = b.head ∧ a.challenge = b.challenge := by
  cases a
  cases b
  simp

theorem finish_exact (i : Input) (b : Binding) :
    evaluate i = .finish b ↔ Admissible i ∧ b = i.expected := by
  by_cases hr : i.expected.request = i.current.request
  · by_cases hd : i.expected.draft = i.current.draft
    · by_cases hh : i.expected.head = i.current.head
      · by_cases hc : i.expected.challenge = i.current.challenge
        · have eq : i.expected = i.current := (binding_eq _ _).mpr ⟨hr,hd,hh,hc⟩
          cases hg : i.grantLive <;> cases he : i.challengeChecked <;>
            cases ha : i.replyAvailable <;> cases hs : i.replyChecked <;>
            by_cases hb : i.replyBinding = i.expected <;>
            simp [evaluate, Admissible, Bound, hr,hd,hh,hc,hg,he,ha,hs,hb] <;> simp_all only [eq_comm] <;> simp
        · simp [evaluate, Admissible, Bound, binding_eq, hr,hd,hh,hc]
      · simp [evaluate, Admissible, Bound, binding_eq, hr,hd,hh]
    · simp [evaluate, Admissible, Bound, binding_eq, hr,hd]
  · simp [evaluate, Admissible, Bound, binding_eq, hr]

theorem request_exact (i : Input) (b : Binding) :
    evaluate i = .requestReply b ↔ Bound i ∧ i.replyAvailable = false ∧ b = i.expected := by
  by_cases hr : i.expected.request = i.current.request
  · by_cases hd : i.expected.draft = i.current.draft
    · by_cases hh : i.expected.head = i.current.head
      · by_cases hc : i.expected.challenge = i.current.challenge
        · have eq : i.expected = i.current := (binding_eq _ _).mpr ⟨hr,hd,hh,hc⟩
          cases hg : i.grantLive <;> cases he : i.challengeChecked <;>
            cases ha : i.replyAvailable <;> cases hs : i.replyChecked <;>
            by_cases hb : i.replyBinding = i.expected <;>
            simp [evaluate, Bound, hr,hd,hh,hc,hg,he,ha,hs,hb] <;> simp_all only [eq_comm] <;> simp
        · simp [evaluate, Bound, binding_eq, hr,hd,hh,hc]
      · simp [evaluate, Bound, binding_eq, hr,hd,hh]
    · simp [evaluate, Bound, binding_eq, hr,hd]
  · simp [evaluate, Bound, binding_eq, hr]

/-- Input can change while a reply travels. Re-evaluate the whole current
binding and grant. This theorem is only about the returned proposal. -/
def complete (i : Input) (binding : Binding) (verified : Bool) : Input :=
  { i with replyAvailable := true, replyBinding := binding, replyChecked := verified }

theorem complete_exact (i : Input) (h : Bound i) :
    evaluate (complete i i.expected true) = .finish i.expected := by
  apply (finish_exact _ _).mpr
  simpa [Admissible, Bound, complete] using h

theorem revoked (i : Input) (h : i.grantLive = false) (b : Binding) :
    evaluate i ≠ .finish b ∧ evaluate i ≠ .requestReply b := by
  constructor
  · intro e
    have := ((finish_exact i b).mp e).1.1.2.1
    simp [h] at this
  · intro e
    have := ((request_exact i b).mp e).1.2.1
    simp [h] at this

theorem changed_response (i : Input) (b : Binding) (h : i.replyBinding ≠ i.expected) :
    evaluate i ≠ .finish b := by
  intro e
  exact h ((finish_exact i b).mp e).1.2.2.1

def render : Verdict → String
  | .blocked why => s!"blocked {repr why}"
  | .requestReply b => s!"request-reply {b.challenge}"
  | .finish b => s!"propose-finish {b.draft} {b.challenge}"

def exampleBinding : Binding := ⟨"request-A","draft-A","grant-head-1","challenge-A"⟩
def missing : Input := ⟨exampleBinding,exampleBinding,true,true,false,exampleBinding,false⟩

theorem controls :
    evaluate missing = .requestReply exampleBinding ∧
    evaluate (complete missing exampleBinding true) = .finish exampleBinding ∧
    evaluate {missing with grantLive := false} = .blocked .grant ∧
    evaluate {missing with challengeChecked := false} = .blocked .evidence ∧
    evaluate {missing with current := {exampleBinding with request := "request-B"}} = .blocked .request ∧
    evaluate {missing with current := {exampleBinding with draft := "draft-B"}} = .blocked .draft ∧
    evaluate {missing with current := {exampleBinding with head := "grant-head-2"}} = .blocked .head ∧
    evaluate {missing with current := {exampleBinding with challenge := "challenge-B"}} = .blocked .challenge ∧
    evaluate (complete missing {exampleBinding with challenge := "challenge-B"} true) = .blocked .replyBinding ∧
    evaluate (complete missing exampleBinding false) = .blocked .signature := by decide

end Finish

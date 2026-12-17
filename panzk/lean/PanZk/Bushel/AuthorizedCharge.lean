import PanZk.Bushel.ResultCharge

/-!
An owner can approve a fixed charge before seeing a ModelReceipt. The
owner selects the exact suspended form, current capability, delegate and
membrane statement. The delegate signs the mandate and complete parked
evidence after checking the result. No capability handoff accompanies it.

This models one pending hole over a single ordered, rollback-protected
history. The host authenticates tags in its own domain, opens the form,
checks grant identity, and atomically consumes the pending hole. Its result
cell must still be writable and all sibling debits count against the cap.
The model does not infer arithmetic correctness from a worker signature or
turn a receipt's public debit into an external transfer.
-/
namespace PanZk.Bushel.AgentContinuation.AuthorizedCharge
set_option autoImplicit false

variable {D S E K P : Type} [DecidableEq D] [DecidableEq K]

/-- The statement commitment includes the counterparty's inputs and
all public outputs. The debit field is read from that same statement. -/
structure Mandate (D : Type) where
  form : D
  grant : D
  delegate : Nat
  statement : D
  debit : Nat

/-- Checks provided by a fixed deployment. The two tags have distinct
domains. ModelReceipt validation is also part of the inner resume. -/
structure Check (D E K : Type) where
  statement : FillStmt D K → D
  owner : Nat → Mandate D → Bool
  delivery : Nat → Mandate D → E → Bool

structure Pending (D E : Type) where
  grant : D
  parked : E
  /-- The current meter, including every sibling that has already finished. -/
  spent : Nat

variable (W : World D S E K P) (f : Form D S K)
  (auth : Check D E K) (m : Mandate D)
  (a : FillStmt D K × P) (now : Nat)

def agrees (s : Pending D E) (current : D) : Bool :=
  decide (m.form = W.formDigest f ∧ m.grant = s.grant ∧ s.grant = current ∧
          m.statement = auth.statement a.1 ∧ m.debit = a.1.debit ∧ 0 < m.debit ∧
          m.delegate ≠ f.owner) &&
  auth.owner f.owner m && auth.delivery m.delegate m s.parked

def room (s : Pending D E) : Bool :=
  match f.bounds with
  | none => false
  | some b =>
    match W.invoke f.owner b.slot b.target b.op with
    | none => false
    | some g => decide (s.spent + m.debit ≤ g.cap)

/-- Taking the charge consumes this hole. A later replay can inspect
the receipt, but cannot obtain a second action from an absent hole. -/
def take (current : D) : Option (Pending D E) → Option (Outcome D × Option (Pending D E))
  | none => none
  | some s => do
    guard (agrees W f auth m a s current && room W f m s)
    let out ← pricedResume W f (fun _ _ => some m.debit) s.parked a now
    return (out, none)

variable {s : Pending D E} {current : D} {out : Outcome D} {next : Option (Pending D E)}

/-- Exact characterization. The preapproval never weakens the original
membrane, expiry, tool or capability checks. -/
theorem take_iff :
    take W f auth m a now current (some s) = some (out, next) ↔
      agrees W f auth m a s current = true ∧ room W f m s = true ∧
      resume W f s.parked (some a) now = some out ∧ m.debit = out.debit ∧ next = none := by
  cases ha : agrees W f auth m a s current <;> cases hr : room W f m s <;>
    simp [take, ha, hr, guard, Option.bind_eq_some_iff, pricedResume_iff, eq_comm (a := next)]
  constructor
  · rintro ⟨_, ⟨accepted, price⟩, rfl, spent⟩
    exact ⟨accepted, price, spent⟩
  · rintro ⟨accepted, price, spent⟩
    exact ⟨_, ⟨accepted, price⟩, rfl, spent⟩

theorem pinned
    (ok : take W f auth m a now current (some s) = some (out, next)) :
    m.form = W.formDigest f ∧ m.grant = current ∧ m.statement = auth.statement a.1 ∧
    m.delegate ≠ f.owner ∧ auth.owner f.owner m = true ∧ auth.delivery m.delegate m s.parked = true ∧
    out.heap = W.write f.heap f.cell (W.output s.parked) ∧ out.debit = m.debit ∧ 0 < out.debit := by
  obtain ⟨check, _, accepted, amount, _⟩ := (take_iff W f auth m a now).mp ok
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨form, saved, live, stmt, _, positive, distinct⟩, approved⟩, delivered⟩ := check
  exact ⟨form, saved.trans live, stmt, distinct, approved, delivered,
    (resume_boundary_determined W f accepted).2, amount.symm, amount ▸ positive⟩

theorem cumulative
    (ok : take W f auth m a now current (some s) = some (out, next)) :
    ∃ b g, f.bounds = some b ∧ W.invoke f.owner b.slot b.target b.op = some g ∧
      s.spent + out.debit ≤ g.cap ∧ out.debit ≤ b.maxSpend ∧
      out.asset = some b.asset ∧ now ≤ g.expiry := by
  obtain ⟨_, fits, accepted, amount, _⟩ := (take_iff W f auth m a now).mp ok
  obtain ⟨_, b, g, _, bounds, _, _, _, _, granted, _, price, _, expires, _, asset⟩ :=
    resume_action_confined W f accepted
  exact ⟨b, g, bounds, granted, by simpa [room, bounds, granted, amount] using fits,
    price, asset, expires⟩

/-- A sibling may have used credit after suspension. Applying an
otherwise admissible fill to that later meter must then fail. The
guard is independent of proof choice and of the original meter. -/
theorem sibling_blocks {b : Bounds} {g : Grant}
    (bounds : f.bounds = some b)
    (grant : W.invoke f.owner b.slot b.target b.op = some g)
    (over : g.cap < s.spent + m.debit) :
    take W f auth m a now current (some s) = none := by
  have full : room W f m s = false := by
    simp [room, bounds, grant, Nat.not_le.mpr over]
  simp [take, full, guard]

/-! Project the host to parked components, live spend and the set of
consumed holes. Allow arbitrary sibling activity between two attempts.
Replaying a checkpoint preserves this projection. Whole-store rollback
or a second fork outside the selected history is excluded. -/

structure Slot (D E : Type) where
  parked : D → Option (D × E)
  resumed : D → Bool
  spent : Nat

def erase (h : Slot D E) (id : D) : Slot D E :=
  { h with parked := fun i => if i = id then none else h.parked i }

def commit (h : Slot D E) (id : D) (amount : Nat) : Slot D E :=
  { erase h id with resumed := fun i => if i = id then true else h.resumed i
                    spent := h.spent + amount }

def propose (h : Slot D E) (liveGrant : D) : Option (Slot D E × Outcome D) := do
  let id := W.formDigest f
  let (grant,ev) ← h.parked id
  let (result,_) ← take W f auth m a now liveGrant (some ⟨grant, ev, h.spent⟩)
  return (commit h id result.debit, result)

/-- Overapproximate the intervening host transitions. Even an arbitrary
fresh suspension, expiry or sibling charge must preserve consumed IDs.
Silent steps include a successful restart from the authoritative head. -/
inductive Step : Slot D E → Slot D E → Prop where
  | idle (h) : Step h h
  | expire (h id) : Step h (erase h id)
  | park (h id reply) (fresh : h.resumed id = false) :
      Step h { h with parked := fun i => if i = id then some reply else h.parked i }
  | finish (h id amount) (ready : h.parked id ≠ none) : Step h (commit h id amount)

inductive History : Slot D E → Slot D E → Prop where
  | start (h) : History h h
  | next {h k l} : History h k → Step k l → History h l

def Consumed (h : Slot D E) (id : D) : Prop :=
  h.resumed id = true ∧ h.parked id = none

theorem persists {h k : Slot D E} {id : D} (already : Consumed h id) (path : History h k) :
    Consumed k id := by
  induction path with
  | start => exact already
  | next _ step ih =>
    obtain ⟨done, empty⟩ := ih
    cases step with
    | idle => exact ⟨done, empty⟩
    | expire => simp [Consumed, erase, done, empty]
    | park j _ fresh =>
      have diff : id ≠ j := by intro eq; cases eq; simp [done] at fresh
      simp [Consumed, done, empty, diff]
    | finish => simp [Consumed, commit, erase, done, empty]

theorem commit_once {h k : Slot D E}
    (ok : propose W f auth m a now h current = some (k,out)) :
    Step h k ∧ Consumed k (W.formDigest f) ∧ k.spent = h.spent + m.debit ∧
      (∀ id, id ≠ W.formDigest f → k.parked id = h.parked id) := by
  obtain ⟨⟨grant, ev⟩, found⟩ : ∃ x, h.parked (W.formDigest f) = some x := by
    cases eq : h.parked (W.formDigest f) with
    | none => simp [propose, eq] at ok
    | some x => exact ⟨x,rfl⟩
  obtain ⟨⟨result, rest⟩, accepted⟩ :
      ∃ x, take W f auth m a now current (some ⟨grant, ev, h.spent⟩) = some x := by
    cases eq : take W f auth m a now current (some ⟨grant, ev, h.spent⟩) with
    | none => simp [propose, found, eq] at ok
    | some x => exact ⟨x,rfl⟩
  simp [propose, found, accepted] at ok
  obtain ⟨rfl,rfl⟩ := ok
  have amount := ((take_iff W f auth m a now).mp accepted).2.2.2.1
  refine ⟨Step.finish h (W.formDigest f) _ (by rw [found]; simp), ?_, ?_, ?_⟩
  · simp [Consumed, commit, erase]
  · simp [commit, amount]
  · intro id different; simp [commit, erase, different]

theorem no_second_charge {h k later : Slot D E}
    (ok : propose W f auth m a now h current = some (k,out))
    (path : History k later)
    (W' : World D S E K P) (auth' : Check D E K)
    (m' : Mandate D) (a' : FillStmt D K × P) (time : Nat) (other : D)
    (same : W'.formDigest f = W.formDigest f) :
    propose W' f auth' m' a' time later other = none := by
  have gone := persists (commit_once W f auth m a now ok).2.1 path
  simp [propose, same, gone.2]

#assert_std_axioms take_iff pinned cumulative sibling_blocks persists commit_once no_second_charge

end PanZk.Bushel.AgentContinuation.AuthorizedCharge

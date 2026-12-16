-- A one-step exit after proof preparation, conditional on the live vault guards.
namespace PreparedExit

structure Packet where
  root : Nat
  nf0 : Nat
  nf1 : Nat
  recipient : Nat
  amount : Nat

structure Vault where
  known : Nat → Prop
  spent : Nat → Prop
  liability : Nat
  received : Nat → Nat

-- Static validity includes the receiver's approval, scope, proof and
-- canonical fields. Execution also needs inclusion, enough gas, insertion
-- capacity, backed liability and an accepting destination.
def Ready (p : Packet) (s : Vault) : Prop :=
  s.known p.root ∧ ¬s.spent p.nf0 ∧ ¬s.spent p.nf1 ∧ p.amount ≤ s.liability

def pay (p : Packet) (s : Vault) : Vault :=
  { s with
    spent := fun n => s.spent n ∨ n = p.nf0 ∨ n = p.nf1
    liability := s.liability - p.amount
    received := fun a => if a = p.recipient then s.received a + p.amount else s.received a }

-- A root publication leaves existing known roots valid. A different
-- withdrawal may draw on the slack above this payment's amount.
inductive Advance (p : Packet) : Vault → Vault → Prop where
  | publish (s : Vault) (r : Nat) :
    Advance p s {s with known := fun x => s.known x ∨ x = r}
  | other (s : Vault) (q : Packet)
      (a : p.nf0 ≠ q.nf0) (b : p.nf0 ≠ q.nf1)
      (c : p.nf1 ≠ q.nf0) (d : p.nf1 ≠ q.nf1)
      (funded : p.amount + q.amount ≤ s.liability) : Advance p s (pay q s)

inductive History (p : Packet) (s : Vault) : Vault → Prop where
  | start : History p s s
  | step {x y} : History p s x → Advance p x y → History p s y

theorem stillReady {p s t} (ready : Ready p s) (h : History p s t) : Ready p t := by
  induction h with
  | start => exact ready
  | step _ a ih =>
    obtain ⟨known, fresh0, fresh1, funds⟩ := ih
    cases a with
    | publish => exact ⟨Or.inl known, fresh0, fresh1, funds⟩
    | other q a b c d funded =>
      exact ⟨known, by simp [pay, fresh0, a, b], by simp [pay, fresh1, c, d],
        by simp only [pay]; omega⟩

-- The payout and the consumed nullifiers appear in the same transition.
theorem oneStep {p s t} (ready : Ready p s) (h : History p s t) :
    Ready p t ∧ (pay p t).received p.recipient = t.received p.recipient + p.amount ∧
    (pay p t).liability + p.amount = t.liability ∧ ¬ Ready p (pay p t) := by
  have ok := stillReady ready h
  exact ⟨ok, by simp [pay], Nat.sub_add_cancel ok.2.2.2, fun bad => bad.2.1 (Or.inr (Or.inl rfl))⟩

end PreparedExit
#print axioms PreparedExit.oneStep

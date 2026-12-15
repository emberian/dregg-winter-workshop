import ActionCut
import EscrowWindow
import MeterRecovery

/-! Two independent resources with one adaptive client. Run check-recovery.sh.
An action cannot debit both resources. The result applies to the displayed
views only. It does not justify erasing a worker's unpaid balance, proving
finality, or identifying a tab's funding with an interchain reservation. -/
namespace ActionCut

variable {S T U V O P A B R Q : Type}

def interleave (m : Machine S O A R) (n : Machine U P B Q) :
    Machine (S × U) (O × P) (Sum A B) (Sum R Q) where
  view s := (m.view s.1, n.view s.2)
  step s
    | .inl a => (m.step s.1 a).map fun (x, r) => ((x, s.2), .inl r)
    | .inr b => (n.step s.2 b).map fun (y, q) => ((s.1, y), .inr q)

theorem Exact.interleaved {m : Machine S O A R} {n : Machine T O A R}
    {u : Machine U P B Q} {v : Machine V P B Q} {f : S → T} {g : U → V}
    (h : Exact m n f) (i : Exact u v g) :
    Exact (interleave m u) (interleave n v) (Prod.map f g) where
  observe s := by simp only [interleave, Prod.map, h.observe, i.observe]
  act s a := by
    cases a with
    | inl a =>
      simp only [interleave, Prod.map, h.act]
      cases m.step s.1 a <;> rfl
    | inr b =>
      simp only [interleave, Prod.map, i.act]
      cases u.step s.2 b <;> rfl

open EscrowWindow
def escrow (t : Terms) (keep : State → State) : Machine State State Event Unit where
  view := forgetRequest
  step s e := (step t s e).map fun next => (keep next, ())

theorem escrow_exact (t : Terms) :
    Exact (escrow t id) (escrow t forgetRequest) forgetRequest where
  observe s := by cases s <;> rfl
  act s e := by
    simp only [escrow, same_decision]
    cases step t s e <;> rfl

open MeterRecovery Dreggference.TabEscrow
variable {D : Type} [DecidableEq D]

def meter (H : D → D) (t : OpenTerms D) (cap : Nat) :
    Machine (Worker D) Nat (Checkpoint D) (Nat × Nat) where
  view s := s.tip.tick
  step s a :=
    let result := observe H t cap s a
    result.1.map fun bill => (result.2, bill)

def fromTip (H : D → D) (t : OpenTerms D) (cap : Nat) :
    Machine (Checkpoint D) Nat (Checkpoint D) (Nat × Nat) where
  view c := c.tick
  step c a := ((meter H t cap).step (resume c) a).map fun p => (p.1.tip, p.2)

theorem meter_exact (H : D → D) (t : OpenTerms D) (cap : Nat) :
    Exact (meter H t cap) (fromTip H t cap) Worker.tip where
  observe _ := rfl
  act w a := by
    have same : MeterRecovery.verify H t cap (resume w.tip) a =
        MeterRecovery.verify H t cap w a := rfl
    simp only [fromTip, meter, observe, same]
    cases MeterRecovery.verify H t cap w a <;> rfl

theorem recovered_session {X : Type} (e : Terms) (H : D → D) (t : OpenTerms D)
    (cap : Nat) (s : State × Worker D)
    (p : Client (State × Nat) (Sum Event (Checkpoint D)) (Sum Unit (Nat × Nat)) X) :
    run (interleave (escrow e forgetRequest) (fromTip H t cap)) p
        (forgetRequest s.1, s.2.tip) =
      Prod.map (Prod.map forgetRequest Worker.tip) id
        (run (interleave (escrow e id) (meter H t cap)) p s) :=
  ((escrow_exact e).interleaved (meter_exact H t cap)).run_eq p s

end ActionCut

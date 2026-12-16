/-! Cash available at each prefix of a fixed recovery path. Each turn
charges its fee before execution. The remaining balance must cover both
the payer floor and the maximum temporary debit before any incoming
credit. A floor after execution is a separate constraint. No promises
about inclusion, signature availability or rent policy are made here. -/
namespace ExitLiquidity

structure Turn where
  fee : Nat
  floor : Nat
  debit : Nat
  credit : Nat

def feasible : List Turn → Nat → Prop
  | [], _ => True
  | t :: ts, cash =>
    t.fee + t.floor ≤ cash ∧ t.fee + t.debit ≤ cash ∧
    t.floor ≤ cash - (t.fee + t.debit) + t.credit ∧
    feasible ts (cash - (t.fee + t.debit) + t.credit)

def required : List Turn → Nat
  | [] => 0
  | t :: ts => t.fee + max t.floor
      (t.debit + (max t.floor (required ts) - t.credit))

theorem exact_budget (ts : List Turn) (cash : Nat) :
    feasible ts cash ↔ required ts ≤ cash := by
  induction ts generalizing cash with
  | nil => simp [feasible, required]
  | cons t ts ih =>
    rw [feasible, required, ih]
    omega

theorem sharp (ts : List Turn) (h : 0 < required ts) :
    feasible ts (required ts) ∧ ¬ feasible ts (required ts - 1) := by
  simp only [exact_budget]
  omega

def crank (fee floor : Nat) : Turn := ⟨fee, floor, 0, 0⟩

theorem prepend_cranks (fee floor n : Nat) (ts : List Turn) (h : floor ≤ required ts) :
    required (List.replicate n (crank fee floor) ++ ts) = n * fee + required ts := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, required, ih, Nat.succ_mul]
    simp only [crank]
    omega

theorem close (fee floor rent payout n : Nat) (reimbursed : floor ≤ payout) :
    required (List.replicate n (crank fee floor) ++ [⟨fee,floor,2*rent,payout⟩]) =
      (n+1)*fee + max floor (2*rent) := by
  rw [prepend_cranks] <;> simp only [required, Nat.add_mul, Nat.one_mul] <;> omega

theorem sweep (fee floor reward : Nat) :
    required [⟨fee,floor,0,reward⟩,crank fee floor] = floor + fee + (fee - reward) := by
  simp only [required, crank]
  omega

theorem upload (fee floor bond n : Nat) :
    required (⟨fee,floor,bond,0⟩ :: List.replicate n (crank fee floor)) =
      floor + bond + (n+1)*fee := by
  cases n with
  | zero => simp [required]; omega
  | succ n =>
    rw [← List.append_nil (List.replicate (n+1) _), List.replicate_succ', List.append_nil,
        required, prepend_cranks, Nat.succ_mul, Nat.succ_mul] <;> simp only [required, crank] <;> omega

/-- A fresh signer takes over after at least one completed fee-only
turn. Splitting the remaining operations preserves their total fee,
but both payers must keep a floor. This excludes sponsor fees. -/
theorem split (fee floor rent payout first rest : Nat) (reimbursed : floor ≤ payout) :
    let tail : List Turn := [⟨fee,floor,2*rent,payout⟩]
    required (List.replicate (first+1) (crank fee floor)) +
      required (List.replicate rest (crank fee floor) ++ tail) =
    floor + required (List.replicate (first+1+rest) (crank fee floor) ++ tail) := by
  dsimp
  rw [close fee floor rent payout rest reimbursed,
      close fee floor rent payout (first+1+rest) reimbursed,
      List.replicate_succ', prepend_cranks] <;>
    simp only [required, crank, Nat.add_mul, Nat.one_mul] <;> omega

end ExitLiquidity

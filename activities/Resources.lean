import Lease
import RecoveryRights

/-!
The ETH operator holds one dedicated signer. A new transaction consumes
authority to incur its gas ceiling. The operator never credits that
authority back, even on expiry, revert, or a later payment to this account.
A restart using an already committed nonce and identical signed transaction
uses the original headroom. Zero *additional* authorization does not mean
zero transaction cost, inclusion, or even an available RPC.

Lower every answer to an uncontrollable branch of RecoveryRights.Plan.
A refusal ends the path without undoing earlier authorizations. Reserve
even on failure of the persistence primitive: the record may have landed.
The resulting bound is exact against arbitrary Boolean replies. Particular
adapters may rule out some replies. No liveness assumption is made here.
-/
namespace Resources

open Activity
open RecoveryRights (Action Context Funds Plan)

def maxGas : Nat := 2000000
def maxFee : Nat := 1000000000
def budget : Nat := 20000000000000000
def margin : Nat := 60

/-- All amounts are wei. Role zero is the dedicated signer. There is no
local floor, incoming payment, borrowing or second signer in this projection. -/
def reserve (amount : Nat) : Action :=
  { role := 0, fee := amount, floor := 0, debit := 0, credit := 0 }

variable {O S : Type}

def lower (charge : O → Nat) : Program O → Plan
  | .done | .refuse => .done
  | .step op yes no =>
    .act (reserve (charge op)) (.every (lower charge yes) (lower charge no))

def peak (charge : O → Nat) : Program O → Nat
  | .done | .refuse => 0
  | .step op yes no => charge op + max (peak charge yes) (peak charge no)

def purse (cash : Nat) : Funds := fun i => if i = 0 then cash else 0

/-- There is exactly one strategy's budget because lowering introduces
no discretionary choice. This also justifies extracting the sole number. -/
theorem lower_compile (charge : O → Nat) (p : Program O) (c : Context) :
    RecoveryRights.compile (lower charge p) c = [purse (peak charge p)] := by
  induction p generalizing c with
  | done | refuse => simp [lower, peak, RecoveryRights.compile]; funext i; simp [purse]
  | step op yes no y n =>
    have allowed : (reserve (charge op)).allowed c = true := by
      simp [reserve, RecoveryRights.Action.allowed]
    simp only [lower, peak, RecoveryRights.compile, allowed, ite_true, y, n,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    congr 1
    funext i
    by_cases hi : i = 0 <;>
      simp [RecoveryRights.prepend, RecoveryRights.join, purse, reserve, hi]

/-- The executable quote calls the existing verified plan compiler. -/
def quote (charge : O → Nat) (p : Program O) : Nat :=
  ((RecoveryRights.compile (lower charge p) ⟨0, []⟩).map (fun f => f 0)).sum

theorem quote_peak (charge : O → Nat) (p : Program O) :
    quote charge p = peak charge p := by
  simp [quote, lower_compile, purse]

theorem quote_exact (charge : O → Nat) (p : Program O) (c : Context) (cash : Nat) :
    RecoveryRights.runs (lower charge p) c (purse cash) ↔ quote charge p ≤ cash := by
  rw [RecoveryRights.compile_exact, lower_compile, quote_peak]
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · intro h
    simpa [purse] using h 0
  · intro h i
    by_cases hi : i = 0 <;> simp [purse, hi, h]

def incurred (charge : O → Nat) (trace : List (O × Bool)) :=
  (trace.map (fun e => charge e.1)).sum

theorem run_bound (charge : O → Nat) (p : Program O) (f : S → O → Bool × S) (s : S) :
    incurred charge (run f p s).1 ≤ peak charge p := by
  induction p generalizing s with
  | done | refuse => simp [incurred, run, peak]
  | step op y n hy hn =>
    obtain ⟨b,t,eq⟩ : ∃ b t, f s op = (b,t) := ⟨_, _, rfl⟩
    cases b
    · simpa [run, eq, incurred, peak] using (Nat.le_trans (hn t) (Nat.le_max_right (peak charge y) _))
    · simpa [run, eq, incurred, peak] using (Nat.le_trans (hy t) (Nat.le_max_left _ (peak charge n)))

private def answer (answers : List Bool) (_ : O) : Bool × List Bool :=
  (answers.headD false, answers.tail)

/-- A syntactic path attaining the bound. This is a trace of the
interaction tree, not a claim that a particular bank could produce it. -/
theorem attained (charge : O → Nat) (p : Program O) :
    ∃ answers : List Bool, incurred charge (run answer p answers).1 = peak charge p := by
  induction p with
  | done | refuse => exact ⟨[],rfl⟩
  | step op y n hy hn =>
    rcases Nat.le_total (peak charge y) (peak charge n) with h | h
    · obtain ⟨bs,hb⟩ := hn
      exact ⟨false::bs, by simp [run, answer, peak, Nat.max_eq_right h, incurred] at hb ⊢; exact hb⟩
    · obtain ⟨bs,hb⟩ := hy
      exact ⟨true::bs, by simp [run, answer, peak, Nat.max_eq_left h, incurred] at hb ⊢; exact hb⟩

/-- Exact under arbitrary stateful responders, on the compiled control
table. The host's terminal status does not affect the preceding charge. -/
theorem compiled_iff [DecidableEq O] (charge : O → Nat) (p : Program O)
    (c : Context) (cash : Nat) :
    RecoveryRights.runs (lower charge p) c (purse cash) ↔
      ∀ (T : Type) (f : T → O → Bool × T) (s : T) trace ok post,
        exec f (compile p) s = some (trace,ok,post) → incurred charge trace ≤ cash := by
  rw [quote_exact, quote_peak]
  constructor
  · intro h T f s trace ok post result
    rw [compile_correct] at result
    have first : (run f p s).1 = trace := congrArg Prod.fst (Option.some.inj result)
    rw [← first]
    exact Nat.le_trans (run_bound charge p f s) h
  · intro h
    obtain ⟨answers,eq⟩ := attained charge p
    rw [← eq]
    exact h (List Bool) answer answers _ _ _ (compile_correct answer p answers)

/-- A prefix plus its residual budget always fits the original ceiling.
This includes any prompt where a host could interrupt the activity. -/
theorem seek_budget [DecidableEq O] (charge : O → Nat) (p q : Program O)
    (trace : List (O × Bool)) (path : seek p trace = some q) :
    incurred charge trace + quote charge q ≤ quote charge p := by
  simp only [quote_peak]
  induction trace generalizing p with
  | nil => simp [seek] at path; simp [path, incurred]
  | cons pair trace ih =>
    obtain ⟨o,b⟩ := pair
    cases p with
    | done | refuse => simp [seek] at path
    | step op y n =>
      by_cases e : op = o
      · subst o
        cases b
        · simp [seek] at path
          have h := ih n path
          simp [incurred, peak] at *
          omega
        · simp [seek] at path
          have h := ih y path
          simp [incurred, peak] at *
          omega
      · simp [seek, e] at path

theorem interrupted_bound [DecidableEq O] (charge : O → Nat) (p : Program O)
    (trace : List (O × Bool)) (pc : Nat) (path : locate (compile p) trace = some pc) :
    incurred charge trace ≤ quote charge p := by
  rcases compile_prefix p trace with bad | ⟨q,_,h,_,_⟩
  · rw [bad.2] at path
    contradiction
  exact Nat.le_trans (Nat.le_add_right _ _) (seek_budget charge p q trace h)

def fresh : Lease.Op → Nat
  | .persistClaim => maxGas * maxFee
  | _ => 0

/-- The same activity after it is known that a durable selection exists.
The claim check itself is still run, including its side effects. -/
def existing : Lease.Process → Lease.Process
  | .done => .done
  | .refuse => .refuse
  | .step op yes no =>
    .step op (existing yes) (if op = .claim then .refuse else existing no)

theorem existing_eq (p : Lease.Process) (f : S → Lease.Op → Bool × S) (s : S)
    (seen : (Lease.Op.claim,false) ∉ (run f p s).1) :
    run f (existing p) s = run f p s := by
  induction p generalizing s with
  | done | refuse => rfl
  | step op y n hy hn =>
    obtain ⟨b,t,eq⟩ : ∃ b t, f s op = (b,t) := ⟨_, _, rfl⟩
    cases b
    · simp [run, eq] at seen
      have ne : op ≠ Lease.Op.claim := Ne.symm seen.1
      simp [run, existing, eq, ne, hn t seen.2]
    · simp [run, eq] at seen
      simp [run, existing, eq, hy t seen]

def workerWei : Nat := quote fresh Lease.worker
def relayWei : Nat := quote fresh Lease.relay
def existingWei : Nat := quote fresh (existing Lease.worker)

theorem worker_quote : workerWei = maxGas * maxFee := by
  unfold workerWei
  rw [quote_peak]
  decide

theorem replay_quote : relayWei = 0 ∧ existingWei = 0 := by
  unfold relayWei existingWei
  rw [quote_peak, quote_peak]
  decide

/-- A worker replay that never observes an absent journal cannot
reach a fresh reservation charge, even with arbitrary other answers. -/
theorem no_fresh_on_retry (f : S → Lease.Op → Bool × S) (s : S) {trace ok post}
    (h : exec f (compile Lease.worker) s = some (trace,ok,post))
    (seen : (Lease.Op.claim,false) ∉ trace) : incurred fresh trace = 0 := by
  rw [compile_correct] at h
  have eq : (run f Lease.worker s).1 = trace := congrArg Prod.fst (Option.some.inj h)
  rw [← eq] at seen ⊢
  rw [← existing_eq Lease.worker f s seen]
  have bound := run_bound fresh (existing Lease.worker) f s
  rw [← quote_peak] at bound
  exact Nat.eq_zero_of_le_zero (Nat.le_trans bound (Nat.le_of_eq replay_quote.2))

/-- Gas portion of the admission check. Existing nonce checks, policy pins,
trusted clocks and independent chain observations remain host obligations.
The two comparisons constrain one debit; adding them would count it twice. -/
def capacity (base reserved balance : Nat) : Bool :=
  decide (base < maxFee ∧ reserved + workerWei ≤ budget ∧ workerWei ≤ balance)

theorem capacity_exact (base reserved balance : Nat) :
    capacity base reserved balance = true ↔
      base < maxFee ∧ reserved ≤ budget ∧
      RecoveryRights.runs (lower fresh Lease.worker) ⟨0,[]⟩ (purse (min (budget-reserved) balance)) := by
  rw [quote_exact]
  unfold capacity workerWei
  simp only [decide_eq_true_eq]
  omega

/-- Link the Boolean control trace to the gas limits added to the local
claim journal. The adapter must ensure no more than one fresh record
per persistence call and bound its gas before signing. A persistence
call can report failure after making its record durable. -/
inductive Posted : List (Lease.Op × Bool) → List Nat → Prop where
  | nil : Posted [] []
  | skip {t gs op} : Posted t gs → Posted (op :: t) gs
  | record {t gs b g} : Posted t gs → g ≤ maxGas →
      Posted ((.persistClaim, b) :: t) (g :: gs)

theorem Posted.bound {t gs} (posts : Posted t gs) :
    gs.sum * maxFee ≤ incurred fresh t := by
  induction posts with
  | nil => simp [incurred]
  | skip _ ih =>
    simp only [incurred, List.map_cons, List.sum_cons]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | record _ limit ih =>
    simp only [incurred, List.sum_cons, Nat.add_mul, List.map_cons, fresh]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ limit) ih

/-- At every cut of an admitted invocation, the new records' total
fee ceiling fits the signer's available cash and the enlarged journal
fits the lifetime limit. The already reserved amount must come from a
current serialized ledger. No later payment is counted as a rebate. -/
theorem admitted_prefix {base reserved balance trace pc gas}
    (admitted : capacity base reserved balance = true)
    (prefixOk : locate (compile Lease.worker) trace = some pc)
    (posts : Posted trace gas) :
    gas.sum * maxFee ≤ balance ∧ reserved + gas.sum * maxFee ≤ budget := by
  have amount : gas.sum * maxFee ≤ workerWei :=
    Nat.le_trans posts.bound (interrupted_bound fresh Lease.worker trace pc prefixOk)
  simp only [capacity, decide_eq_true_eq] at admitted
  omega

theorem capacity_edge :
    capacity (maxFee-1) (budget-workerWei) workerWei = true ∧
    capacity (maxFee-1) (budget-workerWei+1) workerWei = false ∧
    capacity (maxFee-1) (budget-workerWei) (workerWei-1) = false ∧
    capacity maxFee 0 budget = false := by
  unfold capacity
  rw [worker_quote]
  decide

end Resources

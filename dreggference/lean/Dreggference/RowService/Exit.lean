-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Reserve

/-!
# Wind-down under arbitrary interleaved reserve operations

The sponsor observes a stage key and requests its close, or recalls if
there are no active stages. Any finite series of legal operations may
intervene before each request is processed. If the observed stage has
already gone away the request stutters and may still incur its fee.
The sponsor never needs a cooperative writer. The budget counts *sponsor
turns*. It assumes each submitted request reaches a decision and all
resource and admission guards other than a stale key are discharged.
-/
namespace Dreggference.RowService.Exit
open Reserve
set_option autoImplicit false

def observe (s : State) : Option Nat := (s.active.map Lease.key).head?

def attempt (seen : Option Nat) (s : State) : State :=
  match s.active with
  | [] => if seen.isNone then recallState s else s
  | l :: rest => if seen = some l.key then sweepState s l rest else s

variable {line : Line} {s t : State}

/-- Include every pre-existing penalty and every still-locked stage's
    penalty. The sweeper can never take this portion of the bond. -/
def capital (s : State) : Nat :=
  s.funded + s.supplements + penalty * (s.swept + s.active.length)

set_option maxRecDepth 4096 in
private theorem one {a b : State} (step : Step line a b) (due : line.deadline ≤ a.slot) :
    capital a ≤ capital b ∧
    (b.active.length = a.active.length → b.active.map Lease.key = a.active.map Lease.key) := by
  cases step with
  | tick | fund | «recall» => simp [capital,recallState] <;> omega
  | allocate | settle => omega
  | donate _ _ _ _ present => simp [capital,present] <;> omega
  | sweep _ _ _ present _ => simp [capital,sweepState,present,penalty,bond,reward] <;> omega

theorem stable_keys (h : Runs line s t) (due : line.deadline ≤ s.slot) :
    capital s ≤ capital t ∧ (t.active.length = s.active.length → observe t = observe s) := by
  obtain ⟨_,path⟩ := h
  induction path with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | @cons n s u t st rest ih =>
    obtain ⟨f,k⟩ := one st due
    have hd := st.expired due
    have ht := (Runs.expired (line:=line) (s:=u) (t:=t) ⟨n,rest⟩ hd.1).2.2.2
    obtain ⟨g,j⟩ := ih hd.1
    refine ⟨Nat.le_trans f g, fun eq => ?_⟩
    rw [j (by omega)]
    exact congrArg List.head? (k (by omega))

/-- If the target is still the first stage the sponsor can close it.
    The no-stage case is the ordinary recall. Stale requests stutter. -/
theorem attempt_valid (seen : Option Nat) (due : line.deadline ≤ t.slot) :
    attempt seen t = t ∨ Step line t (attempt seen t) := by
  unfold attempt
  cases h : t.active with
  | nil =>
    simp only
    split
    · exact .inr (.recall t line.sponsor (.inl rfl))
    · exact .inl rfl
  | cons l rest =>
    simp only
    split
    · exact .inr (.sweep t [] rest l h due)
    · exact .inl rfl

def eligible (line : Line) (target : Nat) (s : State) : Prop :=
  Accounted s ∧ line.deadline ≤ s.slot ∧ target ≤ capital s

/-- Either the whole target has been recalled or one turn consumes
    rank. Funding the reserve again does not reset the target. -/
theorem turn {target : Nat} (ok : eligible line target s) (h : Runs line s t) :
    let u := attempt (observe s) t
    eligible line target u ∧
      (target ≤ u.recalled ∨ u.active.length < s.active.length) := by
  intro u
  obtain ⟨accounted,due,budget⟩ := ok
  have eq := h.accounted accounted
  have exp := h.expired due
  obtain ⟨more,stable⟩ := stable_keys h due
  have ut : eligible line target t := ⟨eq,exp.1,by omega⟩
  obtain ⟨valid,le⟩ : eligible line target u ∧ u.active.length ≤ t.active.length := by
    rcases attempt_valid (observe s) exp.1 with same|st
    · change u = t at same
      rw [same]; exact ⟨ut,Nat.le_refl _⟩
    · have keep := (one st exp.1).1
      have later := st.expired exp.1
      exact ⟨⟨st.preserves eq,later.1,Nat.le_trans ut.2.2 keep⟩,later.2.2.2⟩
  refine ⟨valid,?_⟩
  by_cases lt : t.active.length < s.active.length
  · exact .inr (Nat.lt_of_le_of_lt le lt)
  have same : t.active.length = s.active.length := by omega
  dsimp only [u]
  rw [← stable same, ← same]
  cases a : t.active with
  | nil =>
    have bal := eq.1
    rw [a,locked] at bal
    have enough := ut.2.2
    simp [capital,a] at enough
    left
    simp [attempt,observe,a,recallState]
    omega
  | cons l rest => simp [attempt,observe,a,sweepState]

/-- `env` may inspect the complete current state before choosing its
    interleaving. Its first argument is the number of turns remaining. -/
def wind (target : Nat) (env : Nat → State → State) : Nat → State → State
  | 0, s => s
  | n+1, s =>
    if target ≤ s.recalled then s
    else wind target env n (attempt (observe s) (env n s))

theorem must_recall (env : Nat → State → State)
    (legal : ∀ n a, Runs line a (env n a)) {target : Nat}
    (ok : eligible line target s) (turns : Nat) (enough : s.active.length < turns) :
    target ≤ (wind target env turns s).recalled := by
  induction turns generalizing s with
  | zero => omega
  | succ n ih =>
    rw [wind]
    split
    · assumption
    · obtain ⟨ok',goal⟩ := turn ok (legal n s)
      rcases goal with done|smaller
      · cases n with
        | zero => exact done
        | succ m => rw [wind, ite_eq_left done]; exact done
      · exact ih ok' (by omega)

theorem sovereign (env : Nat → State → State)
    (legal : ∀ n a, Runs line a (env n a)) (h : Runs line initial s)
    (due : line.deadline ≤ s.slot) :
    s.funded ≤ (wind s.funded env (s.active.length+1) s).recalled :=
  must_recall env legal ⟨accounted h,due,by unfold capital; omega⟩ _ (by omega)


/-- Admission envelope for a *single* recovery instruction, supplied by
    a concrete host. Account discovery includes complete prefix reads,
    recipient availability and signing capability. The CU and fee figures
    must be conservative bounds for all states reached by the strategy. -/
structure Limits where
  fee : Nat
  cu : Nat
  bytes : Nat
  deriving Repr

structure Meter where
  charged : Nat
  used : Nat
  size : Nat
  accounts : Bool
  deriving Repr

def Fits (l : Limits) (m : Meter) : Prop :=
  m.accounts ∧ m.charged ≤ l.fee ∧ m.used ≤ l.cu ∧ m.size ≤ l.bytes

instance (l : Limits) (m : Meter) : Decidable (Fits l m) := by unfold Fits; infer_instance

def packet (l : Limits) (m : Meter) (cash : Nat) (seen : Option Nat) (u : State) :
    Option (State × Nat) :=
  if Fits l m ∧ m.charged ≤ cash then some (attempt seen u, cash - m.charged)
  else none

/-- Reverse feasibility for the selected action, not for every possible
    action in the VM. The attempt may have gone stale in flight. -/
theorem ready (l : Limits) (m : Meter) (cash : Nat) (seen : Option Nat) (u : State) :
    (packet l m cash seen u).isSome = true ↔ Fits l m ∧ m.charged ≤ cash := by
  simp [packet]

/-- Erasing refusals admits the empty execution yet misses the exit.
    A valid system-level transaction includes a funded fee payer. -/
theorem one_short (seen : Option Nat) (u : State) :
    packet ⟨5000,1400000,4096⟩ ⟨5000,3498,362,true⟩ 4999 seen u = none ∧
    packet ⟨5000,1400000,4096⟩ ⟨5000,3498,362,true⟩ 5000 seen u =
      some (attempt seen u,0) := by
  simp [packet,Fits]

/-- The environment can select a different charge and post-interference
    account state at every turn. Costs are gross, ignoring any bounty. -/
def metered (l : Limits) (target : Nat) (env : Nat → State → State)
    (meter : Nat → State → Meter) : Nat → State → Nat → Option (State × Nat)
  | 0, a, cash => some (a,cash)
  | n+1, a, cash =>
    if target ≤ a.recalled then some (a,cash) else do
      let (b,remaining) ← packet l (meter n a) cash (observe a) (env n a)
      metered l target env meter n b remaining

theorem project (l : Limits) (env : Nat → State → State)
    (meter : Nat → State → Meter) (fits : ∀ n a, Fits l (meter n a))
    (target turns cash : Nat) (s : State) (budget : turns*l.fee ≤ cash) :
    ∃ left, metered l target env meter turns s cash =
        some (wind target env turns s,left) ∧
      left ≤ cash ∧ cash ≤ left + turns*l.fee := by
  induction turns generalizing s cash with
  | zero => exact ⟨cash,rfl,Nat.le_refl _,by simp⟩
  | succ n ih =>
    rw [metered,wind]
    split
    · exact ⟨cash,rfl,Nat.le_refl _,by omega⟩
    · rw [Nat.succ_mul] at budget ⊢
      have all := fits n s
      have fee := all.2.1
      have enough : (meter n s).charged ≤ cash := by omega
      simp only [packet, ite_eq_left (And.intro all enough)]
      obtain ⟨left,h,x,y⟩ := ih (cash - (meter n s).charged) (attempt (observe s) (env n s)) (by omega)
      exact ⟨left,h,by omega,by omega⟩

/-- Transport the abstract strategy through a metered, refusal-aware
    interface. Assumptions cover resource admission and finitely many
    legal intervening operations before each processed turn. -/
theorem bounded_exit (l : Limits) (env : Nat → State → State)
    (legal : ∀ n a, Runs line a (env n a))
    (meter : Nat → State → Meter) (fits : ∀ n a, Fits l (meter n a))
    (h : Runs line initial s) (due : line.deadline ≤ s.slot)
    (cash : Nat) (budget : (s.active.length+1)*l.fee ≤ cash) :
    ∃ t left, metered l s.funded env meter (s.active.length+1) s cash = some (t,left) ∧
      s.funded ≤ t.recalled ∧ left ≤ cash ∧ cash ≤ left + (s.active.length+1)*l.fee := by
  obtain ⟨left,eq,cost⟩ := project l env meter fits s.funded _ cash s budget
  exact ⟨_,left,eq,sovereign env legal h due,cost⟩

/-- Net of all processing fees. Paid keeper rewards are excluded even
    when the sponsor itself collects them. The left side includes all
    prior recalls, and principal is fixed at the first expiry snapshot. -/
theorem net_exit (l : Limits) (env : Nat → State → State)
    (legal : ∀ n a, Runs line a (env n a))
    (meter : Nat → State → Meter) (fits : ∀ n a, Fits l (meter n a))
    (h : Runs line initial s) (due : line.deadline ≤ s.slot)
    (cash : Nat) (budget : (s.active.length+1)*l.fee ≤ cash) :
    ∃ t left, metered l (capital s) env meter (s.active.length+1) s cash = some (t,left) ∧
      s.funded + penalty*s.active.length + cash ≤
        t.recalled + left + (s.active.length+1)*l.fee := by
  obtain ⟨left,eq,cost⟩ := project l env meter fits (capital s) _ cash s budget
  have done := must_recall env legal (target := capital s) (s := s)
    ⟨accounted h,due,Nat.le_refl _⟩ (s.active.length+1) (by omega)
  refine ⟨_,left,eq,?_⟩
  unfold capital at *
  simp only [Nat.mul_add] at done ⊢
  omega

/-- With at most 5,000 per attempt and n≥1 stages, even losing every
    sweep leaves at least 5,000*(n-1) above the frozen funding target.
    No statement about earlier costs, idle capital, or higher fees. -/
theorem base_fee_surplus (l : Limits) (env : Nat → State → State)
    (legal : ∀ n a, Runs line a (env n a))
    (meter : Nat → State → Meter) (fits : ∀ n a, Fits l (meter n a))
    (h : Runs line initial s) (due : line.deadline ≤ s.slot)
    (cash : Nat) (budget : (s.active.length+1)*l.fee ≤ cash)
    (low : l.fee ≤ 5000) (nonempty : 0 < s.active.length) :
    ∃ t left, metered l (capital s) env meter (s.active.length+1) s cash = some (t,left) ∧
      s.funded + 5000*(s.active.length-1) + cash ≤ t.recalled + left := by
  obtain ⟨t,left,eq,out⟩ := net_exit l env legal meter fits h due cash budget
  have cheap := Nat.mul_le_mul_left (s.active.length+1) low
  simp only [penalty,bond,reward] at out
  refine ⟨t,left,eq,?_⟩
  omega

end Dreggference.RowService.Exit

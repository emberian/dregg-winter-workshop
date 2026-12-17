import Std

/-! One serial queue for a set of pending obligations that are ready now.
Every packet consumes a common latency budget. Settlement must complete
strictly before its deadline, as in RecoveryRights.Action.allowed.
Bookings for post-expiry cleanup (zero packets, zero deadline) count
against the purse but make no promise about dispatch time.

Cash is the independent payer's total, including its protected floor.
Each job reserves its complete quote, including funding. No credit,
recycling, or refund is assumed. The host authenticates jobs, prices,
availability and time bounds. This checker does not reserve a queue,
extend a signed deadline, or establish network inclusion. -/

namespace Dispatch

structure Job where
  name : String
  packets : Nat
  deadline : Nat
  quote : Nat
  deriving DecidableEq, Repr

def timed (jobs : List Job) := jobs.filter (fun j => j.packets != 0)

def duration (latency : Nat) (j : Job) := latency * j.packets

/-- Total serial work due by a given exclusive cutoff. -/
def demand (latency cutoff : Nat) : List Job → Nat
  | [] => 0
  | j :: rest =>
    (if j.deadline ≤ cutoff then duration latency j else 0) + demand latency cutoff rest

theorem demand_perm (latency cutoff : Nat) {a b : List Job} (p : a.Perm b) :
    demand latency cutoff a = demand latency cutoff b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [demand, ih]
  | swap => simp only [demand]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def Meets (latency extra : Nat) (now : Nat) : List Job → Prop
  | [] => True
  | j :: rest =>
    now + duration latency j < j.deadline + extra ∧
    Meets latency extra (now + duration latency j) rest

/-- In every successful ordering all jobs due by a cutoff must fit. -/
theorem cutoff_bound {latency extra now cutoff : Nat} {jobs : List Job}
    (runs : Meets latency extra now jobs)
    (due : ∃ j ∈ jobs, j.deadline ≤ cutoff) :
    now + demand latency cutoff jobs < cutoff + extra := by
  induction jobs generalizing now with
  | nil => simp at due
  | cons j tail ih =>
    rw [Meets] at runs
    rw [demand]
    by_cases h : ∃ k ∈ tail, k.deadline ≤ cutoff
    · have := ih runs.2 h
      split <;> omega
    · have eq : demand latency cutoff tail = 0 := by
        clear runs ih due
        induction tail with
        | nil => rfl
        | cons k ks ind =>
          simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, not_or] at h
          simp [demand, h.1, ind h.2]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left] at due
      have le := due.resolve_right h
      rw [eq, ite_eq_left le]
      omega

def earlier (a b : Job) : Bool := decide (a.deadline ≤ b.deadline)
def order (jobs : List Job) := jobs.mergeSort earlier

theorem ordered (jobs : List Job) :
    (order jobs).Pairwise (fun a b => a.deadline ≤ b.deadline) := by
  apply List.Pairwise.imp (R := fun a b => earlier a b = true)
  · simp [earlier]
  · apply List.pairwise_mergeSort
    · simp [earlier]; omega
    · simp [earlier]; omega

theorem meets_of_cutoffs {latency extra now : Nat} {jobs : List Job}
    (sorted : jobs.Pairwise (fun a b => a.deadline ≤ b.deadline))
    (bounds : ∀ j ∈ jobs, now + demand latency j.deadline jobs < j.deadline + extra) :
    Meets latency extra now jobs := by
  induction jobs generalizing now with
  | nil => trivial
  | cons j tail ih =>
    obtain ⟨le, sub⟩ := List.pairwise_cons.mp sorted
    constructor
    · have head := bounds j (by simp)
      rw [demand, ite_eq_left (Nat.le_refl _)] at head
      omega
    · apply ih sub
      intro k mem
      have hk := bounds k (List.mem_cons_of_mem _ mem)
      rw [demand, ite_eq_left (le k mem)] at hk
      omega

structure Delay where
  extra : Nat
  witness : Option Job
  deriving DecidableEq, Repr

/-- Scan a proposed order, tracking the largest miss. -/
def scan (latency now : Nat) : List Job → Delay
  | [] => ⟨0, none⟩
  | j :: tail =>
    let finish := now + duration latency j
    let miss := finish + 1 - j.deadline
    let later := scan latency finish tail
    if later.extra < miss then ⟨miss, some j⟩ else later

theorem scan_exact (latency now extra : Nat) (jobs : List Job) :
    (scan latency now jobs).extra ≤ extra ↔ Meets latency extra now jobs := by
  induction jobs generalizing now with
  | nil => simp [scan, Meets]
  | cons j tail ih =>
    rw [Meets, ← ih, scan]
    simp only
    split <;> (try dsimp only) <;> omega

def delays (latency now : Nat) (jobs : List Job) := scan latency now (order jobs)

/-- Earliest deadline first achieves the smallest uniform deadline extension
over every ordering of the ready jobs. -/
theorem earliest_exact (latency now extra : Nat) (jobs : List Job) :
    (delays latency now jobs).extra ≤ extra ↔
      ∃ schedule, schedule.Perm jobs ∧ Meets latency extra now schedule := by
  have perm : (order jobs).Perm jobs := List.mergeSort_perm _ _
  rw [delays, scan_exact]
  constructor
  · exact fun h => ⟨_, perm, h⟩
  · rintro ⟨schedule, hp, runs⟩
    apply meets_of_cutoffs (ordered jobs)
    intro j mem
    have p := perm.trans hp.symm
    rw [demand_perm _ _ p]
    exact cutoff_bound runs ⟨j, p.mem_iff.mp mem, Nat.le_refl _⟩

private theorem critical {latency now : Nat} {jobs : List Job}
    (sorted : jobs.Pairwise (fun a b => a.deadline ≤ b.deadline))
    (behind : 0 < (scan latency now jobs).extra) :
    ∃ j ∈ jobs, (scan latency now jobs).witness = some j ∧
      j.deadline + (scan latency now jobs).extra ≤ now + demand latency j.deadline jobs + 1 := by
  induction jobs generalizing now with
  | nil => simp [scan] at behind
  | cons j tail ih =>
    obtain ⟨le, sub⟩ := List.pairwise_cons.mp sorted
    rw [scan] at behind ⊢
    dsimp only at behind ⊢
    split at behind
    · rename_i h
      refine ⟨j, by simp, ?_, ?_⟩
      · rw [ite_eq_left h]
      · rw [ite_eq_left h, demand, ite_eq_left (Nat.le_refl _)]
        dsimp only
        omega
    · rename_i h
      obtain ⟨k, mem, key, bound⟩ := ih sub behind
      refine ⟨k, List.mem_cons_of_mem _ mem, ?_, ?_⟩
      · rwa [ite_eq_right h]
      · rw [ite_eq_right h, demand, ite_eq_left (le k mem)]
        omega

/-- The named witness identifies a whole deadline cut. Every ordering
must finish that much work, including every tie at the same deadline. -/
theorem witness_exact {latency now : Nat} {jobs : List Job}
    (behind : 0 < (delays latency now jobs).extra) :
    ∃ j ∈ jobs, (delays latency now jobs).witness = some j ∧
      now + demand latency j.deadline jobs + 1 = j.deadline + (delays latency now jobs).extra := by
  have p : (order jobs).Perm jobs := List.mergeSort_perm _ _
  obtain ⟨j, mem, key, bound⟩ := critical (ordered jobs) behind
  have runs := (scan_exact latency now (delays latency now jobs).extra (order jobs)).mp
    (Nat.le_refl _)
  have upper := cutoff_bound (cutoff := j.deadline) runs ⟨j, mem, Nat.le_refl _⟩
  refine ⟨j, p.mem_iff.mp mem, key, ?_⟩
  rw [← demand_perm _ _ p]
  unfold delays at *
  omega

structure Report where
  needed : Nat
  topup : Nat
  delay : Delay
  deriving DecidableEq, Repr

def total (floor : Nat) (jobs : List Job) := floor + (jobs.map Job.quote).sum

def report (now latency cash floor : Nat) (jobs : List Job) : Report :=
  ⟨total floor jobs, total floor jobs - cash, delays latency now (timed jobs)⟩

def Ready (now latency cash floor : Nat) (jobs : List Job)
    (moreCash moreSlots : Nat) : Prop :=
  total floor jobs ≤ cash + moreCash ∧
  ∃ schedule, schedule.Perm (timed jobs) ∧ Meets latency moreSlots now schedule

/-- The two shortfalls are independently necessary and jointly sufficient.
Time here means a uniform extension of all modeled deadlines, not extra
execution lanes, earlier start, or permission to amend a live commitment. -/
theorem report_exact (now latency cash floor : Nat) (jobs : List Job) (funds slots : Nat) :
    let r := report now latency cash floor jobs
    r.topup ≤ funds ∧ r.delay.extra ≤ slots ↔ Ready now latency cash floor jobs funds slots := by
  simp only [report, Ready, earliest_exact]
  exact and_congr (by omega) Iff.rfl

def Report.accepted (r : Report) := r.topup == 0 && r.delay.extra == 0

theorem accepted_exact (now latency cash floor : Nat) (jobs : List Job) :
    (report now latency cash floor jobs).accepted = true ↔
      Ready now latency cash floor jobs 0 0 := by
  simpa [Report.accepted] using report_exact now latency cash floor jobs 0 0

/-- A cash-only booking (zero packets) adds its quote to the purse and
changes nothing in the timed schedule. -/
theorem cleanup_untimed (now latency cash floor : Nat) (j : Job) (jobs : List Job)
    (cash_only : j.packets = 0) :
    (report now latency cash floor (j :: jobs)).delay = (report now latency cash floor jobs).delay ∧
    (report now latency cash floor (j :: jobs)).needed = j.quote + (report now latency cash floor jobs).needed := by
  constructor
  · simp [report, timed, cash_only]
  · simp only [report, total, List.map_cons, List.sum_cons]
    omega

/-- Acceptance does not depend on the order in which jobs are submitted. -/
theorem accepted_perm (now latency cash floor : Nat) {jobs other : List Job}
    (p : jobs.Perm other) :
    (report now latency cash floor jobs).accepted = (report now latency cash floor other).accepted := by
  apply Bool.eq_iff_iff.mpr
  rw [accepted_exact, accepted_exact]
  have cost : total floor jobs = total floor other := by
    unfold total
    rw [(p.map Job.quote).sum_nat]
  have due : (timed jobs).Perm (timed other) := p.filter _
  unfold Ready
  rw [cost]
  exact and_congr Iff.rfl
    ⟨fun ⟨s, hs, m⟩ => ⟨s, hs.trans due, m⟩, fun ⟨s, hs, m⟩ => ⟨s, hs.trans due.symm, m⟩⟩

private def first : Job := ⟨"alpha",37,85,2078120⟩
private def second : Job := ⟨"beta",37,85,2078120⟩
private def cleanup : Job := ⟨"cleanup",0,0,900880⟩

/-- The Agave wallet's two jobs can each fit its original timeline and
still overload a shared timeline. Cash-only cleanup does not compete for
the pre-expiry queue. All quotes include their individual funding fee. -/
example :
    (report 10 2 2969000 890880 [first]).accepted = true ∧
    (report 10 2 2969000 890880 [second]).accepted = true ∧
    report 10 2 3869880 890880 [first, second] = ⟨5047120,1177240,⟨74,some second⟩⟩ ∧
    report 10 2 5047120 890880 [first, second] = ⟨5047120,0,⟨74,some second⟩⟩ ∧
    (report 10 2 5047120 890880 [first,{second with deadline := 159}]).accepted = true ∧
    (report 10 2 5047120 890880 [{second with deadline := 159},first]).accepted = true ∧
    (report 10 2 5047120 890880 [first,{second with deadline := 158}]).delay.extra = 1 ∧
    (report 10 2 3869880 890880 [cleanup,first]).accepted = true ∧
    (report 10 2 3869879 890880 [cleanup,first]).topup = 1 := by
  simp [report, delays, timed, order, first, second, cleanup, List.mergeSort_pair, earlier]
  decide +kernel

def Report.render (r : Report) : String :=
  let status := if r.accepted then "accepted" else "blocked"
  let witness := (r.delay.witness.map Job.name).getD "-"
  s!"{status} {r.needed} {r.topup} {r.delay.extra} {witness}"

def u64 (s : String) : Except String Nat := do
  if s.length > 20 then throw "u64 overflow"
  let some n := s.toNat? | throw "expected u64"
  if n ≥ 2^64 || toString n != s then throw "expected canonical u64"
  return n

def job (arg : String) : Except String Job := do
  let [name, packets, deadline, quote] := arg.splitOn ":" | throw "invalid job"
  if name.isEmpty || name == "-" || name.length > 128 ||
      !(name.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')) then
    throw "invalid name"
  let packets ← u64 packets
  let deadline ← u64 deadline
  if (packets == 0) != (deadline == 0) then throw "zero packets require zero deadline and vice versa"
  return ⟨name, packets, deadline, ← u64 quote⟩

/-- NOW LATENCY CASH FLOOR NAME:PACKETS:EXCLUSIVE_DEADLINE:LAMPORTS ...
Input quantities are u64; diagnostics use unbounded natural arithmetic.
A shortfall may exceed u64 or available resources. Never submit it as
an amended schedule without independent checks. -/
def parse (args : List String) : Except String Report := do
  let n :: l :: c :: f :: rows := args | throw "missing dispatch arguments"
  if rows.isEmpty || rows.length > 1024 then throw "expected 1 to 1024 jobs"
  let latency ← u64 l
  if latency == 0 then throw "positive packet latency required"
  let jobs ← rows.mapM job
  unless (jobs.map Job.name).Nodup do throw "duplicate job"
  return report (← u64 n) latency (← u64 c) (← u64 f) jobs

end Dispatch

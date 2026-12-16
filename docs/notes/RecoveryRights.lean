import ExitLiquidity

/-!
Recovery paths and reservations. Compile ExitLiquidity.lean first and set LEAN_PATH
to its olean directory. No Mathlib imports.

The control graph of consensus/recovery/plan.py is a finite binary tree
after expanding multiway choices and distributing sequential suffixes to
the leaves. A final goals check is a zero-cost action requiring those labels.
Keep only strategies without missing requirements. The model assumes the
search budget sufficed. It does not prove the Python enumerator or SQLite
implementation refines the model. Natural numbers stand for canonical role and capability IDs.
A role owns one liquid balance. Distinct roles may not alias that balance.
Availability facts, clocks and bounds on slots spent are supplied assumptions.
-/
namespace RecoveryRights

abbrev Funds := Nat → Nat

structure Context where
  slot : Nat
  held : List Nat

structure Action extends ExitLiquidity.Turn where
  role : Nat
  needs : List Nat := []
  loses : List Nat := []
  grants : List Nat := []
  earliest : Nat := 0
  slots : Nat := 0
  deadline : Option Nat := none

def Action.endAt (a : Action) (c : Context) := max c.slot a.earliest + a.slots

def Action.allowed (a : Action) (c : Context) : Bool :=
  a.needs.all (fun k => c.held.contains k) &&
  a.loses.all (fun k => !(a.grants.contains k)) &&
  match a.deadline with
  | none => true
  | some d => decide (a.endAt c < d)

def Action.next (a : Action) (c : Context) : Context :=
  ⟨a.endAt c, c.held.filter (fun k => !(a.loses.contains k)) ++ a.grants⟩

inductive Plan where
  | done
  | act (a : Action) (rest : Plan)
  | choose (left right : Plan)
  | every (left right : Plan)

def covers (cash need : Funds) := ∀ i, need i ≤ cash i

def after (a : Action) (cash : Funds) : Funds :=
  fun i => if i = a.role then cash i - (a.fee + a.debit) + a.credit else cash i

def affordable (a : Action) (cash : Funds) :=
  a.fee + a.floor ≤ cash a.role ∧
  a.fee + a.debit ≤ cash a.role ∧
  a.floor ≤ after a cash a.role

/-- A controller chooses using only outcomes already observed. -/
def runs : Plan → Context → Funds → Prop
  | .done, _, _ => True
  | .act a p, c, b => a.allowed c = true ∧ affordable a b ∧ runs p (a.next c) (after a b)
  | .choose p q, c, b => runs p c b ∨ runs q c b
  | .every p q, c, b => runs p c b ∧ runs q c b

def prepend (a : Action) (required : Funds) : Funds :=
  fun i => if i = a.role then
    a.fee + max a.floor (a.debit + (max a.floor (required i) - a.credit))
  else required i

def join (x y : Funds) : Funds := fun i => max (x i) (y i)

/-- The pointwise maximum applies only across mutually exclusive futures of
a single already-chosen strategy. Different strategies stay separate. -/
def compile : Plan → Context → List Funds
  | .done, _ => [fun _ => 0]
  | .act a p, c => if a.allowed c then (compile p (a.next c)).map (prepend a) else []
  | .choose p q, c => compile p c ++ compile q c
  | .every p q, c => (compile p c).flatMap fun x => (compile q c).map (join x)

theorem prepend_exact (a : Action) (b r : Funds) :
    covers b (prepend a r) ↔ affordable a b ∧ covers (after a b) r := by
  constructor
  · intro h
    have atRole := h a.role
    simp [prepend] at atRole
    constructor
    · simp [affordable, after]
      omega
    · intro i
      by_cases e : i = a.role
      · subst i
        simp [after]
        omega
      · simpa [prepend, after, e] using h i
  · rintro ⟨h, rest⟩ i
    by_cases e : i = a.role
    · subst i
      have hs := rest a.role
      simp [affordable, after] at h hs
      simp [prepend]
      omega
    · simpa [prepend, after, e] using rest i

theorem join_exact (b x y : Funds) :
    covers b (join x y) ↔ covers b x ∧ covers b y := by
  simp only [covers, join, Nat.max_le, forall_and]

/-- Exact for supplied fee, receipt and time bounds, before dominance pruning.
The plans are finite. The actor learns which every arm ran before its next choice. -/
theorem compile_exact (p : Plan) (c : Context) (b : Funds) :
    runs p c b ↔ ∃ r ∈ compile p c, covers b r := by
  induction p generalizing c b with
  | done => simp [runs, compile, covers]
  | act a p ih =>
    by_cases legal : a.allowed c = true
    · simp only [runs, legal, true_and, compile, ite_true, List.mem_map]
      rw [ih]
      constructor
      · rintro ⟨ha, r, mem, sufficient⟩
        exact ⟨_, ⟨r, mem, rfl⟩, (prepend_exact a b r).mpr ⟨ha, sufficient⟩⟩
      · rintro ⟨_, ⟨r, mem, rfl⟩, h⟩
        obtain ⟨ha, sufficient⟩ := (prepend_exact a b r).mp h
        exact ⟨ha, r, mem, sufficient⟩
    · simp [runs, compile, legal]
  | choose p q ip iq =>
    simp only [runs, compile, List.mem_append, ip, iq]
    constructor
    · rintro (⟨r,h,v⟩|⟨r,h,v⟩)
      · exact ⟨r, Or.inl h, v⟩
      · exact ⟨r, Or.inr h, v⟩
    · rintro ⟨r,h|h,v⟩
      · exact Or.inl ⟨r,h,v⟩
      · exact Or.inr ⟨r,h,v⟩
  | every p q ip iq =>
    simp only [runs, compile, List.mem_flatMap, List.mem_map, ip, iq]
    constructor
    · rintro ⟨⟨x,hx,vx⟩, ⟨y,hy,vy⟩⟩
      exact ⟨_, ⟨x,hx,y,hy,rfl⟩, (join_exact b x y).mpr ⟨vx,vy⟩⟩
    · rintro ⟨_, ⟨x,hx,y,hy,rfl⟩, h⟩
      obtain ⟨vx,vy⟩ := (join_exact b x y).mp h
      exact ⟨⟨x,hx,vx⟩, ⟨y,hy,vy⟩⟩

/-- Restriction to a single role reproduces the arithmetic used to check
the SDK, with no authority guards or deadlines. -/
def sequential (i : Nat) : List ExitLiquidity.Turn → Plan
  | [] => .done
  | t :: ts => .act { toTurn := t, role := i } (sequential i ts)

theorem single_role (i : Nat) (ts : List ExitLiquidity.Turn) (c : Context) :
    compile (sequential i ts) c =
    [fun j => if j = i then ExitLiquidity.required ts else 0] := by
  induction ts generalizing c with
  | nil => simp [sequential, compile, ExitLiquidity.required]
  | cons t ts ih =>
    simp only [sequential, compile, ih]
    simp [Action.allowed, ExitLiquidity.required]
    funext j
    by_cases h : j = i <;> simp [prepend, h]

/-! A single funded scope under a serialized local reservation book.
The caller must bind the plan and initial context to its commitment and
supply terminal evidence. A receipt is a stable ID, not itself a proof.
All balances charged to this scope have a common unit. -/

structure Ticket where
  job : Nat
  commitment : Nat
  amount : Nat
  deriving DecidableEq

structure Closed where
  ticket : Ticket
  receipt : Nat
  retired : Nat
  deriving DecidableEq

structure Book where
  free : Nat
  live : List Ticket
  closed : List Closed

def start (capacity : Nat) : Book := ⟨capacity, [], []⟩

def Book.total (b : Book) :=
  b.free + (b.live.map Ticket.amount).sum + (b.closed.map Closed.retired).sum

def Book.fresh (b : Book) (job : Nat) :=
  (∀ t ∈ b.live, t.job ≠ job) ∧ (∀ r ∈ b.closed, r.ticket.job ≠ job)

/-- Successful durable mutations and exact retries. Anything else (including
waiting for a timeout) has no authority to change this state. -/
inductive Commit : Book → Book → Prop
  | reserve (b : Book) (t : Ticket) (unused : b.fresh t.job)
      (positive : 0 < t.amount) (room : t.amount ≤ b.free) :
      Commit b ⟨b.free - t.amount, t :: b.live, b.closed⟩
  | release (f : Nat) (xs ys : List Ticket) (rs : List Closed) (r : Closed)
      (loss : r.retired ≤ r.ticket.amount)
      (unique : ∀ prev ∈ rs, prev.receipt ≠ r.receipt) :
      Commit ⟨f, xs ++ r.ticket :: ys, rs⟩
        ⟨f + r.ticket.amount - r.retired, xs ++ ys, r :: rs⟩
  | retryReserve (b : Book) (t : Ticket) (prior : t ∈ b.live) : Commit b b
  | retryRelease (b : Book) (r : Closed) (prior : r ∈ b.closed) : Commit b b

/-- One row per job globally. A closed reservation also permanently
uses its receipt identity, independently of how much cash returned. -/
def Book.unique (b : Book) :=
  (b.live.map Ticket.job ++ b.closed.map (fun r => r.ticket.job)).Nodup ∧
  (b.closed.map Closed.receipt).Nodup

theorem conserved {b c : Book} (h : Commit b c) : c.total = b.total := by
  cases h with
  | reserve => simp [Book.total]; omega
  | release => simp [Book.total, List.sum_append]; omega
  | _ => rfl

theorem unique_commit {b c : Book} (h : Commit b c) (hb : b.unique) : c.unique := by
  cases h with
  | reserve b t unused =>
    refine ⟨List.nodup_cons.mpr ⟨?_, hb.1⟩, hb.2⟩
    change t.job ∉ (b.live.map Ticket.job ++ b.closed.map (fun r => r.ticket.job))
    simp only [List.mem_append, List.mem_map]
    rintro (⟨u,hu,e⟩|⟨r,hr,e⟩)
    · exact unused.1 _ hu e
    · exact unused.2 _ hr e
  | release f xs ys rs r loss uniq =>
    rcases hb with ⟨jobs, receipts⟩
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at jobs
    constructor
    · simp only [List.map_append, List.map_cons, List.append_assoc]
      have perm := List.perm_middle (l₁ := ys.map Ticket.job)
        (l₂ := rs.map fun u => u.ticket.job) (a := r.ticket.job)
      exact (perm.append_left (xs.map Ticket.job)).nodup_iff.mpr jobs
    · refine List.nodup_cons.mpr ⟨?_, receipts⟩
      intro h
      obtain ⟨u, hu, e⟩ := List.mem_map.mp h
      exact uniq u hu e
  | _ => exact hb

/-- A receipt once committed remains available to answer a lost ACK. -/
theorem persists {b c : Book} (h : Commit b c) (r : Closed) (hr : r ∈ b.closed) :
    r ∈ c.closed := by
  cases h with
  | release => exact List.mem_cons_of_mem _ hr
  | _ => exact hr

inductive History (capacity : Nat) : Book → Prop
  | init : History capacity (start capacity)
  | step {b c : Book} : History capacity b → Commit b c → History capacity c

theorem invariant {capacity : Nat} {b : Book} (h : History capacity b) :
    b.total = capacity ∧ b.unique := by
  induction h with
  | init => simp [Book.total, Book.unique, start]
  | step _ h ih => exact ⟨(conserved h).trans ih.1, unique_commit h ih.2⟩

/-- The sponsor allocates one explicit balance per role that may require
cash. The list must cover every positive component of the selected plan. -/
structure Request where
  plan : Plan
  initial : Context
  roles : List Nat

def cost (r : Request) (allocation : Funds) := (r.roles.map allocation).sum

def backed (r : Request) (t : Ticket) :=
  ∃ b ∈ compile r.plan r.initial,
    (∀ i, 0 < b i → i ∈ r.roles) ∧ cost r b ≤ t.amount

theorem run_covered {r : Request} {t : Ticket} (h : backed r t) :
    ∃ b, runs r.plan r.initial b ∧ (∀ i, 0 < b i → i ∈ r.roles) ∧ cost r b ≤ t.amount := by
  obtain ⟨b, hb, hs, hc⟩ := h
  exact ⟨b, (compile_exact ..).mpr ⟨b,hb, fun _ => Nat.le_refl _⟩, hs, hc⟩

/-- Simultaneously feasible paths of separate jobs must be funded
additively. Their roles and exclusive capabilities are separately assigned:
no assumption of atomic cross-job enactment. -/
theorem joint_bound {capacity : Nat} {b : Book} (h : History capacity b)
    (request : Ticket → Request) (allocation : Ticket → Funds)
    (bounded : ∀ t ∈ b.live, cost (request t) (allocation t) ≤ t.amount) :
    b.free + (b.live.map fun t => cost (request t) (allocation t)).sum +
      (b.closed.map Closed.retired).sum ≤ capacity := by
  have aux (l : List Ticket)
      (bound : ∀ t ∈ l, cost (request t) (allocation t) ≤ t.amount) :
      (l.map fun t => cost (request t) (allocation t)).sum ≤ (l.map Ticket.amount).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (bound t (by simp))
        (ih (fun u hu => bound u (List.mem_cons_of_mem _ hu)))
  have e := (invariant h).1
  unfold Book.total at e
  have := aux b.live bounded
  omega

/-- The book alone cannot ensure an amount covers a plan. Given that
check at the consumer, every live reservation admits a strategy and all
the resulting budgets plus retired balances and free cash fit together. -/
theorem all_live {capacity : Nat} {b : Book} (h : History capacity b)
    (request : Ticket → Request) (check : ∀ t ∈ b.live, backed (request t) t) :
    ∃ allocation : Ticket → Funds,
      (∀ t ∈ b.live, runs (request t).plan (request t).initial (allocation t) ∧
         (∀ i, 0 < allocation t i → i ∈ (request t).roles) ∧
         cost (request t) (allocation t) ≤ t.amount) ∧
      b.free + (b.live.map fun t => cost (request t) (allocation t)).sum +
        (b.closed.map Closed.retired).sum ≤ capacity := by
  let funds (t : Ticket) : Funds :=
    if ht : t ∈ b.live then Classical.choose (run_covered (check t ht)) else fun _ => 0
  have spec (t : Ticket) (ht : t ∈ b.live) :
      runs (request t).plan (request t).initial (funds t) ∧
      (∀ i, 0 < funds t i → i ∈ (request t).roles) ∧ cost (request t) (funds t) ≤ t.amount := by
    simp only [funds, dite_eq_left ht]
    exact Classical.choose_spec (run_covered (check t ht))
  exact ⟨funds, spec, joint_bound h request funds fun t ht => (spec t ht).2.2⟩

/-- A positive query of available cash does not reserve anything. Two jobs
starting from copies of a book could each pass locally. This schedule
cannot be committed at a common authority. -/
theorem stale_copy (capacity : Nat) (x y : Ticket)
    (hx : 0 < x.amount) (hy : 0 < y.amount)
    (ax : x.amount ≤ capacity) (ay : y.amount ≤ capacity)
    (over : capacity < x.amount + y.amount) :
    Commit (start capacity) ⟨capacity - x.amount, [x], []⟩ ∧
    Commit (start capacity) ⟨capacity - y.amount, [y], []⟩ ∧
    ∀ f, ¬ History capacity ⟨f, [y, x], []⟩ := by
  refine ⟨Commit.reserve _ _ (by simp [Book.fresh, start]) hx ax,
    Commit.reserve _ _ (by simp [Book.fresh, start]) hy ay, ?_⟩
  intro f h
  have := (invariant h).1
  simp only [Book.total, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at this
  omega

/-- A lost release reply cannot justify returning a second time or
resurrecting a permanently inaccessible portion. -/
theorem closed_bound {capacity : Nat} {b : Book} (h : History capacity b)
    (r : Closed) (already : r ∈ b.closed) :
    Commit b b ∧ ¬ b.fresh r.ticket.job ∧ b.free + r.retired ≤ capacity := by
  refine ⟨Commit.retryRelease _ _ already, fun hf => hf.2 r already rfl, ?_⟩
  have bound (l : List Closed) (mem : r ∈ l) : r.retired ≤ (l.map Closed.retired).sum := by
    induction l with
    | nil => simp at mem
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with e|m
      · subst a
        omega
      · have := ih m
        omega
  have := bound _ already
  have total := (invariant h).1
  unfold Book.total at total
  omega

/-- One role can afford either future. Reserving the maximum is exact for
this adversarial choice, yet two concurrent jobs need both amounts. -/
example :
    let p := sequential 0 [⟨5000,890880,0,0⟩, ⟨5000,890880,1893120,2106000⟩]
    let q := sequential 0 [⟨5000,890880,0,15000⟩, ⟨5000,890880,0,0⟩]
    runs (.every p q) ⟨0,[]⟩ (fun _ => 1903120) ∧
    ∀ f, ¬ History 1903120 ⟨f, [⟨2,2,895880⟩, ⟨1,1,1903120⟩], []⟩ := by
  constructor
  · simp [runs, sequential, affordable, after, Action.allowed]
  · exact (stale_copy 1903120 ⟨1,1,1903120⟩ ⟨2,2,895880⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)).2.2

/-- A plan with a surviving writer can finish. A lost writer with exactly
the same balance cannot, even if we wait for expiry. A different operation
can be authorized by a keeper after that deadline. -/
example :
    let w : Action := { toTurn := ⟨5000,890880,0,0⟩, role := 0, needs := [7],
                        slots := 1, deadline := some 5 }
    let k : Action := { toTurn := ⟨5000,890880,0,15000⟩, role := 1, needs := [8],
                        earliest := 5, slots := 1 }
    let b := fun _ : Nat => 895880
    runs (.act w .done) ⟨3,[7]⟩ b ∧
    ¬runs (.act w .done) ⟨3,[]⟩ b ∧
    ¬runs (.act w .done) ⟨4,[7]⟩ b ∧
    runs (.act k .done) ⟨4,[8]⟩ b := by
  simp [runs, affordable, after, Action.allowed, Action.endAt]

/-- A revealed cut permits a contingent choice; a hidden cut does not.
The initial state holds two alternate capabilities. One disappears in
each outcome. A planner moving choose across every changes feasibility. -/
theorem observable_cut :
    let c := Context.mk 0 [1,2]
    let cash := fun _ : Nat => 0
    let lose := fun x : Nat => ({ toTurn := ⟨0,0,0,0⟩, role := 0, loses := [x] } : Action)
    let use := fun x : Nat => Plan.act
      { toTurn := ⟨0,0,0,0⟩, role := 0, needs := [x], loses := [x] } .done
    let available := Plan.choose (use 1) (use 2)
    let both := fun p => Plan.every (.act (lose 1) p) (.act (lose 2) p)
    runs (both available) c cash ∧ ¬runs (.choose (both (use 1)) (both (use 2))) c cash := by
  simp [runs, affordable, after, Action.allowed, Action.next]

/-- Retiring any positive amount (for example 890880 lamports on a
departed signer) precludes another job using the original full capacity.
The zero-cost replay cannot make those funds usable again. -/
theorem floor_not_reusable (capacity loss : Nat) (positive : 0 < loss)
    (bounded : loss ≤ capacity) (r : Closed) (retired : r.retired = loss)
    (initial : r.ticket.amount = capacity) :
    let released := Book.mk (capacity - loss) [] [r]
    History capacity released ∧
    Commit released released ∧
    ¬ released.fresh r.ticket.job ∧
    ∀ f j k, ¬ History capacity ⟨f, [⟨j,k,capacity⟩], [r]⟩ := by
  intro released
  have h : History capacity released := by
    have h1 := History.step (History.init (capacity := capacity))
      (Commit.reserve (start capacity) r.ticket (by simp [Book.fresh, start])
        (by omega) (by simp [start,initial]))
    simp [start,initial] at h1
    have rel := Commit.release 0 [] [] [] r (by omega) (by simp)
    simp [initial,retired] at rel
    exact History.step h1 rel
  have hc := closed_bound h r (by simp [released])
  refine ⟨h,hc.1,hc.2.1,?_⟩
  intro f j k bad
  have total := (invariant bad).1
  simp only [Book.total, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at total
  omega

end RecoveryRights

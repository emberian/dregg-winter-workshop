import Core
import Native

/-!
Settling one batch of a SolanaSquared vault on L1, by a payer who may stop anywhere.

A vault that asks for a proof, or for the batch's items to be run, takes some two hundred transactions: an account is
made and paid rent for, the work is done in it by calls, and one transaction settles by it and closes it. The payer has one
address for such an account per vault. So a restart finds what was left there: this batch's work, which goes on, or another's,
which is closed for its rent.

The activity signs no promise and chooses no batch. It is given a header and a certificate, and its operations have
no way to make either. A node that takes over from an operator whose lease lapsed runs the same program with its own payer.

`World` is what the program's questions are about, for one payer and one batch: the payer's account, and the vault. Other
payers and later batches move the vault between any two operations. An operation that is not answered may have been carried
out. That the driver's answers are L1's is the driver's to see to (`l1.rs` in solana-squared-node); L1's own rules, that an
address holds one account and that a vault settles a batch only while it is the next, are in `answers`.
-/
namespace Settlement
open Activity

inductive Op where
  /-- The batch is the vault's next: its number, its epoch, the state it starts from; and the vault is not frozen. -/
  | next
  /-- A quorum of the vault's committee signed the header. -/
  | certified
  /-- The key that settles holds the lease, or nobody does. -/
  | due
  /-- There is an account at the payer's address for this vault's work. -/
  | held
  /-- What is in it is this batch's work, as far as that went. -/
  | fits
  /-- Close it. The payer has the rent back. -/
  | clear
  /-- Make and begin it. -/
  | make
  /-- Go on with the work until it is whole. -/
  | work
  /-- Settle, by the work if there is any, whose account the same transaction closes. -/
  | settle
  /-- The vault's last batch is this one. -/
  | ours
  /-- Close the records of deposits that batches have taken in. -/
  | tidy
  deriving DecidableEq, Repr

def Op.name : Op → String
  | .next => "next"
  | .certified => "certified"
  | .due => "due"
  | .held => "held"
  | .fits => "fits"
  | .clear => "clear"
  | .make => "make"
  | .work => "work"
  | .settle => "settle"
  | .ours => "ours"
  | .tidy => "tidy"

abbrev Process := Program Op

/-- The batch is settled whether or not the records go. -/
def tidied : Process := .step .tidy .done .done

/-- Leave no account behind. -/
def dropped (after : Process) : Process := .step .held (.step .clear after .refuse) after

/-- A settlement whose answer was lost looks like a refusal of the next one, and so does one by another payer. -/
def passed : Process := .step .ours (dropped tidied) (dropped .refuse)

/-- For a vault that settles by work done on L1. -/
def worked : Process :=
  let finish : Process := .step .work (.step .settle (dropped tidied) passed) passed
  let fresh : Process := .step .make finish (dropped .refuse)
  let resume : Process := .step .held (.step .fits finish (.step .clear fresh .refuse)) fresh
  .step .next (.step .certified (.step .due resume (dropped .refuse)) (dropped .refuse)) passed

/-- For a vault that takes its committee's word. -/
def vouched : Process :=
  let passed : Process := .step .ours tidied .refuse
  .step .next (.step .certified (.step .due (.step .settle tidied passed) .refuse) .refuse) passed

/-! ## What the operations do -/

inductive Slot where
  | empty
  /-- An earlier batch's, or work that is not a beginning of this one's. -/
  | stale
  | part
  | whole
  deriving DecidableEq, Repr

inductive Vault where
  | next
  /-- This batch is the last it settled. -/
  | ours
  /-- It settled another in its place, or more since. -/
  | other
  deriving DecidableEq, Repr

structure World where
  slot : Slot
  vault : Vault
  deriving DecidableEq, Repr

inductive Kind where
  | vouched | worked
  deriving DecidableEq, Repr

def activity : Kind → Process
  | .vouched => vouched
  | .worked => worked

/-- What others may have made of the world since the last operation. Nobody else signs for the payer's account. -/
def others (w : World) : List World :=
  match w.vault with
  | .next => [w, ⟨w.slot, .ours⟩, ⟨w.slot, .other⟩]
  | .ours => [w, ⟨w.slot, .other⟩]
  | .other => [w]

/-- The answers an operation may have in a world, with the world it leaves. -/
def answers (k : Kind) (w : World) : Op → List (Bool × World)
  | .next => (false, w) :: if w.vault = .next then [(true, w)] else []
  | .certified | .due | .tidy => [(true, w), (false, w)]
  | .held => [(w.slot != .empty, w)]
  | .fits => [(w.slot == .part || w.slot == .whole, w)]
  | .clear => (false, w) :: if w.slot = .empty then [] else [(true, ⟨.empty, w.vault⟩)]
  | .make => (false, w) :: if w.slot = .empty then [(true, ⟨.part, w.vault⟩)] else []
  | .work => match w.slot with
    | .part => [(false, w), (false, ⟨.whole, w.vault⟩), (true, ⟨.whole, w.vault⟩)]
    | .whole => [(false, w), (true, w)]
    | _ => [(false, w)]
  | .settle => (false, w) ::
      if w.vault = .next ∧ (k = .vouched ∨ w.slot = .whole) then [(true, ⟨if k = .worked then .empty else w.slot, .ours⟩)] else []
  | .ours => [(w.vault == .ours, w)]

/-- What this attempt was told so far. A restart begins with nothing. -/
structure Told where
  certified : Bool := false
  due : Bool := false
  /-- The vault settled this batch. -/
  landed : Bool := false
  /-- L1 would not close the account. -/
  stuck : Bool := false
  deriving DecidableEq, Repr

def Told.hear (t : Told) : Op → Bool → Told
  | .certified, true => { t with certified := true }
  | .due, true => { t with due := true }
  | .settle, true | .ours, true => { t with landed := true }
  | .clear, false => { t with stuck := true }
  | _, _ => t

/-- An operation as it was carried out, answered or not. -/
structure Event where
  told : Told
  before : World
  op : Op
  ok : Bool

structure State where
  world : World
  told : Told
  log : List Event

def State.enter (w : World) : State := ⟨w, {}, []⟩

/-- `s` after `op` was carried out in `u` with this answer, leaving `w`. -/
def State.after (s : State) (op : Op) (u : World) (b : Bool) (w : World) : State :=
  ⟨w, s.told.hear op b, s.log ++ [⟨s.told, u, op, b⟩]⟩

/-- A call that is not answered was made or was not. -/
def host (k : Kind) (s : State) (op : Op) : Option Bool → State → Prop
  | some b, t => ∃ u ∈ others s.world, ∃ w, (b, w) ∈ answers k u op ∧ t = s.after op u b w
  | none, t => ∃ u ∈ others s.world, t = { s with world := u } ∨
      ∃ b w, (b, w) ∈ answers k u op ∧ t = s.after op u b w

/-! ## The check -/

/-- When an operation may be sent. This is of the sending: a refused one counts too. -/
def allowed (k : Kind) (told : Told) (w : World) : Op → Bool
  | .settle => told.certified && told.due && (k == .vouched || w.slot == .whole)
  | .make => told.certified && told.due && w.slot == .empty
  | .work => told.certified && told.due && (w.slot == .part || w.slot == .whole)
  | .clear => w.slot != .empty
  | _ => true

/-- How an attempt may end, once it ends: no account is left unless L1 kept it, and `done` is of a settled batch. -/
def ended (k : Kind) (accepted : Bool) (told : Told) (w : World) : Bool :=
  (k == .vouched || w.slot == .empty || (told.stuck && !accepted)) &&
    (!accepted || (told.landed && w.vault != .next))

/-- Follow a program through every answer and everything others may do. -/
def check (k : Kind) (may : Told → World → Op → Bool) : Process → Told → World → Bool
  | .done, t, w => ended k true t w
  | .refuse, t, w => ended k false t w
  | .step op y n, t, w => (others w).all fun u => may t u op && (answers k u op).all fun a =>
      if a.1 then check k may y (t.hear op true) a.2 else check k may n (t.hear op false) a.2

theorem checked (k : Kind) (w : World) : check k (allowed k) (activity k) {} w = true := by
  rcases w with ⟨s, v⟩
  cases k <;> cases s <;> cases v <;> decide +kernel

private theorem check_sound {k may} {p : Process} {s u : State} {trace stop}
    (run : Attempts (host k) p s trace stop u) (ok : check k may p s.told s.world = true) :
    (∃ new, u.log = s.log ++ new ∧ ∀ e ∈ new, may e.told e.before e.op = true) ∧
    ∀ b, stop = .completed b → ended k b u.told u.world = true := by
  induction run with
  | done => exact ⟨⟨[], by simp, by simp⟩, fun b h => by cases h; exact ok⟩
  | refuse => exact ⟨⟨[], by simp, by simp⟩, fun b h => by cases h; exact ok⟩
  | interrupt act =>
    refine ⟨?_, by simp⟩
    obtain ⟨v, near, rfl | ⟨b, w, _, rfl⟩⟩ := act
    · exact ⟨[], by simp, by simp⟩
    · simp only [check, List.all_eq_true, Bool.and_eq_true] at ok
      exact ⟨[_], rfl, by simpa using (ok v near).1⟩
  | @answer _ _ b _ _ _ _ _ _ act _ ih =>
    obtain ⟨v, near, w, reply, rfl⟩ := act
    simp only [check, List.all_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨new, eq, good⟩, fin⟩ := ih (by cases b <;> simpa [State.after] using (ok v near).2 _ reply)
    refine ⟨⟨_ :: new, by rw [eq, State.after, List.append_assoc]; rfl, ?_⟩, fin⟩
    simpa using ⟨(ok v near).1, good⟩

/-! ## One attempt -/

/-- An attempt by the functions that are printed as Rust (`Native.link`), wherever it stopped. -/
def Attempt (k : Kind) (w : World) (stop : Stop Op) (u : State) : Prop :=
  let code := compile (activity k)
  ∃ trace, Native.link (host k) code.rows code.rows.length code.entry (.enter w) trace stop u

private theorem Attempt.source {k w stop u} (h : Attempt k w stop u) :
    ∃ trace, Attempts (host k) (activity k) (.enter w) trace stop u := by
  simpa only [Attempt, Native.native_correct] using h

/-- Every operation of an attempt was sent when it may be. In particular a settlement is sent, answered or not, only for a header
whose quorum was checked in this attempt, by a key that may settle it, and with whole work to show if the vault asks for it; and an account is
only made where there is none. -/
theorem sent_when_allowed {k w stop u} (h : Attempt k w stop u) :
    ∀ e ∈ u.log, allowed k e.told e.before e.op = true := by
  obtain ⟨_, run⟩ := h.source
  obtain ⟨⟨new, eq, good⟩, _⟩ := check_sound run (checked k w)
  simpa [eq, State.enter] using good

/-- An attempt that comes to an end leaves no account, whatever was there when it began, unless L1 refused to close it; and one that
says the batch is settled is right. -/
theorem ends_clean {k w b u} (h : Attempt k w (.completed b) u) : ended k b u.told u.world = true := by
  obtain ⟨_, run⟩ := h.source
  exact (check_sound run (checked k w)).2 b rfl

/-- One that finds its own work goes on with it: no account is made again. -/
theorem work_is_kept {v s stop u} (own : s = .part ∨ s = .whole) (h : Attempt .worked ⟨s, v⟩ stop u) :
    ∀ e ∈ u.log, e.op ≠ .make := by
  obtain ⟨_, run⟩ := h.source
  have ok : check .worked (fun _ _ op => op != .make) worked {} ⟨s, v⟩ = true := by
    rcases own with rfl | rfl <;> cases v <;> decide +kernel
  obtain ⟨⟨new, eq, good⟩, _⟩ := check_sound run ok
  simpa [eq, State.enter] using good

/-! ## Any number of attempts, and of batches -/

/-- What was left for one batch is stale for the next. -/
def World.following (w : World) : World := ⟨if w.slot = .empty then .empty else .stale, .next⟩

/-- Attempts of one payer, one after another, each stopped anywhere, over `n` batches after the first. -/
inductive History (k : Kind) : World → Nat → List Event → World → Prop where
  | rest {w} : History k w 0 [] w
  | attempt {w stop u n log z} (now : Attempt k w stop u) (later : History k u.world n log z) :
      History k w n (u.log ++ log) z
  | batch {w n log z} (over : w.vault ≠ .next) (later : History k w.following n log z) :
      History k w (n + 1) log z

def made (e : Event) : Bool := e.op == .make && e.ok
/-- The account was closed, by itself or with the settlement by it. -/
def cleared (k : Kind) (e : Event) : Bool := (e.op == .clear || (e.op == .settle && k == .worked)) && e.ok
def landed (e : Event) : Bool := e.op == .settle && e.ok

def World.rent (w : World) : Nat := if w.slot = .empty then 0 else 1
def World.waits (w : World) : Nat := if w.vault = .next then 1 else 0

private theorem others_keep : ∀ w, ∀ u ∈ others w, u.rent = w.rent ∧ u.waits ≤ w.waits := by
  rintro ⟨s, v⟩; cases s <;> cases v <;> decide

private theorem answers_count (k : Kind) : ∀ (w : World) (op : Op), ∀ a ∈ answers k w op,
    (made ⟨{}, w, op, a.1⟩).toNat + w.rent = (cleared k ⟨{}, w, op, a.1⟩).toNat + a.2.rent ∧
    (landed ⟨{}, w, op, a.1⟩).toNat + a.2.waits ≤ w.waits := by
  rintro ⟨s, v⟩ op
  cases k <;> cases s <;> cases v <;> cases op <;> decide

private def Counts (k : Kind) (w : World) (log : List Event) (u : World) (n : Nat) : Prop :=
  log.countP made + w.rent = log.countP (cleared k) + u.rent ∧ log.countP landed + u.waits ≤ n + w.waits

private theorem attempts_count {k} {p : Process} {s u : State} {trace stop}
    (run : Attempts (host k) p s trace stop u) :
    ∃ new, u.log = s.log ++ new ∧ Counts k s.world new u.world 0 := by
  have one {s : State} {v op b w} (near : v ∈ others s.world) (reply : (b, w) ∈ answers k v op) :
      Counts k s.world [⟨s.told, v, op, b⟩] w 0 := by
    have a := answers_count k v op _ reply
    change (made ⟨s.told, v, op, b⟩).toNat + _ = (cleared k ⟨s.told, v, op, b⟩).toNat + _ ∧
      (landed ⟨s.told, v, op, b⟩).toNat + _ ≤ _ at a
    have o := others_keep _ _ near
    simp only [Counts, List.countP_cons, List.countP_nil, Nat.zero_add]
    simp only [Bool.toNat, cond_eq_ite] at a
    omega
  induction run with
  | done | refuse => exact ⟨[], by simp, by simp [Counts]⟩
  | interrupt act =>
    obtain ⟨v, near, rfl | ⟨b, w, reply, rfl⟩⟩ := act
    · have o := others_keep _ _ near
      exact ⟨[], by simp, by simp only [Counts, List.countP_nil]; omega⟩
    · exact ⟨_, rfl, one near reply⟩
  | answer act _ ih =>
    obtain ⟨v, near, w, reply, rfl⟩ := act
    obtain ⟨new, eq, tail⟩ := ih
    refine ⟨_ :: new, by rw [eq, State.after, List.append_assoc]; rfl, ?_⟩
    have head := one near reply
    simp only [Counts, State.after, List.countP_cons, List.countP_nil] at head tail ⊢
    omega

private theorem history_counts {k w n log z} (h : History k w n log z) : Counts k w log z n := by
  induction h with
  | rest => simp [Counts]
  | attempt now _ ih =>
    obtain ⟨_, run⟩ := now.source
    obtain ⟨new, eq, c⟩ := attempts_count run
    simp only [State.enter, List.nil_append] at eq c
    simp only [Counts, eq, List.countP_append] at c ih ⊢
    omega
  | @batch w _ _ _ over _ ih =>
    have same : w.following.rent = w.rent := by
      cases w with | mk s v => cases s <;> rfl
    have : w.following.waits = 1 := rfl
    simp only [Counts, same, this] at ih ⊢
    omega

/-- However often a payer stops and over however many batches, it is out the rent of one account at most: every other one it made is
closed. -/
theorem one_account {k w n log z} (h : History k w n log z) :
    log.countP made + w.rent = log.countP (cleared k) + z.rent ∧ z.rent ≤ 1 :=
  ⟨(history_counts h).1, by unfold World.rent; split <;> omega⟩

/-- It settles no batch twice. -/
theorem settled_once {k w n log z} (h : History k w n log z) : log.countP landed ≤ n + w.waits := by
  have := (history_counts h).2
  omega

theorem history_allowed {k w n log z} (h : History k w n log z) :
    ∀ e ∈ log, allowed k e.told e.before e.op = true := by
  induction h with
  | rest => simp
  | attempt now _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with l | r
    · exact sent_when_allowed now e l
    · exact ih e r
  | batch _ _ ih => exact ih

/-- What this payer does to the vault is among the things `others` lets another payer expect. So the theorems hold for each of any
number of payers at once: an operator, and whoever takes over from it. -/
theorem one_of_others (k : Kind) : ∀ (w : World) (op : Op), ∀ a ∈ answers k w op,
    ∃ u ∈ others w, u.vault = a.2.vault := by
  rintro ⟨s, v⟩ op
  cases k <;> cases s <;> cases v <;> cases op <;> decide

/-! ## A restart gets there

A program that always gives up would meet everything above. When L1 answers and nobody else moves the vault, one attempt ends with
the batch settled and the rent back, whatever the ones before it left. -/

/-- L1 when it takes everything that it can. -/
def willing (k : Kind) (w : World) (op : Op) : Bool × World :=
  ((answers k w op).find? (·.1)).getD (false, w)

theorem willing_answers (k : Kind) (w : World) (op : Op) : willing k w op ∈ answers k w op := by
  rcases w with ⟨s, v⟩
  cases k <;> cases s <;> cases v <;> cases op <;> decide

theorem restart_settles (k : Kind) (s : Slot) :
    ∃ trace, exec (willing k) (compile (activity k)) ⟨s, .next⟩ =
      some (trace, true, ⟨if k = .worked then .empty else s, .ours⟩) := by
  rw [compile_correct]
  cases k <;> cases s <;> exact ⟨_, rfl⟩

/-- The same after a settlement whose answer was lost. -/
theorem restart_finds (k : Kind) (s : Slot) :
    ∃ trace, exec (willing k) (compile (activity k)) ⟨s, .ours⟩ =
      some (trace, true, ⟨if k = .worked then .empty else s, .ours⟩) := by
  rw [compile_correct]
  cases k <;> cases s <;> exact ⟨_, rfl⟩

/-! ## Programs the check turns down -/

/-- Going on without looking whether the account is this batch's. -/
example : check .worked (allowed .worked)
    (.step .certified (.step .due (.step .held (.step .work .refuse .refuse) .refuse) .refuse) .refuse) {}
    ⟨.stale, .next⟩ = false := by decide

/-- Making the account without looking at the address, as after a restart that forgot it. -/
example : check .worked (allowed .worked)
    (.step .certified (.step .due (.step .make (dropped .refuse) (dropped .refuse)) .refuse) .refuse) {}
    ⟨.part, .next⟩ = false := by decide

/-- Ending at a refused settlement without closing the account. -/
example : check .worked (allowed .worked)
    (.step .certified (.step .due (.step .settle .done .refuse) .refuse) .refuse) {}
    ⟨.whole, .next⟩ = false := by decide

end Settlement

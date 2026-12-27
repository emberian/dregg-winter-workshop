import Core
import Native

/-!
Settling one batch of a SolanaSquared vault on L1, by a payer who may stop anywhere.

Clean custody uses the separate `Clean.driver` at the end of this module. Its upload and verifier
accounts have independent refunds. Direct proof checks use one work account.

A producer with a certified proof can run `prepare` while the preceding settlement travels.
It leaves a complete check, never tells flows (which would bind the current cursor), and
never settles. The ordinary `kept` attempt must read the vault and check the certificate and slot
again. One account here counts the batch proof only. The separate claims and private verifier
accounts are internal to make/work, and have their own rent.

A payer uses one address per vault for checking proofs. After a restart the
payer can resume an interrupted check or close a stale account to recover its rent.

A payer who settles batch after batch keeps the account (`kept`): the next batch's proof is written over the last one's, by the transactions that
bring it, and no block is waited for that has an account made. One who settles a single batch, for somebody who is gone, has the rent back with it (`worked`).

A block has the last of the work a second before anybody hears of it. So the settlement goes out behind the work, while that is
still landing (`rush`). L1 refuses one that comes before the work is whole, and it is sent once more when the work is seen to be: that
costs a transaction's fee, once an attempt at most (`early_once`).

The activity signs no promise and chooses no batch. It is given a header and a certificate, and its operations have
no way to make either. A node that takes over from an operator whose lease lapsed runs the same program with its own payer.

`World` is what the program's questions are about, for one payer and one batch: the payer's account, and the vault. Other
payers and later batches move the vault between any two operations. An operation that is not answered may have been carried
out. That the driver's answers are L1's is the driver's to see to (`l1.rs` in solana-squared-runtime); L1's own rules, that an
address holds one account and that a vault settles a batch only while it is the next, are in `answers`.
-/
namespace Settlement
open Activity

inductive Op where
  /-- The vault is still behind this batch, live, in the right epoch and on the observed prefix. -/
  | ahead
  /-- The batch is the vault's next: its number, its epoch, the state it starts from; and the vault is not frozen. -/
  | next
  /-- A quorum of the vault's committee signed the header. -/
  | certified
  /-- The header’s slot has begun. -/
  | due
  /-- There is an account at the payer's address for this vault's work. -/
  | held
  /-- What is in it is this batch's work, as far as that went, or this batch's can be begun in it. -/
  | fits
  /-- Close it. The payer has the rent back. -/
  | clear
  /-- Make and begin it. -/
  | make
  /-- Send all that the work lacks, and wait for a block to have so much of it that the rest will be there before what is sent next. -/
  | rush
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
  | .ahead => "ahead"
  | .next => "next"
  | .certified => "certified"
  | .due => "due"
  | .held => "held"
  | .fits => "fits"
  | .clear => "clear"
  | .make => "make"
  | .rush => "rush"
  | .work => "work"
  | .settle => "settle"
  | .ours => "ours"
  | .tidy => "tidy"

abbrev Process := Program Op

/-- The batch is settled whether or not the records go. -/
def tidied : Process := .step .tidy .done .done

/-- Leave no account behind. -/
def dropped (after : Process) : Process := .step .held (.step .clear after .refuse) after

/-- Both attempts read the same durable account and can reuse it. -/
def resumeWith (finish failed : Process) : Process :=
  let fresh : Process := .step .make finish failed
  .step .held (.step .fits finish (.step .clear fresh .refuse)) fresh

/-- Failure leaves any partial work for the ordinary attempt. No rush or flow transaction here. -/
def prepare : Process :=
  let resume := resumeWith (.step .work .done .refuse) .refuse
  .step .ahead (.step .certified (.step .due resume .refuse) .refuse) .refuse

/-- For a vault that settles by work done on L1, and a payer who ends with `after` when the batch is settled. A settlement whose answer was lost looks like a
refusal of the next one, and so does one by another payer. -/
def byWork (after : Process) : Process :=
  let passed : Process := .step .ours after (dropped .refuse)
  let seen : Process := .step .work (.step .settle after passed) passed
  let finish : Process := .step .rush (.step .settle after seen) seen
  let resume := resumeWith finish (dropped .refuse)
  .step .next (.step .certified (.step .due resume (dropped .refuse)) (dropped .refuse)) passed

/-- By a payer who settles this batch and no other. -/
def worked : Process := byWork (dropped tidied)

/-- By one who settles the next one as well, in the same account. -/
def kept : Process := byWork tidied

/-! ## What the operations do -/

inductive Slot where
  | empty
  /-- An earlier batch's, or work that is not a beginning of this one's. -/
  | stale
  | part
  | whole
  deriving DecidableEq, Repr

inductive Vault where
  | behind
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
  | worked | kept
  deriving DecidableEq, Repr

def activity : Kind → Process
  | .worked => worked
  | .kept => kept

/-- What the payer's transactions that were sent and not waited for may still make of its account. Nobody else signs for it. -/
def landing (k : Kind) : Slot → List Slot
  | .part => [.part, .whole]
  | .stale => if k = .kept then [.stale, .part, .whole] else [.stale]
  | s => [s]

/-- What the world may have become since the last operation: by others, who move the vault, and by what is on its way. -/
def others (k : Kind) (w : World) : List World :=
  (landing k w.slot).flatMap fun s => match w.vault with
    | .behind => [⟨s, .behind⟩, ⟨s, .next⟩, ⟨s, .ours⟩, ⟨s, .other⟩]
    | .next => [⟨s, .next⟩, ⟨s, .ours⟩, ⟨s, .other⟩]
    | .ours => [⟨s, .ours⟩, ⟨s, .other⟩]
    | .other => [⟨s, .other⟩]

/-- The answers an operation may have in a world, with the world it leaves. -/
def answers (k : Kind) (w : World) : Op → List (Bool × World)
  | .ahead => (false, w) :: if w.vault = .behind then [(true, w)] else []
  | .next => (false, w) :: if w.vault = .next then [(true, w)] else []
  | .certified | .due | .tidy => [(true, w), (false, w)]
  | .held => [(w.slot != .empty, w)]
  | .fits => (w.slot == .part || w.slot == .whole, w) :: if k = .kept ∧ w.slot = .stale then [(true, w)] else []
  | .clear => (false, w) :: if w.slot = .empty then [] else [(true, ⟨.empty, w.vault⟩)]
  | .make => (false, w) :: if w.slot = .empty then [(true, ⟨.part, w.vault⟩)] else []
  | .rush => (landing k w.slot).flatMap fun s =>
      (false, ⟨s, w.vault⟩) :: if s = .part ∨ s = .whole then [(true, ⟨s, w.vault⟩)] else []
  | .work => (landing k w.slot).flatMap fun s =>
      (false, ⟨s, w.vault⟩) :: if s = .whole then [(true, ⟨s, w.vault⟩)] else []
  | .settle => (false, w) ::
      if w.vault = .next ∧ w.slot = .whole then [(true, ⟨if k = .worked then .empty else w.slot, .ours⟩)] else []
  | .ours => [(w.vault == .ours, w)]

/-- What this attempt was told so far. A restart begins with nothing. -/
structure Told where
  current : Bool := false
  certified : Bool := false
  due : Bool := false
  /-- The vault settled this batch. -/
  landed : Bool := false
  /-- L1 would not close the account. -/
  stuck : Bool := false
  deriving DecidableEq, Repr

def Told.hear (t : Told) : Op → Bool → Told
  | .next, true => { t with current := true }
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
  | some b, t => ∃ u ∈ others k s.world, ∃ w, (b, w) ∈ answers k u op ∧ t = s.after op u b w
  | none, t => ∃ u ∈ others k s.world, t = { s with world := u } ∨
      ∃ b w, (b, w) ∈ answers k u op ∧ t = s.after op u b w

/-! ## The check -/

/-- When an operation may be sent. This is of the sending: a refused one counts too. -/
def allowed (k : Kind) (told : Told) (w : World) : Op → Bool
  | .settle => told.current && told.certified && told.due && (w.slot == .part || w.slot == .whole)
  | .make => told.certified && told.due && w.slot == .empty
  | .rush | .work => told.certified && told.due && (w.slot == .part || w.slot == .whole || (k == .kept && w.slot == .stale))
  | .clear => w.slot != .empty
  | _ => true

/-- How an attempt may end, once it ends: no account is left unless L1 kept it, or the next batch is to have it; and `done` is of a settled batch. -/
def ended (k : Kind) (accepted : Bool) (told : Told) (w : World) : Bool :=
  (w.slot == .empty || (told.stuck && !accepted) || (k == .kept && accepted)) &&
    (!accepted || (told.landed && w.vault != .next))

/-- Follow a program through every answer and everything others may do. -/
def checkWith (post : Bool → Told → World → Bool) (k : Kind) (may : Told → World → Op → Bool) : Process → Told → World → Bool
  | .done, t, w => post true t w
  | .refuse, t, w => post false t w
  | .step op y n, t, w => (others k w).all fun u => may t u op && (answers k u op).all fun a =>
      if a.1 then checkWith post k may y (t.hear op true) a.2 else checkWith post k may n (t.hear op false) a.2

abbrev check (k : Kind) := checkWith (ended k) k

theorem checked (k : Kind) (w : World) : check k (allowed k) (activity k) {} w = true := by
  rcases w with ⟨s, v⟩
  cases k <;> cases s <;> cases v <;> decide +kernel

private theorem check_sound {post k may} {p : Process} {s u : State} {trace stop}
    (run : Attempts (host k) p s trace stop u) (ok : checkWith post k may p s.told s.world = true) :
    (∃ new, u.log = s.log ++ new ∧ ∀ e ∈ new, may e.told e.before e.op = true) ∧
    ∀ b, stop = .completed b → post b u.told u.world = true := by
  induction run with
  | done => exact ⟨⟨[], by simp, by simp⟩, fun b h => by cases h; exact ok⟩
  | refuse => exact ⟨⟨[], by simp, by simp⟩, fun b h => by cases h; exact ok⟩
  | interrupt act =>
    refine ⟨?_, by simp⟩
    obtain ⟨v, near, rfl | ⟨b, w, _, rfl⟩⟩ := act
    · exact ⟨[], by simp, by simp⟩
    · simp only [checkWith, List.all_eq_true, Bool.and_eq_true] at ok
      exact ⟨[_], rfl, by simpa using (ok v near).1⟩
  | @answer _ _ b _ _ _ _ _ _ act _ ih =>
    obtain ⟨v, near, w, reply, rfl⟩ := act
    simp only [checkWith, List.all_eq_true, Bool.and_eq_true] at ok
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
whose quorum was checked in this attempt, by a key that may settle it, and with work of this batch on L1 if the vault asks for it; and an account is
only made where there is none. -/
theorem sent_when_allowed {k w stop u} (h : Attempt k w stop u) :
    ∀ e ∈ u.log, allowed k e.told e.before e.op = true := by
  obtain ⟨_, run⟩ := h.source
  obtain ⟨⟨new, eq, good⟩, _⟩ := check_sound run (checked k w)
  simpa [eq, State.enter] using good

/-- An attempt that comes to an end leaves no account, whatever was there when it began, unless L1 refused to close it, or the batch is settled and the payer
keeps the account for the next; and one that says the batch is settled is right. -/
theorem ends_clean {k w b u} (h : Attempt k w (.completed b) u) : ended k b u.told u.world = true := by
  obtain ⟨_, run⟩ := h.source
  exact (check_sound run (checked k w)).2 b rfl

/-- One that finds its own work goes on with it: no account is made again. -/
theorem work_is_kept {k v s stop u} (own : s = .part ∨ s = .whole) (h : Attempt k ⟨s, v⟩ stop u) :
    ∀ e ∈ u.log, e.op ≠ .make := by
  obtain ⟨_, run⟩ := h.source
  have ok : check k (fun _ _ op => op != .make) (activity k) {} ⟨s, v⟩ = true := by
    cases k <;> rcases own with rfl | rfl <;> cases v <;> decide +kernel
  obtain ⟨⟨new, eq, good⟩, _⟩ := check_sound run ok
  simpa [eq, State.enter] using good

/-- The most times that a run of a program sends `op`. -/
def most (op : Op) : Process → Nat
  | .step o y n => (if o = op then 1 else 0) + max (most op y) (most op n)
  | _ => 0

private theorem most_sound {k op} {p : Process} {s u : State} {trace stop} (run : Attempts (host k) p s trace stop u) :
    u.log.countP (·.op == op) ≤ s.log.countP (·.op == op) + most op p := by
  induction run with
  | done | refuse => exact Nat.le_add_right _ _
  | @interrupt _ o _ _ _ act =>
    obtain ⟨v, _, rfl | ⟨b, w, _, rfl⟩⟩ := act
    · exact Nat.le_add_right _ _
    · simp only [State.after, List.countP_append, List.countP_cons, List.countP_nil, most, beq_iff_eq]
      omega
  | @answer _ o b _ _ _ _ _ _ act _ ih =>
    obtain ⟨v, _, w, _, rfl⟩ := act
    simp only [State.after, List.countP_append, List.countP_cons, List.countP_nil, most, beq_iff_eq] at ih ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at ih <;> omega

/-- A settlement that came before the work was whole is sent once more, and no attempt sends a third: what speed costs is one transaction's fee. -/
theorem early_once {k w stop u} (h : Attempt k w stop u) : u.log.countP (·.op == .settle) ≤ 2 := by
  obtain ⟨_, run⟩ := h.source
  have bound : most .settle (activity k) ≤ 2 := by cases k <;> decide +kernel
  have := most_sound (op := .settle) run
  simp only [State.enter, List.countP_nil] at this
  omega

/-- The actual preparatory entry point, including interruption and a lost reply. -/
def Preparation (w : World) (stop : Stop Op) (u : State) : Prop :=
  let code := compile prepare
  ∃ trace, Native.link (host .kept) code.rows code.rows.length code.entry (.enter w) trace stop u

private theorem Preparation.source {w stop u} (h : Preparation w stop u) :
    ∃ trace, Attempts (host .kept) prepare (.enter w) trace stop u := by
  simpa only [Preparation, Native.native_correct] using h

/-- Even when another producer moves the vault during the check, preparation sends
no settlement and records no success on the vault. A positive reply means the work is whole. -/
theorem prepare_only {w stop u} (h : Preparation w stop u) :
    (∀ e ∈ u.log, allowed .kept e.told e.before e.op = true ∧ e.op ≠ .settle ∧ e.op ≠ .rush) ∧
    (stop = .completed true → u.world.slot = .whole ∧ u.told.landed = false) := by
  obtain ⟨_, run⟩ := h.source
  have ok : checkWith (fun b t v => !b || (v.slot == .whole && !t.landed)) .kept
      (fun t v op => allowed .kept t v op && op != .settle && op != .rush) prepare {} w = true := by
    rcases w with ⟨s, v⟩
    cases s <;> cases v <;> decide +kernel
  obtain ⟨⟨new, eq, good⟩, fin⟩ := check_sound run ok
  refine ⟨?_, fun done => by simpa using fin true done⟩
  simpa [eq, State.enter, and_assoc] using good

/-! ## Any number of attempts, and of batches -/

/-- What was left for one batch is stale for the next. -/
def World.following (w : World) : World := ⟨if w.slot = .empty then .empty else .stale, .next⟩

/-- Attempts of one payer, one after another, each stopped anywhere, over `n` batches after the first. -/
inductive History (k : Kind) : World → Nat → List Event → World → Prop where
  | rest {w} : History k w 0 [] w
  | attempt {w stop u n log z} (now : Attempt k w stop u) (later : History k u.world n log z) :
      History k w n (u.log ++ log) z
  | prepare {w stop u n log z} (kept : k = .kept) (now : Preparation w stop u) (later : History k u.world n log z) :
      History k w n (u.log ++ log) z
  | advance {w v n log z} (move : v ∈ others k w) (later : History k v n log z) : History k w n log z
  | batch {w n log z} (over : w.vault = .ours ∨ w.vault = .other) (later : History k w.following n log z) :
      History k w (n + 1) log z

def made (e : Event) : Bool := e.op == .make && e.ok
/-- The account was closed, by itself or with the settlement by it. -/
def cleared (k : Kind) (e : Event) : Bool := (e.op == .clear || (e.op == .settle && k == .worked)) && e.ok
def landed (e : Event) : Bool := e.op == .settle && e.ok

def World.rent (w : World) : Nat := if w.slot = .empty then 0 else 1
def World.waits (w : World) : Nat := if w.vault = .next ∨ w.vault = .behind then 1 else 0

private theorem others_keep : ∀ k w, ∀ u ∈ others k w, u.rent = w.rent ∧ u.waits ≤ w.waits := by
  rintro k ⟨s, v⟩; cases k <;> cases s <;> cases v <;> decide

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
  have one {s : State} {v op b w} (near : v ∈ others k s.world) (reply : (b, w) ∈ answers k v op) :
      Counts k s.world [⟨s.told, v, op, b⟩] w 0 := by
    have a := answers_count k v op _ reply
    change (made ⟨s.told, v, op, b⟩).toNat + _ = (cleared k ⟨s.told, v, op, b⟩).toNat + _ ∧
      (landed ⟨s.told, v, op, b⟩).toNat + _ ≤ _ at a
    have o := others_keep _ _ _ near
    simp only [Counts, List.countP_cons, List.countP_nil, Nat.zero_add]
    simp only [Bool.toNat, cond_eq_ite] at a
    omega
  induction run with
  | done | refuse => exact ⟨[], by simp, by simp [Counts]⟩
  | interrupt act =>
    obtain ⟨v, near, rfl | ⟨b, w, reply, rfl⟩⟩ := act
    · have o := others_keep _ _ _ near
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
  | prepare kept now _ ih =>
    subst k
    obtain ⟨_, run⟩ := now.source
    obtain ⟨new, eq, c⟩ := attempts_count run
    simp only [State.enter, List.nil_append] at eq c
    simp only [Counts, eq, List.countP_append] at c ih ⊢
    omega
  | advance move _ ih =>
    have h := others_keep _ _ _ move
    unfold Counts at ih ⊢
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
  | prepare kept now _ ih =>
    subst k
    intro e mem
    rcases List.mem_append.mp mem with l | r
    · exact ((prepare_only now).1 e l).1
    · exact ih e r
  | advance _ _ ih => exact ih
  | batch _ _ ih => exact ih

/-- What this payer does to the vault is among the things `others` lets another payer expect. So the theorems hold for each of any
number of payers at once: an operator, and whoever takes over from it. -/
theorem one_of_others (k : Kind) : ∀ (w : World) (op : Op), ∀ a ∈ answers k w op,
    ∃ u ∈ others k w, u.vault = a.2.vault := by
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
      some (trace, true, ⟨match k with | .worked => .empty | .kept => .whole, .ours⟩) := by
  rw [compile_correct]
  cases k <;> cases s <;> exact ⟨_, rfl⟩

/-- An executable run lifts to the native host, preserving its complete
transcript, answer and final world. Each host step can additionally
record events invisible to the executable. -/
private theorem lift_exec {A S W : Type} [DecidableEq A] (view : S → W)
    (reply : W → A → Bool × W) (respond : Native.Host A S)
    (step : ∀ s o, ∃ t, respond s o (some (reply (view s) o).1) t ∧ view t = (reply (view s) o).2)
    (p : Program A) (s : S) {trace ok w}
    (h : exec reply (compile p) (view s) = some (trace, ok, w)) :
    ∃ t, Native.link respond (compile p).rows (compile p).rows.length (compile p).entry s trace
      (.completed ok) t ∧ view t = w := by
  rw [Native.native_correct]
  rw [compile_correct, Option.some.injEq] at h
  induction p generalizing s trace with
  | done => cases h; exact ⟨s, .done, rfl⟩
  | refuse => cases h; exact ⟨s, .refuse, rfl⟩
  | step o y n yes no =>
    obtain ⟨v, act, eq⟩ := step s o
    rcases e : reply (view s) o with ⟨b, u⟩
    rw [e] at act eq
    let q := if b then y else n
    have ih : ∀ a t, run reply q (view a) = (t, ok, w) →
        ∃ z, Attempts respond q a t (.completed ok) z ∧ view z = w := by
      cases b
      · exact no
      · exact yes
    have tail : ∃ t, trace = (o, b) :: t ∧ run reply q (view v) = (t, ok, w) := by
      rw [eq]
      simp only [run, e] at h
      change ((o, b) :: (if b then run reply y u else run reply n u).1,
        (if b then run reply y u else run reply n u).2) = (trace, ok, w) at h
      rw [← apply_ite (fun a => run reply a u)] at h
      rcases a : run reply q u with ⟨t, out, final⟩
      change ((o, b) :: (run reply q u).1, (run reply q u).2) = (trace, ok, w) at h
      rw [a] at h
      cases h
      exact ⟨t, rfl, rfl⟩
    obtain ⟨t, rfl, rest⟩ := tail
    obtain ⟨z, next, fin⟩ := ih v t rest
    exact ⟨z, .answer (b := b) act next, fin⟩

/-- For either proof account policy, the successful restart is a native
attempt to which the authorization and rent theorems apply. -/
theorem native_restart (k : Kind) (s : Slot) :
    ∃ t, Attempt k ⟨s, .next⟩ (.completed true) t ∧
      t.world = ⟨match k with | .worked => .empty | .kept => .whole, .ours⟩ := by
  obtain ⟨trace, h⟩ := restart_settles k s
  obtain ⟨t, run, endAt⟩ := lift_exec State.world (willing k) (host k) (by
    intro v o
    have same : v.world ∈ others k v.world := by
      generalize v.world = w
      rcases w with ⟨a, b⟩
      cases k <;> cases a <;> cases b <;> decide
    exact ⟨v.after o v.world (willing k v.world o).1 (willing k v.world o).2,
      ⟨v.world, same, _, willing_answers k v.world o, rfl⟩, rfl⟩)
    (activity k) (.enter ⟨s, .next⟩) h
  exact ⟨t, ⟨trace, run⟩, endAt⟩

/-- A real native trace from every initial slot. Someone else advances the
predecessor, and a new attempt with no remembered answers can use the prepared account. -/
theorem prepare_then_restart (s : Slot) :
    ∃ p t, Preparation ⟨s, .behind⟩ (.completed true) p ∧ p.world = ⟨.whole, .behind⟩ ∧
      Attempt .kept ⟨.whole, .next⟩ (.completed true) t ∧ t.world = ⟨.whole, .ours⟩ ∧
      History .kept ⟨s, .behind⟩ 0 (p.log ++ t.log) t.world := by
  have ready : ∃ tr, exec (willing .kept) (compile prepare) ⟨s, .behind⟩ =
      some (tr, true, ⟨.whole, .behind⟩) := by
    rw [compile_correct]
    cases s <;> exact ⟨_, rfl⟩
  obtain ⟨tr, h⟩ := ready
  obtain ⟨p, run, fin⟩ := lift_exec State.world (willing .kept) (host .kept) (by
    intro v o
    have same : v.world ∈ others .kept v.world := by
      generalize v.world = w
      rcases w with ⟨a, b⟩
      cases a <;> cases b <;> decide
    exact ⟨v.after o v.world (willing .kept v.world o).1 (willing .kept v.world o).2,
      ⟨v.world, same, _, willing_answers .kept v.world o, rfl⟩, rfl⟩)
    prepare (.enter ⟨s, .behind⟩) h
  have early : Preparation ⟨s, .behind⟩ (.completed true) p := ⟨tr, run⟩
  obtain ⟨t, now, endAt⟩ := native_restart .kept .whole
  refine ⟨p, t, early, fin, now, endAt, .prepare rfl early ?_⟩
  have move : (⟨.whole, .next⟩ : World) ∈ others .kept p.world := by rw [fin]; decide
  exact .advance move (by simpa using History.attempt now (.rest (w := t.world)))

/-- The same after a settlement whose answer was lost. -/
theorem restart_finds (k : Kind) (s : Slot) :
    ∃ trace, exec (willing k) (compile (activity k)) ⟨s, .ours⟩ =
      some (trace, true, ⟨if k = .worked then .empty else s, .ours⟩) := by
  rw [compile_correct]
  cases k <;> cases s <;> exact ⟨_, rfl⟩

/-- What a batch costs the payer who keeps the account, when the work is whole by the time the settlement comes: it is written over the last one's, nothing is made or closed,
and one settlement is sent. -/
theorem next_batch_goes_in_the_same_account {s : Slot} (there : s ≠ .empty) :
    exec (fun w op => if op = .rush then (true, ⟨.whole, w.vault⟩) else if op = .fits then (true, w) else willing .kept w op) (compile kept) ⟨s, .next⟩ =
      some ([(.next, true), (.certified, true), (.due, true), (.held, true), (.fits, true), (.rush, true), (.settle, true), (.tidy, true)], true, ⟨.whole, .ours⟩) := by
  rw [compile_correct]
  cases s <;> first | exact absurd rfl there | rfl

/-- Those answers are among L1's. -/
example : ∀ s, s ≠ Slot.empty → (true, ⟨.whole, .next⟩) ∈ answers .kept ⟨s, .next⟩ .rush ∧ (true, ⟨s, .next⟩) ∈ answers .kept ⟨s, .next⟩ .fits := by
  intro s; cases s <;> decide

/-! ## Programs the check turns down -/

/-- Settling behind another batch's work, by one who did not look whose it is. -/
example : check .worked (allowed .worked)
    (.step .certified (.step .due (.step .held (.step .settle .done .refuse) .refuse) .refuse) .refuse) {}
    ⟨.stale, .next⟩ = false := by decide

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

/-! ## Clean custody, one payer and one proof

The two rent-bearing addresses are derived from the same proof and payer,
under distinct owners. A different proof has its own pair. A restart reads
the chain again. The vault can distinguish a current batch from a past one,
but a past batch need not be ours. Only a confirmed settlement in this
attempt can report success. Both kinds of past batch still require cleanup.

A close reports whether it found and refunded an account. Failure to read
or to confirm a close interrupts the attempt. Partial uploads and cranks,
and the two possible outcomes of a lost settlement reply, are durable.
As above, progress assumes responsive L1, no further competing settlement,
and a valid proof. No assumption of progress enters the history bound. -/
namespace Clean

inductive Op where
  | current | ready | upload | verify | unstage | settle | refund
  deriving DecidableEq, Repr

def Op.name : Op → String
  | .current => "current"
  | .ready => "ready"
  | .upload => "upload"
  | .verify => "verify"
  | .unstage => "unstage"
  | .settle => "settle"
  | .refund => "refund"

def driver : Program Op :=
  let returned : Program Op := .step .refund .refuse .refuse
  let cancel : Program Op := .step .unstage returned returned
  let pay : Program Op := .step .settle (.step .refund .done .done) returned
  let checked : Program Op := .step .unstage pay pay
  let work : Program Op := .step .upload (.step .verify checked cancel) cancel
  .step .current (.step .ready checked work) cancel

inductive Upload where
  | empty | partialBytes | full
  deriving DecidableEq, Repr

inductive Verifier where
  | empty | cranking | checked
  deriving DecidableEq, Repr

structure World where
  buffer : Upload
  verifier : Verifier
  vault : Vault
  deriving DecidableEq, Repr

def World.bufferRent (w : World) : Nat := (w.buffer != .empty).toNat
def World.verifierRent (w : World) : Nat := (w.verifier != .empty).toNat
def World.waits (w : World) : Nat := (w.vault == .next).toNat

/-- A close is idempotent. Neither settling nor closing the upload
refunds the verifier account. -/
def willing (w : World) : Op → Bool × World
  | .current => (w.vault == .next, w)
  | .ready => (w.verifier == .checked, w)
  | .upload => (true, { w with buffer := .full })
  | .verify => if w.buffer = .full then (true, { w with verifier := .checked }) else (false, w)
  | .unstage => (w.buffer != .empty, { w with buffer := .empty })
  | .settle => if w.vault = .next ∧ w.verifier = .checked then
      (true, { w with vault := .ours }) else (false, w)
  | .refund => (w.verifier != .empty, { w with verifier := .empty })

/-- An upload or a verification may fail before, during or after its
writes. A competing settlement can win the race after the initial read. -/
def effects (w : World) (o : Op) : List (Bool × World) :=
  willing w o :: match o with
    | .upload => [(false, w), (false, { w with buffer := .partialBytes }), (false, { w with buffer := .full })]
    | .verify => [(false, w), (false, { w with verifier := .cranking }), (false, { w with verifier := .checked })]
    | .settle | .current => if w.vault = .next then [(false, w), (false, { w with vault := .other })] else []
    | _ => []

structure Event where
  before : World
  op : Op
  ok : Bool
  after : World

structure State where
  world : World
  log : List Event

def State.after (s : State) (o : Op) (a : Bool × World) : State :=
  ⟨a.2, s.log ++ [⟨s.world, o, a.1, a.2⟩]⟩

/-- On an unanswered call the effect can be absent or already on chain. -/
def host (s : State) (o : Op) : Option Bool → State → Prop
  | some b, u => ∃ w, (b, w) ∈ effects s.world o ∧ u = s.after o (b, w)
  | none, u => u = s ∨ ∃ a ∈ effects s.world o, u = s.after o a

def Attempt (w : World) (stop : Stop Op) (u : State) : Prop :=
  let code := compile driver
  ∃ t, Native.link host code.rows code.rows.length code.entry ⟨w, []⟩ t stop u

private theorem Attempt.source {w stop u} (h : Attempt w stop u) :
    ∃ t, Attempts host driver ⟨w, []⟩ t stop u := by
  simpa only [Attempt, Native.native_correct] using h

/-- Transactions the payer may issue, including ones that lose their reply. -/
def allowed (w : World) : Op → Bool
  | .upload => w.vault == .next && w.verifier != .checked
  | .verify => w.vault == .next && w.buffer == .full && w.verifier != .checked
  | .settle => w.vault == .next && w.buffer == .empty && w.verifier == .checked
  | _ => true

def ended (w : World) (seen accepted : Bool) : Bool :=
  w.buffer == .empty && w.verifier == .empty && accepted == seen && (!accepted || w.vault == .ours)

def check (may : World → Op → Bool) : Program Op → World → Bool → Bool
  | .done, w, seen => ended w seen true
  | .refuse, w, seen => ended w seen false
  | .step o y n, w, seen => may w o && (effects w o).all fun a =>
      if a.1 then check may y a.2 (seen || o == .settle) else check may n a.2 seen

theorem checked (w : World) : check allowed driver w false = true := by
  rcases w with ⟨b, v, h⟩
  cases b <;> cases v <;> cases h <;> decide +kernel

def landed (e : Event) : Bool := e.op == .settle && e.ok

private theorem check_sound {may p s trace stop u}
    (run : Attempts host p s trace stop u) (ok : check may p s.world (s.log.any landed) = true) :
    (∃ new, u.log = s.log ++ new ∧ ∀ e ∈ new, may e.before e.op = true) ∧
    ∀ b, stop = .completed b → ended u.world (u.log.any landed) b = true := by
  induction run with
  | done | refuse => exact ⟨⟨[], by simp, by simp⟩, fun b h => by cases h; exact ok⟩
  | interrupt act =>
    refine ⟨?_, by simp⟩
    rcases act with rfl | ⟨a, _, rfl⟩
    · exact ⟨[], by simp, by simp⟩
    · simp only [check, Bool.and_eq_true] at ok
      exact ⟨[_], rfl, by simpa using ok.1⟩
  | @answer _ o b _ _ _ _ _ _ act _ ih =>
    obtain ⟨w, reply, rfl⟩ := act
    simp only [check, List.all_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨new, eq, good⟩, fin⟩ := ih (by
      cases b <;> simpa [State.after, List.any_append, landed] using ok.2 _ reply)
    refine ⟨⟨_ :: new, by rw [eq, State.after, List.append_assoc]; rfl, ?_⟩, fin⟩
    simpa using ⟨ok.1, good⟩

theorem attempt_safe {w stop u} (h : Attempt w stop u) :
    (∀ e ∈ u.log, allowed e.before e.op = true) ∧
    ∀ b, stop = .completed b → ended u.world (u.log.any landed) b = true := by
  obtain ⟨_, run⟩ := h.source
  obtain ⟨⟨new, eq, good⟩, fin⟩ := check_sound run (checked w)
  exact ⟨by simpa [eq] using good, fin⟩

/-- Charge once on first allocation, including an interrupted partial
write. Count a refund only when its close actually found an account. -/
def paidBuffer (e : Event) : Bool :=
  e.op == .upload && e.before.buffer == .empty && e.after.buffer != .empty
def paidVerifier (e : Event) : Bool :=
  e.op == .verify && e.before.verifier == .empty && e.after.verifier != .empty
def backBuffer (e : Event) : Bool := e.op == .unstage && e.ok
def backVerifier (e : Event) : Bool := e.op == .refund && e.ok

def Counts (w : World) (log : List Event) (u : World) : Prop :=
  log.countP paidBuffer + w.bufferRent = log.countP backBuffer + u.bufferRent ∧
  log.countP paidVerifier + w.verifierRent = log.countP backVerifier + u.verifierRent ∧
  log.countP landed + u.waits ≤ w.waits

private theorem one : ∀ w o, ∀ a ∈ effects w o, Counts w [⟨w, o, a.1, a.2⟩] a.2 := by
  rintro ⟨b, v, h⟩ o
  cases b <;> cases v <;> cases h <;> cases o <;> unfold Counts <;> decide

private theorem Counts.append {w a x b u} (l : Counts w a x) (r : Counts x b u) :
    Counts w (a ++ b) u := by
  simp only [Counts, List.countP_append] at *
  omega

private theorem counts_attempt {p s trace stop u} (run : Attempts host p s trace stop u) :
    ∃ new, u.log = s.log ++ new ∧ Counts s.world new u.world := by
  induction run with
  | done | refuse => exact ⟨[], by simp, by simp [Counts]⟩
  | interrupt act =>
    rcases act with rfl | ⟨a, mem, rfl⟩
    · exact ⟨[], by simp, by simp [Counts]⟩
    · exact ⟨_, rfl, one _ _ _ mem⟩
  | answer act _ ih =>
    obtain ⟨w, mem, rfl⟩ := act
    obtain ⟨new, eq, tail⟩ := ih
    exact ⟨_ :: new, by rw [eq, State.after, List.append_assoc]; rfl, (one _ _ _ mem).append tail⟩

inductive History : World → List Event → World → Prop where
  | rest {w} : History w [] w
  | attempt {w stop u log z} (now : Attempt w stop u) (later : History u.world log z) :
      History w (u.log ++ log) z

/-- Account-by-account conservation, including both pending refunds.
The number of successful settlements in the whole history is at most
one, and zero if the first observation was already past this batch. -/
theorem history_counts {w log z} (h : History w log z) :
    Counts w log z ∧ z.bufferRent + z.verifierRent ≤ 2 ∧ log.countP landed ≤ 1 ∧
    (w.vault ≠ .next → log.countP landed = 0) := by
  have counts : Counts w log z := by
    induction h with
    | rest => simp [Counts]
    | attempt now _ ih =>
      obtain ⟨_, run⟩ := now.source
      obtain ⟨new, eq, c⟩ := counts_attempt run
      rw [eq, List.nil_append]
      exact c.append ih
  refine ⟨counts, ?_, ?_, ?_⟩
  · unfold World.bufferRent World.verifierRent
    cases z.buffer <;> cases z.verifier <;> decide
  · have bound : w.waits ≤ 1 := by unfold World.waits; cases w.vault <;> decide
    have := counts.2.2
    omega
  · intro past
    have bound := counts.2.2
    have closed : w.waits = 0 := by
      unfold World.waits
      cases hv : w.vault <;> first | exact absurd hv past | rfl
    omega

/-- Once the vault is past the batch, even an interrupted attempt cannot
send another settlement or start staging again. This holds for every
subsequent restart, whether this payer or somebody else settled it. -/
theorem past_only_refunds {w log z} (h : History w log z) (past : w.vault ≠ .next) :
    ∀ e ∈ log, e.op = .current ∨ e.op = .unstage ∨ e.op = .refund := by
  induction h with
  | rest => simp
  | @attempt w stop u log z now _ ih =>
    obtain ⟨_, run⟩ := now.source
    have ok : check (fun _ o => o == .current || o == .unstage || o == .refund)
        driver w false = true := by
      rcases w with ⟨b, v, h⟩
      cases h <;> first | exact absurd rfl past | cases b <;> cases v <;> decide
    obtain ⟨⟨new, eq, good⟩, _⟩ := check_sound run ok
    have over : u.world.vault ≠ .next := by
      intro next
      obtain ⟨_, _, c⟩ := counts_attempt run
      have bound := c.2.2
      have closed : w.waits = 0 := by
        unfold World.waits
        cases hv : w.vault <;> first | exact absurd hv past | rfl
      change _ + u.world.waits ≤ w.waits at bound
      rw [closed] at bound
      simp [World.waits, next] at bound
    intro e mem
    rcases List.mem_append.mp mem with l | r
    · simp only [List.nil_append] at eq
      rw [eq] at l
      simpa [or_assoc] using good e l
    · exact ih over _ r

/-- Every possible cut with the batch still open resumes, including
partial writes, partial cranks, and a checked receipt with no upload. -/
theorem restart_settles (b : Upload) (v : Verifier) :
    ∃ trace, exec willing (compile driver) ⟨b, v, .next⟩ =
      some (trace, true, ⟨.empty, .empty, .ours⟩) ∧
      trace.count (.settle, true) = 1 := by
  rw [compile_correct]
  cases b <;> cases v <;> exact ⟨_, rfl, rfl⟩

/-- With the vault past this batch a cold restart only reads and closes.
A past batch is insufficient evidence for reporting our own success. -/
theorem restart_refunds (w : World) (past : w.vault ≠ .next) :
    exec willing (compile driver) w =
      some ([(.current, false), (.unstage, w.buffer != .empty), (.refund, w.verifier != .empty)],
        false, ⟨.empty, .empty, w.vault⟩) := by
  rw [compile_correct]
  rcases w with ⟨b, v, h⟩
  cases h <;> first | exact absurd rfl past | cases b <;> cases v <;> rfl

/-- The responsive execution is an actual linked attempt, including
all log events used to measure rent and count accepted settlements. -/
private theorem willing_attempt {w trace ok z}
    (run : exec willing (compile driver) w = some (trace, ok, z)) :
    ∃ t, Attempt w (.completed ok) t ∧ t.world = z := by
  obtain ⟨t, calls, eq⟩ := lift_exec State.world willing host (by
    intro s o
    exact ⟨s.after o (willing s.world o), ⟨_, .head _, rfl⟩, rfl⟩)
    driver ⟨w, []⟩ run
  exact ⟨t, ⟨trace, calls⟩, eq⟩

/-- Any interrupted history has a completing fresh attempt. If the batch
is still open that attempt settles exactly once. If the batch passed,
only the payer's outstanding accounts are closed. -/
theorem native_restart {w log z} (h : History w log z) :
    ∃ t, Attempt z (.completed (z.vault == .next)) t ∧
      History w (log ++ t.log) t.world ∧ t.world.buffer = .empty ∧ t.world.verifier = .empty ∧
      t.log.countP landed = z.waits := by
  have last : ∃ t, Attempt z (.completed (z.vault == .next)) t ∧
      t.world = ⟨.empty, .empty, if z.vault == .next then .ours else z.vault⟩ := by
    rcases z with ⟨b, v, a⟩
    cases a
    · exact willing_attempt (restart_refunds ⟨b, v, .behind⟩ (by simp))
    · obtain ⟨_, run, _⟩ := restart_settles b v
      exact willing_attempt run
    · exact willing_attempt (restart_refunds ⟨b, v, .ours⟩ (by simp))
    · exact willing_attempt (restart_refunds ⟨b, v, .other⟩ (by simp))
  obtain ⟨t, run, eq⟩ := last
  have suffix : History z t.log t.world := by
    simpa using (History.attempt run .rest)
  have joined : History w (log ++ t.log) t.world := by
    induction h with
    | rest => exact suffix
    | attempt now _ ih => rw [List.append_assoc]; exact .attempt now (ih run eq suffix)
  refine ⟨t, run, joined, by rw [eq], by rw [eq], ?_⟩
  by_cases pending : z.vault = .next
  · have good := (attempt_safe run).2 _ rfl
    have pos : 0 < t.log.countP landed := by
      simp [ended, pending] at good
      exact List.countP_pos_iff.mpr good.1.2
    have le := (history_counts suffix).2.2.1
    simp [World.waits, pending]
    omega
  · have closed := (history_counts suffix).2.2.2 pending
    unfold World.waits
    cases e : z.vault <;> first | exact absurd e pending | exact closed

/-- Once a settlement took effect, acknowledged or not, any number of
further cuts can only interrupt the refunds. The first uninterrupted
restart with responsive L1 returns every rent still outstanding. -/
theorem recover_after_settlement {w log z more x} (h : History w log z)
    (paid : 0 < log.countP landed) (retries : History z more x) :
    (∀ e ∈ more, e.op ≠ .settle ∧ e.op ≠ .upload ∧ e.op ≠ .verify) ∧
    exec willing (compile driver) x =
      some ([(.current, false), (.unstage, x.buffer != .empty), (.refund, x.verifier != .empty)],
        false, ⟨.empty, .empty, x.vault⟩) := by
  have before := (history_counts h).1.2.2
  have after := (history_counts retries).1.2.2
  have bound : w.waits ≤ 1 := by unfold World.waits; cases w.vault <;> decide
  have past : z.vault ≠ .next := by
    intro eq
    have : z.waits = 1 := by simp [World.waits, eq]
    omega
  constructor
  · intro e mem
    rcases past_only_refunds retries past e mem with eq | eq | eq <;> simp [eq]
  · apply restart_refunds
    intro eq
    have : x.waits = 1 := by simp [World.waits, eq]
    omega

/-- A settlement may have taken effect even though it never answered.
The receipt is still funded, and a fresh invocation refunds it. -/
theorem lost_confirmation (b : Upload) :
    ∃ log, Attempt ⟨b, .checked, .next⟩ (.interrupted .settle)
      ⟨⟨.empty, .checked, .ours⟩, log⟩ ∧ log.countP landed = 1 := by
  simp only [Attempt, Native.native_correct]
  let w : World := ⟨b, .checked, .next⟩
  let x : World := ⟨.empty, .checked, .next⟩
  let z : World := ⟨.empty, .checked, .ours⟩
  refine ⟨[⟨w, .current, true, w⟩, ⟨w, .ready, true, w⟩,
           ⟨w, .unstage, b != .empty, x⟩, ⟨x, .settle, true, z⟩],
          ⟨[(.current, true), (.ready, true), (.unstage, b != .empty)], ?_⟩, ?_⟩
  · refine .answer (b := true) ⟨w, .head _, rfl⟩ ?_
    refine .answer (b := true) ⟨w, .head _, rfl⟩ ?_
    refine .answer (b := b != .empty) ⟨x, .head _, rfl⟩ ?_
    rw [ite_self]
    exact .interrupt (.inr ⟨(true, z), .head _, rfl⟩)
  · rfl

/-- A lost settlement reply followed by a fresh invocation of the linked
program. The second attempt returns the verifier rent but refuses to claim
success. The two attempts together have exactly one landed settlement. -/
theorem lost_then_refunded (b : Upload) :
    ∃ first retry,
      Attempt ⟨b, .checked, .next⟩ (.interrupted .settle) ⟨⟨.empty, .checked, .ours⟩, first⟩ ∧
      Attempt ⟨.empty, .checked, .ours⟩ (.completed false) ⟨⟨.empty, .empty, .ours⟩, retry⟩ ∧
      History ⟨b, .checked, .next⟩ (first ++ retry) ⟨.empty, .empty, .ours⟩ ∧
      (first ++ retry).countP landed = 1 ∧ retry.countP backVerifier = 1 ∧
      retry.map Event.op = [.current, .unstage, .refund] := by
  obtain ⟨first, lost, once⟩ := lost_confirmation b
  let w : World := ⟨.empty, .checked, .ours⟩
  let z : World := ⟨.empty, .empty, .ours⟩
  let retry : List Event := [⟨w, .current, false, w⟩, ⟨w, .unstage, false, w⟩, ⟨w, .refund, true, z⟩]
  have back : Attempt w (.completed false) ⟨z, retry⟩ := by
    simp only [Attempt, Native.native_correct]
    refine ⟨[(.current, false), (.unstage, false), (.refund, true)], ?_⟩
    refine .answer (b := false) ⟨w, .head _, rfl⟩ ?_
    refine .answer (b := false) ⟨w, .head _, rfl⟩ ?_
    exact .answer (b := true) ⟨z, .head _, rfl⟩ .refuse
  refine ⟨first, retry, lost, back, ?_, ?_, rfl, rfl⟩
  · have last : History w (retry ++ []) z := .attempt back .rest
    exact .attempt lost (by simpa using last)
  · rw [List.countP_append, once]
    rfl

/-- Neither forgetting the receipt refund nor paying twice can pass. -/
theorem rejects_mutations :
    check allowed (.step .settle .done .refuse) ⟨.empty, .checked, .next⟩ false = false ∧
    check allowed (.step .settle (.step .settle driver driver) driver) ⟨.empty, .checked, .next⟩ false = false ∧
    check allowed (.step .settle .done .refuse) ⟨.empty, .cranking, .next⟩ false = false := by decide

end Clean

end Settlement

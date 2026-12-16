import Lease

/-!
## One selection across interrupted executions

The adapter retains the signed transaction while the program sees a Boolean
answer. Here `W` is an arbitrary wire type. Equality of two `W`s means equality
of bytes, not just of their hash. A legacy entry stores only a digest.

We model one lease under a serialized, authoritative journal. Reading a
nonempty file either yields its actual contents or interrupts. Publication
is atomic and durable. The call is allowed to overwrite the journal in the
model. It is the *program* that must prevent this. A crash may occur before
a call or after its effect but before its answer is available to the client.
A broadcast counts at issuance, even when the RPC returns false or never
returns. The transport may drop or repeat it. No bank finality, signature
security, eventual delivery or anti-rollback property of the store follows
from this theorem.
-/
namespace Lease.Recovery
open Activity

inductive Journal (W D : Type) where
  | empty
  | legacy (digest : D)
  | selected (wire : W)
  deriving Repr

/-- Only the journal survives a restart. The packet scratch space can
start with any contents. -/
structure State (W D : Type) where
  disk : Journal W D
  packet : W

inductive Kind where
  | empty | legacy | selected
  deriving DecidableEq

/-- Relevant effects on the journal and the packet register. Every
other instruction, including RPC reads, can give either answer and
does not affect these two fields. -/
inductive Effect where
  | probe | sign | publish | read | hasWire | validate | restore | send | other
  deriving DecidableEq

def effect : Op → Effect
  | .claim => .probe
  | .sign => .sign
  | .persistClaim => .publish
  | .readClaim => .read
  | .hasWire => .hasWire
  | .exactWire => .validate
  | .restoreWire => .restore
  | .broadcast => .send
  | _ => .other

variable {W D : Type}

def kind : Journal W D → Kind
  | .empty => .empty
  | .legacy _ => .legacy
  | .selected _ => .selected

/-- A file existence probe cannot answer "absent" on an I/O error.
A missing or invalid current wire cannot validate. -/
def possible (k : Kind) (b : Bool) : Effect → Bool
  | .probe => b == (k != .empty)
  | .hasWire => b == (k == .selected)
  | .validate => !b || k == .selected
  | _ => true

/-- Signing can produce any packet. Successful legacy reconstruction
must match the saved digest. A failed check may interrupt at any point. -/
def replies (hash : W → D) (s : State W D) (e : Effect) (b : Bool) (candidate : W) : Prop :=
  possible (kind s.disk) b e = true ∧
  (e = .restore → b = true → s.disk = .legacy (hash candidate))

def update (s : State W D) (e : Effect) (b : Bool) (candidate : W) : State W D :=
  if b then
    match e with
    | .publish => ⟨.selected s.packet, s.packet⟩
    | .read => match s.disk with
      | .selected w => ⟨s.disk,w⟩
      | _ => s
    | .sign | .restore => ⟨s.disk,candidate⟩
    | _ => s
  else s

/-- Audit labels for the proof, not a log the adapter must persist. The
packet is the *argument* of publish and send. -/
structure Event (W : Type) where
  role : Role
  effect : Effect
  packet : W
  ok : Bool

/-- A prefix of the *emitted table*. Stop does not require a terminal PC.
An unanswered successful effect is represented by step followed by stop
at its nominal continuation. We never resume from this PC. -/
inductive Prefix (hash : W → D) (r : Role) (rows : List (Instr Op)) :
    Nat → State W D → List (Event W) → Journal W D → Prop where
  | stop {pc s} : Prefix hash r rows pc s [] s.disk
  | step {pc s op y n b candidate events final}
      (atPC : rows[pc]? = some (.step op y n))
      (reply : replies hash s (effect op) b candidate)
      (rest : Prefix hash r rows (if b then y else n)
        (update s (effect op) b candidate) events final) :
      Prefix hash r rows pc s (⟨r,effect op,s.packet,b⟩ :: events) final

/-- Finite dataflow check. The packet must come from a successful sign
or read before its validation, and be validated before a send. -/
inductive Phase where
  | cold | signed | loaded | ready
  deriving DecidableEq

def legal (r : Role) (k : Kind) (m : Phase) : Effect → Bool
  | .sign => r == .worker && k == .empty
  | .publish => r == .worker && k == .empty && m == .signed
  | .read => k != .empty
  | .hasWire | .validate => m == .loaded
  | .restore => r == .worker && k == .legacy && m == .loaded
  | .send => m == .ready && (k == .selected || r == .worker)
  | .probe | .other => true

def nextKind (k : Kind) (e : Effect) (b : Bool) : Kind :=
  if b && e == .publish then .selected else k

def nextPhase (m : Phase) (e : Effect) (b : Bool) : Phase :=
  if b then
    match e with
    | .sign => .signed
    | .publish | .read => .loaded
    | .validate | .restore => .ready
    | _ => m
  else m

def check (r : Role) : Process → Kind → Phase → Bool
  | .done, _, _ | .refuse, _, _ => true
  | .step op y n, k, m =>
    let e := effect op
    legal r k m e &&
      (!possible k true e || check r y (nextKind k e true) (nextPhase m e true)) &&
      (!possible k false e || check r n (nextKind k e false) (nextPhase m e false))

def activity : Role → Process
  | .worker => worker
  | .relay => relay

theorem checked (r : Role) (k : Kind) : check r (activity r) k .cold = true := by
  cases r <;> cases k <;> decide +kernel

/-- Skipping the read in a cold relay would send arbitrary scratch bytes. -/
example : check .relay (.step .broadcast .done .refuse) .selected .cold = false := by decide

/-- Re-selecting a fresh wire after a recorded claim is forbidden. -/
example : check .worker select .selected .cold = false := by decide +kernel

/-- The event conditions are checked against the input and output journals
of the *whole* run. A selected packet may be sent many times, but no other
packet may be sent. A digest-only legacy record gives a weaker bound. -/
def permitted (hash : W → D) (start final : Journal W D) (e : Event W) : Prop :=
  match e.effect with
  | .sign => e.role = .worker ∧ start = .empty
  | .publish => e.role = .worker ∧ start = .empty ∧ (e.ok = true → final = .selected e.packet)
  | .restore => e.role = .worker ∧ (∃ d, final = .legacy d)
  | .send => final = .selected e.packet ∨ (final = .legacy (hash e.packet) ∧ e.role = .worker)
  | _ => True

def extendsDisk (d d' : Journal W D) : Prop := d = .empty ∨ d = d'

/-- Count committed publications rather than mere signing attempts.
A lost local signature before publication is deliberately retryable. -/
def writes (e : Event W) : Bool := e.effect == .publish && e.ok

def occupied : Journal W D → Nat
  | .empty => 0
  | _ => 1

structure Safe (hash : W → D) (d : Journal W D) (events : List (Event W)) (d' : Journal W D) : Prop where
  count : events.countP writes + occupied d = occupied d'
  kept : extendsDisk d d'
  valid : ∀ e ∈ events, permitted hash d d' e

private structure Fits (hash : W → D) (s : State W D) (m : Phase) : Prop where
  loaded : m = .loaded → ∀ w, s.disk = .selected w → s.packet = w
  ready : m = .ready →
    s.disk = .selected s.packet ∨ s.disk = .legacy (hash s.packet)


private theorem adjust {hash : W → D} {a b c d : Journal W D} {e : Event W}
    (ab : extendsDisk a b) (cd : extendsDisk c d)
    (h : permitted hash b c e) : permitted hash a d e := by
  cases e with
  | mk role effect packet ok =>
    cases effect <;> simp [permitted] at h ⊢ <;> unfold extendsDisk at ab cd <;> grind

theorem Safe.append {hash : W → D} {a b c : Journal W D} {x y}
    (first : Safe hash a x b) (second : Safe hash b y c) : Safe hash a (x ++ y) c := by
  constructor
  · rw [List.countP_append]
    have a := first.count
    have b := second.count
    omega
  · rcases first.kept with h | h
    · exact .inl h
    · exact h.symm ▸ second.kept
  intro e mem
  rcases List.mem_append.mp mem with l | r
  · exact adjust (.inr rfl) second.kept (first.valid _ l)
  · exact adjust first.kept (.inr rfl) (second.valid _ r)

private theorem kind_update {s : State W D} {e : Effect} {b} {w : W} :
    kind (update s e b w).disk = nextKind (kind s.disk) e b := by
  cases s with | mk d packet =>
    cases b <;> cases e <;> cases d <;> rfl

private theorem single {hash : W → D} {s : State W D} {m r e b candidate}
    (fit : Fits hash s m) (ok : legal r (kind s.disk) m e = true)
    (reply : replies hash s e b candidate) :
    Safe hash s.disk [⟨r,e,s.packet,b⟩] (update s e b candidate).disk ∧
    Fits hash (update s e b candidate) (nextPhase m e b) := by
  have h := fit.loaded
  have t := fit.ready
  rcases reply with ⟨can, legacy⟩
  cases s with
  | mk disk packet =>
    cases e <;> cases b <;> cases disk <;>
      simp [legal, possible, update, nextPhase, kind] at ok can legacy h t ⊢ <;>
      constructor <;> constructor <;>
      simp_all [permitted, extendsDisk, writes, occupied] <;> grind


private theorem prefix_safe {hash : W → D} {r rows pc s events final}
    (h : Prefix hash r rows pc s events final) {p m}
    (sim : Realizes rows pc p)
    (ok : check r p (kind s.disk) m = true)
    (fit : Fits hash s m) : Safe hash s.disk events final := by
  induction h generalizing p m with
  | stop => exact ⟨by simp, .inr rfl, by simp⟩
  | @step pc s op y n b candidate t final atPC reply rest ih =>
    cases sim with
    | done h | refuse h => simp [atPC] at h
    | @step _ op' y' n' left right eq _ _ sy sn =>
      rw [atPC] at eq
      cases eq
      simp only [check, Bool.and_eq_true] at ok
      obtain ⟨head, fit'⟩ := single fit ok.1.1 reply
      apply head.append
      have legalAnswer := reply.1
      cases b
      · apply ih sn _ fit'
        rw [kind_update]
        simpa [legalAnswer] using ok.2
      · apply ih sy _ fit'
        rw [kind_update]
        simpa [legalAnswer] using ok.1.2

/-- Every invocation, including after a lost acknowledgement, restarts
at the root of its compiled program with fresh scratch data. A handoff
copies only the authoritative journal to the relay. The role and every
observation may differ at the next invocation. -/
inductive History (hash : W → D) : Journal W D → List (Event W) → Journal W D → Prop where
  | empty {d} : History hash d [] d
  | restart {d d' final scratch t u} (r : Role)
      (attempt : Prefix hash r (compile (activity r)).rows (compile (activity r)).entry
        ⟨d,scratch⟩ t d') (next : History hash d' u final) :
      History hash d (t ++ u) final

/-- A later broadcast must agree with the signed packet that survived
publication, regardless of the number and length of interrupted attempts. -/
theorem history_safe {hash : W → D} {start t final}
    (h : History hash start t final) : Safe hash start t final := by
  induction h with
  | empty => exact ⟨by simp, .inr rfl, by simp⟩
  | restart r attempt next ih =>
    exact (prefix_safe attempt (compile_realizes _) (checked r _) ⟨by simp, by simp⟩).append ih

/-- No key use (including legacy reconstruction), no replacement, and
exact byte equality of *every* send after a durable selection. This is
also true for a digest function with collisions. -/
theorem selected_restart {hash : W → D} {wire t final}
    (h : History hash (.selected wire) t final) :
    final = .selected wire ∧
    ∀ e ∈ t, e.effect ≠ .sign ∧ e.effect ≠ .restore ∧ e.effect ≠ .publish ∧
      (e.effect = .send → e.packet = wire) := by
  obtain ⟨_, keep, valid⟩ := history_safe h
  rcases keep with bad | eq
  · contradiction
  subst final
  refine ⟨rfl, ?_⟩
  intro e mem
  have ok := valid e mem
  cases e with
  | mk role effect packet ok' =>
    cases effect <;> simp [permitted] at ok ⊢
    exact ok.symm

/-- In the hash-only format the relay cannot send anything. Only the
worker may reconstruct, and only a matching hash can leave it. -/
theorem legacy_restart {hash : W → D} {digest t final}
    (h : History hash (.legacy digest) t final) :
    final = .legacy digest ∧
    ∀ e ∈ t, e.effect = .send → e.role = .worker ∧ hash e.packet = digest := by
  obtain ⟨_, keep, valid⟩ := history_safe h
  rcases keep with bad | eq
  · contradiction
  subst final
  refine ⟨rfl, ?_⟩
  intro e mem send
  have ok := valid e mem
  simp [permitted, send] at ok
  exact ⟨ok.2, ok.1.symm⟩

/-- Link an arbitrary publication in one history to *all* its sends,
including sends after a crash with no answer to the publish operation. -/
theorem publish_pins {hash : W → D} {start t final}
    (h : History hash start t final) (e : Event W) (mem : e ∈ t)
    (publ : e.effect = .publish) (ok : e.ok = true) :
    start = .empty ∧ e.role = .worker ∧ final = .selected e.packet ∧
    ∀ x ∈ t, x.effect = .send → x.packet = e.packet := by
  have valid := (history_safe h).valid
  have chosen := valid e mem
  simp [permitted, publ, ok] at chosen
  obtain ⟨worker, fresh, eq⟩ := chosen
  subst final
  refine ⟨fresh, worker, rfl, ?_⟩
  intro x xmem sends
  have sent := valid x xmem
  simp [permitted,sends] at sent
  exact sent.symm



/-- At every interruption boundary there was at most one successful
publication across all worker attempts. This counts only the durable
effect, never the number of RPCs. -/
theorem one_publication {hash : W → D} {start t final}
    (h : History hash start t final) :
    t.countP writes ≤ 1 := by
  have count := (history_safe h).count
  have cap : occupied final ≤ 1 := by cases final <;> simp [occupied]
  omega

/-- Every packet put on the transport from a fresh journal comes from
the unique durable publication. -/
theorem fresh_send {hash : W → D} {t final} (h : History hash .empty t final)
    (e : Event W) (mem : e ∈ t) (send : e.effect = .send) :
    t.countP writes = 1 ∧ final = .selected e.packet := by
  obtain ⟨count, _, valid⟩ := history_safe h
  have sent := valid e mem
  simp only [permitted, send] at sent
  rcases sent with eq | ⟨eq, _⟩
  · subst final; simpa [occupied] using count
  · have nonzero : t.countP writes ≠ 0 := by
      rw [eq] at count
      simp [occupied] at count
      omega
    have some : ∃ event ∈ t, writes event = true := by
      apply Classical.byContradiction
      intro no
      have all : ∀ event ∈ t, writes event ≠ true := by
        intro event he write
        exact no ⟨event,he,write⟩
      exact nonzero (List.countP_eq_zero.mpr all)
    obtain ⟨pub, hpub, written⟩ := some
    simp [writes] at written
    have recorded := (publish_pins h pub hpub written.1 written.2).2.2.1
    rw [eq] at recorded
    contradiction



/-! Link the prefix semantics to the compiler's partial-host interface.
A host may interrupt either before recording anything or just after
performing an effect. Only an ordinary answer authorizes a table jump. -/

abbrev Logged (W D : Type) := State W D × List (Event W)

def recorded (hash : W → D) (r : Role) (s : Logged W D) (op : Op)
    (b : Bool) (t : Logged W D) : Prop :=
  ∃ x, replies hash s.1 (effect op) b x ∧
    t = (update s.1 (effect op) b x, s.2 ++ [⟨r,effect op,s.1.packet,b⟩])

def host (hash : W → D) (r : Role) (s : Logged W D) (op : Op) :
    Option Bool → Logged W D → Prop
  | some b, t => recorded hash r s op b t
  | none, t => t = s ∨ ∃ b, recorded hash r s op b t

theorem after_interrupt {hash : W → D} {r rows pc s t repliesSeen stop}
    (run : Executes (host hash r) rows pc s repliesSeen stop t) :
    ∃ events, t.2 = s.2 ++ events ∧ Prefix hash r rows pc s.1 events t.1.disk := by
  induction run with
  | done | refuse => exact ⟨[], by simp, .stop⟩
  | interrupt hit act =>
    rcases act with eq | ⟨b,x,reply,eq⟩
    · subst_vars; exact ⟨[], by simp, .stop⟩
    · subst_vars; exact ⟨_, rfl, .step hit reply .stop⟩
  | answer hit act rest ih =>
    obtain ⟨x,reply,eq⟩ := act
    subst_vars
    obtain ⟨events,hist,tail⟩ := ih
    refine ⟨_,?_, .step hit reply tail⟩
    simpa using hist

/-- In particular, completed and interrupted table executions both
contribute a valid restart prefix with no artificial reply at the cut. -/
theorem attempt_history {hash : W → D} {r : Role} {s : State W D} {t repliesSeen stop}
    (run : Executes (host hash r) (compile (activity r)).rows
      (compile (activity r)).entry (s,[]) repliesSeen stop t) :
    History hash s.disk t.2 t.1.disk := by
  obtain ⟨events, hist, attempt⟩ := after_interrupt run
  rw [hist]
  simpa using History.restart r attempt (.empty)



/-! A constructive interruption trace. These are replies supplied by the
test environment, not a guarantee of network inclusion or progress. -/
private def advance (r : Role) (x : W) (s : Logged W D) (op : Op) (b : Bool) : Logged W D :=
  (update s.1 (effect op) b x, s.2 ++ [⟨r,effect op,s.1.packet,b⟩])

private theorem answers {hash : W → D} {r : Role} {op : Op} {b : Bool}
    {x : W} {s : Logged W D} {y n t u z}
    (a : replies hash s.1 (effect op) b x)
    (h : Attempts (host hash r) (if b then y else n) (advance r x s op b) t z u) :
    Attempts (host hash r) (.step op y n) s ((op,b)::t) z u :=
  .answer ⟨x,a,rfl⟩ h

private theorem cut {hash : W → D} {r : Role} {op : Op} {b : Bool}
    {x : W} {s : Logged W D} {y n} (a : replies hash s.1 (effect op) b x) :
    Attempts (host hash r) (.step op y n) s [] (.interrupted op) (advance r x s op b) :=
  .interrupt (.inr ⟨b,x,a,rfl⟩)

private def selection := Handoff.signed.dropLast
private def retry := Handoff.reopened ++ [(.receipt,false),(.openForRetry,true),(.known,false),
  (.nonceMatches,true),(.latestMargin,true),(.exactWire,true)]

private def play (r : Role) (d : Journal W D) (x : W) (t : List (Op × Bool)) :=
  t.foldl (fun s q => advance r x s q.1 q.2) ((⟨d,x⟩,[]) : Logged W D)

set_option maxHeartbeats 800000 in
/-- Lost publication reply followed by a lost broadcast reply and
a second relay. Even unrelated scratch contents must be displaced. -/
theorem lost_acks (hash : W → D) (w junk : W) :
    ∃ t, History hash .empty t (.selected w) ∧
      (t.filter (fun e => e.effect == .send)).map Event.packet = [w,w] := by
  let saved := play .worker (.empty : Journal W D) w Handoff.signed
  have publish : Attempts (host hash .worker) worker (⟨.empty,w⟩,[]) selection
      (.interrupted .persistClaim) saved := by
    repeat (refine answers (x := w) ⟨rfl,by intro eq; contradiction⟩ ?_)
    exact cut (b := true) (x := w) ⟨rfl,by intro eq; contradiction⟩
  let sent := play .relay (.selected w : Journal W D) junk (retry ++ [(.broadcast,true)])
  have broadcast : Attempts (host hash .relay) relay (⟨.selected w,junk⟩,[]) retry
      (.interrupted .broadcast) sent := by
    repeat (refine answers (x := junk) ⟨rfl,by intro eq; contradiction⟩ ?_)
    exact cut (b := true) (x := junk) ⟨rfl,by intro eq; contradiction⟩
  obtain ⟨pre,ep,hw⟩ := after_interrupt ((compile_attempts_iff _ _ _ _ _ _).mp publish)
  obtain ⟨post,eq,hr⟩ := after_interrupt ((compile_attempts_iff _ _ _ _ _ _).mp broadcast)
  refine ⟨pre ++ (post ++ (post ++ [])), .restart .worker hw (.restart .relay hr (.restart .relay hr .empty)), ?_⟩
  simp only [List.nil_append] at ep eq
  rw [← ep, ← eq]
  simp [saved, sent, play, retry, Handoff.signed, Handoff.reopened, advance, update, effect]


end Lease.Recovery

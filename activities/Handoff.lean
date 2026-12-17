import Recovery

/-!
## From publication or a cold read to the same reconciliation

This instantiates the abstract simulation in Lease.lean. The worker has a
signing result. The relay has none. Start the worker with no journal and
start the relay with only its copy of the durable claim. Scratch contents
are arbitrary on both sides. The ordinary admission checks succeed in this
model. A common external responder supplies every *later* observation,
including refusals. It may use all previous observations and the packet.

This is a conditional comparison of executions in one environment. It
does not say a live worker and a later relay see the same bank, that a
lease is always admitted, or that the Rust adapter in dreggference-lease
realizes this model.
For changed environments and partial effects see Recovery.lean.
-/
namespace Lease.Handoff
open Activity

variable {W D S : Type}

structure Frame (W D S : Type) where
  mem : Recovery.State W D
  loaded : Bool
  sent : List W
  env : S

def fresh (d : Recovery.Journal W D) (junk : W) (env : S) : Frame W D S :=
  ⟨⟨d,junk⟩,false,[],env⟩

def ready (w : W) (env : S) : Frame W D S :=
  ⟨⟨.selected w,w⟩,true,[],env⟩

abbrev Script (W S : Type) := S → Op → W → Bool × S

/-- A successful ordinary admission, with the decisive file and key
questions answered from this host's state. A cold relay lacks both
signing and legacy reconstruction. -/
private def localBit (signer : Option W) (s : Frame W D S) : Op → Bool
  | .finished | .early | .expiredUnpaid | .restoreWire => false
  | .claim => Recovery.kind s.mem.disk != .empty
  | .readClaim | .hasWire => Recovery.kind s.mem.disk == .selected
  | .sign => signer.isSome
  | .persistClaim => Recovery.kind s.mem.disk == .empty && signer.isSome
  | _ => true

private def tick (signer : Option W) (s : Frame W D S) (op : Op) (bit : Bool) (next : S) :
    Frame W D S :=
  { mem := Recovery.update s.mem (Recovery.effect op) bit (signer.getD s.mem.packet)
    loaded := s.loaded || (bit && (op == .readClaim || op == .persistClaim))
    sent := if op == .broadcast then s.sent ++ [s.mem.packet] else s.sent
    env := next }

/-- Record the operand at broadcast even on a negative answer. Only a
successfully loaded wire can validate. The script can reject it too. -/
def respond (signer : Option W) (script : Script W S) (s : Frame W D S) (op : Op) :
    Bool × Frame W D S :=
  if common op then
    let answer := script s.env op s.mem.packet
    let b := answer.1 && (op != .exactWire ||
      (s.loaded && Recovery.kind s.mem.disk == .selected))
    (b, tick signer s op b answer.2)
  else
    let b := localBit signer s op
    (b, tick signer s op b s.env)

/-- Each responder step is allowed in the crash model. -/
theorem respond_replies (hash : W → D) (signer : Option W) (script : Script W S)
    (s : Frame W D S) (op : Op) :
    let a := respond signer script s op
    let x := signer.getD s.mem.packet
    Recovery.replies hash s.mem (Recovery.effect op) a.1 x ∧
      a.2.mem = Recovery.update s.mem (Recovery.effect op) a.1 x := by
  cases op <;> simp [Recovery.replies, Recovery.possible, Recovery.effect, respond,
    common, tick, localBit] <;> grind

def Loaded (w : W) (a b : Frame W D S) : Prop :=
  a = b ∧ a.mem = ⟨.selected w,w⟩ ∧ a.loaded = true ∧ ∀ x ∈ a.sent, x = w

theorem positive_probe (w : W) (script : Script W S) {a b : Frame W D S}
    (h : Loaded w a b) : respond (some w) script a .hasWire = (true,a) := by
  rcases a with ⟨mem,l,t,u⟩
  have hw : mem = _ := h.2.1
  subst mem
  simp [respond,common,localBit,tick,Recovery.kind,Recovery.update,Recovery.effect]

theorem wire_hosts (w : W) (script : Script W S) :
    Hosts (Loaded (D := D) w) (respond (some w) script) (respond none script) := by
  constructor
  · intro a b h
    rw [positive_probe w script h]
    exact ⟨rfl,h⟩
  intro a b h op visible
  obtain ⟨rfl,wire,loaded,sent⟩ := h
  cases op <;> simp [common] at visible
  all_goals
    simp [respond,common,tick,Loaded,Recovery.update,Recovery.effect,Recovery.kind,
      wire,loaded] <;> grind

/-- Check each predicted branch against the concrete responder. -/
def follow {T : Type} (f : T → Op → Bool × T) : T → List (Op × Bool) → Option T
  | s, [] => some s
  | s, (a,b)::rest =>
    let r := f s a
    if b = r.1 then follow f r.2 rest else none

theorem publication_loads (w scratch : W) (e : S) (script : Script W S) :
    follow (respond (some w) script) (fresh (.empty : Recovery.Journal W D) scratch e) signed =
      some (ready w e) := by rfl

theorem read_loads (w scratch : W) (e : S) (script : Script W S) :
    follow (respond none script) (fresh (.selected w : Recovery.Journal W D) scratch e) reopened =
      some (ready w e) := by rfl

def appendTrace {T : Type} (t : List (Op × Bool)) (q : Outcome T) : Outcome T :=
  (t ++ q.1, q.2)

/-- Successful replay of the branch labels and machine state relates
a full entry run to continuation execution. Locating the PC alone does not. -/
private theorem joinRun {T : Type} (f : T → Op → Bool × T)
    {p q s u t} (control : seek p t = some q) (replay : follow f s t = some u) :
    run f p s = appendTrace t (run f q u) := by
  induction t generalizing s p with
  | nil =>
    simp [follow] at replay
    simp [seek] at control
    subst_vars
    rfl
  | cons event rest ih =>
    obtain ⟨a,b⟩ := event
    cases p with
    | done | refuse => simp [seek] at control
    | step op y n =>
      by_cases h : op = a
      · subst op
        simp only [seek, ↓reduceIte] at control
        simp only [follow] at replay
        split at replay
        · rename_i hb
          subst b
          cases ha : (f s a).1 with
          | true | false =>
            simp [ha] at control
            simp [run, ha, ih control replay, appendTrace]
        · contradiction
      · simp [seek,h] at control

private theorem entry {T : Type} (f : T → Op → Bool × T)
    {p q s u t out} (control : seek p t = some q) (replay : follow f s t = some u)
    (residual : continueFrom (compile p) t f u = some out) :
    exec f (compile p) s = some (appendTrace t out) := by
  rcases compile_prefix p t with ⟨bad,_⟩ | ⟨q',pc,h,loc,sim⟩
  · rw [control] at bad; contradiction
  cases Option.some.inj (control.symm.trans h)
  simp only [continueFrom,loc,Option.bind_some,sim.correct f u sim.bound] at residual
  rw [compile_correct,joinRun f control replay,Option.some.inj residual]

/-- Agreement of compiled runs after successful ordinary admission,
under the model responder `respond`, whose `localBit` answers every
admission check in the admitting direction and decides claim, read and key operations
from the model journal. The relay may start with unrelated scratch and no
worker signing result. Only the worker's private legacy probe stutters.
All subsequent public operations, answers, the terminal outcome and
the actual broadcast operands agree. The script can adapt to its own
prior observations. -/
theorem compiled_from_entry (w oldScratch newScratch : W) (e : S) (script : Script W S) :
    ∃ a b : Outcome (Frame W D S),
      exec (respond (some w) script) (compile worker) (fresh .empty oldScratch e) =
        some (appendTrace signed a) ∧
      exec (respond none script) (compile relay) (fresh (.selected w) newScratch e) =
        some (appendTrace reopened b) ∧
      Agrees (Loaded w) a b ∧ a.2.2.sent = b.2.2.sent ∧
      ∀ x ∈ b.2.2.sent, x = w := by
  have sync : Loaded (D := D) w (ready w e) (ready w e) :=
    ⟨rfl, rfl, rfl, by simp [ready]⟩
  obtain ⟨a,b,l,r,h⟩ := compiled_handoff (wire_hosts w script) sync selected admitted
  have eq := h.2.2.1
  exact ⟨a,b,
    entry _ selected (publication_loads w oldScratch e script) l,
    entry _ admitted (read_loads w newScratch e script) r,
    h, congrArg Frame.sent eq, eq ▸ h.2.2.2.2.2⟩

/-- The relay has no fallback to a signing operation on an old journal.
It stops at readClaim before contacting the reconciliation script. -/
theorem legacy_refuses (d : D) (junk : W) (e : S) (script : Script W S) :
    let s := fresh (.legacy d) junk e
    exec (respond none script) (compile relay) s =
      some (reopened.dropLast ++ [(.readClaim,false)],false,s) := by
  dsimp only
  rw [compile_correct]
  rfl

/-- Dropping the successful read from the relay opening and then
querying the receipt is not a path from the compiled entry. -/
theorem read_required :
    ∀ b, locate (compile relay) (reopened.dropLast ++ [(.receipt,b)]) = none := by
  intro b
  have absent : seek relay (reopened.dropLast ++ [(.receipt,b)]) = none := by
    cases b <;> decide +kernel
  rcases compile_prefix relay (reopened.dropLast ++ [(.receipt,b)]) with
    h | ⟨_,_,ok,_⟩
  · exact h.2
  rw [absent] at ok
  contradiction

/-! The next control distinguishes a dynamic residual from an unchecked
PC jump. The receipt is missing, no transaction is known, the nonce and
margin checks pass, and the broadcast itself answers negatively. -/

private def tryOnce {W : Type} : Script W Unit :=
  fun s op _ => (match op with
    | .receipt | .known | .broadcast => false
    | _ => true, s)

private def beforeSend := reopened ++ [(.receipt,false),(.openForRetry,true),
    (.known,false),(.nonceMatches,true),(.latestMargin,true),(.exactWire,true)]

private def sendOnly : Process := .step .broadcast
    (.step .wait (.step .receipt confirm .refuse) .refuse) .refuse

/-- A full run from cold entry sends the archived packet. A naked jump
past the read and validation instead sends the *scratch* operand in this
model. Hence an installation cannot use a stored PC plus a control log
as a substitute for re-running the relay's actual entry. This is not a
claim that the adapter offers a jump API. -/
theorem cold_jump {journalDigest : Type} (w junk : W) (different : w ≠ junk) :
    let cold := fresh (.selected w : Recovery.Journal W journalDigest) junk ()
    let code := compile relay
    let f := respond none tryOnce (W := W) (D := journalDigest)
    ∃ a b, exec f code cold = some a ∧ continueFrom code beforeSend f cold = some b ∧
      a.2.2.sent = [w] ∧ b.2.2.sent = [junk] ∧ a.2.2.sent ≠ b.2.2.sent := by
  dsimp only
  let cold := fresh (.selected w : Recovery.Journal W journalDigest) junk ()
  let f := respond none tryOnce (W := W) (D := journalDigest)
  have seekSend : seek relay beforeSend = some sendOnly := by decide +kernel
  have jump : continueFrom (compile relay) beforeSend f cold = some (run f sendOnly cold) := by
    rcases compile_prefix relay beforeSend with ⟨bad,_⟩ | ⟨_,_,found,hit,sim⟩
    · rw [seekSend] at bad; contradiction
    cases Option.some.inj (found.symm.trans seekSend)
    simp only [continueFrom,hit,Option.bind_some]
    exact sim.correct f cold sim.bound
  refine ⟨_,_,compile_correct f relay cold,jump,rfl,rfl,?_⟩
  change [w] ≠ [junk]
  simpa

end Lease.Handoff

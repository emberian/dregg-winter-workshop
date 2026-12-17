import PrivateContinuation
import Dsig.Tactics.StdAxioms

/-!
# Owner-pinned replay of an adaptive R1 pass

The owner commits to the ordered clear trace before the last dispatch.
The first digest is `stapled_prompt_digest_for_tokens`, BLAKE3 in the
DRGSTPL1/prompt/v1 context. It then alternately commits to the raw bits
of x_rot and the actual opened projection. Dispatch 96 commits to X96,
but does not yet have Y96. No worker signature or packet from 1..95 is
an input to local reconstruction.

Only the 32-byte accumulator is retained. The inductive tape is a proof
object for the inputs actually fed to it. Equality of the final digests
implies agreement with the local model at every prior step, or exhibits
a collision at *aligned inputs on the two tapes*. No global injectivity
of a finite hash is assumed. The host must authenticate the original
accumulator independently of the replay, preserve the exact bit strings,
pin the rest of the order and implement the same deterministic decoder.
-/

namespace PrivateTrace
open PrivateContinuation
set_option autoImplicit false

abbrev Words := List UInt32
abbrev Bytes := List UInt8
abbrev Hash := Vector UInt8 32

/-- The prompt context and the ordinary trace compression may be
different algorithms. Their inputs are explicit bytes in both cases. -/
structure Scheme where
  prompt : Bytes → Hash
  link : Bytes → Hash

def le64 (n : Nat) : Bytes :=
  (List.range 8).map fun i => (n / 256^i).toUInt8

def le32 (n : UInt32) : Bytes :=
  [n.toNat.toUInt8, (n.toNat / 256).toUInt8,
   (n.toNat / 65536).toUInt8, (n.toNat / 16777216).toUInt8]

/-- The length counts elements. The words are token IDs at the root
and `f32::to_bits` at every subsequent frame, including the clear scale
information that can be lost by quantization. -/
def payload (words : Words) : Bytes := le64 words.length ++ words.flatMap le32

theorem le32_exact {x y : UInt32} (h : le32 x = le32 y) : x = y := by
  simp only [le32, List.cons.injEq] at h
  obtain ⟨a,b,c,d,_⟩ := h
  have eq {u v : Nat} (same : u.toUInt8 = v.toUInt8) : u % 256 = v % 256 := by
    simpa using congrArg UInt8.toNat same
  have h0 := eq a
  have h1 := eq b
  have h2 := eq c
  have h3 := eq d
  have hx : x.toNat < 4294967296 := x.toNat_lt_size
  have hy : y.toNat < 4294967296 := y.toNat_lt_size
  apply UInt32.toNat_inj.mp
  omega

private theorem words_exact {x y : Words}
    (h : x.flatMap le32 = y.flatMap le32) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [le32]
  | cons a xs ih =>
    cases y with
    | nil => simp [le32] at h
    | cons b ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      obtain ⟨first,rest⟩ := List.append_inj h (by simp [le32])
      rw [le32_exact first,ih rest]

theorem payload_exact {x y : Words} (h : payload x = payload y) : x = y := by
  exact words_exact (List.append_inj_right h (by simp [le64]))

/-- Byte input to SHA-256 in `examples/conditional/private_resume.rs`.
The frame count is in elements, not bytes. -/
def packet (prev : Hash) (kind : UInt8) (seq : Nat) (words : Words) : Bytes :=
  "DWW/R1/TRACE/v1".toUTF8.toList ++ (prev.toList ++
    (kind :: (le64 seq ++ payload words)))

/-- Frame k is zero-based. Indices on the wire are one-based. -/
def frame (k : Nat) (prev : Hash) (words : Words) : Bytes :=
  packet prev (if k % 2 = 0 then 88 else 89) (k/2+1) words

theorem interleaved (n : Nat) (p : Hash) (x : Words) :
    frame (2*n) p x = packet p 88 (n+1) x ∧
    frame (2*n+1) p x = packet p 89 (n+1) x := by
  have odd : (2*n+1) % 2 ≠ 0 := by omega
  have halves : (2*n+1) / 2 = n := by omega
  have even : 2*n / 2 = n := by omega
  simp [frame, odd, halves, even]

theorem frame_exact {k : Nat} {p q : Hash} {x y : Words}
    (h : frame k p x = frame k q y) : p = q ∧ x = y := by
  simp only [frame,packet,List.append_right_inj] at h
  obtain ⟨prev,rest⟩ := List.append_inj h (by simp)
  simp only [List.cons.injEq,List.append_right_inj] at rest
  exact ⟨Vector.toList_inj.mp prev,payload_exact rest.2⟩

/-- The index counts vector frames, excluding the prompt. -/
inductive Tape : Nat → Type where
  | start (prompt : Words) : Tape 0
  | push {k : Nat} (past : Tape k) (words : Words) : Tape (k+1)

def root (h : Scheme) : {n : Nat} → Tape n → Hash
  | _, .start p => h.prompt (payload p)
  | _, @Tape.push k past words => h.link (frame k (root h past) words)

/-- Each witness contains two different actual byte strings with equal
hashes, or points one frame back on these same two executions. -/
inductive Collision (h : Scheme) : {n : Nat} → Tape n → Tape n → Prop where
  | prompt {p q : Words} (different : payload p ≠ payload q)
      (same : h.prompt (payload p) = h.prompt (payload q)) :
      Collision h (.start p) (.start q)
  | link {n : Nat} {p q : Tape n} {x y : Words}
      (different : frame n (root h p) x ≠ frame n (root h q) y)
      (same : h.link (frame n (root h p) x) = h.link (frame n (root h q) y)) :
      Collision h (.push p x) (.push q y)
  | earlier {n : Nat} {p q : Tape n} {x y : Words}
      (older : Collision h p q) : Collision h (.push p x) (.push q y)

theorem binding {h : Scheme} {n : Nat} {a b : Tape n} (same : root h a = root h b) :
    a = b ∨ Collision h a b := by
  induction a with
  | start p =>
    cases b with
    | start q =>
      by_cases eq : payload p = payload q
      · exact .inl (congrArg Tape.start (payload_exact eq))
      · exact .inr (.prompt eq same)
  | @push k a x ih =>
    cases b with
    | push b y =>
      by_cases eq : frame k (root h a) x = frame k (root h b) y
      · obtain ⟨heads, values⟩ := frame_exact eq
        rcases ih heads with rfl | clash
        · exact .inl (by rw [values])
        · exact .inr (.earlier clash)
      · exact .inr (.link eq same)

/-- Fixed model, arithmetic profile, channel and identity pins are captured
by the decoder. The two callers may initially supply *different* prompts.
Token IDs, activation vectors and projection vectors contain raw u32s. -/
abbrev Pass (S K Q R T : Type) := Decoder Words S K Words Q R Words T
variable {S K Q R T H : Type} (D : Pass S K Q R T)

/-- The original pass. Each actual clear result determines the next state.
In particular the constructor does not require that this result agree with
the model, that later activations coincide, or that the old responses are
available at restart. -/
inductive Live (prompt : Words) : (n : Nat) → S → Tape (2*n) → Prop where
  | start : Live prompt 0 (D.prefill prompt) (.start prompt)
  | step {n : Nat} {s : S} {t : Tape (2*n)} {k : K} {q : Q} {r : R} {v : Words}
      (past : Live prompt n s t)
      (actual : Opened D prompt (n+1) s k q r v) :
      Live prompt (n+1) (D.advance prompt (n+1) s v)
        (.push (.push t (D.activation prompt (n+1) s)) v)

/-- Proof tape of the local prefix. It depends only on the decoder and
the returning user's prompt, never on the live execution. -/
def localTape (prompt : Words) : (n : Nat) → Tape (2*n)
  | 0 => .start prompt
  | n+1 =>
    let s := rebuild D prompt n
    .push (.push (localTape prompt n) (D.activation prompt (n+1) s))
      (ideal D prompt (n+1) s)

/-- X_(n+1) is present in the owner's pre-dispatch record. The response
for that projection has not yet happened and is excluded. -/
def dispatch (prompt : Words) (n : Nat) (s : S) (t : Tape (2*n)) : Tape (2*n+1) :=
  .push t (D.activation prompt (n+1) s)

def replay (prompt : Words) (n : Nat) : Tape (2*n+1) :=
  dispatch D prompt n (rebuild D prompt n) (localTape D prompt n)

variable {h : Scheme} {c w : Words} {n : Nat} {s : S} {t : Tape (2*n)}

/-- The prior arithmetic premise of `PrivateContinuation.reconstruct`
follows one result at a time from the original execution and tape identity. -/
theorem agreement (past : Live D c n s t) (same : t = localTape D w n) :
    c = w ∧ Agreed D c n s := by
  induction past with
  | start =>
    rw [localTape] at same
    exact ⟨Tape.start.inj same, .start⟩
  | step _ actual ih =>
    rw [localTape] at same
    obtain ⟨xx,out⟩ := Tape.push.inj same
    obtain ⟨old,_⟩ := Tape.push.inj xx
    obtain ⟨rfl,agreed⟩ := ih old
    rw [reconstruct D agreed] at out
    exact ⟨rfl,.step agreed actual out⟩

/-- The independently pinned clear trace is sufficient for the entire
hidden decoder state at the cut, including activation scale, recurrent
state and residuals. A false match yields two different byte inputs at
a specific prompt or vector frame with a common hash. -/
theorem dispatch_exact (past : Live D c n s t)
    (matched : root h (dispatch D c n s t) = root h (replay D w n)) :
    Collision h (dispatch D c n s t) (replay D w n) ∨
    (c = w ∧ t = localTape D w n ∧
      D.activation c (n+1) s = D.activation w (n+1) (rebuild D w n) ∧
      s = rebuild D w n ∧ Agreed D c n s) := by
  rcases binding matched with same | clash
  · obtain ⟨before,act⟩ := Tape.push.inj same
    obtain ⟨rfl,exactPrefix⟩ := agreement D past before
    exact .inr ⟨rfl,before,act,(reconstruct D exactPrefix).symm,exactPrefix⟩
  · exact .inl clash

/-- A single streaming pass. Only the decoder state and 32-byte trace
accumulator survive each local projection. Neither previous values nor
a full proof tape need to be allocated by a reader. -/
def fold (hash : Scheme) (p : Words) : Nat → S × Hash
  | 0 => (D.prefill p, hash.prompt (payload p))
  | n+1 =>
    let prior := fold hash p n
    let x := D.activation p (n+1) prior.1
    let y := D.reference p (n+1) x
    let input := hash.link (frame (2*n) prior.2 x)
    (D.advance p (n+1) prior.1 y, hash.link (frame (2*n+1) input y))

theorem fold_exact (hash : Scheme) (p : Words) (i : Nat) :
    fold D hash p i = (rebuild D p i,root hash (localTape D p i)) := by
  induction i with
  | zero => rfl
  | succ n ih => rw [fold,ih]; rfl

variable [DecidableEq Q] [DecidableEq H]
    (digest : Pending Words K Q → H) (receipt : R → H)

/-- Reader-side barrier. It checks the two pins, folds the local prefix,
then checks X96 against the pre-dispatch trace before passing any worker
answer to the opening operation. -/
def read (hash : Scheme) (ownerTrace : Hash) (orderPin answerPin : H)
    (p : Pending Words K Q) (answer : Option R) : Option (Result Q R Words T) := do
  let r ← answer
  if p.seq ≠ 96 ∨ digest p ≠ orderPin ∨ receipt r ≠ answerPin then none else
  let prior := fold D hash p.order 95
  let here := hash.link (frame 190 prior.2 (D.activation p.order 96 prior.1))
  if here = ownerTrace then reopen D p prior.1 r else none

theorem read_eq (hash : Scheme) (ownerTrace : Hash) (orderPin answerPin : H)
    (p : Pending Words K Q) (answer : Option R) :
    read D digest receipt hash ownerTrace orderPin answerPin p answer =
      if p.seq = 96 ∧ root hash (replay D p.order 95) = ownerTrace then
        selected D digest receipt orderPin answerPin p answer
      else none := by
  cases answer with
  | none => simp [selected,read]
  | some r =>
    by_cases seq : p.seq = 96
    · by_cases pin : digest p = orderPin <;> by_cases reply : receipt r = answerPin <;>
        simp [read,selected,recover,replay,dispatch,fold_exact,seq,pin,reply,root]
    · simp [read,seq]

/-- Complete positive case. Arbitrary prior actual openings are sufficient.
Only the final answer is checked directly against the local model here.
An equal trace gives the exact token the interactive decoder would return,
or a collision. No `Agreed` hypothesis appears. -/
theorem token96 {u : Tape (2*95)} {k : K} {q : Q} {r : R} {v : Words}
    (past : Live D c 95 s u)
    (matched : root h (dispatch D c 95 s u) = root h (replay D w 95))
    (opened : Opened D c 96 s k q r v)
    (last : v = ideal D c 96 s) :
    let original : Pending Words K Q := ⟨c,96,k,q⟩
    let restored : Pending Words K Q := ⟨w,96,k,q⟩
    Collision h (dispatch D c 95 s u) (replay D w 95) ∨
    read D digest receipt h (root h (dispatch D c 95 s u)) (digest original)
      (receipt r) restored (some r) =
      some ⟨96,q,r,v,some (D.finish c (D.advance c 96 s v))⟩ := by
  rcases dispatch_exact D past matched with clash | ⟨rfl,_,_,_,agreed⟩
  · exact .inl clash
  · right
    simp only [read_eq, matched, and_self, ite_true]
    exact PrivateContinuation.token96 D digest receipt agreed opened last

/-- Conversely a successful cold read identifies the decoded final
projection and token of the original computation. No hypothesis of
clear arithmetic agreement is required for any projection, including
the last. A mismatch localizes to one of three concrete bindings:
the trace frames, the owner's capsule, or the selected worker packet. -/
theorem accepted96 {u : Tape (2*95)} {k : K} {q : Q} {r : R}
    {restored : Pending Words K Q} {answer : Option R} {z : Result Q R Words T}
    (past : Live D c 95 s u)
    (ok : read D digest receipt h (root h (dispatch D c 95 s u))
      (digest ⟨c,96,k,q⟩) (receipt r) restored answer = some z) :
    let original : Pending Words K Q := ⟨c,96,k,q⟩
    Collision h (dispatch D c 95 s u) (replay D restored.order 95) ∨
    (restored ≠ original ∧ digest restored = digest original) ∨
    (∃ other, answer = some other ∧ other ≠ r ∧ receipt other = receipt r) ∨
    (restored = original ∧ answer = some r ∧ u = localTape D c 95 ∧
      s = rebuild D c 95 ∧ Opened D c 96 s k q r z.projection ∧
      z.projection = ideal D c 96 s ∧ z.seq = 96 ∧ z.request = q ∧ z.receipt = r ∧
      Agreed D c 96 (D.advance c 96 s z.projection) ∧
      z.token = some (D.finish c (D.advance c 96 s z.projection))) := by
  rw [read_eq] at ok
  split at ok
  next matched =>
    rcases dispatch_exact D past matched.2.symm with clash | ⟨_,tape,_,state,agreed⟩
    · exact .inl clash
    right
    rcases selection_exact D digest receipt ok with archive | signed | ⟨rfl,replied,_,result⟩
    · exact .inl archive
    · exact .inr (.inl signed)
    · right
      right
      obtain ⟨_, _, _, _, same, opened, rfl⟩ := (recover_iff D digest).mp result
      cases same
      change Opened D c 96 (rebuild D c 95) k q r (ideal D c 96 (rebuild D c 95)) at opened
      change s = rebuild D c 95 at state
      subst s
      exact ⟨rfl, replied, tape, rfl, opened, rfl, rfl, rfl, rfl, .step agreed opened rfl, rfl⟩
  · contradiction

#assert_std_axioms le32_exact payload_exact interleaved frame_exact binding agreement dispatch_exact
  fold_exact read_eq token96 accepted96

end PrivateTrace

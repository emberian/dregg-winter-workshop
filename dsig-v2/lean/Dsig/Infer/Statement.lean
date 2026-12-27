import Dsig.Infer.Model

/-! # `Dsig.Infer.Statement`: what a token certificate establishes

A model is a `Step`: the integer program of one token with its input and output layout
(`Dsig.Infer.stepProg`). Its commitment is the pin of the emitted file, which fixes the program,
its tables and its weights.

**Sessions.** `session s invT prompt draws` is the canonical generation from a fresh state: the
prompt tokens are fed at positions `0 ..`, the token sampled at the last prompt position with
`draws[0]` is fed next, and so on. Every step is `Prog.run` of the step program on
`stepInputs`: the one-hot token, the one-hot position and its mask, the draw, the inverse
temperature, and the state the previous step output. `draws` is the public 32-bit randomness of
each sample; a statement names how it is derived (a beacon, a seed), and the program only reads
the number.

**Statements.**
* `StepClaim.holds`: the step program on this token, position, draw, temperature and state gives
  this next state and this token. A step proof (`clear_infer::Model::verify_step`) is of one
  such claim; the states are public, or named by their digests.
* `BlockClaim.holds`: these `n` tokens are `session` of this prompt and these draws. A block
  proof (`clear_infer::Model::verify_block`) is one proof over the step's circuit instanced at
  every position, each instance reading the state and one-hot token the one before it output:
  the wiring `linked` states.
* `claims_give_session`: a receiver that checked one step claim per position, each fed the
  state and (after the prompt) the token of the one before, holds the session's tokens.

**What it does not establish.** Nothing is hidden: prompt, draws, tokens and (in a step claim)
the state are public, and the weights are in the model file. Nothing is said about the machine
that ran the model, about time, or about any model other than the committed program: a
floating-point implementation of the same architecture is a different function.
-/
namespace Dsig.Infer

set_option autoImplicit false

def oneHot (n i : Nat) : List Int := (List.range n).map fun j => if j = i then 1 else 0

/-- The inputs of a step in segment order. `state` holds the segments already written; the rest
are zero. -/
def stepInputs (s : Step) (tok pos : Nat) (draw invT : Int) (state : List (String × List Int)) : List Int :=
  s.ins.flatMap fun (name, n) =>
    if name == "tok" then oneHot n tok
    else if name == "pos" then oneHot n pos
    else if name == "mask" then (List.range n).map fun j => if j ≤ pos then 1 else 0
    else if name == "draw" then [draw]
    else if name == "invT" then [invT]
    else match state.find? (·.1 == name) with
      | some (_, v) => v
      | none => List.replicate n 0

/-- Split a step's outputs by segment. -/
def splitOuts (s : Step) (outs : List Int) : List (String × List Int) :=
  (s.outs.foldl (fun (acc : List (String × List Int) × List Int) seg =>
    (acc.1 ++ [(seg.1, acc.2.take seg.2)], acc.2.drop seg.2)) ([], outs)).1

/-- Feed the prompt, then feed each sampled token back: the sampled tokens. `run` is the step
function on a full input vector. -/
def chain (s : Step) (run : List Int → List Int) (invT : Int) (prompt : List Nat) (draws : List Int) : List Nat :=
  let k := prompt.length
  let go := (List.range (k + draws.length - 1)).foldl
    (fun (acc : List (String × List Int) × Nat × List Nat) t =>
      let (state, last, toks) := acc
      let tok := if t < k then prompt.getD t 0 else last
      let draw := if k ≤ t + 1 then draws.getD (t + 1 - k) 0 else 0
      let outs := splitOuts s (run (stepInputs s tok t draw invT state))
      let sampled : Nat := match outs.find? (fun o => o.1 == "tok") with
        | some o => (o.2.headD 0).toNat
        | none => 0
      (outs.filter (fun o => o.1.startsWith "state:"), sampled, if k ≤ t + 1 then toks ++ [sampled] else toks))
    ([], 0, [])
  go.2.2

/-- The step function of a model on a token, position, draw and state: the next state by
segment, and the sampled token. -/
def stepFn (s : Step) (invT : Int) (tok pos : Nat) (draw : Int) (state : List (String × List Int)) :
    List (String × List Int) × Nat :=
  let outs := splitOuts s (s.prog.run (stepInputs s tok pos draw invT state))
  let sampled : Nat := match outs.find? (fun o => o.1 == "tok") with
    | some o => (o.2.headD 0).toNat
    | none => 0
  (outs.filter (fun o => o.1.startsWith "state:"), sampled)

/-- The canonical generation: the tokens sampled after a prompt, one per draw. -/
def session (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int) : List Nat :=
  chain s s.prog.run invT prompt draws

/-- One step of a session, as a receiver states it. -/
structure StepClaim where
  invT : Int
  tok : Nat
  pos : Nat
  draw : Int
  stateIn : List (String × List Int)
  stateOut : List (String × List Int)
  token : Nat

def StepClaim.holds (s : Step) (c : StepClaim) : Prop :=
  stepFn s c.invT c.tok c.pos c.draw c.stateIn = (c.stateOut, c.token)

/-- A block of tokens from a fresh session. -/
structure BlockClaim where
  invT : Int
  prompt : List Nat
  draws : List Int
  tokens : List Nat

def BlockClaim.holds (s : Step) (c : BlockClaim) : Prop :=
  c.tokens = session s c.invT c.prompt c.draws

/-- The state, last sampled token and sampled tokens after the first `m` positions of a
session. -/
def sessionState (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int) (m : Nat) :
    List (String × List Int) × Nat × List Nat :=
  (List.range m).foldl
    (fun (acc : List (String × List Int) × Nat × List Nat) t =>
      let tok := if t < prompt.length then prompt.getD t 0 else acc.2.1
      let draw := if prompt.length ≤ t + 1 then draws.getD (t + 1 - prompt.length) 0 else 0
      let r := stepFn s invT tok t draw acc.1
      (r.1, r.2, if prompt.length ≤ t + 1 then acc.2.2 ++ [r.2] else acc.2.2))
    ([], 0, [])

theorem session_eq (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int) :
    session s invT prompt draws = (sessionState s invT prompt draws (prompt.length + draws.length - 1)).2.2 := by
  rfl

/-- The claims a receiver of per-step proofs holds: claim `t` is at position `t`, is fed the
prompt token or the token the claim before it sampled, the draw of its sample, and the state
the claim before it output (the first, the empty state). -/
def linked (invT : Int) (prompt : List Nat) (draws : List Int) :
    List StepClaim → Nat → List (String × List Int) → Nat → Prop
  | [], _, _, _ => True
  | c :: cs, t, state, last =>
    c.invT = invT ∧ c.pos = t ∧ c.stateIn = state ∧
      c.tok = (if t < prompt.length then prompt.getD t 0 else last) ∧
      c.draw = (if prompt.length ≤ t + 1 then draws.getD (t + 1 - prompt.length) 0 else 0) ∧
      linked invT prompt draws cs (t + 1) c.stateOut c.token

/-- The sampled tokens a list of claims carries, from position `t` on. -/
def sampledFrom (k : Nat) : List StepClaim → Nat → List Nat
  | [], _ => []
  | c :: cs, t => (if k ≤ t + 1 then [c.token] else []) ++ sampledFrom k cs (t + 1)

theorem sessionState_succ (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int) (m : Nat) :
    sessionState s invT prompt draws (m + 1) =
      (let acc := sessionState s invT prompt draws m
       let tok := if m < prompt.length then prompt.getD m 0 else acc.2.1
       let draw := if prompt.length ≤ m + 1 then draws.getD (m + 1 - prompt.length) 0 else 0
       let r := stepFn s invT tok m draw acc.1
       (r.1, r.2, if prompt.length ≤ m + 1 then acc.2.2 ++ [r.2] else acc.2.2)) := by
  simp only [sessionState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Linked claims that hold extend the session state position by position. -/
theorem linked_sessionState (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int) :
    ∀ (cs : List StepClaim) (t : Nat),
      linked invT prompt draws cs t (sessionState s invT prompt draws t).1
        (sessionState s invT prompt draws t).2.1 →
      (∀ c ∈ cs, c.holds s) →
      (sessionState s invT prompt draws (t + cs.length)).2.2 =
        (sessionState s invT prompt draws t).2.2 ++ sampledFrom prompt.length cs t
  | [], t, _, _ => by simp [sampledFrom]
  | c :: cs, t, hl, hh => by
    obtain ⟨hinv, hpos, hst, htok, hdraw, hrest⟩ := hl
    have hc : c.holds s := hh c (List.mem_cons_self ..)
    have hstep : sessionState s invT prompt draws (t + 1) =
        (c.stateOut, c.token,
          if prompt.length ≤ t + 1 then (sessionState s invT prompt draws t).2.2 ++ [c.token]
          else (sessionState s invT prompt draws t).2.2) := by
      rw [sessionState_succ]
      simp only [StepClaim.holds] at hc
      rw [hinv, htok, hpos, hdraw, hst] at hc
      simp only [hc]
    have ih := linked_sessionState s invT prompt draws cs (t + 1)
      (by rw [hstep]; exact hrest) (fun c' hc' => hh c' (List.mem_cons_of_mem _ hc'))
    rw [List.length_cons, show t + (cs.length + 1) = t + 1 + cs.length by omega, ih, hstep]
    simp only [sampledFrom]
    split <;> simp

/-- **Per-step claims give the session.** A receiver that checked `k + n - 1` linked step claims
from the empty state holds exactly the tokens of `session`: the block claim holds of them. -/
theorem claims_give_session (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int)
    (cs : List StepClaim) (hlen : cs.length = prompt.length + draws.length - 1)
    (hl : linked invT prompt draws cs 0 [] 0) (hh : ∀ c ∈ cs, c.holds s) :
    BlockClaim.holds s ⟨invT, prompt, draws, sampledFrom prompt.length cs 0⟩ := by
  have h := linked_sessionState s invT prompt draws cs 0 (by simpa [sessionState] using hl) hh
  simp only [BlockClaim.holds, session_eq, ← hlen]
  simpa [sessionState] using h.symm


/-- Check each incoming state and token against the previous output, using
the prompt until the first sampled position. -/
def checkLinks (invT : Int) (prompt : List Nat) (draws : List Int) :
    List StepClaim → Nat → List (String × List Int) → Nat → Bool
  | [], _, _, _ => true
  | c :: cs, t, state, last =>
    decide (c.invT = invT) && decide (c.pos = t) && decide (c.stateIn = state) &&
      decide (c.tok = if t < prompt.length then prompt.getD t 0 else last) &&
      decide (c.draw = if prompt.length ≤ t + 1 then draws.getD (t + 1 - prompt.length) 0 else 0) &&
      checkLinks invT prompt draws cs (t + 1) c.stateOut c.token

theorem linked_of_check {invT : Int} {prompt : List Nat} {draws : List Int} {cs : List StepClaim}
    {t : Nat} {state : List (String × List Int)} {last : Nat}
    (h : checkLinks invT prompt draws cs t state last = true) :
    linked invT prompt draws cs t state last := by
  induction cs generalizing t state last with
  | nil => trivial
  | cons c cs ih =>
    simp only [checkLinks, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ih h.2.2.2.2.2⟩

theorem checked_session (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int)
    (cs : List StepClaim) (hlen : cs.length = prompt.length + draws.length - 1)
    (hl : checkLinks invT prompt draws cs 0 [] 0 = true) (hh : ∀ c ∈ cs, c.holds s) :
    BlockClaim.holds s ⟨invT, prompt, draws, sampledFrom prompt.length cs 0⟩ :=
  claims_give_session s invT prompt draws cs hlen (linked_of_check hl) hh

end Dsig.Infer

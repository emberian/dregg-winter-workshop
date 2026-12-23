-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.ChoreoTranscript` — a public-coin protocol written once, and its two endpoints

The spine's protocols are written twice, as a prover and as a verifier, and the two must agree on
which message comes when and how many field elements it has. Here a protocol is written once, as a
**choreography**, and both parties are computed from it.

* **Messages** (`MsgShape`, `MsgShape.Val`). A message's shape is a field element, `n` field
  elements, or a pair of shapes; its values are a type computed from the shape, so a message of
  shape `vec n` has `n` elements because it is a `Vec R n`, with no length hypothesis beside it.
* **Protocols** (`Spec`, `Transcript`). A protocol is the list of its moves: the prover sends a
  message of a shape, or the verifier draws `n` coins. The moves are fixed in advance (a list, not a
  tree branching on what was sent): no protocol of the spine chooses a later message's shape from an
  earlier message, and with a list the number of field elements a prover sends is a function of the
  protocol alone (`sentLen`). A transcript is a value of the type computed from the list.
* **Choreographies** (`Choreo`). The moves in order, each binding what it produced for everything
  after it: `send s msg k` (the prover computes a message from its private state, the rest `k x` is
  a function of the message), `coins n k` (the rest is a function of the coins), `check name ok k`
  (a verifier check, a Boolean of what is bound so far), `update` (a private prover step) and
  `finish out` (the claim the verifier is left with). Scoping is Lean's: a prover message is a
  closure outside the binder of every later coin, a check or a coin is outside the binder of every
  later message.
* **The two endpoints.** `Choreo.toProver` keeps the messages and forgets the checks: a
  `ProverEndpoint`, which at a `send` holds a message and at `coins` is a function of them.
  `Choreo.toPublic` forgets the prover's state and its closures: a `Public`, which is a function of
  each message and each coin and holds the checks. The coins come from a `CoinSupply`, which at a
  coin move is shown the messages sent before it (a tape of coins ignores them; a Fiat–Shamir
  transcript such as `Dsig.Spine.BinPcsVerify.Transcript` hashes them).
* `epp_runEndpoints_eq_jointRun`: running the prover endpoint against the coin supply and then the
  verifier endpoint on the transcript it made (`runEndpoints`, the two share nothing else) gives
  the transcript, the prover's output and the verdict of running the choreography itself
  (`Choreo.jointRun`).
* **Sequential composition** (`Choreo.bind`, protocol `p₁ ++ p₂`): the second choreography is a
  function of the first's claim. Both projections commute with it (`toPublic_bind`,
  `toProver_bind`), so endpoints composed from the parts' endpoints run to the joint run of the whole
  (`epp_bind`); the composed verifier's checks are the first's on the first part of the transcript
  followed by the second's on the rest (`Public.eval_bind`), so a check of the first part is a
  function of the first part alone.
* **Bounded repetition** (`Choreo.rounds`, protocol `roundsSpec round i n`): rounds `i, …, i + n - 1`
  of a step that threads a claim, by `bind`; `toPublic_rounds`.

The flat list a prover sends and its decoder are `Dsig.Spine.ChoreoTranscriptFlat`; the
round-by-round error of a protocol is `Dsig.Spine.ChoreoTranscriptRbr`; the pointer link's row
exchange as a choreography is `Dsig.Spine.ChoreoTranscriptRowLink`.
-/

namespace Dsig.Spine.Choreo

set_option autoImplicit false

/-! ## 1. Messages with their length in their type -/

/-- `n` field elements. -/
abbrev Vec (R : Type) (n : Nat) : Type := { l : List R // l.length = n }

/-- The shape of a message: one field element, `n` of them, or two messages together. -/
inductive MsgShape where
  | one : MsgShape
  | vec (n : Nat) : MsgShape
  | pair (a b : MsgShape) : MsgShape
  deriving DecidableEq, Repr

namespace MsgShape

/-- The messages of a shape. -/
@[reducible] def Val (R : Type) : MsgShape → Type
  | .one => R
  | .vec n => Vec R n
  | .pair a b => Val R a × Val R b

/-- The number of field elements of a message of this shape. -/
def size : MsgShape → Nat
  | .one => 1
  | .vec n => n
  | .pair a b => a.size + b.size

/-- A message as the field elements sent, in order. -/
def flat {R : Type} : (s : MsgShape) → s.Val R → List R
  | .one, x => [x]
  | .vec _, v => v.val
  | .pair a b, v => a.flat v.1 ++ b.flat v.2

theorem length_flat {R : Type} : ∀ (s : MsgShape) (v : s.Val R), (s.flat v).length = s.size
  | .one, _ => rfl
  | .vec _, v => v.property
  | .pair a b, v => by
    show (a.flat v.1 ++ b.flat v.2).length = a.size + b.size
    rw [List.length_append, length_flat a v.1, length_flat b v.2]

end MsgShape

/-! ## 2. Protocols and transcripts -/

/-- A move: the prover sends a message of a shape, or the verifier draws `n` coins. -/
inductive Move where
  | send (s : MsgShape) : Move
  | coins (n : Nat) : Move
  deriving DecidableEq, Repr

/-- A protocol: its moves in order. -/
abbrev Spec : Type := List Move

/-- The field elements the prover sends in a protocol. -/
def sentLen : Spec → Nat
  | [] => 0
  | .send s :: p => s.size + sentLen p
  | .coins _ :: p => sentLen p

/-- The coins the verifier draws in a protocol. -/
def coinLen : Spec → Nat
  | [] => 0
  | .send _ :: p => coinLen p
  | .coins n :: p => n + coinLen p

/-- The messages a protocol has. -/
def sendCount : Spec → Nat
  | [] => 0
  | .send _ :: p => sendCount p + 1
  | .coins _ :: p => sendCount p

/-- A full transcript of a protocol: every message and every coin, in order. -/
@[reducible] def Transcript (R : Type) : Spec → Type
  | [] => Unit
  | .send s :: p => s.Val R × Transcript R p
  | .coins n :: p => Vec R n × Transcript R p

namespace Transcript

variable {R : Type}

/-- A transcript of `p₁` followed by one of `p₂`. -/
def append : (p₁ p₂ : Spec) → Transcript R p₁ → Transcript R p₂ → Transcript R (p₁ ++ p₂)
  | [], _, _, t₂ => t₂
  | .send _ :: p₁, p₂, t₁, t₂ => (t₁.1, append p₁ p₂ t₁.2 t₂)
  | .coins _ :: p₁, p₂, t₁, t₂ => (t₁.1, append p₁ p₂ t₁.2 t₂)

/-- The part of a transcript of `p₁ ++ p₂` that is a transcript of `p₁`. -/
def take : (p₁ p₂ : Spec) → Transcript R (p₁ ++ p₂) → Transcript R p₁
  | [], _, _ => ()
  | .send _ :: p₁, p₂, t => (t.1, take p₁ p₂ t.2)
  | .coins _ :: p₁, p₂, t => (t.1, take p₁ p₂ t.2)

/-- The part of a transcript of `p₁ ++ p₂` that is a transcript of `p₂`. -/
def drop : (p₁ p₂ : Spec) → Transcript R (p₁ ++ p₂) → Transcript R p₂
  | [], _, t => t
  | .send _ :: p₁, p₂, t => drop p₁ p₂ t.2
  | .coins _ :: p₁, p₂, t => drop p₁ p₂ t.2

theorem append_take_drop : ∀ (p₁ p₂ : Spec) (t : Transcript R (p₁ ++ p₂)),
    append p₁ p₂ (take p₁ p₂ t) (drop p₁ p₂ t) = t
  | [], _, _ => rfl
  | .send _ :: p₁, p₂, t => congrArg (Prod.mk t.1) (append_take_drop p₁ p₂ t.2)
  | .coins _ :: p₁, p₂, t => congrArg (Prod.mk t.1) (append_take_drop p₁ p₂ t.2)

theorem take_append : ∀ (p₁ p₂ : Spec) (t₁ : Transcript R p₁) (t₂ : Transcript R p₂),
    take p₁ p₂ (append p₁ p₂ t₁ t₂) = t₁
  | [], _, _, _ => rfl
  | .send _ :: p₁, p₂, t₁, t₂ => congrArg (Prod.mk t₁.1) (take_append p₁ p₂ t₁.2 t₂)
  | .coins _ :: p₁, p₂, t₁, t₂ => congrArg (Prod.mk t₁.1) (take_append p₁ p₂ t₁.2 t₂)

theorem drop_append : ∀ (p₁ p₂ : Spec) (t₁ : Transcript R p₁) (t₂ : Transcript R p₂),
    drop p₁ p₂ (append p₁ p₂ t₁ t₂) = t₂
  | [], _, _, _ => rfl
  | .send _ :: p₁, p₂, t₁, t₂ => drop_append p₁ p₂ t₁.2 t₂
  | .coins _ :: p₁, p₂, t₁, t₂ => drop_append p₁ p₂ t₁.2 t₂

end Transcript

/-! ## 3. Choreographies and their two projections -/

/-- A verifier check that was made: its name and whether it held. -/
structure Check where
  name : String
  holds : Bool
  deriving DecidableEq, Repr

/-- **A choreography** of the protocol `p` over the field `R`: the prover goes from private state
`P` to `Q`, the verifier is left with a claim of type `Out`. Each `send` and each `coins` binds
its value for the rest; a `check` is a Boolean of what is bound where it stands. -/
inductive Choreo (R : Type) : (P Q Out : Type) → Spec → Type 1 where
  /-- The end: the claim the verifier is left with. -/
  | finish {Q Out : Type} (out : Out) : Choreo R Q Q Out []
  /-- The prover computes a message of shape `s` from its state. -/
  | send {P P' Q Out : Type} (s : MsgShape) {p : Spec} (msg : P → s.Val R × P')
      (k : s.Val R → Choreo R P' Q Out p) : Choreo R P Q Out (Move.send s :: p)
  /-- The verifier draws `n` coins. -/
  | coins {P Q Out : Type} (n : Nat) {p : Spec} (k : Vec R n → Choreo R P Q Out p) :
      Choreo R P Q Out (Move.coins n :: p)
  /-- The verifier checks `ok`. -/
  | check {P Q Out : Type} {p : Spec} (name : String) (ok : Bool) (k : Choreo R P Q Out p) :
      Choreo R P Q Out p
  /-- The prover updates its private state. -/
  | update {P P' Q Out : Type} {p : Spec} (step : P → P') (k : Choreo R P' Q Out p) :
      Choreo R P Q Out p

/-- **The verifier endpoint**: a choreography with the prover's state and closures left out. -/
inductive Public (R Out : Type) : Spec → Type where
  | finish (out : Out) : Public R Out []
  | send (s : MsgShape) {p : Spec} (k : s.Val R → Public R Out p) : Public R Out (Move.send s :: p)
  | coins (n : Nat) {p : Spec} (k : Vec R n → Public R Out p) : Public R Out (Move.coins n :: p)
  | check {p : Spec} (name : String) (ok : Bool) (k : Public R Out p) : Public R Out p

/-- **The prover endpoint**: at a `send` the message and the rest, at `coins` a function of them,
at the end its output. It holds no check. -/
@[reducible] def ProverEndpoint (R OutVal : Type) : Spec → Type
  | [] => OutVal
  | .send s :: p => s.Val R × ProverEndpoint R OutVal p
  | .coins n :: p => Vec R n → ProverEndpoint R OutVal p

/-- A source of coins: at a coin move the coins, at a `send` a function of the message sent. -/
@[reducible] def CoinSupply (R : Type) : Spec → Type
  | [] => Unit
  | .send s :: p => s.Val R → CoinSupply R p
  | .coins n :: p => Vec R n × CoinSupply R p

variable {R : Type}

namespace Choreo

/-- The verifier endpoint of a choreography. -/
def toPublic : {P Q Out : Type} → {p : Spec} → Choreo R P Q Out p → Public R Out p
  | _, _, _, _, .finish out => .finish out
  | _, _, _, _, .send s _ k => .send s fun x => (k x).toPublic
  | _, _, _, _, .coins n k => .coins n fun c => (k c).toPublic
  | _, _, _, _, .check name ok k => .check name ok k.toPublic
  | _, _, _, _, .update _ k => k.toPublic

/-- The prover endpoint of a choreography from a private state. -/
def toProver : {P Q Out : Type} → {p : Spec} → Choreo R P Q Out p → P →
    ProverEndpoint R (Out × Q) p
  | _, _, _, _, .finish out, q => (out, q)
  | _, _, _, _, .send _ msg k, st => ((msg st).1, (k (msg st).1).toProver (msg st).2)
  | _, _, _, _, .coins _ k, st => fun c => (k c).toProver st
  | _, _, _, _, .check _ _ k, st => k.toProver st
  | _, _, _, _, .update step k, st => k.toProver (step st)

end Choreo

/-- What a run produces. -/
structure RunOutcome (R : Type) (p : Spec) (Out Q : Type) where
  transcript : Transcript R p
  proverOut : Out × Q
  /-- The verifier's claim, or `none` when a check failed. -/
  verdict : Option Out

namespace Choreo

/-- The choreography run as one program: messages, coins and checks in the order written.
`ok` is whether every check so far held. -/
def jointRunAux : {P Q Out : Type} → {p : Spec} → Choreo R P Q Out p → P → Bool →
    CoinSupply R p → RunOutcome R p Out Q
  | _, _, _, _, .finish out, q, ok, _ =>
    { transcript := (), proverOut := (out, q), verdict := if ok then some out else none }
  | _, _, _, _, .send _ msg k, st, ok, cs =>
    { transcript := ((msg st).1, ((k (msg st).1).jointRunAux (msg st).2 ok (cs (msg st).1)).transcript)
      proverOut := ((k (msg st).1).jointRunAux (msg st).2 ok (cs (msg st).1)).proverOut
      verdict := ((k (msg st).1).jointRunAux (msg st).2 ok (cs (msg st).1)).verdict }
  | _, _, _, _, .coins _ k, st, ok, cs =>
    { transcript := (cs.1, ((k cs.1).jointRunAux st ok cs.2).transcript)
      proverOut := ((k cs.1).jointRunAux st ok cs.2).proverOut
      verdict := ((k cs.1).jointRunAux st ok cs.2).verdict }
  | _, _, _, _, .check _ b k, st, ok, cs => k.jointRunAux st (ok && b) cs
  | _, _, _, _, .update step k, st, ok, cs => k.jointRunAux (step st) ok cs

/-- **The joint run** of a choreography from the prover's state `wit` on the coins `cs`. -/
def jointRun {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P) (cs : CoinSupply R p) :
    RunOutcome R p Out Q :=
  s.jointRunAux wit true cs

end Choreo

/-- The prover endpoint run against a coin supply: the transcript and the prover's output. -/
def execProver {OutVal : Type} : (p : Spec) → ProverEndpoint R OutVal p → CoinSupply R p →
    Transcript R p × OutVal
  | [], out, _ => ((), out)
  | .send _ :: p, ep, cs => ((ep.1, (execProver p ep.2 (cs ep.1)).1), (execProver p ep.2 (cs ep.1)).2)
  | .coins _ :: p, ep, cs => ((cs.1, (execProver p (ep cs.1) cs.2).1), (execProver p (ep cs.1) cs.2).2)

namespace Public

variable {Out : Type}

/-- The verifier endpoint on a transcript: the checks it made, in order, and its claim. -/
def eval : {p : Spec} → Public R Out p → Transcript R p → List Check × Out
  | _, .finish out, _ => ([], out)
  | _, .send _ k, t => (k t.1).eval t.2
  | _, .coins _ k, t => (k t.1).eval t.2
  | _, .check name ok k, t => (Check.mk name ok :: (k.eval t).1, (k.eval t).2)

/-- Every check held. -/
def accepts {p : Spec} (pub : Public R Out p) (t : Transcript R p) : Bool :=
  (pub.eval t).1.all Check.holds

/-- The verifier's claim, or `none` when a check failed. -/
def verify {p : Spec} (pub : Public R Out p) (t : Transcript R p) : Option Out :=
  if (pub.eval t).1.all Check.holds then some (pub.eval t).2 else none

theorem verify_eq_some_iff {p : Spec} (pub : Public R Out p) (t : Transcript R p) (o : Out) :
    pub.verify t = some o ↔ pub.accepts t = true ∧ (pub.eval t).2 = o := by
  unfold verify accepts
  cases h : (pub.eval t).1.all Check.holds with
  | false => simp
  | true => simp

end Public

/-- **The two endpoints run together.** The prover endpoint makes the transcript against the coin
supply; the verifier endpoint reads that transcript and nothing else. -/
def runEndpoints {Out Q : Type} {p : Spec} (prov : ProverEndpoint R (Out × Q) p)
    (pub : Public R Out p) (cs : CoinSupply R p) : RunOutcome R p Out Q :=
  { transcript := (execProver p prov cs).1
    proverOut := (execProver p prov cs).2
    verdict := pub.verify (execProver p prov cs).1 }

namespace Choreo

/-- The projection theorem with the checks so far carried: the endpoints' run, its verdict gated by
`ok`, is the joint run from `ok`. -/
theorem epp_aux : {P Q Out : Type} → {p : Spec} → (s : Choreo R P Q Out p) → (st : P) →
    (ok : Bool) → (cs : CoinSupply R p) →
    ({ transcript := (execProver p (s.toProver st) cs).1
       proverOut := (execProver p (s.toProver st) cs).2
       verdict :=
        if ok && (s.toPublic.eval (execProver p (s.toProver st) cs).1).1.all Check.holds
        then some (s.toPublic.eval (execProver p (s.toProver st) cs).1).2 else none } :
      RunOutcome R p Out Q) = s.jointRunAux st ok cs
  | _, _, _, _, .finish out, q, ok, _ => by
    cases ok <;> rfl
  | _, Q, Out, _, .send s msg k, st, ok, cs =>
    congrArg
      (fun res : RunOutcome R _ Out Q =>
        ({ transcript := ((msg st).1, res.transcript), proverOut := res.proverOut,
           verdict := res.verdict } : RunOutcome R (Move.send s :: _) Out Q))
      (epp_aux (k (msg st).1) (msg st).2 ok (cs (msg st).1))
  | _, Q, Out, _, .coins n k, st, ok, cs =>
    congrArg
      (fun res : RunOutcome R _ Out Q =>
        ({ transcript := (cs.1, res.transcript), proverOut := res.proverOut,
           verdict := res.verdict } : RunOutcome R (Move.coins n :: _) Out Q))
      (epp_aux (k cs.1) st ok cs.2)
  | _, _, _, _, .check _ b k, st, ok, cs => by
    have h := epp_aux k st (ok && b) cs
    rw [Bool.and_assoc] at h
    exact h
  | _, _, _, _, .update step k, st, ok, cs => epp_aux k (step st) ok cs

/-- **The endpoint projection theorem.** For every choreography, prover state and coin supply:
the prover endpoint and the verifier endpoint, run together with only the transcript between them,
produce the transcript, the prover's output and the verdict of the choreography's joint run. -/
theorem epp_runEndpoints_eq_jointRun {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) :
    runEndpoints (s.toProver wit) s.toPublic cs = s.jointRun wit cs :=
  epp_aux s wit true cs

/-- The joint run's verdict is the verifier endpoint's on the joint run's transcript. -/
theorem jointRun_verdict {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) :
    (s.jointRun wit cs).verdict = s.toPublic.verify (s.jointRun wit cs).transcript := by
  rw [← epp_runEndpoints_eq_jointRun]
  rfl

/-- The joint run's transcript is the one the prover endpoint makes against the coins. -/
theorem jointRun_transcript {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) :
    (s.jointRun wit cs).transcript = (execProver p (s.toProver wit) cs).1 := by
  rw [← epp_runEndpoints_eq_jointRun]
  rfl

end Choreo

/-! ## 4. Sequential composition -/

namespace Choreo

/-- **Sequential composition**: `s₁`, then `s₂` of the claim `s₁` ends with, on the protocol
`p₁ ++ p₂`. The prover's state runs through; the verifier's claim is `s₂`'s. -/
def bind : {P Q W Mid Out : Type} → {p₁ p₂ : Spec} → Choreo R P Q Mid p₁ →
    (Mid → Choreo R Q W Out p₂) → Choreo R P W Out (p₁ ++ p₂)
  | _, _, _, _, _, _, _, .finish mid, s₂ => s₂ mid
  | _, _, _, _, _, _, _, .send s msg k, s₂ => .send s msg fun x => (k x).bind s₂
  | _, _, _, _, _, _, _, .coins n k, s₂ => .coins n fun c => (k c).bind s₂
  | _, _, _, _, _, _, _, .check name ok k, s₂ => .check name ok (k.bind s₂)
  | _, _, _, _, _, _, _, .update step k, s₂ => .update step (k.bind s₂)

end Choreo

namespace Public

variable {Mid Out : Type}

/-- Sequential composition of verifier endpoints. -/
def bind : {p₁ p₂ : Spec} → Public R Mid p₁ → (Mid → Public R Out p₂) → Public R Out (p₁ ++ p₂)
  | _, _, .finish mid, f => f mid
  | _, _, .send s k, f => .send s fun x => (k x).bind f
  | _, _, .coins n k, f => .coins n fun c => (k c).bind f
  | _, _, .check name ok k, f => .check name ok (k.bind f)

/-- **The composed verifier, part by part.** Its checks are the first verifier's on the first part
of the transcript, then the second's (chosen by the first's claim) on the rest; its claim is the
second's. The first part's checks and claim do not read the rest of the transcript. -/
theorem eval_bind : {p₁ p₂ : Spec} → (pub : Public R Mid p₁) → (f : Mid → Public R Out p₂) →
    (t : Transcript R (p₁ ++ p₂)) →
    (pub.bind f).eval t =
      ((pub.eval (Transcript.take p₁ p₂ t)).1 ++
          ((f (pub.eval (Transcript.take p₁ p₂ t)).2).eval (Transcript.drop p₁ p₂ t)).1,
        ((f (pub.eval (Transcript.take p₁ p₂ t)).2).eval (Transcript.drop p₁ p₂ t)).2)
  | _, _, .finish _, _, _ => rfl
  | _, _, .send _ k, f, t => eval_bind (k t.1) f t.2
  | _, _, .coins _ k, f, t => eval_bind (k t.1) f t.2
  | _, _, .check name ok k, f, t =>
    congrArg (fun r : List Check × Out => (Check.mk name ok :: r.1, r.2)) (eval_bind k f t)

/-- The composed verifier accepts when the first accepts its part and the second the rest. -/
theorem accepts_bind {p₁ p₂ : Spec} (pub : Public R Mid p₁) (f : Mid → Public R Out p₂)
    (t : Transcript R (p₁ ++ p₂)) :
    (pub.bind f).accepts t =
      (pub.accepts (Transcript.take p₁ p₂ t) &&
        (f (pub.eval (Transcript.take p₁ p₂ t)).2).accepts (Transcript.drop p₁ p₂ t)) := by
  unfold accepts
  rw [eval_bind]
  exact List.all_append

end Public

/-- Sequential composition of prover endpoints: the second is a function of the first's output. -/
def ProverEndpoint.bind {A B : Type} : (p₁ p₂ : Spec) → ProverEndpoint R A p₁ →
    (A → ProverEndpoint R B p₂) → ProverEndpoint R B (p₁ ++ p₂)
  | [], _, a, f => f a
  | .send _ :: p₁, p₂, ep, f => (ep.1, ProverEndpoint.bind p₁ p₂ ep.2 f)
  | .coins _ :: p₁, p₂, ep, f => fun c => ProverEndpoint.bind p₁ p₂ (ep c) f

namespace Choreo

/-- The verifier endpoint of a composition is the composition of the verifier endpoints. -/
theorem toPublic_bind : {P Q W Mid Out : Type} → {p₁ p₂ : Spec} → (s₁ : Choreo R P Q Mid p₁) →
    (s₂ : Mid → Choreo R Q W Out p₂) →
    (s₁.bind s₂).toPublic = s₁.toPublic.bind fun mid => (s₂ mid).toPublic
  | _, _, _, _, _, _, _, .finish _, _ => rfl
  | _, _, _, _, _, _, _, .send s _ k, s₂ =>
    congrArg (Public.send s) (funext fun x => toPublic_bind (k x) s₂)
  | _, _, _, _, _, _, _, .coins n k, s₂ =>
    congrArg (Public.coins n) (funext fun c => toPublic_bind (k c) s₂)
  | _, _, _, _, _, _, _, .check name ok k, s₂ =>
    congrArg (Public.check name ok) (toPublic_bind k s₂)
  | _, _, _, _, _, _, _, .update _ k, s₂ => toPublic_bind k s₂

/-- The prover endpoint of a composition is the composition of the prover endpoints. -/
theorem toProver_bind : {P Q W Mid Out : Type} → {p₁ p₂ : Spec} → (s₁ : Choreo R P Q Mid p₁) →
    (s₂ : Mid → Choreo R Q W Out p₂) → (st : P) →
    (s₁.bind s₂).toProver st =
      ProverEndpoint.bind p₁ p₂ (s₁.toProver st) fun r => (s₂ r.1).toProver r.2
  | _, _, _, _, _, _, _, .finish _, _, _ => rfl
  | _, _, _, _, _, _, _, .send _ msg k, s₂, st =>
    congrArg (Prod.mk (msg st).1) (toProver_bind (k (msg st).1) s₂ (msg st).2)
  | _, _, _, _, _, _, _, .coins _ k, s₂, st => funext fun c => toProver_bind (k c) s₂ st
  | _, _, _, _, _, _, _, .check _ _ k, s₂, st => toProver_bind k s₂ st
  | _, _, _, _, _, _, _, .update step k, s₂, st => toProver_bind k s₂ (step st)

/-- **The projection theorem through composition.** Endpoints composed from the two parts'
endpoints run to the joint run of the composed choreography. -/
theorem epp_bind {P Q W Mid Out : Type} {p₁ p₂ : Spec} (s₁ : Choreo R P Q Mid p₁)
    (s₂ : Mid → Choreo R Q W Out p₂) (wit : P) (cs : CoinSupply R (p₁ ++ p₂)) :
    runEndpoints (ProverEndpoint.bind p₁ p₂ (s₁.toProver wit) fun r => (s₂ r.1).toProver r.2)
        (s₁.toPublic.bind fun mid => (s₂ mid).toPublic) cs
      = (s₁.bind s₂).jointRun wit cs := by
  have h := epp_runEndpoints_eq_jointRun (s₁.bind s₂) wit cs
  rw [toProver_bind s₁ s₂ wit, toPublic_bind s₁ s₂] at h
  exact h

end Choreo

/-! ## 5. Bounded repetition -/

/-- The protocol of rounds `i, i + 1, …, i + n - 1`. -/
def roundsSpec (round : Nat → Spec) : Nat → Nat → Spec
  | _, 0 => []
  | i, n + 1 => round i ++ roundsSpec round (i + 1) n

/-- **Bounded repetition**: rounds `i, …, i + n - 1` of `step`, each a choreography of the claim
the round before it ended with, from the claim `st`. -/
def Choreo.rounds {P St : Type} {round : Nat → Spec}
    (step : (i : Nat) → St → Choreo R P P St (round i)) :
    (i n : Nat) → St → Choreo R P P St (roundsSpec round i n)
  | _, 0, st => .finish st
  | i, n + 1, st => (step i st).bind (Choreo.rounds step (i + 1) n)

/-- Bounded repetition of a verifier endpoint. -/
def Public.rounds {St : Type} {round : Nat → Spec} (step : (i : Nat) → St → Public R St (round i)) :
    (i n : Nat) → St → Public R St (roundsSpec round i n)
  | _, 0, st => .finish st
  | i, n + 1, st => (step i st).bind (Public.rounds step (i + 1) n)

/-- The verifier endpoint of a repetition is the repetition of the step's verifier endpoint. -/
theorem Choreo.toPublic_rounds {P St : Type} {round : Nat → Spec}
    (step : (i : Nat) → St → Choreo R P P St (round i)) :
    ∀ (n i : Nat) (st : St),
      (Choreo.rounds step i n st).toPublic = Public.rounds (fun j st' => (step j st').toPublic) i n st
  | 0, _, _ => rfl
  | n + 1, i, st =>
    (Choreo.toPublic_bind (step i st) (Choreo.rounds step (i + 1) n)).trans
      (congrArg (Public.bind (step i st).toPublic)
        (funext fun st' => Choreo.toPublic_rounds step n (i + 1) st'))

/-- The projection theorem for a repetition: the endpoints of `n` rounds run to their joint run. -/
theorem Choreo.epp_rounds {P St : Type} {round : Nat → Spec}
    (step : (i : Nat) → St → Choreo R P P St (round i)) (i n : Nat) (st : St) (wit : P)
    (cs : CoinSupply R (roundsSpec round i n)) :
    runEndpoints ((Choreo.rounds step i n st).toProver wit)
        (Public.rounds (fun j st' => (step j st').toPublic) i n st) cs
      = (Choreo.rounds step i n st).jointRun wit cs := by
  rw [← Choreo.toPublic_rounds step n i st]
  exact Choreo.epp_runEndpoints_eq_jointRun _ wit cs

#assert_std_axioms Choreo.epp_runEndpoints_eq_jointRun Choreo.epp_bind Choreo.epp_rounds
  Choreo.toPublic_bind Choreo.toProver_bind Choreo.toPublic_rounds Public.eval_bind
  Public.accepts_bind Transcript.append_take_drop

end Dsig.Spine.Choreo

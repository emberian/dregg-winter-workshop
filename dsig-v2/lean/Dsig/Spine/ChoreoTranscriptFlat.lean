-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.ChoreoTranscript

/-!
# `Dsig.Spine.ChoreoTranscriptFlat` — a transcript as the field elements sent, and its decoder

A prover sends one flat list of field elements and a verifier reads it back; the spine's verifier
models read that list at fixed positions under a length hypothesis (`u.length = L.N`, `getD` with a
default). Here the reading is a function of the protocol (`Dsig.Spine.ChoreoTranscript`):

* `Transcript.sent p t`: the field elements of `t`'s messages in order, `sentLen p` of them
  (`Transcript.length_sent`). `Transcript.coins p t`: its coins, `coinLen p` of them.
* `Transcript.read p cs l`: **the decoder**. It reads each message off the front of `l` by its
  declared shape (`MsgShape.read`) and takes each coin move's coins from the supply `cs`, which is
  shown the messages read before it — what a Fiat–Shamir verifier does.
* `Transcript.read_sent`, `Transcript.read_eq_some`: decoding the encoding of a transcript whose
  coins are the supply's gives that transcript, and the decoder returns a transcript only on its
  encoding. So `read` and `sent` are inverse.
* `Transcript.read_isSome_of_length`, `Transcript.read_eq_none_of_length`: the decoder returns a
  transcript on **every** list of `sentLen p` elements and on **no** other list. A caller states no
  length; one element missing or one too many is a rejection.
* `Choreo.read_wire`, `Choreo.verifyFlat_wire`: the list the prover endpoint of a choreography
  puts on the wire has `sentLen p` elements; the verifier endpoint, decoding it against the same
  coins, reads the joint run's transcript and returns the joint run's verdict. Both parties have
  the same messages in the same order with the same lengths, because both are projections of one
  choreography (`Choreo.epp_runEndpoints_eq_jointRun`).

**The prover endpoint as a strategy.** `ProverEndpoint.strat p ep : List R → Nat → List R` is the
endpoint's `k`-th message as a function of the coins drawn before it: the form of
`Dsig.Spine.IntMulSound.Strat` and of the fields of `Dsig.Piop.PointerLink.One.Prover`.
`msg_eq_strat`: in every run the `k`-th message is `strat` of exactly the coins bound above it
(`Transcript.coinsBefore`), and `strat_append`: `strat` does not read past them. `msg_causal`: two
coin supplies that agree before the `k`-th message get the same `k`-th message. A message written
above a coin move in a choreography cannot depend on those coins; one written below it can.
-/

namespace Dsig.Spine.Choreo

set_option autoImplicit false

variable {R : Type}

/-! ## 1. Reading a message off the front of a list -/

/-- Split the first `n` elements off `l` and go on with `f`; `d` when `l` is shorter. -/
def Vec.withSplit {α : Type} (n : Nat) (l : List R) (d : α) (f : Vec R n → List R → α) : α :=
  if h : n ≤ l.length then
    f (⟨l.take n, by rw [List.length_take]; exact Nat.min_eq_left h⟩ : Vec R n) (l.drop n)
  else d

theorem Vec.withSplit_append {α : Type} {n : Nat} (v : Vec R n) (rest : List R) (d : α)
    (f : Vec R n → List R → α) : Vec.withSplit n (v.val ++ rest) d f = f v rest := by
  have hl : n ≤ (v.val ++ rest).length := by
    rw [List.length_append, v.property]; exact Nat.le_add_right n rest.length
  have h1 : ∀ hp : ((v.val ++ rest).take n).length = n,
      (⟨(v.val ++ rest).take n, hp⟩ : Vec R n) = v :=
    fun _ => Subtype.ext (List.take_left' v.property)
  unfold Vec.withSplit
  rw [dite_eq_left hl, h1, List.drop_left' v.property]

theorem Vec.withSplit_short {α : Type} {n : Nat} {l : List R} (h : l.length < n) (d : α)
    (f : Vec R n → List R → α) : Vec.withSplit n l d f = d := by
  unfold Vec.withSplit
  rw [dite_eq_right (Nat.not_le.mpr h)]

namespace MsgShape

/-- Read a message of shape `s` off the front of `l` and go on with `f` of the message and the
rest; `d` when `l` has fewer than `s.size` elements. -/
def read {α : Type} : (s : MsgShape) → List R → α → (s.Val R → List R → α) → α
  | .one, [], d, _ => d
  | .one, x :: l, _, f => f x l
  | .vec n, l, d, f => Vec.withSplit n l d f
  | .pair a b, l, d, f => a.read l d fun x l' => b.read l' d fun y l'' => f (x, y) l''

/-- Reading a message's encoding gives the message and what followed it. -/
theorem read_flat {α : Type} : ∀ (s : MsgShape) (v : s.Val R) (rest : List R) (d : α)
    (f : s.Val R → List R → α), s.read (s.flat v ++ rest) d f = f v rest
  | .one, _, _, _, _ => rfl
  | .vec _, v, rest, d, f => Vec.withSplit_append v rest d f
  | .pair a b, v, rest, d, f => by
    show a.read ((a.flat v.1 ++ b.flat v.2) ++ rest) d
        (fun x l' => b.read l' d fun y l'' => f (x, y) l'') = f v rest
    rw [List.append_assoc, read_flat a v.1]
    exact read_flat b v.2 rest d fun y l'' => f (v.1, y) l''

/-- A list of at least `s.size` elements starts with the encoding of a message of shape `s`. -/
theorem exists_flat : ∀ (s : MsgShape) (l : List R), s.size ≤ l.length →
    ∃ (v : s.Val R) (rest : List R), l = s.flat v ++ rest
  | .one, [], h => absurd h (Nat.not_succ_le_zero 0)
  | .one, x :: l, _ => ⟨x, l, rfl⟩
  | .vec n, l, h =>
    ⟨(⟨l.take n, by rw [List.length_take]; exact Nat.min_eq_left h⟩ : Vec R n), l.drop n,
      (List.take_append_drop n l).symm⟩
  | .pair a b, l, h => by
    have hsz : (MsgShape.pair a b).size = a.size + b.size := rfl
    obtain ⟨x, l', hx⟩ := exists_flat a l (by omega)
    have hl' : b.size ≤ l'.length := by
      have h1 := congrArg List.length hx
      rw [List.length_append, length_flat] at h1
      omega
    obtain ⟨y, l'', hy⟩ := exists_flat b l' hl'
    exact ⟨(x, y), l'', hx.trans ((congrArg (a.flat x ++ ·) hy).trans (List.append_assoc _ _ _).symm)⟩

/-- A list shorter than the shape is not read. -/
theorem read_short {α : Type} : ∀ (s : MsgShape) (l : List R) (d : α) (f : s.Val R → List R → α),
    l.length < s.size → s.read l d f = d
  | .one, [], _, _, _ => rfl
  | .one, _ :: l, _, _, h => by
    have h1 : (MsgShape.one).size = 1 := rfl
    rw [h1, List.length_cons] at h
    omega
  | .vec _, _, d, f, h => Vec.withSplit_short h d f
  | .pair a b, l, d, f, h => by
    show a.read l d (fun x l' => b.read l' d fun y l'' => f (x, y) l'') = d
    by_cases ha : l.length < a.size
    · exact read_short a l d _ ha
    · obtain ⟨x, l', hx⟩ := exists_flat a l (Nat.le_of_not_lt ha)
      have hl' : l'.length < b.size := by
        have h1 := congrArg List.length hx
        rw [List.length_append, length_flat] at h1
        have hsz : (MsgShape.pair a b).size = a.size + b.size := rfl
        omega
      rw [hx, read_flat a x l']
      exact read_short b l' d _ hl'

end MsgShape

/-! ## 2. The flat transcript -/

namespace Transcript

/-- **The field elements the prover sends**, in order. -/
def sent : (p : Spec) → Transcript R p → List R
  | [], _ => []
  | .send s :: p, t => s.flat t.1 ++ sent p t.2
  | .coins _ :: p, t => sent p t.2

/-- The coins the verifier draws, in order. -/
def coins : (p : Spec) → Transcript R p → List R
  | [], _ => []
  | .send _ :: p, t => coins p t.2
  | .coins _ :: p, t => t.1.val ++ coins p t.2

theorem length_sent : ∀ (p : Spec) (t : Transcript R p), (sent p t).length = sentLen p
  | [], _ => rfl
  | .send s :: p, t => by
    show (s.flat t.1 ++ sent p t.2).length = s.size + sentLen p
    rw [List.length_append, MsgShape.length_flat, length_sent p t.2]
  | .coins _ :: p, t => length_sent p t.2

theorem length_coins : ∀ (p : Spec) (t : Transcript R p), (coins p t).length = coinLen p
  | [], _ => rfl
  | .send _ :: p, t => length_coins p t.2
  | .coins n :: p, t => by
    show (t.1.val ++ coins p t.2).length = n + coinLen p
    rw [List.length_append, t.1.property, length_coins p t.2]

/-- The `k`-th message of a transcript as the elements sent (`[]` past the last message). -/
def msg : (p : Spec) → Transcript R p → Nat → List R
  | [], _, _ => []
  | .send s :: _, t, 0 => s.flat t.1
  | .send _ :: p, t, k + 1 => msg p t.2 k
  | .coins _ :: p, t, k => msg p t.2 k

/-- The coins drawn before the `k`-th message. -/
def coinsBefore : (p : Spec) → Transcript R p → Nat → List R
  | [], _, _ => []
  | .send _ :: _, _, 0 => []
  | .send _ :: p, t, k + 1 => coinsBefore p t.2 k
  | .coins _ :: p, t, k => t.1.val ++ coinsBefore p t.2 k

end Transcript

/-- The transcript's coins are the supply's: at each coin move the supply, shown the transcript's
messages so far, gives the transcript's coins. -/
def CoinSupply.Follows : (p : Spec) → CoinSupply R p → Transcript R p → Prop
  | [], _, _ => True
  | .send _ :: p, cs, t => CoinSupply.Follows p (cs t.1) t.2
  | .coins _ :: p, cs, t => cs.1 = t.1 ∧ CoinSupply.Follows p cs.2 t.2

/-- The supply that gives a transcript's coins whatever is sent. -/
def CoinSupply.ofTranscript : (p : Spec) → Transcript R p → CoinSupply R p
  | [], _ => ()
  | .send _ :: p, t => fun _ => CoinSupply.ofTranscript p t.2
  | .coins _ :: p, t => (t.1, CoinSupply.ofTranscript p t.2)

theorem follows_ofTranscript : ∀ (p : Spec) (t : Transcript R p),
    CoinSupply.Follows p (CoinSupply.ofTranscript p t) t
  | [], _ => trivial
  | .send _ :: p, t => follows_ofTranscript p t.2
  | .coins _ :: p, t => ⟨rfl, follows_ofTranscript p t.2⟩

/-- The transcript a prover endpoint makes against a supply has the supply's coins. -/
theorem follows_exec {OutVal : Type} : ∀ (p : Spec) (ep : ProverEndpoint R OutVal p)
    (cs : CoinSupply R p), CoinSupply.Follows p cs (execProver p ep cs).1
  | [], _, _ => trivial
  | .send _ :: p, ep, cs => follows_exec p ep.2 (cs ep.1)
  | .coins _ :: p, ep, cs => ⟨rfl, follows_exec p (ep cs.1) cs.2⟩

/-! ## 3. The decoder -/

/-- **The decoder.** Read the messages of `p` off the flat list `l`, each by its declared shape,
taking each coin move's coins from the supply. `none` unless `l` is used up exactly. -/
def Transcript.read : (p : Spec) → CoinSupply R p → List R → Option (Transcript R p)
  | [], _, [] => some ()
  | [], _, _ :: _ => none
  | .send s :: p, cs, l =>
    s.read l none fun x l' => (Transcript.read p (cs x) l').map fun t => (x, t)
  | .coins _ :: p, cs, l => (Transcript.read p cs.2 l).map fun t => (cs.1, t)

/-- **Decoding an encoding.** The decoder, on the elements of a transcript whose coins are the
supply's, returns that transcript. -/
theorem Transcript.read_sent : ∀ (p : Spec) (cs : CoinSupply R p) (t : Transcript R p),
    CoinSupply.Follows p cs t → Transcript.read p cs (Transcript.sent p t) = some t
  | [], _, _, _ => rfl
  | .send s :: p, cs, t, h => by
    show s.read (s.flat t.1 ++ Transcript.sent p t.2) none
        (fun x l' => (Transcript.read p (cs x) l').map fun t' => (x, t')) = some t
    rw [MsgShape.read_flat]
    exact congrArg (Option.map fun t' => (t.1, t')) (Transcript.read_sent p (cs t.1) t.2 h)
  | .coins _ :: p, cs, t, h => by
    show (Transcript.read p cs.2 (Transcript.sent p t.2)).map (fun t' => (cs.1, t')) = some t
    rw [Transcript.read_sent p cs.2 t.2 h.2, h.1]
    try rfl

/-- **Encoding a decoding.** The decoder returns a transcript only on that transcript's elements,
and the transcript has the supply's coins. -/
theorem Transcript.read_eq_some : ∀ (p : Spec) (cs : CoinSupply R p) (l : List R)
    (t : Transcript R p), Transcript.read p cs l = some t →
    l = Transcript.sent p t ∧ CoinSupply.Follows p cs t
  | [], _, [], _, _ => ⟨rfl, trivial⟩
  | [], _, _ :: _, t, h => by
    have h' : (none : Option (Transcript R [])) = some t := h
    cases h'
  | .send s :: p, cs, l, t, h => by
    have h' : s.read l none (fun x l' => (Transcript.read p (cs x) l').map fun t' => (x, t'))
        = some t := h
    by_cases hs : l.length < s.size
    · rw [MsgShape.read_short s l none _ hs] at h'
      cases h'
    · obtain ⟨x, l', hx⟩ := MsgShape.exists_flat s l (Nat.le_of_not_lt hs)
      rw [hx, MsgShape.read_flat] at h'
      cases hr : Transcript.read p (cs x) l' with
      | none =>
        rw [hr] at h'
        exact absurd h' (by simp)
      | some t' =>
        rw [hr] at h'
        have ht : t = (x, t') := (Option.some.inj h').symm
        obtain ⟨h1, h2⟩ := Transcript.read_eq_some p (cs x) l' t' hr
        subst ht
        exact ⟨hx.trans (congrArg (s.flat x ++ ·) h1), h2⟩
  | .coins _ :: p, cs, l, t, h => by
    have h' : (Transcript.read p cs.2 l).map (fun t' => (cs.1, t')) = some t := h
    cases hr : Transcript.read p cs.2 l with
    | none =>
      rw [hr] at h'
      exact absurd h' (by simp)
    | some t' =>
      rw [hr] at h'
      have ht : t = (cs.1, t') := (Option.some.inj h').symm
      obtain ⟨h1, h2⟩ := Transcript.read_eq_some p cs.2 l t' hr
      subst ht
      exact ⟨h1, rfl, h2⟩

/-- **Every list of the protocol's length decodes.** -/
theorem Transcript.read_isSome_of_length : ∀ (p : Spec) (cs : CoinSupply R p) (l : List R),
    l.length = sentLen p → ∃ t, Transcript.read p cs l = some t
  | [], _, [], _ => ⟨(), rfl⟩
  | [], _, _ :: _, h => absurd h (Nat.succ_ne_zero _)
  | .send s :: p, cs, l, h => by
    have hsz : sentLen (Move.send s :: p) = s.size + sentLen p := rfl
    obtain ⟨x, l', hx⟩ := MsgShape.exists_flat s l (by omega)
    have hl' : l'.length = sentLen p := by
      have h1 := congrArg List.length hx
      rw [List.length_append, MsgShape.length_flat] at h1
      omega
    obtain ⟨t', ht'⟩ := Transcript.read_isSome_of_length p (cs x) l' hl'
    refine ⟨(x, t'), ?_⟩
    show s.read l none (fun x l' => (Transcript.read p (cs x) l').map fun t' => (x, t'))
      = some ((x, t') : Transcript R (Move.send s :: p))
    rw [hx, MsgShape.read_flat, ht']
    try rfl
  | .coins n :: p, cs, l, h => by
    obtain ⟨t', ht'⟩ := Transcript.read_isSome_of_length p cs.2 l h
    refine ⟨(cs.1, t'), ?_⟩
    show (Transcript.read p cs.2 l).map (fun t' => (cs.1, t'))
      = some ((cs.1, t') : Transcript R (Move.coins n :: p))
    rw [ht']
    try rfl

/-- **No list of another length decodes**: one element short or one too many is rejected. -/
theorem Transcript.read_eq_none_of_length (p : Spec) (cs : CoinSupply R p) (l : List R)
    (h : l.length ≠ sentLen p) : Transcript.read p cs l = none := by
  cases hr : Transcript.read p cs l with
  | none => rfl
  | some t =>
    have h1 := (Transcript.read_eq_some p cs l t hr).1
    exact absurd (by rw [h1, Transcript.length_sent]) h

/-- The decoder returns a transcript exactly on the lists of the protocol's length. -/
theorem Transcript.read_isSome_iff (p : Spec) (cs : CoinSupply R p) (l : List R) :
    (∃ t, Transcript.read p cs l = some t) ↔ l.length = sentLen p := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    rw [(Transcript.read_eq_some p cs l t ht).1, Transcript.length_sent]
  · exact Transcript.read_isSome_of_length p cs l

/-! ## 4. The verifier endpoint on the wire -/

/-- The verifier endpoint on the flat list a prover sent: `none` when the list does not decode,
else its verdict on the decoded transcript. -/
def Public.verifyFlat {Out : Type} {p : Spec} (pub : Public R Out p) (cs : CoinSupply R p)
    (l : List R) : Option (Option Out) :=
  (Transcript.read p cs l).map pub.verify

/-- A list of the wrong length is rejected before any check. -/
theorem Public.verifyFlat_eq_none_of_length {Out : Type} {p : Spec} (pub : Public R Out p)
    (cs : CoinSupply R p) (l : List R) (h : l.length ≠ sentLen p) : pub.verifyFlat cs l = none := by
  unfold Public.verifyFlat
  rw [Transcript.read_eq_none_of_length p cs l h]
  try rfl

namespace Choreo

/-- **What the prover endpoint puts on the wire**: the elements of its messages against the coins. -/
def wire {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P) (cs : CoinSupply R p) :
    List R :=
  Transcript.sent p (execProver p (s.toProver wit) cs).1

theorem length_wire {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) : (s.wire wit cs).length = sentLen p :=
  Transcript.length_sent p _

/-- **The verifier reads what the prover sent.** Decoding the prover endpoint's wire against the
same coins gives the joint run's transcript: the same messages, in the same order, each of its
declared length. -/
theorem read_wire {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) :
    Transcript.read p cs (s.wire wit cs) = some (s.jointRun wit cs).transcript := by
  rw [jointRun_transcript]
  exact Transcript.read_sent p cs _ (follows_exec p _ cs)

/-- **The projection theorem on the wire.** The verifier endpoint, given only the flat list the
prover endpoint sent and the coins, returns the joint run's verdict. -/
theorem verifyFlat_wire {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) :
    s.toPublic.verifyFlat cs (s.wire wit cs) = some (s.jointRun wit cs).verdict :=
  (congrArg (Option.map s.toPublic.verify) (read_wire s wit cs)).trans
    (congrArg some (jointRun_verdict s wit cs).symm)

end Choreo

/-! ## 5. The prover endpoint as a strategy -/

/-- **The prover endpoint as a strategy**: its `k`-th message as a function of the coins `pref`
drawn before it (`[]` when `pref` is too short for the coin moves above the message, or there is
no `k`-th message). -/
def ProverEndpoint.strat {OutVal : Type} : (p : Spec) → ProverEndpoint R OutVal p → List R → Nat →
    List R
  | [], _, _, _ => []
  | .send s :: _, ep, _, 0 => s.flat ep.1
  | .send _ :: p, ep, pref, k + 1 => ProverEndpoint.strat p ep.2 pref k
  | .coins n :: p, ep, pref, k =>
    Vec.withSplit n pref [] fun c rest => ProverEndpoint.strat p (ep c) rest k

/-- **A prover message is a function of the coins bound above it.** In the run of a prover
endpoint against any coin supply, the `k`-th message is the endpoint's strategy at the coins drawn
before that message. -/
theorem msg_eq_strat {OutVal : Type} : ∀ (p : Spec) (ep : ProverEndpoint R OutVal p)
    (cs : CoinSupply R p) (k : Nat),
    Transcript.msg p (execProver p ep cs).1 k
      = ProverEndpoint.strat p ep (Transcript.coinsBefore p (execProver p ep cs).1 k) k
  | [], _, _, _ => rfl
  | .send _ :: _, _, _, 0 => rfl
  | .send _ :: p, ep, cs, k + 1 => msg_eq_strat p ep.2 (cs ep.1) k
  | .coins _ :: p, ep, cs, k =>
    (msg_eq_strat p (ep cs.1) cs.2 k).trans
      (Vec.withSplit_append cs.1 _ [] fun c rest => ProverEndpoint.strat p (ep c) rest k).symm

/-- The strategy does not read past the coins bound above the message. -/
theorem strat_append {OutVal : Type} : ∀ (p : Spec) (ep : ProverEndpoint R OutVal p)
    (cs : CoinSupply R p) (k : Nat) (extra : List R),
    ProverEndpoint.strat p ep (Transcript.coinsBefore p (execProver p ep cs).1 k ++ extra) k
      = ProverEndpoint.strat p ep (Transcript.coinsBefore p (execProver p ep cs).1 k) k
  | [], _, _, _, _ => rfl
  | .send _ :: _, _, _, 0, _ => rfl
  | .send _ :: p, ep, cs, k + 1, extra => strat_append p ep.2 (cs ep.1) k extra
  | .coins n :: p, ep, cs, k, extra => by
    show Vec.withSplit n
          ((cs.1.val ++ Transcript.coinsBefore p (execProver p (ep cs.1) cs.2).1 k) ++ extra) []
          (fun c rest => ProverEndpoint.strat p (ep c) rest k)
        = Vec.withSplit n (cs.1.val ++ Transcript.coinsBefore p (execProver p (ep cs.1) cs.2).1 k)
          [] (fun c rest => ProverEndpoint.strat p (ep c) rest k)
    rw [List.append_assoc, Vec.withSplit_append, Vec.withSplit_append]
    exact strat_append p (ep cs.1) cs.2 k extra

/-- **Coins drawn later do not reach an earlier message.** Against two coin supplies whose coins
before the `k`-th message agree, a prover endpoint sends the same `k`-th message. -/
theorem msg_causal {OutVal : Type} (p : Spec) (ep : ProverEndpoint R OutVal p)
    (cs cs' : CoinSupply R p) (k : Nat)
    (h : Transcript.coinsBefore p (execProver p ep cs).1 k
      = Transcript.coinsBefore p (execProver p ep cs').1 k) :
    Transcript.msg p (execProver p ep cs).1 k = Transcript.msg p (execProver p ep cs').1 k :=
  (msg_eq_strat p ep cs k).trans
    ((congrArg (fun pref => ProverEndpoint.strat p ep pref k) h).trans (msg_eq_strat p ep cs' k).symm)

namespace Choreo

/-- In the joint run of a choreography the `k`-th message is the prover endpoint's strategy at
the coins drawn before it. -/
theorem msg_eq_strat {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs : CoinSupply R p) (k : Nat) :
    Transcript.msg p (s.jointRun wit cs).transcript k
      = ProverEndpoint.strat p (s.toProver wit)
          (Transcript.coinsBefore p (s.jointRun wit cs).transcript k) k := by
  rw [jointRun_transcript]
  exact Dsig.Spine.Choreo.msg_eq_strat p _ cs k

/-- Two joint runs of a choreography whose coins before the `k`-th message agree have the same
`k`-th message. -/
theorem msg_causal {P Q Out : Type} {p : Spec} (s : Choreo R P Q Out p) (wit : P)
    (cs cs' : CoinSupply R p) (k : Nat)
    (h : Transcript.coinsBefore p (s.jointRun wit cs).transcript k
      = Transcript.coinsBefore p (s.jointRun wit cs').transcript k) :
    Transcript.msg p (s.jointRun wit cs).transcript k
      = Transcript.msg p (s.jointRun wit cs').transcript k := by
  rw [jointRun_transcript, jointRun_transcript] at h ⊢
  exact Dsig.Spine.Choreo.msg_causal p _ cs cs' k h

end Choreo

#assert_std_axioms Transcript.read_sent Transcript.read_eq_some Transcript.read_isSome_of_length
  Transcript.read_eq_none_of_length Transcript.read_isSome_iff Transcript.length_sent
  Public.verifyFlat_eq_none_of_length Choreo.read_wire Choreo.verifyFlat_wire Choreo.length_wire
  msg_eq_strat strat_append msg_causal Choreo.msg_eq_strat Choreo.msg_causal

end Dsig.Spine.Choreo

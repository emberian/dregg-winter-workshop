-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# A signer that writes down what it signs

Every role of the network has a rule of one shape: one signature a place. A staker signs one statement a number
(`Samasika.Finality.Net.Ruled.once`), a producer one block a slot, a member one vote a round and phase, a holder one message
a one-time key. Those theorems take the rule as a premise about who signed what. Here is the party that follows it, as a
function, and what follows from the function alone.

The signer keeps a record on its disk: for each place it has signed at, the message (`Record`). Asked for a signature of
`m`, it looks up the place of `m`. With nothing there it writes `m` down and then signs; with `m` there it signs again; with
another message there it refuses (`write`). The record is written before the signature leaves, so what can happen to it is
(`Ev`): a request that is answered, a request after whose write the machine stops, and a record put back from an older
copy.

* `signs_once`: whoever asks whatever, and wherever the machine stops, no two messages of one place leave it, and none
  that differs from what an earlier life wrote down (`agrees_with_before`). Asked the same again, it answers the same
  (`again_the_same`), so a lost answer is asked for again.
* `tooth_a_record_put_back_signs_twice`: with a record put back it is false. That the disk is not rolled back, and that no
  second machine runs with the key and another record, is therefore what is asked of the operator, and it is asked as the
  absence of one event.
* `shown_agree`: what everybody else sees is signatures that verify. Two that verify under the signer's key at one place
  are of one message, or one of them is of a message that the signer never wrote down (`Forged`, with the message and the
  signature named). So the premise of the consensus theorems holds of this party, or its signature scheme was broken at a
  named place.

The Rust that this is the model of: `solana-squared-node` `core/voter.rs` (`Voter::sign`), `holder.rs` (`Signed::keep`),
`core/producers.rs` (`signs`), `core/committee.rs` (`cast`), each of which writes before it signs.
-/

namespace PanZk.Zkvm.SignsOnce

set_option autoImplicit false

variable {σ μ : Type} [DecidableEq σ] [DecidableEq μ]

/-- What is on the disk: the message that was signed at each place, the newest first. -/
abbrev Record (σ μ : Type) := List (σ × μ)

/-- The message written down for a place. -/
def said (r : Record σ μ) (s : σ) : Option μ := (r.find? fun e => e.1 == s).map (·.2)

/-- One message a place. -/
def One (r : Record σ μ) : Prop := ∀ s m m', (s, m) ∈ r → (s, m') ∈ r → m = m'

omit [DecidableEq μ] in
theorem said_some {r : Record σ μ} {s : σ} {m : μ} (h : said r s = some m) : (s, m) ∈ r := by
  unfold said at h
  cases f : r.find? (fun e => e.1 == s) with
  | none => rw [f] at h; cases h
  | some e =>
    rw [f] at h
    have hm := List.mem_of_find?_eq_some f
    have hk : e.1 = s := by simpa using List.find?_some f
    obtain ⟨a, b⟩ := e
    have hb : b = m := by simpa using h
    subst hk; subst hb; exact hm

omit [DecidableEq μ] in
theorem said_none {r : Record σ μ} {s : σ} (h : said r s = none) (m : μ) : (s, m) ∉ r := by
  intro hm
  unfold said at h
  cases f : r.find? (fun e => e.1 == s) with
  | some e => rw [f] at h; cases h
  | none =>
    have := List.find?_eq_none.mp f (s, m) hm
    simp at this

omit [DecidableEq μ] in
theorem said_of_mem {r : Record σ μ} (o : One r) {s : σ} {m : μ} (h : (s, m) ∈ r) : said r s = some m := by
  cases q : said r s with
  | none => exact absurd h (said_none q m)
  | some m' => rw [o s m' m (said_some q) h]

omit [DecidableEq σ] [DecidableEq μ] in
/-- A signer starts with an empty record, which has one message a place. -/
theorem one_nil : One ([] : Record σ μ) := fun _ _ _ h => absurd h List.not_mem_nil

omit [DecidableEq μ] in
/-- A message written at a place that had none keeps one message a place: the record a write extends (`write`). -/
theorem one_cons {r : Record σ μ} (o : One r) {s : σ} (fresh : said r s = none) (m : μ) : One ((s, m) :: r) := by
  intro t a b ha hb
  rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
  · cases ea; cases eb; rfl
  · cases ea; exact absurd hb (said_none fresh b)
  · cases eb; exact absurd ha (said_none fresh a)
  · exact o t a b ha hb

/-- **Asked for a signature of `m`**, whose place is `place m`: the record afterwards, and whether the signer signs. -/
def write (place : μ → σ) (r : Record σ μ) (m : μ) : Record σ μ × Bool :=
  if said r (place m) = none then ((place m, m) :: r, true) else (r, decide (said r (place m) = some m))

theorem write_sub (place : μ → σ) (r : Record σ μ) (m : μ) : ∀ x ∈ r, x ∈ (write place r m).1 := by
  intro x hx
  unfold write
  split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

theorem write_one (place : μ → σ) {r : Record σ μ} (o : One r) (m : μ) : One (write place r m).1 := by
  unfold write
  split
  · rename_i h
    exact one_cons o h m
  · exact o

/-- What it signs, it has written down. -/
theorem write_mem {place : μ → σ} {r : Record σ μ} {m : μ} (h : (write place r m).2 = true) : (place m, m) ∈ (write place r m).1 := by
  unfold write at h ⊢
  by_cases c : said r (place m) = none
  · rw [ite_eq_left c]; exact List.mem_cons_self ..
  · rw [ite_eq_right c] at h ⊢
    exact said_some (by simpa using h)

/-- **Asked the same again, it signs again**, and writes nothing. -/
theorem again_the_same (place : μ → σ) {r : Record σ μ} (o : One r) {m : μ} (h : (place m, m) ∈ r) : write place r m = (r, true) := by
  have q := said_of_mem o h
  unfold write
  rw [ite_eq_right (by rw [q]; simp)]
  simp [q]

/-- Asked for another message at a place that has one, it refuses, and writes nothing. -/
theorem another_is_refused (place : μ → σ) {r : Record σ μ} (o : One r) {m m' : μ} (h : (place m, m') ∈ r) (ne : m' ≠ m) :
    write place r m = (r, false) := by
  have q := said_of_mem o h
  unfold write
  rw [ite_eq_right (by rw [q]; simp)]
  simp [q, ne]

/-- What happens to a signer. Nothing else does: it has no memory that matters but its record. -/
inductive Ev (σ μ : Type) where
  /-- Asked for a signature of `m`, by anybody. -/
  | ask (m : μ)
  /-- The same, and the machine stops when the record is written and before the signature has left. -/
  | cut (m : μ)
  /-- Another record is put in place of the present one: an older copy of the disk, or a second machine with the key. -/
  | back (r : Record σ μ)

/-- One event: the record afterwards, and the message of the signature that leaves. -/
def step (place : μ → σ) (r : Record σ μ) : Ev σ μ → Record σ μ × Option μ
  | .ask m => ((write place r m).1, if (write place r m).2 = true then some m else none)
  | .cut m => ((write place r m).1, none)
  | .back r' => (r', none)

/-- A life: the record at its end, and the messages whose signatures left, in order. -/
def run (place : μ → σ) (r : Record σ μ) : List (Ev σ μ) → Record σ μ × List μ
  | [] => (r, [])
  | e :: es => ((run place (step place r e).1 es).1, (step place r e).2.toList ++ (run place (step place r e).1 es).2)

/-- No record was put back. -/
def Kept (es : List (Ev σ μ)) : Prop := ∀ e ∈ es, ∀ r, e ≠ .back r

theorem step_keeps (place : μ → σ) {r : Record σ μ} {e : Ev σ μ} (o : One r) (k : ∀ r', e ≠ .back r') :
    One (step place r e).1 ∧ (∀ x ∈ r, x ∈ (step place r e).1) ∧ ∀ m, (step place r e).2 = some m → (place m, m) ∈ (step place r e).1 := by
  cases e with
  | ask m =>
    refine ⟨write_one place o m, write_sub place r m, fun x hx => ?_⟩
    have hx' : (if (write place r m).2 = true then some m else none) = some x := hx
    split at hx'
    · rename_i w
      cases hx'
      exact write_mem w
    · cases hx'
  | cut m => exact ⟨write_one place o m, write_sub place r m, fun x hx => by simp [step] at hx⟩
  | back r' => exact absurd rfl (k r')

/-- **The record of a life**: it has one message a place still, all that it had, and every message whose signature left. -/
theorem run_keeps (place : μ → σ) : ∀ (es : List (Ev σ μ)) (r : Record σ μ), One r → Kept es →
    One (run place r es).1 ∧ (∀ x ∈ r, x ∈ (run place r es).1) ∧ ∀ m ∈ (run place r es).2, (place m, m) ∈ (run place r es).1
  | [], _, o, _ => ⟨o, fun _ h => h, fun m h => by simp [run] at h⟩
  | e :: es, r, o, k => by
    obtain ⟨o1, s1, m1⟩ := step_keeps place (e := e) o (fun r' => k e (List.mem_cons_self ..) r')
    obtain ⟨o2, s2, m2⟩ := run_keeps place es (step place r e).1 o1 (fun e' h => k e' (List.mem_cons_of_mem _ h))
    refine ⟨o2, fun x h => s2 x (s1 x h), fun m h => ?_⟩
    have h' : m ∈ (step place r e).2.toList ++ (run place (step place r e).1 es).2 := h
    rcases List.mem_append.mp h' with a | a
    · cases q : (step place r e).2 with
      | none => rw [q] at a; simp at a
      | some y =>
        rw [q] at a
        have : m = y := by simpa using a
        subst this
        exact s2 _ (m1 m q)
    · exact m2 m a

/-- **One signature a place.** Whoever asks whatever, and wherever the machine stops: of two messages whose signatures left, at
one place, there is one. -/
theorem signs_once (place : μ → σ) {r : Record σ μ} {es : List (Ev σ μ)} (o : One r) (k : Kept es) {m m' : μ}
    (h : m ∈ (run place r es).2) (h' : m' ∈ (run place r es).2) (same : place m = place m') : m = m' := by
  obtain ⟨o', -, mem⟩ := run_keeps place es r o k
  exact o' (place m) m m' (mem m h) (same ▸ mem m' h')

/-- And none differs from what an earlier life wrote down. -/
theorem agrees_with_before (place : μ → σ) {r : Record σ μ} {es : List (Ev σ μ)} (o : One r) (k : Kept es) {m m' : μ}
    (b : (place m, m) ∈ r) (h' : m' ∈ (run place r es).2) (same : place m = place m') : m = m' := by
  obtain ⟨o', sub, mem⟩ := run_keeps place es r o k
  exact o' (place m) m m' (sub _ b) (same ▸ mem m' h')

/-- **With a record put back it signs twice.** One request, an empty record in place of the one that has it, another request
for the same place: both signatures leave. -/
theorem tooth_a_record_put_back_signs_twice :
    ∃ es : List (Ev Nat (Nat × Nat)), (∃ e ∈ es, ∃ r, e = .back r) ∧
      (0, 1) ∈ (run (·.1) ([] : Record Nat (Nat × Nat)) es).2 ∧ (0, 2) ∈ (run (·.1) ([] : Record Nat (Nat × Nat)) es).2 :=
  ⟨[.ask (0, 1), .back [], .ask (0, 2)], ⟨_, by simp, [], rfl⟩, by decide, by decide⟩

/-! ## What everybody else sees -/

/-- **The scheme was broken here**: `g` verifies under the signer's key as a signature of `m`, and the signer never wrote `m`
down. -/
def Forged {ς : Type} (verify : μ → ς → Bool) (place : μ → σ) (r : Record σ μ) (m : μ) (g : ς) : Prop :=
  verify m g = true ∧ (place m, m) ∉ r

/-- **Two signatures that verify at one place are of one message, or one of them is forged.** `verify` is the scheme under
the signer's key; nothing is asked of it. This is `Net.Ruled.once` of a party that runs `write`, with the failure named. -/
theorem shown_agree {ς : Type} (verify : μ → ς → Bool) (place : μ → σ) {r : Record σ μ} {es : List (Ev σ μ)} (o : One r) (k : Kept es)
    {m m' : μ} {g g' : ς} (v : verify m g = true) (v' : verify m' g' = true) (same : place m = place m') :
    m = m' ∨ Forged verify place (run place r es).1 m g ∨ Forged verify place (run place r es).1 m' g' := by
  obtain ⟨o', -, -⟩ := run_keeps place es r o k
  by_cases a : (place m, m) ∈ (run place r es).1
  · by_cases b : (place m', m') ∈ (run place r es).1
    · exact .inl (o' (place m) m m' a (same ▸ b))
    · exact .inr (.inr ⟨v', b⟩)
  · exact .inr (.inl ⟨v, a⟩)

end PanZk.Zkvm.SignsOnce

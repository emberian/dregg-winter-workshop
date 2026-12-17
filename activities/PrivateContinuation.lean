import Std

/-!
# A terminal can disappear at a private projection

One paid Bonsai token uses 96 adaptive projections. At the last dispatch
the client can commit to its order, reconstruction secret, signed request
and sequence, before any response exists. Its replacement needs the
owner's opening and the worker's answer. It can reconstruct the earlier
decoder state locally, reproduce this *same* query and key switch, verify
the worker, decrypt and check this projection against the pinned model.

Two conclusions matter. Successful reopening establishes the last signed
answer for the replayed activation without assuming that previous replies
were correct. A separate theorem states when the outcome is also the one
the original interactive decoder would have produced.

The context includes the pinned model, prompt, arithmetic conventions,
channel, sequence origin and identities. An activation X includes the
clear scale as well as quantized inputs. Equality of V means equality of
the bit representations used by the decoder. The reconstruction secret is
owner-only. Nothing here proves secrecy, cryptographic correctness, lawful
custody of the pins, filesystem durability or Rust refinement.
-/

namespace PrivateContinuation
set_option autoImplicit false

variable {C S K X Q R V T H : Type}

/-- The geometry is local to one paid pass. Projection numbers are
one-based. A host with a global counter includes its offset in C. `build`
reconstructs the exact authenticated request from owner-held material.
`verify` checks the signed answer under the expected identities and
observation rules. Neither operation has a transport or wallet argument. -/
structure Decoder (C S K X Q R V T : Type) where
  prefill : C → S
  activation : C → Nat → S → X
  reference : C → Nat → X → V
  advance : C → Nat → S → V → S
  finish : C → S → T
  build : C → Nat → K → X → Q
  verify : C → Nat → Q → R → Bool
  decrypt : C → Nat → K → X → Q → R → Option V

/-- Pin this before transmission. The original query includes its KSK and
the client's authorization. The reply cannot be known at this point. -/
structure Pending (C K Q : Type) where
  order : C
  seq : Nat
  secret : K
  request : Q

/-- A recovered record is evidence about exactly one projection. The
token field is present only at the last projection of a complete pass. -/
structure Result (Q R V T : Type) where
  seq : Nat
  request : Q
  receipt : R
  projection : V
  token : Option T

variable (D : Decoder C S K X Q R V T)

/-- Local work, including recurrence, caches and all adaptive inputs. -/
def ideal (c : C) (i : Nat) (s : S) : V :=
  D.reference c i (D.activation c i s)

def rebuild (c : C) : Nat → S
  | 0 => D.prefill c
  | n+1 =>
    let s := rebuild c n
    D.advance c (n+1) s (ideal D c (n+1) s)

/-- Exact per-projection reading of a live or stored packet. The private
decoder could have been interrupted before learning the signed answer. -/
def Opened (c : C) (i : Nat) (s : S) (k : K) (q : Q) (r : R) (v : V) : Prop :=
  let x := D.activation c i s
  D.build c i k x = q ∧ D.verify c i q r = true ∧
    D.decrypt c i k x q r = some v

/-- This is a premise about the prefix of the original computation.
An authenticated remote reply alone does not establish agreement with
the local arithmetic. The prefix can be arbitrarily long and adaptive.
No prior packet or secret is an input to the replacement decoder. -/
inductive Agreed (c : C) : Nat → S → Prop where
  | start : Agreed c 0 (D.prefill c)
  | step {n : Nat} {s : S} {k : K} {q : Q} {r : R} {v : V}
      (earlier : Agreed c n s)
      (opened : Opened D c (n+1) s k q r v)
      (arithmetic : v = ideal D c (n+1) s) :
      Agreed c (n+1) (D.advance c (n+1) s v)

theorem reconstruct {c : C} {n : Nat} {s : S} (past : Agreed D c n s) :
    rebuild D c n = s := by
  induction past with
  | start => rfl
  | step _ _ eq ih => rw [rebuild, ih, eq]

def expected (p : Pending C K Q) (s : S) (r : R) : Result Q R V T :=
  let v := ideal D p.order p.seq s
  let token := if p.seq = 96 then some (D.finish p.order (D.advance p.order p.seq s v))
    else none
  ⟨p.seq, p.request, r, v, token⟩

variable [DecidableEq Q] [DecidableEq V]

/-- Regenerate the pending wire from the replayed private input. A
reference calculation never substitutes for a missing worker reply.
The output value is the actual decrypted one after comparison. -/
def reopen (p : Pending C K Q) (s : S) (r : R) : Option (Result Q R V T) := do
  let x := D.activation p.order p.seq s
  if D.build p.order p.seq p.secret x ≠ p.request then none else
  if !D.verify p.order p.seq p.request r then none else
  let v ← D.decrypt p.order p.seq p.secret x p.request r
  if v ≠ D.reference p.order p.seq x then none else
  let token := if p.seq = 96 then some (D.finish p.order (D.advance p.order p.seq s v))
    else none
  return ⟨p.seq, p.request, r, v, token⟩

theorem reopen_iff {p : Pending C K Q} {s : S} {r : R} {z : Result Q R V T} :
    reopen D p s r = some z ↔
      Opened D p.order p.seq s p.secret p.request r (ideal D p.order p.seq s) ∧
        z = expected D p s r := by
  unfold reopen Opened ideal expected
  dsimp only [ideal]
  split
  · simp_all
  next wire =>
    split
    · simp_all
    next auth =>
      cases hv : D.decrypt p.order p.seq p.secret (D.activation p.order p.seq s) p.request r with
      | none => simp
      | some value =>
        by_cases eq : value = D.reference p.order p.seq (D.activation p.order p.seq s)
        · simp_all
          exact eq_comm
        · simp_all

variable [DecidableEq H] (digest : Pending C K Q → H)

/-- Input to a new process. Session ownership, evidence, and availability
of a payment are different facts. No re-signing, new query, dispatch,
debit or claim submission occurs on this path. -/
def recover (pin : H) (p : Pending C K Q) (answer : Option R) :
    Option (Result Q R V T) := do
  if digest p ≠ pin ∨ p.seq = 0 ∨ 96 < p.seq then none else
  let reply ← answer
  reopen D p (rebuild D p.order (p.seq-1)) reply

theorem recover_iff {pin : H} {p : Pending C K Q} {answer : Option R}
    {z : Result Q R V T} :
    recover D digest pin p answer = some z ↔
    digest p = pin ∧ 0 < p.seq ∧ p.seq ≤ 96 ∧
      ∃ r, answer = some r ∧
        let s := rebuild D p.order (p.seq-1)
        Opened D p.order p.seq s p.secret p.request r (ideal D p.order p.seq s) ∧
        z = expected D p s r := by
  unfold recover
  split
  next h =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨e, l, u, _⟩
    exact h.elim (fun ne => ne e) (by omega)
  next h =>
    obtain ⟨e, l, u⟩ : digest p = pin ∧ 0 < p.seq ∧ p.seq ≤ 96 := by
      simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at h
      exact ⟨h.1, by omega, by omega⟩
    cases answer <;> simp [e, l, u, reopen_iff]

/-- A fresh successful read is either a collision with the independently
pinned order or exactly that order's authenticated reply for the replayed
activation. Even without a faithful live prefix the token, when present,
is the pinned decoder's local reference output. -/
theorem authenticated {orig restored : Pending C K Q} {answer : Option R}
    {z : Result Q R V T} (ok : recover D digest (digest orig) restored answer = some z) :
    (restored ≠ orig ∧ digest restored = digest orig) ∨
    (restored = orig ∧ 0 < orig.seq ∧ orig.seq ≤ 96 ∧ answer = some z.receipt ∧
      z.request = orig.request ∧ z.seq = orig.seq ∧
      Opened D orig.order orig.seq (rebuild D orig.order (orig.seq-1))
        orig.secret orig.request z.receipt z.projection ∧
      z.token = if orig.seq = 96 then some (D.finish orig.order (rebuild D orig.order 96))
        else none) := by
  obtain ⟨pin, lo, hi, r, reply, valid, rfl⟩ := (recover_iff D digest).mp ok
  by_cases same : restored = orig
  · subst restored
    right
    refine ⟨rfl, lo, hi, reply, rfl, rfl, valid, ?_⟩
    dsimp only [expected]
    split
    next eq => rw [eq]; rfl
    · rfl
  · exact .inl ⟨same,pin⟩

/-- The pre-dispatch commitment and the post-observation commitment
have different custodians. The latter binds the selected answer, including
its signature and ciphertext. It must be established independently before
fresh private openings, and survive each restart unchanged. -/
def selected (receipt : R → H) (orderPin answerPin : H)
    (p : Pending C K Q) (answer : Option R) : Option (Result Q R V T) := do
  let r ← answer
  if receipt r = answerPin then recover D digest orderPin p (some r) else none

/-- Successful selection cannot be replayed onto a different answer or
a different owner's opening without a collision. The theorem places no
restriction on how many *other* valid replies a worker might sign. -/
theorem selection_exact (receipt : R → H) {orig p : Pending C K Q}
    {r : R} {answer : Option R} {z : Result Q R V T}
    (ok : selected D digest receipt (digest orig) (receipt r) p answer = some z) :
    (p ≠ orig ∧ digest p = digest orig) ∨
    (∃ other, answer = some other ∧ other ≠ r ∧ receipt other = receipt r) ∨
    (p = orig ∧ answer = some r ∧ z.receipt = r ∧
      recover D digest (digest orig) orig (some r) = some z) := by
  cases answer with
  | none => simp [selected] at ok
  | some other =>
    simp only [selected, Option.bind_eq_bind, Option.bind] at ok
    split at ok
    next hash =>
      by_cases same : other = r
      · subst other
        rcases authenticated D digest ok with h|⟨rfl, _, _, eq, _⟩
        · exact .inl h
        · exact .inr (.inr ⟨rfl, rfl, (Option.some.inj eq).symm, ok⟩)
      · exact .inr (.inl ⟨other, rfl, same, hash⟩)
    · contradiction

/-- Executable agreement with the interactive decoder at *any* cut.
The cold reader only needs the original capsule and one selected packet.
No earlier replies, charge vouchers or model state are inputs. -/
theorem same_continuation (receipt : R → H) {p : Pending C K Q} {s : S} (r : R)
    (range : 0 < p.seq ∧ p.seq ≤ 96)
    (past : Agreed D p.order (p.seq - 1) s) :
    selected D digest receipt (digest p) (receipt r) p (some r) =
      reopen D p s r := by
  simp [selected, recover, reconstruct D past, Nat.ne_of_gt range.1, Nat.not_lt.mpr range.2]

/-- When live responses agree with the model this is the *decrypted*
projection and the exact next private state of the interactive run.
The final token is obtained from this state and only at projection 96. -/
theorem finish_live (receipt : R → H) {p : Pending C K Q} {s : S} {r : R} {v : V}
    (range : 0 < p.seq ∧ p.seq ≤ 96)
    (past : Agreed D p.order (p.seq-1) s)
    (opened : Opened D p.order p.seq s p.secret p.request r v)
    (arithmetic : v = ideal D p.order p.seq s) :
    let final := D.advance p.order p.seq s v
    Agreed D p.order p.seq final ∧
    selected D digest receipt (digest p) (receipt r) p (some r) =
      some ⟨p.seq, p.request, r, v,
        if p.seq = 96 then some (D.finish p.order final) else none⟩ := by
  dsimp only
  constructor
  · rw [show p.seq = p.seq-1+1 by omega] at opened arithmetic ⊢
    exact .step past opened arithmetic
  · rw [same_continuation D digest receipt r range past]
    subst v
    exact (reopen_iff D).mpr ⟨opened,rfl⟩

/-- A concrete one-token pass. A terminal can disappear before it reads
the 96th answer and still recover the original token, projection and
receipt, with all 95 adaptive prefix states reconstructed locally. -/
theorem token96 (receipt : R → H) {c : C} {s : S} {k : K} {q : Q} {r : R} {v : V}
    (past : Agreed D c 95 s)
    (opened : Opened D c 96 s k q r v)
    (arithmetic : v = ideal D c 96 s) :
    let p : Pending C K Q := ⟨c,96,k,q⟩
    selected D digest receipt (digest p) (receipt r) p (some r) =
      some ⟨96,q,r,v,some (D.finish c (D.advance c 96 s v))⟩ :=
  (finish_live D digest receipt (p := ⟨c,96,k,q⟩)
    (by change 0 < 96 ∧ 96 ≤ 96; decide) past opened arithmetic).2

/-- Equality of the *complete* activation at the cut yields the same
decrypted projection, but it need not imply equality of the hidden
decoder state. This is exactly the extra condition for the last token.
It includes effects of the residual stream beyond the matrix input. -/
theorem cut_iff {p : Pending C K Q} {s t : S} {r : R} {z : Result Q R V T}
    (act : D.activation p.order p.seq s = D.activation p.order p.seq t)
    (ok : reopen D p s r = some z) :
    reopen D p t r = some z ↔
      (p.seq = 96 →
        D.finish p.order (D.advance p.order p.seq s z.projection) =
        D.finish p.order (D.advance p.order p.seq t z.projection)) := by
  obtain ⟨valid,rfl⟩ := (reopen_iff D).mp ok
  have same : ideal D p.order p.seq s = ideal D p.order p.seq t := by
    simp only [ideal,act]
  rw [reopen_iff, ← same]
  simp only [Opened] at valid ⊢
  rw [← act, and_iff_right valid]
  by_cases last : p.seq = 96
  · rw [last] at same
    simp [expected, last, same]
  · simp [expected, last, same]

/-- No number of local prefix calculations can attest a worker answer.
Two different authenticated packets yielding the same clear output
are still different recoveries. -/
theorem needs_evidence {p : Pending C K Q} {r : R} {z : Result Q R V T}
    (ok : recover D digest (digest p) p (some r) = some z) :
    recover D digest (digest p) p none = none ∧
    ∀ alt, alt ≠ r → recover D digest (digest p) p (some alt) ≠ some z := by
  obtain ⟨_, lo, hi, _, eq, _, rfl⟩ := (recover_iff D digest).mp ok
  cases eq
  refine ⟨?_, ?_⟩
  · simp [recover, Nat.ne_of_gt lo, Nat.not_lt.mpr hi]
  · intro alt diff bad
    obtain ⟨_, _, _, _, same, _, output⟩ := (recover_iff D digest).mp bad
    exact diff ((Option.some.inj same).trans (congrArg Result.receipt output).symm)

/-- A fresh reader can rebuild the private verifier sketch with fresh
coins. Its behaviour is allowed to differ, even on an invalid packet.
It cannot change the model, prefill, reference projection or readout. -/
def withOpening (check : C → Nat → K → X → Q → R → Option V) :=
  { D with decrypt := check }

omit [DecidableEq Q] [DecidableEq V] in
theorem same_rebuild (check : C → Nat → K → X → Q → R → Option V)
    (c : C) (n : Nat) :
    rebuild (withOpening D check) c n = rebuild D c n := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [rebuild, rebuild, ih]
    rfl

/-- Importing a signed reply after loss of the original response is
different from reading an independently selected reply. A worker may
have signed several candidates. All successfully opened candidates yield
the same projection and token under the original order, even with fresh
verification randomness. Their evidence agrees exactly when their full
replies agree. This does not assert that either attempt will succeed. -/
theorem detached_reply (check : C → Nat → K → X → Q → R → Option V)
    {p : Pending C K Q} {a b : Option R} {x y : Result Q R V T}
    (first : recover D digest (digest p) p a = some x)
    (second : recover (withOpening D check) digest (digest p) p b = some y) :
    x.projection = y.projection ∧ x.token = y.token ∧ x.request = y.request ∧
      (x = y ↔ a = b) := by
  obtain ⟨_, _, _, r, rfl, _, rfl⟩ := (recover_iff D digest).mp first
  obtain ⟨_, _, _, s, rfl, _, rfl⟩ :=
    (recover_iff (withOpening D check) digest).mp second
  rw [same_rebuild]
  refine ⟨rfl, rfl, rfl, ?_⟩
  constructor
  · exact fun eq => congrArg some (congrArg Result.receipt eq)
  · intro eq
    cases eq
    rfl

end PrivateContinuation

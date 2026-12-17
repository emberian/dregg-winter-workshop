import PrivateTrace

/-!
# Which promise does a portable recovery file preserve?

The application exports a pending owner record, with a signed answer if
it already has one. With only the query, an operator or another holder
must supply a candidate at read time. The token can then be available
without preservation of the original evidence. These are two different
conditions on the files and services that survive a failure.

The parameters below are after authenticated decryption of the owner's
file. They include the independent trace and order pins. No live funding
or issuance operation is available to the replacement reader.
-/
namespace PortableAnswer
open PrivateContinuation
open PrivateTrace
set_option autoImplicit false
variable {S K Q R T H L : Type} [DecidableEq Q] [DecidableEq H]
    (D : Decoder Words S K Words Q R Words T)
    (digest : Pending Words K Q → H) (receipt : R → H)
    (h : Scheme) (trace : Hash) (order : Pending Words K Q)

/-- The terminal authenticates an attachment against the pending order.
This alone does not say it is the packet a previous device observed. -/
def attach (reply : Option R) : Option (Result Q R Words T) := do
  let r ← reply
  read D digest receipt h trace (digest order) (receipt r) order (some r)

variable {trace order}

theorem attach_iff {packet : Option R} {z : Result Q R Words T} :
    attach D digest receipt h trace order packet = some z ↔
      order.seq = 96 ∧ root h (replay D order.order 95) = trace ∧
      recover D digest (digest order) order packet = some z := by
  cases packet with
  | none => simp [attach, recover]
  | some r =>
    simp only [attach, Option.bind_eq_bind, Option.bind, read_eq, selected]
    split <;> simp_all

variable {a : R} {x : Result Q R Words T}
    (saved : attach D digest receipt h trace order (some a) = some x)
    (fresh : Words → Nat → K → Words → Q → R → Option Words)

include saved in
/-- The new verifier can use fresh sketch randomness. The two successful
clients agree on the answer, and agree on evidence exactly when the same
bytes were available. -/
theorem readouts {candidate : Option R} {y : Result Q R Words T}
    (opened : attach (withOpening D fresh) digest receipt h trace order candidate = some y) :
    x.projection = y.projection ∧ x.token = y.token ∧ x.request = y.request ∧
      (x = y ↔ some a = candidate) :=
  detached_reply D digest fresh ((attach_iff D digest receipt h).mp saved).2.2
    ((attach_iff _ digest receipt h).mp opened).2.2

include saved in
/-- A service that keeps a copy for the owner can be replaced by any
survivor providing an acceptable opening when only the answer matters.
This condition is necessary as well as sufficient in each failure world. -/
theorem answer_available {World : Type} (survivor : World → Option R) :
    (∀ w, ∃ y, attach (withOpening D fresh) digest receipt h trace order (survivor w) = some y ∧
      y.token = x.token) ↔
    ∀ w, ∃ r, survivor w = some r ∧
      let s := rebuild D order.order 95
      Opened (withOpening D fresh) order.order 96 s order.secret order.request r
        (ideal D order.order 96 s) := by
  obtain ⟨seq, equality, _⟩ := (attach_iff D digest receipt h).mp saved
  have ref_eq : ideal (withOpening D fresh) = ideal D := rfl
  constructor
  · intro all w
    obtain ⟨y, ok, _⟩ := all w
    obtain ⟨_, _, _, r, supplied, verified, _⟩ :=
      (recover_iff _ digest).mp ((attach_iff _ digest receipt h).mp ok).2.2
    refine ⟨r, supplied, ?_⟩
    simpa only [seq, same_rebuild, ref_eq, show (96 : Nat) - 1 = 95 from rfl] using verified
  · intro all w
    obtain ⟨r, supplied, ok⟩ := all w
    let y := expected (withOpening D fresh) order (rebuild (withOpening D fresh) order.order (order.seq-1)) r
    have opened : attach (withOpening D fresh) digest receipt h trace order (survivor w) = some y := by
      apply (attach_iff _ digest receipt h).mpr
      refine ⟨seq, ?_, (recover_iff _ digest).mpr ⟨rfl, by omega, by omega, r, supplied, ?_, rfl⟩⟩
      · exact equality
      · simpa only [seq, same_rebuild, ref_eq, show (96 : Nat) - 1 = 95 from rfl] using ok
    exact ⟨y, opened, (readouts D digest receipt h saved fresh opened).2.1.symm⟩

include saved in
/-- For the stronger promise the exact packet must survive somewhere.
A recovery file with a successful embedded reply is one such survivor. -/
theorem evidence_available (candidate : Option R) :
    attach (withOpening D fresh) digest receipt h trace order candidate = some x ↔
      candidate = some a ∧ attach (withOpening D fresh) digest receipt h trace order (some a) = some x := by
  constructor
  · intro ok
    have eq := ((readouts D digest receipt h saved fresh ok).2.2.2.mp rfl).symm
    exact ⟨eq, eq ▸ ok⟩
  · rintro ⟨rfl, ok⟩
    exact ok

/-- No transport in this judgment. If the operator may vanish and the
holder promises original evidence, the retained label has to distinguish
all acceptable packets, even when they yield the exact same token. -/
theorem separates (keep : R → L) (restore : L → Option (Result Q R Words T))
    (sufficient : ∀ r z, attach D digest receipt h trace order (some r) = some z →
      restore (keep r) = some z)
    {r t : R} {u v : Result Q R Words T}
    (first : attach D digest receipt h trace order (some r) = some u)
    (second : attach D digest receipt h trace order (some t) = some v)
    (same : keep r = keep t) : r = t := by
  have eq := sufficient r u first
  rw [same, sufficient t v second] at eq
  obtain ⟨_, _, _, a', ha, _, huv⟩ :=
    (recover_iff _ digest).mp ((attach_iff _ digest receipt h).mp first).2.2
  obtain ⟨_, _, _, b', hb, _, hvw⟩ :=
    (recover_iff _ digest).mp ((attach_iff _ digest receipt h).mp second).2.2
  have ab := congrArg Result.receipt (huv.symm.trans ((Option.some.inj eq).symm.trans hvw))
  exact (Option.some.inj ha).trans (ab.trans (Option.some.inj hb).symm)

#assert_std_axioms attach_iff readouts answer_available evidence_available separates
end PortableAnswer

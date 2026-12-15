import Dsig.DarkCoord.OrderLock

/-!
Run in dsig-v2/lean with OrderLock built:
LEAN_PATH=.lake/build/lib/lean lean ../../docs/notes/OrderRecovery.lean

A concrete instance of the recovery criterion in Provenance.lean. The wallet
must produce one opening for the intended spend key. Distinguish the verifier's
access to the current authenticated Book from the wallet's ability to *read*
that Book. An opaque commitment alone does not provide the latter interface.
The underlying OrderLock model has no salts, owner signatures or Merkle paths.
-/
namespace Provenance.OrderRecovery
open Dsig.DarkCoord.DarkFbaSound
open DirectPayout OrderLock

/-- The actual transition must consume the intended key and pay its refund. -/
def Refunds (s : Book) (now : Nat) (n w : Note) : Prop :=
  w.key = n.key ∧
  recover s now w = some (erase s [n.key], (n.owner, n.held))

theorem refund_iff {s : Book} {now : Nat} {n w : Note}
    (live : s n.key = some n) (paid : funded n) (due : n.expiry ≤ now) :
    Refunds s now n w ↔ w = n := by
  constructor
  · rintro ⟨key, ok⟩
    have eq := (recover_iff.mp ok).1.1
    rw [key, live] at eq
    exact (Option.some.inj eq).symm
  · rintro rfl
    exact ⟨rfl, recover_iff.mpr ⟨⟨live, paid, due⟩, rfl, rfl⟩⟩

/-- Offline reconstruction, followed by submission against the live book.
No lookup, trial submissions or additional retained information. -/
def Offline {S : Type} (keep : Note → S) :=
  ∃ restore : S → Option Note, ∀ n : Note, funded n →
    ∀ (s : Book) (now : Nat), s n.key = some n → n.expiry ≤ now →
      ∃ w, restore (keep n) = some w ∧ Refunds s now n w

/-- Exact information criterion on the funded subset. The reverse direction
uses choice. For a practical decoder see rebuild below. -/
theorem offline_iff {S : Type} (keep : Note → S) :
    Offline keep ↔ ∀ n m, funded n → funded m → keep n = keep m → n = m := by
  constructor
  · rintro ⟨restore, ok⟩ n m hn hm h
    have exact_opening (a : Note) (ha : funded a) : restore (keep a) = some a := by
      let single : Book := fun k => if k = a.key then some a else none
      have live : single a.key = some a := by simp [single]
      obtain ⟨w, hw, paid⟩ := ok a ha single a.expiry live (Nat.le_refl _)
      exact (refund_iff live ha (Nat.le_refl _)).mp paid ▸ hw
    have same := exact_opening n hn
    rw [h, exact_opening m hm] at same
    exact (Option.some.inj same).symm
  · intro inj
    classical
    let existsNote (k : S) := ∃ n, funded n ∧ keep n = k
    refine ⟨fun k => if h : existsNote k then some (Classical.choose h) else none, ?_⟩
    intro n hn s now live due
    have h : existsNote (keep n) := ⟨n, hn, rfl⟩
    obtain ⟨paid, eq⟩ := Classical.choose_spec h
    exact ⟨_, dite_eq_left h, (refund_iff live hn due).mpr (inj _ n paid hn eq)⟩

/-- The cached balance is redundant. Keep the lock descriptor itself.
Prior funding proofs, clearing certificates and counterparty data play
no role in this local branch of OrderLock. -/
structure Descriptor where
  key : Nat
  owner : Nat
  batch : Nat
  expiry : Nat
  terms : Terms
  order : FbaOrder

def retain (n : Note) : Descriptor :=
  ⟨n.key, n.owner, n.batch, n.expiry, n.terms, n.order⟩

def rebuild (d : Descriptor) : Note :=
  ⟨d.key, d.owner, d.batch, d.expiry, d.terms, d.order, lock d.terms d.order⟩

theorem rebuild_exact (n : Note) (h : funded n) : rebuild (retain n) = n := by
  unfold rebuild retain
  simp only [← h.1]

theorem descriptor_suffices : Offline retain := by
  refine ⟨fun d => some (rebuild d), ?_⟩
  intro n hn s now live due
  exact ⟨_, rfl, (refund_iff live hn due).mpr (rebuild_exact n hn)⟩

/-- Seller tick changes leave collateral and the refund identical. -/
def seller (tick : Nat) : Note :=
  ⟨3, 11, 7, 20, ⟨10, 100, 5⟩, ⟨false, tick, 1⟩, (10, 0)⟩

def forgetTick (n : Note) : Note := {n with order := {n.order with tick := 0}}

theorem cannot_forget_tick : ¬Offline forgetTick := by
  intro h
  have bad := (offline_iff _).mp h (seller 4) (seller 5) (by decide) (by decide) rfl
  exact (by decide : seller 4 ≠ seller 5) bad

/-- If full authenticated openings remain retrievable, local retention of
the key suffices. Submission still goes through the same expiry and funding
checks. A spent key yields no opening. -/
def fromBook (s : Book) (now key : Nat) :=
  (s key).bind (fun w => if w.key = key then recover s now w else none)

theorem readable_book {s : Book} {now : Nat} {n : Note} (live : s n.key = some n) :
    fromBook s now n.key = recover s now n := by
  simp [fromBook, live]

theorem after_refund {s s' : Book} {now : Nat} {n : Note} {r : Receipt}
    (ok : recover s now n = some (s', r)) (later : Nat) :
    fromBook s' later n.key = none := by
  obtain ⟨_, rfl, _⟩ := recover_iff.mp ok
  simp [fromBook, erase]

end Provenance.OrderRecovery

namespace Provenance.OrderRecovery
open Dsig.DarkCoord.DarkFbaSound
open DirectPayout OrderLock

/-- Alternative expiry interface. At admission the host authenticates the
funding relation and derives a refund record at the same spend key. The
wallet need never retrieve the underlying order. Active clearing still
needs its own order data. Both paths must atomically consume the same key. -/
abbrev RefundBook := Nat → Option (Nat × Receipt)

def project (s : Book) : RefundBook := fun k =>
  (s k).bind fun n => if n.key = k ∧ funded n then
    some (n.expiry, (n.owner, n.held)) else none

def consume (b : RefundBook) (keys : List Nat) : RefundBook :=
  fun k => if k ∈ keys then none else b k

theorem project_erase (s : Book) (keys : List Nat) :
    project (erase s keys) = consume (project s) keys := by
  funext k
  by_cases h : k ∈ keys <;> simp [consume, project, erase, h]

def refund (b : RefundBook) (now k : Nat) :=
  (b k).bind fun r => if r.1 ≤ now then some (consume b [k], r.2) else none

theorem refund_exact (s : Book) (now k : Nat) :
    refund (project s) now k =
    (fromBook s now k).map (fun p => (project p.1, p.2)) := by
  unfold refund fromBook
  cases h : s k with
  | none => simp [project, h]
  | some n =>
    by_cases key : n.key = k
    · subst k
      by_cases paid : funded n <;> by_cases due : n.expiry ≤ now <;>
        simp [recover, project_erase, h, paid, due, project]
    · simp [project, h, key]

example : project (fun _ => some (seller 4)) = project (fun _ => some (seller 5)) := by
  funext k
  simp [project, seller, funded, lock, fits]

end Provenance.OrderRecovery

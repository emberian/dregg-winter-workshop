import OrderRecovery

/-!
Run from dsig-v2/lean with OrderLock built.

    d=$(mktemp -d)
    export LEAN_PATH="$d:.lake/build/lib/lean"
    lean -R ../../docs/notes -o "$d/OrderRecovery.olean" ../../docs/notes/OrderRecovery.lean
    lean -R ../../docs/notes ../../docs/notes/ActionCut.lean

The agent can observe a view, try an operation and choose the next step
from its result. Rejection is observable and preserves the previous state.
These are logical interfaces. Authentication, availability and real storage
erasure require separate implementation guarantees.
-/

namespace ActionCut

variable {S T U O A R X : Type}

/-- The view can itself be a function answering a family of questions. -/
structure Machine (S O A R : Type) where
  view : S → O
  step : S → A → Option (S × R)

/-- Local obligations on a retained state. A successful action must
also construct the correct state for the next participant. -/
structure Exact (m : Machine S O A R) (n : Machine T O A R) (keep : S → T) : Prop where
  observe : ∀ s, n.view (keep s) = m.view s
  act : ∀ s a, n.step (keep s) a = (m.step s a).map (fun p => (keep p.1, p.2))

variable {m : Machine S O A R} {n : Machine T O A R} {k : Machine U O A R}
  {f : S → T} {g : T → U}

theorem Exact.comp (h : Exact m n f) (i : Exact n k g) :
    Exact m k (g ∘ f) := by
  constructor
  · intro s
    exact (i.observe _).trans (h.observe s)
  · intro s a
    rw [Function.comp_apply, i.act, h.act]
    cases m.step s a <;> rfl

/-- A finite adaptive client. The return value may include an entire
transcript or determine which public effect the client requests next. -/
inductive Client (O A R X : Type) where
  | done (value : X)
  | read (next : O → Client O A R X)
  | attempt (action : A) (next : Option R → Client O A R X)

def run (machine : Machine S O A R) : Client O A R X → S → S × X
  | .done x, s => (s, x)
  | .read next, s => run machine (next (machine.view s)) s
  | .attempt a next, s =>
    match machine.step s a with
    | none => run machine (next none) s
    | some (t, r) => run machine (next (some r)) t

theorem Exact.run_eq (h : Exact m n f) (p : Client O A R X) (s : S) :
    run n p (f s) = Prod.map f id (run m p s) := by
  induction p generalizing s with
  | done => rfl
  | read next ih =>
    rw [run, run, h.observe]
    exact ih _ s
  | attempt a next ih =>
    rw [run, run, h.act]
    cases m.step s a with
    | none => exact ih none s
    | some pair => exact ih (some pair.2) pair.1

/-- Checking just one read and one operation at each state is complete for
all finite clients when the projected successor is part of the contract. -/
theorem exact_iff_clients :
    Exact m n f ↔ ∀ (Y : Type) (p : Client O A R Y) (s : S),
      run n p (f s) = Prod.map f id (run m p s) := by
  constructor
  · intro h Y p s
    exact h.run_eq p s
  · intro clients
    constructor
    · intro s
      exact congrArg Prod.snd (clients O (.read .done) s)
    · intro s a
      have h := clients (Option R) (.attempt a .done) s
      let result (p : T × Option R) := p.2.map fun r => (p.1, r)
      have eq := congrArg result h
      simp only [run] at eq
      cases hm : m.step s a <;> cases hn : n.step (f s) a <;>
        rw [hm, hn] at eq <;> exact eq

/-- One way to refute a proposed summary even when current observations
agree. Successful and rejected requests must be distinguishable. -/
theorem Exact.enabled (h : Exact m n f) {s t : S} (same : f s = f t) (a : A) :
    (m.step s a).isSome = (m.step t a).isSome := by
  have eq := h.act s a
  rw [same, h.act] at eq
  simpa using congrArg Option.isSome eq.symm

namespace Orders
open Dsig.DarkCoord.DarkFbaSound.OrderLock
open Provenance.OrderRecovery

abbrev View := Nat → Option Receipt
abbrev Request := Nat × Nat  -- (time, spend key)

def compact : Machine RefundBook View Request Receipt where
  view b k := (b k).map Prod.snd
  step b a := refund b a.1 a.2

def full : Machine Book View Request Receipt where
  view s k := (s k).bind fun n =>
    if n.key = k ∧ funded n then some (n.owner, n.held) else none
  step s a := fromBook s a.1 a.2

theorem expiry_exact : Exact full compact project := by
  constructor
  · intro s
    funext key
    cases h : s key with
    | none => simp [compact, full, project, h]
    | some n =>
      by_cases ok : n.key = key ∧ funded n <;> simp [compact, full, project, h, ok]
  · intro s a
    exact refund_exact s a.1 a.2

/-- Covers early refusals, retries, successful refunds and subsequent
reads. This client cannot request active clearing or inspect order terms. -/
theorem expiry_client (p : Client View Request Receipt X) (s : Book) :
    run compact p (project s) = Prod.map project id (run full p s) :=
  expiry_exact.run_eq p s

/-- Quantity and recipient alone still answer every balance query. They
cannot implement the expiry interface at the correct time. -/
theorem balance_alone_insufficient :
    ¬ ∃ n : Machine View View Request Receipt, Exact full n full.view := by
  rintro ⟨n, h⟩
  let book (expiry : Nat) : Book := fun key =>
    if key = 3 then some { seller 4 with expiry := expiry } else none
  have same : full.view (book 20) = full.view (book 21) := by
    funext key
    by_cases e : key = 3 <;> simp [full, book, e, seller, funded, fits]
  have impossible := h.enabled same (20, 3)
  exact Bool.noConfusion (show true = false from impossible)

end Orders
end ActionCut

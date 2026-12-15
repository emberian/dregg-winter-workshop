-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.TabEscrow

/-!
From dreggference/lean with TabEscrow built, run
LEAN_PATH=.lake/build/lib/lean:../../dsig-v2/lean/.lake/build/lib/lean lean ../../docs/notes/MeterRecovery.lean

The three counters of an open PayWord tab. Model the arithmetic and hash checks
in identity/crates/dregg-tab and the daemon after matching tab and allowance IDs.
H is fixed by the validated tab and chain. Natural products assume the checked
budget from TabTickVerifier::new. Resume trusts an authentic, current checkpoint
and unchanged terms. It must never reopen a closed tab.

A daemon restore moves the worker base but does not itself pay anyone. The
collection theorem below separately requires a live TabEscrow on the same
chain and enough settlement step capacity to collect in one claim.
-/
namespace MeterRecovery
open Dreggference.TabEscrow
set_option autoImplicit false

structure Checkpoint (D : Type) where
  tick : Nat
  word : D

structure Worker (D : Type) where
  base : Nat
  tip : Checkpoint D

variable {D : Type} [DecidableEq D] {H : D → D} {t : OpenTerms D}
  {cap : Nat} {w : Worker D} {f : Checkpoint D} {delta : Nat}

def resume (c : Checkpoint D) : Worker D := ⟨c.tick, c⟩

/-- verify_tick returns only the incremental number of ticks. -/
def verify (H : D → D) (t : OpenTerms D) (cap : Nat) (s : Worker D)
    (frame : Checkpoint D) : Option Nat :=
  let d := frame.tick - s.tip.tick
  if s.tip.tick < frame.tick ∧ frame.tick ≤ t.maxTicks ∧ d ≤ cap ∧
     iter H d frame.word = s.tip.word then some d else none

/-- The daemon records the frame on success and leaves the checkpoint alone
on rejection. Include both the increment and the absolute gross bill. -/
def observe (H : D → D) (t : OpenTerms D) (cap : Nat) (s : Worker D)
    (frame : Checkpoint D) : Option (Nat × Nat) × Worker D :=
  match verify H t cap s frame with
  | none => (none, s)
  | some d => (some (d, frame.tick * t.unitPrice), ⟨s.base, frame⟩)

def stream (H : D → D) (t : OpenTerms D) (cap : Nat) (s : Worker D) :
    List (Checkpoint D) → List (Option (Nat × Nat)) × Checkpoint D
  | [] => ([], s.tip)
  | x :: xs =>
    let step := observe H t cap s x
    let rest := stream H t cap step.2 xs
    (step.1 :: rest.1, rest.2)

/-- Removing the base preserves all subsequent accept/reject decisions, tick
increments, gross bills and the final voucher, including on a mix of retries. -/
theorem restore_stream (frames : List (Checkpoint D)) (H : D → D)
    (t : OpenTerms D) (cap : Nat) (w : Worker D) :
    stream H t cap (resume w.tip) frames = stream H t cap w frames := by
  induction frames generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have same : verify H t cap (resume w.tip) x = verify H t cap w x := rfl
    simp only [stream, observe, same]
    cases verify H t cap w x with
    | none => exact congrArg (fun a => (none :: a.1, a.2)) (ih w)
    | some d =>
      have bases (s : Worker D) : stream H t cap (resume x) xs =
          stream H t cap ⟨s.base, x⟩ xs := ih ⟨s.base, x⟩
      exact congrArg (fun a => (some (d, x.tick * t.unitPrice) :: a.1, a.2))
        ((bases (resume w.tip)).symm.trans (bases w))

theorem accepted (ok : verify H t cap w f = some delta) :
    w.tip.tick < f.tick ∧ f.tick ≤ t.maxTicks ∧
    delta = f.tick - w.tip.tick ∧ iter H delta f.word = w.tip.word := by
  unfold verify at ok
  dsimp only at ok
  split at ok
  next h =>
    cases ok
    exact ⟨h.1, h.2.1, rfl, h.2.2.2⟩
  next => contradiction

/-- A resumed worker's first accrual is only the delta. Earlier accrual
must remain available separately if the old worker is still owed money. -/
theorem bills (ok : verify H t cap w f = some delta) (base : w.base ≤ w.tip.tick) :
    w.tip.tick * t.unitPrice + delta * t.unitPrice = f.tick * t.unitPrice ∧
    (w.tip.tick - w.base) * t.unitPrice + delta * t.unitPrice =
      (f.tick - w.base) * t.unitPrice := by
  obtain ⟨lt, _, rfl, _⟩ := accepted ok
  refine ⟨tick_mul_split (Nat.le_of_lt lt), ?_⟩
  rw [← Nat.add_mul]
  exact congrArg (· * t.unitPrice) (by omega)

/-- Collection may span many locally accepted increments. Check consistency
with the actual unpaid frontier, independently of the worker base. -/
theorem collect {e : Escrow D} {claimCap : Nat} (live : Sound H t e)
    (behind : e.settledTick ≤ w.tip.tick)
    (linked : iter H (w.tip.tick - e.settledTick) w.tip.word = e.lastPreimage)
    (fits : f.tick - e.settledTick ≤ claimCap)
    (ok : verify H t cap w f = some delta) :
    ∃ e', claim H claimCap e f.tick f.word =
        some (e', (w.tip.tick - e.settledTick) * t.unitPrice + delta * t.unitPrice) ∧
      Sound H t e' ∧ e'.paid = f.tick * t.unitPrice := by
  obtain ⟨lt, le, rfl, hash⟩ := accepted ok
  have adm : Admissible H claimCap e f.tick f.word := by
    refine ⟨Nat.lt_of_le_of_lt behind lt, live.sameMaxTicks ▸ le, fits, ?_⟩
    rw [show f.tick - e.settledTick = (w.tip.tick - e.settledTick) +
      (f.tick - w.tip.tick) by omega, iter_add, hash, linked]
  have step := claim_of_admissible adm
  have sound := (claim_sound live step).1
  refine ⟨_, ?_, sound, sound.paidIsSettled⟩
  rw [step, ← Nat.add_mul, live.sameUnitPrice,
      show w.tip.tick - e.settledTick + (f.tick - w.tip.tick) = f.tick - e.settledTick by omega]

-- Toy H = successor, seed 0 and root 16. Skip from tick 1 to 4,
-- reject replay, then accept tick 5. Delta 3 gives total 4000, not 3000.
example : (stream Nat.succ ⟨16, 16, 1000, 100, 10⟩ 64 (resume ⟨1, 15⟩)
    [⟨4, 12⟩, ⟨4, 12⟩, ⟨5, 11⟩]).1 =
    [some (3, 4000), none, some (1, 5000)] := by decide

end MeterRecovery

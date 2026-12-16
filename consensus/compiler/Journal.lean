import Std

/- The worker's per-file restart rule, measured in encoded frame bytes.
   A frame stands for its immutable contents. Reads, headers, directory
   entries, temporary files and retries of failed I/O are outside this
   accounting. Clock observations are inputs from the trusted host. -/
namespace Journal

structure Frame where
  issued : Nat
  bytes : Nat
  tag : Nat
  deriving DecidableEq, Repr

abbrev File := List Frame

def size (xs : File) : Nat := (xs.map Frame.bytes).sum

def live (slot : Nat) (f : Frame) : Bool := decide (slot - f.issued ≤ 53430)

/-- The receiver takes a finalized config observation. Preserve the
    default minimum and extend it for a longer challenge window. -/
def watermark (slot window : Nat) := slot - (window - 14400)

private theorem adjust (slot issued window base court : Nat) :
    slot - (window - base) - issued ≤ base + court ↔
      slot ≤ issued + max base window + court := by omega

theorem window_exact (slot window : Nat) (f : Frame) :
    live (watermark slot window) f = true ↔
      slot ≤ f.issued + max (14400 : Nat) window + 39030 := by
  unfold live watermark
  rw [decide_eq_true_iff]
  exact adjust slot f.issued window 14400 39030

def due (slot : Nat) (xs : File) := xs.filter (live slot)

structure Restart where
  appended : File
  clock : Nat
  staged : Bool

/-- A failed or skipped rewrite leaves the previous file plus appends. -/
def step (xs : File) (r : Restart) : File × Nat :=
  let source := xs ++ r.appended
  let keep := due r.clock source
  if r.staged && decide (size keep ≤ size source / 2)
  then (keep, size keep)
  else (source, 0)

def run (xs : File) : List Restart → File × Nat
  | [] => (xs, 0)
  | r :: rs =>
    let (next, cost) := step xs r
    let (final, future) := run next rs
    (final, cost + future)

def added (rs : List Restart) := rs.flatMap Restart.appended

theorem size_append (a b : File) : size (a ++ b) = size a + size b := by
  simp [size]

theorem paid (xs : File) (r : Restart) :
    size (step xs r).1 + (step xs r).2 ≤ size (xs ++ r.appended) := by
  simp only [step, Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => simp only; omega
  · simp

/-- Even across repeated compactions interleaved with new arrivals, the
    remaining bytes plus all successful copies fit in the original inputs. -/
theorem amortized (xs : File) (rs : List Restart) :
    size (run xs rs).1 + (run xs rs).2 ≤ size xs + size (added rs) := by
  induction rs generalizing xs with
  | nil => simp [run, added, size]
  | cons r rs ih =>
    have p := paid xs r
    rw [size_append] at p
    have q := ih (step xs r).1
    simp only [run, show added (r :: rs) = r.appended ++ added rs by rfl, size_append]
    omega

theorem due_again (xs : File) {earlier later : Nat} (h : earlier ≤ later) :
    due later (due earlier xs) = due later xs := by
  unfold due
  rw [List.filter_filter]
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  simp only [live, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem step_due (xs : File) (r : Restart) (endSlot : Nat) (h : r.clock ≤ endSlot) :
    due endSlot (step xs r).1 = due endSlot (xs ++ r.appended) := by
  simp only [step]
  split
  · exact due_again _ h
  · rfl

/-- Every frame still owed at the final slot survives in original order,
    even with duplicate keys and nonmonotone issue times. It suffices that
    no disposal clock ran ahead of the final slot being checked. -/
theorem obligations (xs : File) (rs : List Restart) (endSlot : Nat)
    (h : ∀ r ∈ rs, r.clock ≤ endSlot) :
    due endSlot (run xs rs).1 = due endSlot (xs ++ added rs) := by
  induction rs generalizing xs with
  | nil => simp [run, added]
  | cons r rs ih =>
    have head := step_due xs r endSlot (h r (by simp))
    have tail := ih (step xs r).1 (by intro t ht; exact h t (by simp [ht]))
    simp only [run, show added (r :: rs) = r.appended ++ added rs by rfl]
    rw [tail, ← List.append_assoc]
    unfold due at *
    rw [List.filter_append, head, List.filter_append (l₁ := xs ++ r.appended)]

-- The two measured frame bodies include the length and tag. The shared
-- 26-byte file header is outside the frame accounting.
private def first : Frame := ⟨10002, 24720, 1⟩
private def second : Frame := ⟨10019, 24720, 2⟩

theorem mixed_boundary :
    run [first, second] [⟨[], 63432, true⟩] = ([first, second], 0) ∧
    run [first, second] [⟨[], 63433, false⟩] = ([first, second], 0) ∧
    run [first, second] [⟨[], 63433, true⟩, ⟨[], 63449, true⟩] = ([second], 24720) ∧
    run [first, second] [⟨[], 63433, true⟩, ⟨[], 63450, true⟩] = ([], 24720) := by decide

-- Even a one-slot overstatement can invalidate the conclusion at the actual boundary.
theorem clock_matters :
    due 63432 (run [first, second] [⟨[], 63433, true⟩]).1 ≠ due 63432 [first, second] := by decide

#print axioms amortized
#print axioms window_exact
#print axioms obligations
#print axioms mixed_boundary
#print axioms clock_matters
end Journal

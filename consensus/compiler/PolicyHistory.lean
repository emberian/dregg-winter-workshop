import Std

/- Historical retention for the bond-dispute time checks. Each inclusive
   interval records one active configuration. If two configurations could
   be used in one slot, include both. Authentication, ordering and the absence
   of omitted updates are obligations of the host. Numeric slot coverage
   alone cannot detect a missing within-slot change.

   Slots and windows enter as u64 values. Calculating in Nat preserves the
   program's saturating comparisons since a compared slot fits in a u64.
   This is a bound on possible openings for an otherwise admissible receipt.
   It does not predict future updates or identify actual open cases. -/
namespace PolicyHistory

structure Span where
  first : Nat
  last : Nat
  window : Nat
  deriving Repr, DecidableEq

abbrev History := List Span

def Span.opens (s : Span) (issued t : Nat) : Prop :=
  s.first ≤ t ∧ t ≤ s.last ∧ t ≤ issued + s.window ∧ issued ≤ t + 10

def Opens (h : History) (issued t : Nat) : Prop :=
  ∃ s ∈ h, s.opens issued t

/-- Zero encodes no opening. Otherwise store one plus the last possible
    opening slot, keeping slot zero distinct. -/
def Span.score (s : Span) (issued : Nat) : Nat :=
  let t := min s.last (issued + s.window)
  if s.first ≤ t ∧ issued ≤ t + 10 then t + 1 else 0

def score (issued : Nat) : History → Nat
  | [] => 0
  | s :: rest => max (s.score issued) (score issued rest)

theorem score_join (issued : Nat) (a b : History) :
    score issued (a ++ b) = max (score issued a) (score issued b) := by
  induction a with
  | nil => simp [score]
  | cons s rest ih => simp only [List.cons_append, score, ih, Nat.max_assoc]

theorem Span.score_exact (s : Span) (issued threshold : Nat) :
    threshold < s.score issued ↔ ∃ t, threshold ≤ t ∧ s.opens issued t := by
  simp only [score, opens]
  constructor
  · intro h
    refine ⟨min s.last (issued + s.window), ?_⟩
    split at h <;> omega
  · rintro ⟨t, h⟩
    split <;> omega

theorem score_exact (h : History) (issued threshold : Nat) :
    threshold < score issued h ↔ ∃ t, threshold ≤ t ∧ Opens h issued t := by
  induction h with
  | nil => simp [score, Opens]
  | cons s rest ih =>
    have lm (a b c : Nat) : a < max b c ↔ a < b ∨ a < c := by omega
    rw [score, lm, Span.score_exact, ih]
    constructor
    · rintro (⟨t, ht, hs⟩ | ⟨t, ht, r, hr, hs⟩)
      · exact ⟨t, ht, s, List.mem_cons_self, hs⟩
      · exact ⟨t, ht, r, List.mem_cons_of_mem _ hr, hs⟩
    · rintro ⟨t, ht, r, hr, hs⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl ⟨t, ht, hs⟩
      · exact .inr ⟨t, ht, r, hr, hs⟩

def latest (issued : Nat) (h : History) : Option Nat :=
  match score issued h with
  | 0 => none
  | n + 1 => some n

theorem latest_exact (h : History) (issued t : Nat) :
    latest issued h = some t ↔
      Opens h issued t ∧ ∀ u, Opens h issued u → u ≤ t := by
  have at_t := score_exact h issued t
  have after_t := score_exact h issued (t + 1)
  have eq : latest issued h = some t ↔ score issued h = t + 1 := by
    unfold latest
    cases score issued h <;> simp
  rw [eq]
  constructor
  · intro he
    obtain ⟨u, hu, ho⟩ := at_t.mp (by omega)
    have top : ∀ v, Opens h issued v → v ≤ t := by
      intro v hv
      apply Nat.le_of_not_gt
      intro hn
      have := after_t.mpr ⟨v, by omega, hv⟩
      omega
    exact ⟨by rwa [show t = u by exact Nat.le_antisymm hu (top u ho)], top⟩
  · rintro ⟨ht, top⟩
    have lo := at_t.mpr ⟨t, Nat.le_refl _, ht⟩
    have hi : ¬t + 1 < score issued h := by
      intro hn
      obtain ⟨v, hv, ho⟩ := after_t.mp hn
      have := top v ho
      omega
    omega

/-- To keep an opening in play at now, the opening must have occurred no
    earlier than now − 39030. For one interval, the earliest such slot
    gives the lowest eligible issue date (temporarily ignoring future skew).
    now + 11 rejects all possible dates if no interval overlaps. -/
def Span.lower (s : Span) (now : Nat) : Nat :=
  let a := max s.first (now - 39030)
  if a ≤ min s.last now then a - s.window else now + 11

def cutoff (now : Nat) : History → Nat
  | [] => now + 11
  | s :: rest => min (s.lower now) (cutoff now rest)

theorem cutoff_join (now : Nat) (a b : History) :
    cutoff now (a ++ b) = min (cutoff now a) (cutoff now b) := by
  induction a with
  | nil =>
    simp only [List.nil_append, cutoff]
    have bound : cutoff now b ≤ now + 11 := by
      induction b with
      | nil => simp [cutoff]
      | cons s rest ih => rw [cutoff]; omega
    omega
  | cons s rest ih => simp only [List.cons_append, cutoff, ih, Nat.min_assoc]

def Covered (now : Nat) (h : History) : Prop :=
  ∀ t, now - 39030 ≤ t → t ≤ now → ∃ s ∈ h, s.first ≤ t ∧ t ≤ s.last

def Owed (now issued : Nat) (h : History) : Prop :=
  ∃ t, t ≤ now ∧ now ≤ t + 39030 ∧ Opens h issued t

private theorem relaxed (now issued : Nat) (h : History) (possible : issued ≤ now + 10) :
    cutoff now h ≤ issued ↔
      ∃ s ∈ h, ∃ t, s.first ≤ t ∧ t ≤ s.last ∧ t ≤ now ∧ now ≤ t + 39030 ∧ t ≤ issued + s.window := by
  induction h with
  | nil => simp [cutoff]; omega
  | cons s rest ih =>
    have ml (a b c : Nat) : min a b ≤ c ↔ a ≤ c ∨ b ≤ c := by omega
    rw [cutoff, ml, ih]
    constructor
    · rintro (he | ⟨r, hr, t, ht⟩)
      · refine ⟨s, List.mem_cons_self, max s.first (now - 39030), ?_⟩
        simp only [Span.lower] at he
        split at he <;> omega
      · exact ⟨r, List.mem_cons_of_mem _ hr, t, ht⟩
    · rintro ⟨r, hr, t, ht⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · left
        simp only [Span.lower]
        split <;> omega
      · exact .inr ⟨r, hr, t, ht⟩

/-- A single scalar answers every issue date at a fixed horizon. Coverage
    matters when the earliest candidate predates the receipt by more
    than ten slots. In that case use the policy at issued − 10. -/
theorem cutoff_exact (now issued : Nat) (h : History) (complete : Covered now h) :
    Owed now issued h ↔ cutoff now h ≤ issued ∧ issued ≤ now + 10 := by
  constructor
  · rintro ⟨t, ht, hn, s, hs, ha, hb, hw, hi⟩
    have possible : issued ≤ now + 10 := by omega
    exact ⟨(relaxed now issued h possible).mpr ⟨s, hs, t, ha, hb, ht, hn, hw⟩, possible⟩
  · rintro ⟨lo, hi⟩
    obtain ⟨s, hs, t, ha, hb, ht, hn, hw⟩ := (relaxed now issued h hi).mp lo
    by_cases ok : issued ≤ t + 10
    · exact ⟨t, ht, hn, s, hs, ha, hb, hw, ok⟩
    · obtain ⟨r, hr, hx, hy⟩ := complete (issued - 10) (by omega) (by omega)
      exact ⟨issued - 10, by omega, by omega, r, hr, hx, hy, by omega, by omega⟩

/-- Joining extra intervals can only move the cutoff earlier at a fixed
    horizon. Summaries computed at different horizons cannot be combined. -/
theorem cutoff_join_le (now : Nat) (a b : History) :
    cutoff now (a ++ b) ≤ cutoff now a ∧ cutoff now (a ++ b) ≤ cutoff now b := by
  rw [cutoff_join]
  omega

theorem owed_later (h : History) (now i j : Nat) (complete : Covered now h)
    (hi : Owed now i h) (ij : i ≤ j) (hj : j ≤ now + 10) : Owed now j h := by
  rw [cutoff_exact _ _ _ complete] at hi ⊢
  omega

/-- The exact historical threshold agrees with the one-receipt opening
    lookup when every interval ends at or before the observation. -/
theorem score_cutoff (h : History) (now i : Nat) (complete : Covered now h)
    (past : ∀ s ∈ h, s.last ≤ now) :
    now - 39030 < score i h ↔ cutoff now h ≤ i ∧ i ≤ now + 10 := by
  rw [score_exact, ← cutoff_exact now i h complete]
  constructor
  · rintro ⟨t, ht, s, hs, ho⟩
    exact ⟨t, Nat.le_trans ho.2.1 (past s hs), by omega, s, hs, ho⟩
  · rintro ⟨t, _, hn, ho⟩
    exact ⟨t, by omega, ho⟩

/-- A host retaining the journal's 53430-slot default can cap its
    watermark at cutoff + 53430. Take the minimum with the real clock
    so a short configured window never shortens that floor. -/
def watermark (now : Nat) (h : History) := min now (cutoff now h + 53430)

theorem watermark_exact (h : History) (now i : Nat) (complete : Covered now h)
    (valid : i ≤ now + 10) :
    watermark now h - i ≤ 53430 ↔ now - i ≤ 53430 ∨ Owed now i h := by
  rw [cutoff_exact _ _ _ complete]
  unfold watermark
  omega

theorem no_loss (h : History) (now i : Nat) (complete : Covered now h)
    (owed : Owed now i h) : watermark now h - i ≤ 53430 := by
  rw [cutoff_exact _ _ _ complete] at owed
  unfold watermark
  omega

/-- Check an ordered cover without enumerating slots. This is a structural
    guard only. The host must still supply all windows active in each slot. -/
def checkFrom (now next : Nat) : History → Bool
  | [] => decide (now < next)
  | s :: rest => decide (s.first ≤ next) && checkFrom now (max next (s.last + 1)) rest

theorem checkFrom_sound (now next : Nat) (h : History) (ok : checkFrom now next h)
    (t : Nat) (lo : next ≤ t) (hi : t ≤ now) :
    ∃ s ∈ h, s.first ≤ t ∧ t ≤ s.last := by
  induction h generalizing next with
  | nil =>
    simp [checkFrom] at ok
    omega
  | cons s rest ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases before : t ≤ s.last
    · exact ⟨s, List.mem_cons_self, by omega, before⟩
    · obtain ⟨r, hr, p⟩ := ih _ ok.2 (by omega)
      exact ⟨r, List.mem_cons_of_mem _ hr, p⟩

def checked (now : Nat) (h : History) := checkFrom now (now - 39030) h

theorem checked_sound (now : Nat) (h : History) (ok : checked now h) : Covered now h :=
  checkFrom_sound now _ h ok

-- Same sampled policy at both ends and the same update slots. Only the
-- intermediate window differs. Receipt 1000 still needs a possible
-- defense at slot 60000 in the second history only.
private def exampleHistory (middle : Nat) : History :=
  [⟨0,20000,14400⟩, ⟨20000,24000,middle⟩, ⟨24000,60000,14400⟩]

theorem endpoints_miss :
    latest 1000 (exampleHistory 14400) = some 15400 ∧
    latest 1000 (exampleHistory 24000) = some 24000 ∧
    cutoff 60000 (exampleHistory 14400) = 6570 ∧
    cutoff 60000 (exampleHistory 24000) = 0 ∧
    checked 60000 (exampleHistory 14400) = true ∧
    checked 60000 (exampleHistory 24000) = true := by decide

theorem boundary_controls :
    latest 10 [⟨0,0,16⟩] = some 0 ∧ latest 11 [⟨0,0,16⟩] = none ∧
    checked 60000 [⟨20970,24000,20000⟩, ⟨24002,60000,14400⟩] = false ∧
    checked 60000 [⟨20970,24000,20000⟩, ⟨24001,60000,14400⟩] = true := by decide

private def parseNum (x : String) : Except String Nat := do
  let some n := x.toNat? | throw "expected a slot or window"
  if n ≥ 2^64 then throw "expected u64"
  return n

private def parseSpan (x : String) : Except String Span := do
  let [a,b,w] := x.splitOn ":" | throw "expected first:last:window"
  let first ← parseNum a
  let last ← parseNum b
  if last < first then throw "reversed interval"
  return ⟨first, last, ← parseNum w⟩

def command (args : List String) : Except String String := do
  match args with
  | "cutoff" :: now :: rows =>
    let n ← parseNum now
    let spans ← rows.mapM parseSpan
    if spans.any (fun s => s.last > n) then throw "history extends past observation"
    if !checked n spans then throw "incomplete court lookback"
    return toString (cutoff n spans)
  | issued :: rows =>
    let i ← parseNum issued
    let spans ← rows.mapM parseSpan
    match latest i spans with
    | none => return "none"
    | some t => return toString t
  | _ => throw "usage: ISSUE A:B:W ... | cutoff THROUGH A:B:W ..."

end PolicyHistory

def main (args : List String) : IO UInt32 := do
  match PolicyHistory.command args with
  | .ok s => IO.println s; return 0
  | .error e => IO.eprintln e; return 2

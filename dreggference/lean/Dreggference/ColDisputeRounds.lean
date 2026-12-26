-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ColDispute
import Dsig.Tooth

/-!
# Clipped two- and three-round Dispute58 court

Refines the equal-width model in ColDispute to the windows and status transitions of
hfhss-wire/src/col_dispute.rs. False targets lose to the first mismatching cumulative sum.
An honest worker survives every selection, including the clipped last step.
-/

namespace Dreggference.ColDispute

set_option autoImplicit false

/-! ### The shipped court after SELECT_CASE

The state holds two endpoints of a half-open interval. At a pick the child inherits **both**
cumulative sums, including a usually nonzero left endpoint. Its right edge is clipped. There
is a second posting of COARSE_SUMS precisely above 2,048 steps. A worker message is the decoded
vector of canonical residues, read at indices 1 through count. Silence means the other party
claims timeout. Out-of-range picks leave the account unchanged and can be retried before
the deadline. When no legal pick arrives the worker can claim timeout. A matching step
leaves FinePosted in place until timeout. The step function below is the value of the
authenticated opening, after any Case A shift.
-/

namespace Wire58

abbrev F := Fin Q_STREAM

variable {n : Nat}

def running (h : Fin n → F) (a : F) (k : Nat) : F :=
  zAdd Q_STREAM q58Pos a (prefixSumMod Q_STREAM q58Pos h k)

/-- Restart a sum at an arbitrary offset with the inherited accumulator. -/
theorem running_interval (h : Fin n → F) (a : F) {lo width : Nat}
    (fit : lo + width ≤ n) (j : Nat) (hj : j ≤ width) :
    running h a (lo + j) = running (fun i : Fin width => h ⟨lo + i.val, by omega⟩)
      (running h a lo) j := by
  induction j with
  | zero => exact (zAdd_zero_right _ _ _).symm
  | succ j ih =>
    have hj' : j < width := hj
    have ht : lo + j < n := by omega
    specialize ih (by omega)
    unfold running at ih ⊢
    rw [← Nat.add_assoc, prefixSumMod_succ q58Pos _ ht, prefixSumMod_succ q58Pos _ hj',
      ← zAdd_assoc, ← zAdd_assoc Q_STREAM q58Pos (zAdd _ _ _ _), ih]

inductive Scale where
  | superChunk | chunk | step
  deriving DecidableEq, Repr

def Scale.stride : Scale → Nat
  | .superChunk => 2048
  | .chunk => 32
  | .step => 1

def Scale.capacity : Scale → Nat
  | .superChunk => 131072
  | .chunk => 2048
  | .step => 32

structure Window where
  lo : Nat
  hi : Nat
  start : F
  target : F
  deriving Repr

def count (s : Scale) (w : Window) : Nat :=
  (w.hi - w.lo + s.stride - 1) / s.stride

def cut (s : Scale) (w : Window) (k : Nat) : Nat :=
  min (w.lo + k * s.stride) w.hi

def narrow (s : Scale) (w : Window) (v : Nat → F) (i : Nat) : Window :=
  ⟨cut s w i, cut s w (i+1), v i, v (i+1)⟩

theorem geometry (s : Scale) (w : Window) (pos : w.lo < w.hi)
    (cap : w.hi - w.lo ≤ s.capacity) :
    0 < count s w ∧ count s w ≤ (if s = .step then 32 else 64) ∧
    cut s w 0 = w.lo ∧ cut s w (count s w) = w.hi := by
  cases s <;> simp [Scale.stride, Scale.capacity, count, cut] at * <;> omega

theorem narrow_bounds (s : Scale) (w : Window) (v : Nat → F) (i : Nat)
    (pick : i < count s w) :
    (narrow s w v i).lo = w.lo + i * s.stride ∧
    (narrow s w v i).lo < (narrow s w v i).hi ∧ (narrow s w v i).hi ≤ w.hi ∧
    (narrow s w v i).hi - (narrow s w v i).lo = min s.stride (w.hi - (w.lo + i * s.stride)) := by
  cases s <;> simp [count, Scale.stride, narrow, cut] at * <;> omega

def slice (h : Fin n → F) (u : Window) (bound : u.hi ≤ n) (i : Fin (u.hi - u.lo)) : F :=
  h ⟨u.lo + i.val, by omega⟩

/-- Restart first in the selected super-chunk, then in its selected child. The inherited
sums are global prefixes, even when both intervals end at a clipped right edge. -/
theorem two_picks_prefix (h : Fin n → F) (a : F) (w : Window) (bound : w.hi ≤ n)
    (outer inner : Nat → F) (s c : Nat) (hs : s < count .superChunk w)
    (hc : c < count .chunk (narrow .superChunk w outer s)) (j : Nat) :
    let u := narrow .superChunk w outer s
    let v := narrow .chunk u inner c
    let bu := Nat.le_trans (narrow_bounds .superChunk w outer s hs).2.2.1 bound
    let bv := Nat.le_trans (narrow_bounds .chunk u inner c hc).2.2.1 bu
    j ≤ v.hi - v.lo →
      running h a (v.lo + j) = running (slice h v bv)
        (running (slice h u bu) (running h a u.lo) (v.lo - u.lo)) j := by
  intro u v bu bv hj
  have upper : u.hi ≤ n := bu
  obtain ⟨eq, pos, stop, _⟩ := narrow_bounds .chunk u inner c hc
  have lo : u.lo ≤ v.lo := by change v.lo = _ at eq; omega
  change v.lo < v.hi at pos
  change v.hi ≤ u.hi at stop
  have start : running h a v.lo =
      running (slice h u bu) (running h a u.lo) (v.lo - u.lo) := by
    have fit : u.lo + (u.hi - u.lo) ≤ n := by omega
    have h₁ := running_interval h a fit (v.lo - u.lo) (Nat.sub_le_sub_right (Nat.le_trans
      (Nat.le_of_lt pos) stop) _)
    rw [Nat.add_sub_of_le lo] at h₁
    exact h₁
  rw [← start]
  exact running_interval h a (lo := v.lo) (width := v.hi - v.lo) (by omega) j hj

#assert_std_axioms two_picks_prefix

/-- The global step address computed by global_picked_chunk and both resolve instructions. -/
theorem global_step (n s c j : Nat)
    (hc : c < (min 2048 (n - s * 2048) + 31) / 32)
    (hj : j < min 32 (n - (s * 64 + c) * 32)) :
    s * 2048 + c * 32 + j = (s * 64 + c) * 32 + j ∧
    (s * 64 + c) * 32 + j < min n ((s+1) * 2048) ∧
    min 32 (min n ((s+1) * 2048) - (s * 2048 + c * 32)) =
      min 32 (n - (s * 64 + c) * 32) := by omega

/-- The host compares absolute right endpoints in order. A later disagreement cannot replace
the first, because then the left endpoint of the selected interval might also be false. -/
def firstBad (v p : Nat → F) : Nat → Option Nat
  | 0 => none
  | k+1 =>
    match firstBad v p k with
    | some i => some i
    | none => if v (k+1) = p (k+1) then none else some k

theorem firstBad_spec (v p : Nat → F) (start : v 0 = p 0) (m : Nat) :
    match firstBad v p m with
    | none => ∀ j ≤ m, v j = p j
    | some i => i < m ∧ (∀ j ≤ i, v j = p j) ∧ v (i+1) ≠ p (i+1) := by
  induction m with
  | zero =>
    intro j hj
    rw [show j = 0 by omega]
    exact start
  | succ k ih =>
    rw [firstBad]
    cases e : firstBad v p k with
    | none =>
      rw [e] at ih
      by_cases eq : v (k+1) = p (k+1)
      · simp only [ite_eq_left eq]
        intro j hj
        by_cases he : j = k + 1
        · exact he ▸ eq
        · exact ih j (by omega)
      · simp only [ite_eq_right eq]
        exact ⟨Nat.lt_succ_self _, ih, eq⟩
    | some i =>
      rw [e] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

abbrev Worker := Scale → Window → Option (Nat → F)
abbrev Challenger := Scale → Window → (Nat → F) → List Nat

/-- Ignore rejected out-of-range instructions, preserving any following valid retry. -/
def selected (s : Scale) (w : Window) (attempts : List Nat) : Option Nat :=
  attempts.find? fun i => decide (i < count s w)

def truthful (p : Nat → F) : Worker := fun s w => some (p ∘ cut s w)
def challenge (p : Nat → F) : Challenger := fun s w v => (firstBad v (p ∘ cut s w) (count s w)).toList

/-- Position zero is read from the account, never taken from the worker. -/
def posted (w : Window) (v : Nat → F) (i : Nat) : F := if i = 0 then w.start else v i

inductive Status where
  | waitingCoarse | waitingPick | waitingFine | finePosted | slash | exonerate
  deriving DecidableEq, Repr

def Status.byte : Status → Nat
  | .waitingCoarse => 4
  | .waitingPick => 5
  | .waitingFine => 6
  | .finePosted => 7
  | .slash => 8
  | .exonerate => 9

structure Snapshot where
  status : Status
  scale : Scale
  window : Window
  deriving Repr

structure Trace where
  events : List Snapshot
  verdict : Option Dispute58Verdict
  deriving Repr

def Trace.record (s : Scale) (w : Window) (status : Status) (t : Trace) : Trace :=
  ⟨⟨status, s, w⟩ :: t.events, t.verdict⟩

/-- A rejected dimension has no verdict. Only admitted cases can be adjudicated. -/
def rejected : Trace := ⟨[], none⟩

def slash : Trace := ⟨[], some .slashWorker⟩
def exonerate : Trace := ⟨[], some .exonerateWorker⟩

def round (s : Scale) (W : Worker) (C : Challenger) (next : Window → Trace) (w : Window) :
    Trace :=
  Trace.record s w (if s = .step then .waitingFine else .waitingCoarse) <|
    match W s w with
    | none => slash
    | some msg =>
      let v := posted w msg
      if v (count s w) = w.target then
        Trace.record s w (if s = .step then .finePosted else .waitingPick) <|
          match selected s w (C s w v) with
          | none => exonerate
          | some i => next (narrow s w v i)
      else slash

/-- In particular the wire sequence is 4,5,4 for a super-chunk pick and 4,5,6 for a
chunk pick. Both retained endpoints and the new scale are part of the third snapshot. -/
theorem pick_status (s : Scale) (coarse : s ≠ .step) (W : Worker) (C : Challenger)
    (next : Window → Trace) (w : Window) (msg : Nat → F) (i : Nat)
    (sent : W s w = some msg) (last : posted w msg (count s w) = w.target)
    (choice : selected s w (C s w (posted w msg)) = some i) :
    let t := if s = .superChunk then Scale.chunk else Scale.step
    (round s W C (round t W C next) w).events.take 3 =
      [⟨.waitingCoarse, s, w⟩, ⟨.waitingPick, s, w⟩,
        ⟨if s = .superChunk then .waitingCoarse else .waitingFine, t,
          narrow s w (posted w msg) i⟩] := by
  cases s with
  | step => exact False.elim (coarse rfl)
  | superChunk | chunk =>
    simp only [round, sent, last, choice, ite_true, Trace.record]
    rfl

#assert_std_axioms pick_status

/-- Matching a step yields the wire error StepMatchesHonest, then timeout exonerates. -/
def resolve (h : Fin n → F) (w : Window) : Trace :=
  if hi : w.lo < n then
    if zSub Q_STREAM q58Pos w.target w.start = h ⟨w.lo, hi⟩ then
      Trace.record .step w .finePosted exonerate
    else slash
  else rejected

def run (h : Fin n → F) (target : F) (W : Worker) (C : Challenger) : Trace :=
  let regular := round .chunk W C (round .step W C (resolve h))
  let root : Window := ⟨0, n, zZero Q_STREAM q58Pos, target⟩
  if 0 < n ∧ n ≤ 131072 then
    if n ≤ 2048 then regular root else round .superChunk W C regular root
  else rejected

/-- Carry the true left endpoint and a false right endpoint through a single selection. -/
theorem round_false (s : Scale) (p : Nat → F) (W : Worker) (next : Window → Trace)
    (w : Window) (pos : w.lo < w.hi) (cap : w.hi - w.lo ≤ s.capacity)
    (start : w.start = p w.lo) (target : w.target ≠ p w.hi)
    (child : ∀ u : Window, u.lo < u.hi → u.hi ≤ w.hi → u.hi - u.lo ≤ s.stride →
      u.start = p u.lo → u.target ≠ p u.hi → (next u).verdict = some .slashWorker) :
    (round s W (challenge p) next w).verdict = some .slashWorker := by
  obtain ⟨_, _, left, right⟩ := geometry s w pos cap
  unfold round
  cases W s w with
  | none => rfl
  | some msg =>
    let v := posted w msg
    have first : v 0 = (p ∘ cut s w) 0 := by simp [v, posted, start, left]
    have found := firstBad_spec v (p ∘ cut s w) first (count s w)
    dsimp only [Trace.record, challenge]
    by_cases last : v (count s w) = w.target
    · rw [ite_eq_left last]
      cases e : firstBad v (p ∘ cut s w) (count s w) with
      | none =>
        rw [e] at found
        exact absurd (last.symm.trans ((found _ (Nat.le_refl _)).trans (congrArg p right))) target
      | some i =>
        rw [e] at found
        obtain ⟨hi, first', last'⟩ := found
        obtain ⟨_, pos', bound, len⟩ := narrow_bounds s w v i hi
        simp [selected, hi]
        exact child _ pos' bound (by rw [len]; exact Nat.min_le_left ..) (first' i (Nat.le_refl i)) last'
    · rw [ite_eq_right last]
      rfl

/-- For true endpoints every legal child inherits true endpoints. -/
theorem round_true (s : Scale) (p : Nat → F) (C : Challenger) (next : Window → Trace)
    (w : Window) (pos : w.lo < w.hi) (cap : w.hi - w.lo ≤ s.capacity)
    (start : w.start = p w.lo) (target : w.target = p w.hi)
    (child : ∀ u : Window, u.lo < u.hi → u.hi ≤ w.hi → u.hi - u.lo ≤ s.stride →
      u.start = p u.lo → u.target = p u.hi → (next u).verdict = some .exonerateWorker) :
    (round s (truthful p) C next w).verdict = some .exonerateWorker := by
  obtain ⟨_, _, left, right⟩ := geometry s w pos cap
  have eq : posted w (p ∘ cut s w) = p ∘ cut s w := by
    funext i
    by_cases h : i = 0 <;> simp [posted, h, start, left]
  have last : (p ∘ cut s w) (count s w) = w.target := by simp [target, right]
  dsimp only [round, truthful, Trace.record]
  rw [eq, ite_eq_left last]
  cases choice : selected s w (C s w (p ∘ cut s w)) with
  | none => rfl
  | some i =>
    unfold selected at choice
    have found := List.find?_some choice
    have hi : i < count s w := of_decide_eq_true found
    obtain ⟨_, pos', bound, len⟩ := narrow_bounds s w (p ∘ cut s w) i hi
    exact child _ pos' bound (by rw [len]; exact Nat.min_le_left ..) rfl rfl

/-- After the last narrowing only one authenticated step is read. -/
theorem resolve_one (h : Fin n → F) (a : F) (w : Window)
    (pos : w.lo < w.hi) (bound : w.hi ≤ n) (len : w.hi - w.lo ≤ 1)
    (start : w.start = running h a w.lo) :
    (resolve h w).verdict =
      if w.target = running h a w.hi then some .exonerateWorker else some .slashWorker := by
  have step : w.lo + 1 = w.hi := by omega
  have hlt : w.lo < n := by omega
  have sum : running h a w.hi = zAdd Q_STREAM q58Pos w.start (h ⟨w.lo, hlt⟩) := by
    rw [← step, running_interval h a (lo := w.lo) (width := 1) hlt 1 (by decide), ← start]
    unfold running
    rw [prefixSumMod_succ q58Pos _ (k := 0) (by decide)]
    change zAdd _ _ _ (zAdd _ _ (zZero _ _) _) = _
    rw [zero_zAdd]
    rfl
  have iff : zSub Q_STREAM q58Pos w.target w.start = h ⟨w.lo, hlt⟩ ↔
      w.target = running h a w.hi := by
    rw [sum]
    exact ⟨zSub_eq_imp_add _ _ _ _ _, fun eq => by rw [eq, zAdd_sub_cancel]⟩
  unfold resolve
  rw [dite_eq_left hlt]
  simp only [iff]
  split <;> rfl

/-- One or two coarse rounds, then fine. The recomputing challenger slashes every false target
for every legal size, regardless of the worker's postings or timeouts. -/
theorem false_target_slashed (h : Fin n → F) (pos : 0 < n) (cap : n ≤ 131072) (target : F)
    (bad : target ≠ totalSumMod Q_STREAM q58Pos h) (W : Worker) :
    (run h target W (challenge (running h (zZero Q_STREAM q58Pos)))).verdict = some .slashWorker := by
  let p := running h (zZero Q_STREAM q58Pos)
  let root : Window := ⟨0, n, zZero Q_STREAM q58Pos, target⟩
  have first : root.start = p root.lo := (zero_zAdd _).symm
  have last : root.target ≠ p root.hi := by
    change target ≠ zAdd _ _ _ (totalSumMod _ _ h)
    rwa [zero_zAdd]
  have regular (w : Window) (hp : w.lo < w.hi) (hb : w.hi ≤ n) (hc : w.hi - w.lo ≤ 2048)
      (hs : w.start = p w.lo) (ht : w.target ≠ p w.hi) :
      (round .chunk W (challenge p) (round .step W (challenge p) (resolve h)) w).verdict =
        some .slashWorker := by
    apply round_false .chunk p _ _ _ hp hc hs ht
    intro u hu bu cu su tu
    apply round_false .step p _ _ _ hu cu su tu
    intro v hv bv cv sv tv
    rw [resolve_one h (zZero _ q58Pos) v hv (Nat.le_trans bv (Nat.le_trans bu hb)) cv sv, ite_eq_right tv]
  dsimp only [run]
  rw [ite_eq_left (show 0 < n ∧ n ≤ 131072 from ⟨pos, cap⟩)]
  split
  · rename_i small
    exact regular root pos (Nat.le_refl n) (by simpa [root] using small) first last
  · apply round_false .superChunk p _ _ root pos (by simpa [root, Scale.capacity] using cap) first last
    exact regular

/-- Even adversarial choices of super-chunk, chunk and step cannot slash a timely worker
posting true running sums. A matching step awaits the challenger's timeout. -/
theorem honest_worker_survives (h : Fin n → F) (pos : 0 < n) (cap : n ≤ 131072)
    (C : Challenger) :
    (run h (totalSumMod Q_STREAM q58Pos h)
      (truthful (running h (zZero Q_STREAM q58Pos))) C).verdict = some .exonerateWorker := by
  let p := running h (zZero Q_STREAM q58Pos)
  let root : Window := ⟨0, n, zZero Q_STREAM q58Pos, totalSumMod Q_STREAM q58Pos h⟩
  have first : root.start = p root.lo := (zero_zAdd _).symm
  have last : root.target = p root.hi := (zero_zAdd _).symm
  have regular (w : Window) (hp : w.lo < w.hi) (hb : w.hi ≤ n) (hc : w.hi - w.lo ≤ 2048)
      (hs : w.start = p w.lo) (ht : w.target = p w.hi) :
      (round .chunk (truthful p) C (round .step (truthful p) C (resolve h)) w).verdict =
        some .exonerateWorker := by
    apply round_true .chunk p _ _ _ hp hc hs ht
    intro u hu bu cu su tu
    apply round_true .step p _ _ _ hu cu su tu
    intro v hv bv cv sv tv
    rw [resolve_one h (zZero _ q58Pos) v hv (Nat.le_trans bv (Nat.le_trans bu hb)) cv sv, ite_eq_left tv]
  dsimp only [run]
  rw [ite_eq_left (show 0 < n ∧ n ≤ 131072 from ⟨pos, cap⟩)]
  split
  · rename_i small
    exact regular root pos (Nat.le_refl n) (by simpa [root] using small) first last
  · apply round_true .superChunk p _ _ root pos (by simpa [root, Scale.capacity] using cap) first last
    exact regular

/-- A 65th super-chunk cannot fit the 65-slot boundary array, which includes position zero. -/
#tooth tooth_capacity_refuses_65th : ∀ (h : Fin 131073 → F) (target : F) (W : Worker)
    (C : Challenger), (run h target W C).verdict = none := by intros; rfl

#assert_std_axioms tooth_capacity_refuses_65th

/-- Resetting the inherited sum at 2,048 would convict the honest final step. -/
#tooth tooth_reset_frames_clipped_tail :
    let w : Window := ⟨2048, 2049, ⟨6144, by decide⟩, ⟨6147, by decide⟩⟩
    let h : Fin 2049 → F := fun _ => ⟨3, by decide⟩
    (resolve h w).verdict = some .exonerateWorker ∧
    (resolve h {w with start := zZero Q_STREAM q58Pos}).verdict = some .slashWorker := by decide

#assert_std_axioms round_false
#assert_std_axioms round_true
#assert_std_axioms resolve_one
#assert_std_axioms false_target_slashed
#assert_std_axioms honest_worker_survives
#assert_std_axioms tooth_reset_frames_clipped_tail

#assert_std_axioms running_interval
#assert_std_axioms geometry
#assert_std_axioms narrow_bounds
#assert_std_axioms global_step
#assert_std_axioms firstBad_spec

end Wire58
end Dreggference.ColDispute

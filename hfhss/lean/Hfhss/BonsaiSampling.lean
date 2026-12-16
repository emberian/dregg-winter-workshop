import Std

/-!
# Sampling committed Bonsai layer transitions

A job fixes the invalidity of each of the 64 transitions before the challenges.
The referee draws a uniform six-bit layer and a second independent six-bit word.
On zero it checks the entire job instead of that one layer. Embedding, readout,
sampling policy, pin authentication and availability are separate obligations.

The exact counting space includes all 64 choices of layer even on full replay.
Lists below preserve multiplicity. Uniform sampling means a uniform choice of
**position** in a list. A repeated draw uses a new independent position.
These are finite cardinality results. They do not implement the randomness
source or justify a provider-supplied bit as evidence that a check passed.
-/

namespace Hfhss.BonsaiSampling

/-- True marks an invalid transition, as determined by an independent check. -/
abbrev Job := Fin 64 → Bool

/-- Bit i of a pass mask is 1 exactly when transition i is valid.
For a claimed mask the results concern the claims until independently checked. -/
def fromPassMask (mask : Nat) : Job := fun i => !(mask.testBit i.val)

def badCount (bad : Job) : Nat := (List.finRange 64).countP bad

def accept (bad : Job) (layer extra : Fin 64) : Bool :=
  if extra = 0 then !((List.finRange 64).any bad) else !(bad layer)

theorem full_iff (bad : Job) (layer : Fin 64) :
    accept bad layer 0 = true ↔ ∀ i, bad i = false := by
  simp [accept, List.any_eq_false]

theorem single_iff (bad : Job) (layer extra : Fin 64) (hne : extra ≠ 0) :
    accept bad layer extra = true ↔ bad layer = false := by
  simp [accept, hne]

theorem clean_iff (bad : Job) : badCount bad = 0 ↔ ∀ i, bad i = false := by
  simp [badCount, List.countP_eq_zero]

theorem badCount_le (bad : Job) : badCount bad ≤ 64 := by
  simpa [badCount] using (List.countP_le_length (p := bad) (l := List.finRange 64))

theorem perfect_completeness (bad : Job) (h : ∀ i, bad i = false) (layer extra : Fin 64) :
    accept bad layer extra = true := by
  by_cases he : extra = 0
  · subst extra
    exact (full_iff _ _).mpr h
  · exact (single_iff _ _ _ he).mpr (h layer)

/-- Every pair of words occurs once, including all full-replay draws. -/
def draws (bad : Job) : List Bool :=
  (List.finRange 64).flatMap fun extra =>
    (List.finRange 64).map fun layer => accept bad layer extra

def jobMisses (bad : Job) : Nat := (draws bad).countP id

theorem draws_length (bad : Job) : (draws bad).length = 4096 := by
  simp only [draws, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate_nat]

private theorem count_good {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP (fun i => !(p i)) + xs.countP p = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem count_fixed_extra (bad : Job) (extra : Fin 64) :
    ((List.finRange 64).map fun layer => accept bad layer extra).countP id =
      if extra = 0 then (if badCount bad = 0 then 64 else 0) else 64 - badCount bad := by
  rw [List.countP_map]
  by_cases he : extra = 0
  · subst extra
    split
    · split
      · rename_i h
        apply Eq.trans _ (List.length_finRange (n := 64))
        exact List.countP_eq_length.mpr fun x _ => (full_iff bad x).mpr ((clean_iff bad).mp h)
      · rename_i h
        exact List.countP_eq_zero.mpr fun x _ hx => h ((clean_iff bad).mpr ((full_iff bad x).mp hx))
    · contradiction
  · have h := count_good bad (List.finRange 64)
    simp only [List.length_finRange] at h
    simp only [Function.comp_def, id_eq, accept, ite_eq_right he, badCount]
    omega

theorem jobMisses_exact (bad : Job) :
    jobMisses bad = if badCount bad = 0 then 4096 else 63 * (64 - badCount bad) := by
  unfold jobMisses draws
  rw [List.countP_flatMap]
  simp only [Function.comp_def, count_fixed_extra]
  rw [List.finRange_succ (n := 63), List.map_cons, List.sum_cons, List.map_map]
  simp only [Function.comp_def, Fin.succ_ne_zero, ite_false, ite_true, List.map_const',
    List.sum_replicate_nat, List.length_finRange]
  split <;> omega

/-- One uniform job, then two independent six-bit words. -/
def misses (jobs : List Job) : Nat := (jobs.flatMap draws).countP id

theorem total_draws (jobs : List Job) :
    (jobs.flatMap draws).length = 4096 * jobs.length := by
  simp only [List.length_flatMap, draws_length, List.map_const', List.sum_replicate_nat]
  exact Nat.mul_comm _ _

theorem misses_exact (jobs : List Job) :
    misses jobs + 63 * (jobs.map badCount).sum +
      64 * (jobs.countP fun j => badCount j != 0) = 4096 * jobs.length := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    have h : misses (j :: js) = jobMisses j + misses js := by
      simp only [misses, jobMisses, List.flatMap_cons, List.countP_append]
    rw [h, jobMisses_exact]
    have hb := badCount_le j
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, bne_iff_ne]
    split <;> (try split) <;> omega

/-- Holding job count and total bad-layer count fixed, concentration in fewer
jobs increases the number of undetected draws. -/
theorem concentration (xs ys : List Job)
    (hlen : xs.length = ys.length)
    (hmass : (xs.map badCount).sum = (ys.map badCount).sum)
    (haffected : (xs.countP fun j => badCount j != 0) <
      (ys.countP fun j => badCount j != 0)) :
    misses ys < misses xs := by
  have hx := misses_exact xs
  have hy := misses_exact ys
  omega

/-- Combine verdicts from two independent draws. A sequence passes only if
every draw passes. The enumeration defines the experiment, not its implementation. -/
private def paired (xs ys : List Bool) : List Bool :=
  xs.flatMap fun x => ys.map fun y => x && y

private theorem paired_pass (xs ys : List Bool) :
    (paired xs ys).countP id = xs.countP id * ys.countP id := by
  induction xs with
  | nil => simp [paired]
  | cons x xs ih =>
    change ((ys.map fun y => x && y) ++ paired xs ys).countP id = _
    rw [List.countP_append, ih, List.countP_cons, Nat.add_mul]
    cases x <;> simp [List.countP_map, Function.comp_def, List.countP_false, Nat.add_comm]

private theorem paired_length (xs ys : List Bool) :
    (paired xs ys).length = xs.length * ys.length := by
  simp only [paired, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

/-- Sample a fresh uniform job with replacement on each round, followed
by independent layer and escalation words. -/
def repeatDraws (jobs : List Job) : Nat → List Bool
  | 0 => [true]
  | n+1 => paired (repeatDraws jobs n) (jobs.flatMap draws)

/-- The all-pass probability is the first count divided by the second,
when the population is nonempty. This covers any fixed mask per request. -/
theorem repeated_exact (jobs : List Job) (n : Nat) :
    (repeatDraws jobs n).countP id = misses jobs ^ n ∧
    (repeatDraws jobs n).length = (4096 * jobs.length) ^ n := by
  induction n with
  | zero => simp [repeatDraws]
  | succ n ih =>
    simp only [repeatDraws, paired_pass, paired_length, ih.1, ih.2, total_draws, misses, Nat.pow_succ]
    exact ⟨trivial,trivial⟩

/-- Check every request once, with fresh independent words for each request. -/
def eachJob : List Job → List Bool
  | [] => [true]
  | j :: js => paired (draws j) (eachJob js)

theorem eachJob_exact (jobs : List Job) :
    (eachJob jobs).countP id = (jobs.map jobMisses).prod ∧
    (eachJob jobs).length = 4096 ^ jobs.length := by
  induction jobs with
  | nil => simp [eachJob]
  | cons j js ih =>
    simp only [eachJob, paired_pass, paired_length, draws_length, ih.1, ih.2,
      List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    exact ⟨rfl,Nat.mul_comm _ _⟩

theorem affected_bound (bad : Job) (h : badCount bad ≠ 0) :
    jobMisses bad ≤ 3969 := by
  rw [jobMisses_exact, ite_eq_right h]
  omega

/-- For k inconsistent requests, the chance of no detection is at most
(3969 / 4096)^k. Cross multiplication avoids division and applies also at k = 0. -/
theorem eachJob_bound (jobs : List Job) :
    let k := jobs.countP fun j => badCount j != 0
    (eachJob jobs).countP id * 4096 ^ k ≤ (eachJob jobs).length * 3969 ^ k := by
  induction jobs with
  | nil => simp [eachJob]
  | cons j js ih =>
    dsimp only at ih ⊢
    simp only [List.countP_cons, bne_iff_ne, eachJob, paired_pass, paired_length, draws_length]
    change jobMisses j * _ * _ ≤ _
    by_cases hj : badCount j = 0
    · simp only [hj, ne_eq, not_true_eq_false, ite_false, Nat.add_zero, jobMisses_exact, ite_true,
        Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih
    · simp only [ne_eq, hj, not_false_eq_true, ite_true, Nat.pow_succ]
      have h := Nat.mul_le_mul (Nat.mul_le_mul_right 4096 (affected_bound j hj)) ih
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

/-- Planned checks per draw, before any early exit on a failed check.
Escalation replaces the one-layer check, so it never charges that layer twice. -/
def scheduledLayers (extra : Fin 64) : Nat := if extra = 0 then 64 else 1

theorem expected_work : ((List.finRange 64).map scheduledLayers).sum = 127 := by
  rw [List.finRange_succ (n := 63)]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, scheduledLayers,
    Fin.succ_ne_zero, ite_false, ite_true, List.map_const', List.sum_replicate_nat, List.length_finRange]

/-- The original, isolated layer 37, and fully substituted records. -/
theorem fixture_counts :
    jobMisses (fromPassMask 0xffffffffffffffff) = 4096 ∧
    jobMisses (fromPassMask 0xffffffdfffffffff) = 3969 ∧
    jobMisses (fromPassMask 0) = 0 := by
  simp only [jobMisses_exact]
  decide

theorem isolated_controls :
    accept (fromPassMask 0xffffffdfffffffff) 38 1 = true ∧
    accept (fromPassMask 0xffffffdfffffffff) 37 1 = false ∧
    accept (fromPassMask 0xffffffdfffffffff) 38 0 = false := by
  decide

/-! Compare the same two independent six-bit words used as layer positions.
When the two match we need only one replay. The cost metric counts layer
evaluations only, with no early exits, and charges every layer equally. -/

def pairWork (i j : Fin 64) : Nat := if j == i then 1 else 2

private theorem pair_work_sum (i : Fin 64) (xs : List (Fin 64)) :
    (xs.map (pairWork i)).sum + xs.count i = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, pairWork] at *
    cases x == i <;> simp <;> omega

/-- In either schedule the mean number of planned layer evaluations is 127/64. -/
theorem same_work (i : Fin 64) :
    ((List.finRange 64).map (pairWork i)).sum =
      ((List.finRange 64).map scheduledLayers).sum := by
  have h := pair_work_sum i (List.finRange 64)
  rw [(List.nodup_finRange 64).count_of_mem (List.mem_finRange i), List.length_finRange] at h
  rw [expected_work]
  omega

def acceptPair (bad : Job) (i j : Fin 64) : Bool := !(bad i) && !(bad j)

theorem duplicate_once (bad : Job) (i : Fin 64) :
    acceptPair bad i i = !(bad i) := by simp [acceptPair]

def pairDraws (bad : Job) : List Bool :=
  (List.finRange 64).flatMap fun i => (List.finRange 64).map (acceptPair bad i)

private theorem paired_form (bad : Job) :
    let xs := (List.finRange 64).map (fun i => !(bad i))
    pairDraws bad = paired xs xs := by
  simp only [pairDraws, paired, List.flatMap_map, List.map_map, Function.comp_def]; rfl

theorem pair_exact (bad : Job) :
    (pairDraws bad).length = 4096 ∧ (pairDraws bad).countP id = (64 - badCount bad) ^ 2 := by
  have h := count_good bad (List.finRange 64)
  rw [List.length_finRange] at h
  have h' : (List.finRange 64).countP (fun i => !(bad i)) = 64 - badCount bad := by
    unfold badCount
    omega
  rw [paired_form, paired_length, paired_pass]
  simp only [List.length_map, List.length_finRange, List.countP_map, Function.comp_def, id_eq,
    h', Nat.pow_two]
  exact ⟨trivial,trivial⟩

/-- Two layer draws miss fewer inconsistent requests at equal mean layer cost
when b is between 2 and 63. Equality holds at b = 0, 1 or 64. This comparison
does not value the full replay's ability to check endpoints or find the first
disagreement, nor does it charge for transferring arbitrary layer openings. -/
theorem pair_advantage (bad : Job) :
    jobMisses bad = (pairDraws bad).countP id +
      (badCount bad - 1) * (64 - badCount bad) := by
  rw [jobMisses_exact, (pair_exact _).2, Nat.pow_two]
  have h := badCount_le bad
  by_cases h0 : badCount bad = 0
  · simp [h0]
  · rw [ite_eq_right h0, ← Nat.add_mul]
    congr 1
    omega

/-! A limit on *any* distribution that only inspects individual transitions.
A row of `schedules` lists the layer indices paid for at one challenge outcome.
Every occurrence in the outer list has equal weight. Repeating a schedule
models nonuniform probabilities. This argument does not apply to a coded
global relation that can expose an error without opening its layer. -/

private theorem sum_occurrences (xs : List (Fin 64)) :
    ((List.finRange 64).map fun i => xs.count i).sum = xs.length := by
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    have step (ys : List (Fin 64)) :
        (ys.map fun i => (x :: xs).count i).sum =
          (ys.map fun i => xs.count i).sum + ys.count x := by
      induction ys with
      | nil => rfl
      | cons y ys hy =>
        simp only [List.map_cons, List.sum_cons, hy]
        rw [List.count_cons, List.count_cons]
        simp only [beq_iff_eq, eq_comm (a:=x)]
        omega
    rw [step, ih, (List.nodup_finRange 64).count_of_mem (List.mem_finRange x)]
    rfl

private theorem sparse_layer (xs : List (Fin 64)) :
    ∃ i, 64 * xs.count i ≤ xs.length := by
  apply Classical.byContradiction
  intro h
  have all (i : Fin 64) : xs.length + 1 ≤ 64 * xs.count i :=
    Nat.lt_of_not_ge fun hi => h ⟨i, hi⟩
  have sum (ys : List (Fin 64)) :
      ys.length * (xs.length + 1) ≤ 64 * (ys.map fun i => xs.count i).sum := by
    induction ys with
    | nil => simp
    | cons y ys hy =>
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.mul_add 64]
      have := all y
      omega
  have := sum (List.finRange 64)
  rw [List.length_finRange, sum_occurrences] at this
  omega

/-- Some isolated layer has detection probability at most mean layer work
divided by 64. In particular, neither policy above can beat 127/4096 on
every single-layer substitution at its 127/64 expected layer budget. -/
theorem isolated_ceiling (schedules : List (List (Fin 64))) :
    ∃ i : Fin 64, 64 * (schedules.countP fun row => row.contains i) ≤
      (schedules.map List.length).sum := by
  obtain ⟨i, hi⟩ := sparse_layer schedules.flatten
  have once (rows : List (List (Fin 64))) :
      (rows.countP fun row => row.contains i) ≤ rows.flatten.count i := by
    induction rows with
    | nil => exact Nat.le_refl _
    | cons row rows ih =>
      rw [List.countP_cons, List.flatten_cons, List.count_append]
      split
      · rename_i h
        have := List.count_pos_iff.mpr (List.contains_iff_mem.mp h)
        omega
      · omega
  rw [List.length_flatten] at hi
  exact ⟨i, Nat.le_trans (Nat.mul_le_mul_left 64 (once schedules)) hi⟩

#print axioms repeated_exact
#print axioms eachJob_bound
#print axioms misses_exact
#print axioms fixture_counts
#print axioms pair_advantage
#print axioms same_work
#print axioms isolated_ceiling

end Hfhss.BonsaiSampling

import Dsig.Logic.WfsSingleSpec
import Dsig.Tactics.StdAxioms

/-! # A single scan for well-founded certificates

The reference check searches all rules for each head. Its compiler replacement
reduces each body to five Boolean flags in one pass, marking the heads that
have found a support. Both reject malformed programs and wrong array lengths.
The replacement counts iterations in the same folds that compute its answer.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

def trueSet (s : Array WfsVal) (a : Nat) : Bool :=
  decide (s.getD a .undefVal = .trueVal)

def falseSet (s : Array WfsVal) (a : Nat) : Bool :=
  decide (s.getD a .undefVal = .falseVal)

private def header (P : GroundProgram) (s : Array WfsVal) (k : Array Nat) : Bool :=
  decide (0 < P.numAtoms ∧ P.numAtoms < 2 ^ 32 ∧
    s.size = P.numAtoms ∧ k.size = P.numAtoms)

/-- Conditions checked at every rule, independent of support selection. -/
private def admissible (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  decide (r.head < n) && r.pos.all (· < n) && r.neg.all (· < n) &&
  (!(r.pos.all t && r.neg.all f) || t r.head) &&
  (!f r.head || r.pos.any (fun b => f b && decide (k b ≤ k r.head)) ||
    r.neg.any (fun c => t c && decide (k c < k r.head)))

/-- T and U require different supports. F does not consult this flag. -/
private def supports (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  if t r.head then
    r.pos.all (fun b => t b && decide (k b < k r.head)) &&
    r.neg.all (fun c => f c && decide (k c < k r.head))
  else
    r.neg.all (fun c => !t c) &&
    r.pos.all (fun b => !f b && decide (k b < k r.head))

/-- Direct finite formulation of the three tests. -/
def checkSingle (P : GroundProgram) (status : Array WfsVal) (rank : Array Nat) : Bool :=
  let t := trueSet status
  let f := falseSet status
  let k := fun a => rank.getD a 0
  header P status rank && P.rules.all (admissible P.numAtoms t f k) &&
    (List.range P.numAtoms).all fun a =>
      decide (k a < P.numAtoms) &&
      (f a || P.rules.any fun r => decide (r.head = a) && supports t f k r)

private structure Body where
  inside : Bool
  holds : Bool
  earlier : Bool
  blocked : Bool
  possible : Bool
  visits : Nat

private def start : Body := ⟨true, true, true, false, true, 0⟩

@[inline] private def positive (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (h : Nat) (s : Body) (a : Nat) : Body :=
  let ta := t a
  let fa := f a
  let ka := k a
  let lt := decide (ka < h)
  ⟨s.inside && decide (a < n), s.holds && ta, s.earlier && (ta && lt),
    s.blocked || (fa && decide (ka ≤ h)), s.possible && (!fa && lt), s.visits + 1⟩

@[inline] private def negative (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (h : Nat) (s : Body) (a : Nat) : Body :=
  let ta := t a
  let fa := f a
  let lt := decide (k a < h)
  ⟨s.inside && decide (a < n), s.holds && fa, s.earlier && (fa && lt),
    s.blocked || (ta && lt), s.possible && !ta, s.visits + 1⟩

private structure Pass where
  ok : Bool
  marks : Array Bool
  visits : Nat

-- Pass the array after consuming its enclosing record. Without this boundary,
-- the compiler can keep the old Pass alive through the write and copy all n entries.
@[noinline] private def updatePass (ok : Bool) (visits head : Nat) (mark : Bool)
    (marks : Array Bool) : Pass :=
  ⟨ok, if mark then marks.setIfInBounds head true else marks, visits⟩

@[inline] private def step (n : Nat) (t f : AtomSet) (k : Nat → Nat) (s : Pass) (r : GroundRule) : Pass :=
  let h := k r.head
  let pos := r.pos.foldl (positive n t f k h) start
  let body := r.neg.foldl (negative n t f k h) pos
  let th := t r.head
  let good := decide (r.head < n) && body.inside && (!body.holds || th) &&
    (!f r.head || body.blocked)
  let mark := if th then body.earlier else body.possible
  updatePass (s.ok && good) (s.visits + 1 + body.visits) r.head mark s.marks

private def finish (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : Pass) : Bool × Nat :=
  n.fold (fun a _ (acc : Bool × Nat) =>
    (acc.1 && (decide (k a < n) && (f a || s.marks.getD a false)), acc.2 + 1)) (s.ok, s.visits)

/-- Count one visit for each initialized mark, rule, body occurrence and final
atom check. Length mismatches and an invalid atom count fail before allocation. -/
def checkSingleProfile (P : GroundProgram) (status : Array WfsVal) (rank : Array Nat) : Bool × Nat :=
  if header P status rank then
    let n := P.numAtoms
    let t := trueSet status
    let f := falseSet status
    let k := fun a => rank.getD a 0
    let s := P.rules.foldl (step n t f k) ⟨true, Array.replicate n false, n⟩
    finish n f k s
  else (false, 0)

def checkSingleFast (P : GroundProgram) (status : Array WfsVal) (rank : Array Nat) : Bool :=
  (checkSingleProfile P status rank).1

/-- Number of literal occurrences, counting multiplicities and both polarities. -/
def literalCount (rs : List GroundRule) : Nat :=
  (rs.map fun r => r.pos.length + r.neg.length).sum

private theorem pos_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (h : Nat)
    (xs : List Nat) (s : Body) :
    xs.foldl (positive n t f k h) s =
      ⟨s.inside && xs.all (· < n), s.holds && xs.all t,
       s.earlier && xs.all (fun b => t b && decide (k b < h)),
       s.blocked || xs.any (fun b => f b && decide (k b ≤ h)),
       s.possible && xs.all (fun b => !f b && decide (k b < h)), s.visits + xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [positive, Bool.and_assoc, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem neg_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (h : Nat)
    (xs : List Nat) (s : Body) :
    xs.foldl (negative n t f k h) s =
      ⟨s.inside && xs.all (· < n), s.holds && xs.all f,
       s.earlier && xs.all (fun c => f c && decide (k c < h)),
       s.blocked || xs.any (fun c => t c && decide (k c < h)),
       s.possible && xs.all (fun c => !t c), s.visits + xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [negative, Bool.and_assoc, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem step_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (s : Pass) (r : GroundRule) :
    step n t f k s r =
      ⟨s.ok && admissible n t f k r,
        if supports t f k r then s.marks.setIfInBounds r.head true else s.marks,
        s.visits + 1 + (r.pos.length + r.neg.length)⟩ := by
  simp [step, updatePass, neg_eq, pos_eq, start, admissible, supports, Bool.and_assoc, Bool.or_assoc,
    Bool.and_comm, Bool.and_left_comm]

private theorem mark_eq (s : Array Bool) (x a : Nat) (ha : a < s.size) :
    (s.setIfInBounds x true).getD a false = (s.getD a false || decide (x = a)) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = a
  · subst x
    simp [ha]
  · simp [h]

private theorem scan_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (rs : List GroundRule) (s : Pass) :
    let out := rs.foldl (step n t f k) s
    out.ok = (s.ok && rs.all (admissible n t f k)) ∧
    (∀ a, a < s.marks.size → out.marks.getD a false =
      (s.marks.getD a false || rs.any fun r => decide (r.head = a) && supports t f k r)) ∧
    out.visits = s.visits + rs.length + literalCount rs := by
  induction rs generalizing s with
  | nil => simp [literalCount]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hok, hmarks, hcost⟩ := ih (step n t f k s r)
    refine ⟨?_, ?_, ?_⟩
    · rw [hok, step_eq]
      simp [Bool.and_assoc]
    · intro a ha
      have hsize : a < (step n t f k s r).marks.size := by
        rw [step_eq]
        split <;> simpa
      rw [hmarks a hsize, step_eq]
      cases h : supports t f k r <;> simp [h, mark_eq _ _ _ ha, Bool.or_assoc]
    · rw [hcost, step_eq]
      simp only [List.length_cons, literalCount, List.map_cons, List.sum_cons]
      omega

private theorem finish_eq (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : Pass) :
    finish n f k s =
      (s.ok && (List.range n).all (fun a => decide (k a < n) && (f a || s.marks.getD a false)),
        s.visits + n) := by
  let test := fun a => decide (k a < n) && (f a || s.marks.getD a false)
  suffices ∀ m : Nat, m.fold (fun a _ (acc : Bool × Nat) =>
      (acc.1 && test a, acc.2 + 1)) (s.ok, s.visits) =
      (s.ok && (List.range m).all test, s.visits + m) from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, ih]
    simp [List.range_succ, Bool.and_assoc, Nat.add_assoc]

/-- Exact result and loop count of the compiled scan, including rejected
inputs. The count excludes the constant number of header comparisons. -/
theorem checkSingleProfile_eq (P : GroundProgram) (s : Array WfsVal) (k : Array Nat) :
    checkSingleProfile P s k =
      (checkSingle P s k, if 0 < P.numAtoms ∧ P.numAtoms < 2 ^ 32 ∧
          s.size = P.numAtoms ∧ k.size = P.numAtoms then
        2 * P.numAtoms + P.rules.length + literalCount P.rules else 0) := by
  by_cases h : 0 < P.numAtoms ∧ P.numAtoms < 2 ^ 32 ∧
      s.size = P.numAtoms ∧ k.size = P.numAtoms
  · have hhead : header P s k = true := decide_eq_true h
    simp only [checkSingleProfile, checkSingle, hhead, ite_true, ite_eq_left h, finish_eq,
      Bool.true_and]
    obtain ⟨hok, hmarks, hcost⟩ := scan_eq P.numAtoms (trueSet s) (falseSet s)
      (fun a => k.getD a 0) P.rules ⟨true, Array.replicate P.numAtoms false, P.numAtoms⟩
    apply Prod.ext
    · simp only [hok, Bool.true_and]
      apply congrArg (fun x => _ && x)
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      apply forall_congr'
      intro a
      apply forall_congr'
      intro ha
      have ha' := List.mem_range.mp ha
      rw [hmarks a (by simpa)]
      simp [Array.getD_eq_getD_getElem?, ha']
    · simp only [hcost]
      omega
  · have hhead : header P s k = false := decide_eq_false h
    simp [checkSingleProfile, checkSingle, hhead, h]

@[csimp] theorem checkSingle_eq_fast : checkSingle = checkSingleFast := by
  funext P s k
  rw [checkSingleFast, checkSingleProfile_eq]

theorem checkSingle_visits (P : GroundProgram) (s : Array WfsVal) (k : Array Nat) :
    (checkSingleProfile P s k).2 ≤ 2 * P.numAtoms + P.rules.length + literalCount P.rules := by
  rw [checkSingleProfile_eq]
  simp only
  split <;> omega

private theorem admissible_iff (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) :
    admissible n t f k r = true ↔
      ((r.head < n ∧ ∀ b ∈ r.pos, b < n) ∧ ∀ c ∈ r.neg, c < n) ∧
      ((∀ b ∈ r.pos, t b = true) → (∀ c ∈ r.neg, f c = true) → t r.head = true) ∧
      (f r.head = true →
        (∃ b ∈ r.pos, f b = true ∧ k b ≤ k r.head) ∨
        (∃ c ∈ r.neg, t c = true ∧ k c < k r.head)) := by
  have imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> simp
  simp only [admissible, Bool.or_assoc, Bool.and_eq_true, decide_eq_true_eq, imp,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, and_imp, and_assoc]

private theorem status_bounds {P : GroundProgram} {s : Array WfsVal}
    (hs : s.size = P.numAtoms) (a : Nat) :
    (trueSet s a = true → a < P.numAtoms) ∧ (falseSet s a = true → a < P.numAtoms) ∧
      ¬(trueSet s a = true ∧ falseSet s a = true) := by
  by_cases h : a < P.numAtoms
  · simp [trueSet, falseSet, h]
    grind
  · have ha : s.size ≤ a := by omega
    simp [trueSet, falseSet, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ha]

/-- Exact acceptance, also ruling out malformed programs and mismatched arrays. -/
theorem checkSingle_iff_wf (P : GroundProgram) (status : Array WfsVal) (rank : Array Nat) :
    checkSingle P status rank = true ↔ P.WF ∧ status.size = P.numAtoms ∧
      rank.size = P.numAtoms ∧ SingleRankCert P (trueSet status) (falseSet status)
        (fun a => rank.getD a 0) := by
  simp only [checkSingle, header, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    admissible_iff, List.mem_range, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, hn, hs, hk⟩, rules⟩, atoms⟩
    have hwf : P.WF := by
      refine ⟨h0, hn, ?_⟩
      intro r hr
      obtain ⟨⟨hh, hp⟩, hneg⟩ := (rules r hr).1
      exact ⟨hh, hp, hneg⟩
    refine ⟨hwf, hs, hk, ⟨⟨fun a => (status_bounds hs a).1, fun a => (status_bounds hs a).2.1,
      fun a _ => (status_bounds hs a).2.2, fun a ha => (atoms a ha).1,
      fun r hr => (rules r hr).2.1, ?_, ?_⟩, ?_⟩⟩
    · intro a ht
      obtain hf | ⟨r, hr, hh, sup⟩ := (atoms a ((status_bounds hs a).1 ht)).2
      · exact ((status_bounds hs a).2.2 ⟨ht, hf⟩).elim
      · refine ⟨r, hr, hh, ?_⟩
        simpa [supports, hh, ht] using sup
    · intro a hf r hr hh
      subst a
      exact (rules r hr).2.2 hf
    · intro a ha ht hf
      obtain hf' | ⟨r, hr, hh, sup⟩ := (atoms a ha).2
      · simp [hf] at hf'
      · refine ⟨r, hr, hh, ?_⟩
        simpa [supports, hh, ht] using sup
  · rintro ⟨hwf, hs, hk, cert⟩
    refine ⟨⟨⟨hwf.1, hwf.2.1, hs, hk⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨hh, hp, hneg⟩ := hwf.2.2 r hr
      exact ⟨⟨⟨hh, hp⟩, hneg⟩, cert.closed_t r hr,
        fun hf => cert.f_unfounded r.head hf r hr rfl⟩
    · intro a ha
      refine ⟨cert.bounded_rank a ha, ?_⟩
      cases hf : falseSet status a with
      | true => exact Or.inl rfl
      | false =>
        right
        cases ht : trueSet status a with
        | true =>
          obtain ⟨r, hr, hh, sup⟩ := cert.t_rank a ht
          refine ⟨r, hr, hh, ?_⟩
          simpa [supports, hh, ht] using sup
        | false =>
          obtain ⟨r, hr, hh, sup⟩ := cert.u_rank a ha ht hf
          refine ⟨r, hr, hh, ?_⟩
          simpa [supports, hh, ht] using sup

theorem checkSingle_iff {P : GroundProgram} (hWf : P.WF) (status : Array WfsVal)
    (rank : Array Nat) :
    checkSingle P status rank = true ↔ status.size = P.numAtoms ∧ rank.size = P.numAtoms ∧
      SingleRankCert P (trueSet status) (falseSet status) (fun a => rank.getD a 0) := by
  rw [checkSingle_iff_wf, and_iff_right hWf]

#assert_std_axioms checkSingleProfile_eq checkSingle_eq_fast checkSingle_visits
  checkSingle_iff_wf checkSingle_iff

end Dsig.Logic.WfsSingleRank

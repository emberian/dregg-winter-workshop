import Dsig.Tooth

/-! List-based ordered RUP hints and exact linear combinations of integer inequalities. -/
namespace Dsig.CertCheckers

attribute [local instance high] instBEqOfDecidableEq

/-- A variable and its satisfying polarity. Clause identifiers start at one. -/
abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Cnf := List Clause
abbrev Table := List (Nat × Clause)

def flip (l : Literal) : Literal := (l.1, !l.2)
def Holds (a : Nat → Bool) (l : Literal) : Prop := a l.1 = l.2
def Satisfies (a : Nat → Bool) (f : Cnf) := ∀ c ∈ f, ∃ l ∈ c, Holds a l
def TableSat (a : Nat → Bool) (t : Table) := ∀ e ∈ t, ∃ l ∈ e.2, Holds a l

private def lookup (i : Nat) : Table → Option Clause
  | [] => none
  | (j,c) :: t => if i = j then some c else lookup i t

/-- The assumptions are literals required to be false. A live hint must reduce to
a conflict or a single forced literal. Deletions remove entries from the active table. -/
def propagate (t : Table) (falses : Clause) : List Nat → Bool
  | [] => false
  | i :: hints =>
    match lookup i t with
    | none => false
    | some c =>
      match c.filter (fun l => !falses.contains l) with
      | [] => hints.isEmpty
      | [u] => propagate t (flip u :: falses) hints
      | _ => false

private theorem lookup_entry {t : Table} {i : Nat} {c : Clause}
    (h : lookup i t = some c) : (i, c) ∈ t := by
  induction t with
  | nil => contradiction
  | cons e es ih =>
    rcases e with ⟨j,d⟩
    by_cases hij : i = j
    · subst j
      simp [lookup] at h
      subst d
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup, hij] using h))

private theorem conflict {a : Nat → Bool} {t : Table} (hs : TableSat a t)
    (hints : List Nat) (fs : Clause) (hf : ∀ l ∈ fs, ¬ Holds a l)
    (ok : propagate t fs hints = true) : False := by
  induction hints generalizing fs with
  | nil => contradiction
  | cons i hints ih =>
    unfold propagate at ok
    split at ok
    · contradiction
    · rename_i c hc
      obtain ⟨l, hl, hv⟩ := hs _ (lookup_entry hc)
      have hm : l ∈ c.filter (fun k => !fs.contains k) :=
        List.mem_filter.mpr ⟨hl, by simpa using (fun h => hf l h hv : l ∉ fs)⟩
      split at ok
      · rename_i he
        rw [he] at hm
        contradiction
      · rename_i u he
        rw [he, List.mem_singleton] at hm
        subst u
        apply ih _ _ ok
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · change a l.1 ≠ !l.2
          rw [show a l.1 = l.2 from hv]
          cases l.2 <;> decide
        · exact hf k hk
      · contradiction

def rupCheck (t : Table) (c : Clause) (hints : List Nat) := propagate t c hints

theorem rup_sound {t : Table} {c : Clause} {hints : List Nat}
    (ok : rupCheck t c hints = true) (hs : TableSat a t) : ∃ l ∈ c, Holds a l := by
  cases h : c.any (fun l => a l.1 == l.2) with
  | true => simpa [List.any_eq_true, Holds] using h
  | false =>
    exact False.elim (conflict hs hints c (by simpa [List.any_eq_false, Holds] using h) ok)

inductive LratStep where
  | add (id : Nat) (clause : Clause) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr

/-- Normalized additions use increasing positive identifiers. Deleting a clause
invalidates future hints to it and leaves the identifier bound in place. -/
def replay (nextId : Nat) : Table → List LratStep → Bool
  | _, [] => false
  | t, .del ids :: rest => replay nextId (t.filter fun e => !ids.contains e.1) rest
  | t, .add id c hints :: rest =>
    decide (nextId ≤ id) && rupCheck t c hints &&
      (if c.isEmpty then rest.isEmpty else replay (id + 1) ((id,c) :: t) rest)

def indexClauses : Nat → Cnf → Table
  | _, [] => []
  | n, c :: cs => (n,c) :: indexClauses (n+1) cs

def checkLratUnsat (f : Cnf) := replay (f.length + 1) (indexClauses 1 f)

private theorem replay_unsat (p : List LratStep) (t : Table) (hs : TableSat a t)
    (h : replay nextId t p = true) : False := by
  induction p generalizing t nextId with
  | nil => contradiction
  | cons s p ih =>
    cases s with
    | del ids => exact ih _ (fun e he => hs e (List.mem_filter.mp he).1) h
    | add i c hints =>
      simp only [replay, Bool.and_eq_true] at h
      obtain ⟨l, hl, hv⟩ := rup_sound h.1.2 hs
      cases c with
      | nil => contradiction
      | cons u us =>
        apply ih _ _ h.2
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨l, hl, hv⟩
        · exact hs e he

theorem lratUnsat_implies_unsatisfiable (h : checkLratUnsat f p = true) :
    ∀ a, ¬ Satisfies a f := by
  intro a hs
  apply replay_unsat (a := a) p _ _ h
  have satIndex (cs : Cnf) (n : Nat) (sat : Satisfies a cs) : TableSat a (indexClauses n cs) := by
    induction cs generalizing n with
    | nil => simp [TableSat, indexClauses]
    | cons c cs ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact sat c List.mem_cons_self
      · exact ih (n+1) (fun d hd => sat d (List.mem_cons_of_mem _ hd)) e he
  exact satIndex _ _ hs

#tooth tooth_non_rup_clause_rejected :
    checkLratUnsat [[(0,true),(1,true)]] [.add 2 [] [1]] = false := by decide

#guard checkLratUnsat [[(0,true)],[(0,false),(1,true)],[(1,false)]]
  [.add 4 [(1,true)] [1,2], .del [1,2], .add 5 [] [4,3]]
#guard !checkLratUnsat [[(0,true)],[(0,false)]] [.del [1], .add 3 [] [1,2]]

#guard !checkLratUnsat [[(0,true)],[(0,false)],[(1,true)]] [.del [3], .add 3 [] [1,2]]
#guard !checkLratUnsat [[(0,true)],[(0,false)]] [.add 0 [] [1,2]]

/-! ## Farkas certificates

Coordinates beyond the end of a vector denote zero. Thus rows and assignments
can have different stored lengths without silently dropping any coefficient. -/

structure Inequality where
  coeff : List Int
  bound : Int
  deriving Repr, DecidableEq

def dot : List Int → List Int → Int
  | a :: as, x :: xs => a*x + dot as xs
  | _, _ => 0

private def plus : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: plus as bs

private theorem dot_plus (as bs xs : List Int) :
    dot (plus as bs) xs = dot as xs + dot bs xs := by
  induction as generalizing bs xs with
  | nil => simp [plus, dot]
  | cons a as ih =>
    cases bs with
    | nil => simp [plus, dot]
    | cons b bs =>
      cases xs with
      | nil => rfl
      | cons x xs => simp only [dot, plus, Int.add_mul, ih]; omega

private theorem dot_scale (n : Int) (as xs : List Int) :
    dot (as.map (n * ·)) xs = n * dot as xs := by
  induction as generalizing xs with
  | nil => simp [dot]
  | cons a as ih =>
    cases xs with
    | nil => simp [dot]
    | cons x xs => simp [dot, ih, Int.mul_add, Int.mul_assoc]

private def addScaled (n : Int) (r s : Inequality) : Inequality :=
  ⟨plus (r.coeff.map (n * ·)) s.coeff, n*r.bound + s.bound⟩

/-- Exact arity and sign are checked before a row enters the sum. -/
def combine : List Inequality → List Int → Option Inequality
  | [], [] => some ⟨[],0⟩
  | r :: rs, n :: ns =>
    if 0 ≤ n then (combine rs ns).map (addScaled n r) else none
  | _, _ => none

private theorem combine_valid (rs : List Inequality) (ns : List Int)
    (valid : ∀ r ∈ rs, dot r.coeff x ≤ r.bound) (h : combine rs ns = some s) :
    dot s.coeff x ≤ s.bound := by
  induction rs generalizing ns s with
  | nil =>
    cases ns <;> simp [combine] at h
    subst s
    exact Int.le_refl 0
  | cons r rs ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [combine] at h
      split at h
      · rename_i hn
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [addScaled, dot_plus, dot_scale]
        exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (valid _ List.mem_cons_self) hn)
          (ih ns (fun u hu => valid u (List.mem_cons_of_mem _ hu)) ht)
      · contradiction

def checkFarkasUnsat (rows : List Inequality) (multipliers : List Int) : Bool :=
  match combine rows multipliers with
  | none => false
  | some s => s.coeff.all (· == 0) && decide (s.bound < 0)

theorem farkasUnsat_implies_infeasible (h : checkFarkasUnsat rs ns = true) :
    ¬ ∃ x : List Int, ∀ r ∈ rs, dot r.coeff x ≤ r.bound := by
  rintro ⟨x, hx⟩
  unfold checkFarkasUnsat at h
  split at h
  · contradiction
  · rename_i s hs
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hz (as xs : List Int) (ha : ∀ a ∈ as, a = 0) : dot as xs = 0 := by
      induction as generalizing xs with
      | nil => rfl
      | cons a as ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp [dot, ha a List.mem_cons_self, ih ys (fun v hv => ha v (List.mem_cons_of_mem _ hv))]
    have hv := combine_valid rs ns hx hs
    rw [hz _ _ h.1] at hv
    omega

/-- Subtracting the satisfiable inequality 0 ≤ 1 manufactures 0 ≤ -1. -/
#tooth tooth_negative_farkas_multiplier_unsound :
    let r : Inequality := ⟨[0],1⟩
    dot r.coeff [0] ≤ r.bound ∧ (addScaled (-1) r ⟨[],0⟩).bound < 0 ∧
      (addScaled (-1) r ⟨[],0⟩).coeff = [0] ∧ checkFarkasUnsat [r] [-1] = false := by decide

#guard checkFarkasUnsat [⟨[2,-1],0⟩, ⟨[-1,1],-1⟩, ⟨[-1],0⟩] [1,1,1]

end Dsig.CertCheckers

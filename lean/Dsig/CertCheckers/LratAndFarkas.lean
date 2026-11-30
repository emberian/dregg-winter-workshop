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

/-! ## Rational points

Integer multipliers refute rational points as well: the combination only uses that scaling by a
nonnegative number preserves `≤` and that a sum of inequalities is an inequality. -/

/-- `dot` against a rational point; coordinates beyond the end of either vector denote zero. -/
def dotRat : List Int → List Rat → Rat
  | a :: as, x :: xs => (a : Rat) * x + dotRat as xs
  | _, _ => 0

/-- An integer point is a rational point with the same products. -/
theorem dotRat_intCast (as xs : List Int) : dotRat as (xs.map (fun v : Int => (v : Rat))) = (dot as xs : Rat) := by
  induction as generalizing xs with
  | nil => cases xs <;> rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [List.map_cons, dotRat, dot, ih, Rat.intCast_add, Rat.intCast_mul]

private theorem dotRat_plus (as bs : List Int) (xs : List Rat) :
    dotRat (plus as bs) xs = dotRat as xs + dotRat bs xs := by
  induction as generalizing bs xs with
  | nil => cases bs <;> cases xs <;> simp [plus, dotRat, Rat.zero_add]
  | cons a as ih =>
    cases bs with
    | nil => cases xs <;> simp [plus, dotRat, Rat.add_zero]
    | cons b bs =>
      cases xs with
      | nil => simp [plus, dotRat, Rat.add_zero]
      | cons x xs =>
        simp only [dotRat, plus, ih, Rat.intCast_add]
        grind

private theorem dotRat_scale (n : Int) (as : List Int) (xs : List Rat) :
    dotRat (as.map (n * ·)) xs = n * dotRat as xs := by
  induction as generalizing xs with
  | nil => simp [dotRat]
  | cons a as ih =>
    cases xs with
    | nil => simp [dotRat]
    | cons x xs =>
      simp only [List.map_cons, dotRat, ih, Rat.intCast_mul]
      grind

private theorem combine_valid_rat (rs : List Inequality) (ns : List Int) {x : List Rat} {s : Inequality}
    (valid : ∀ r ∈ rs, dotRat r.coeff x ≤ r.bound) (h : combine rs ns = some s) :
    dotRat s.coeff x ≤ s.bound := by
  induction rs generalizing ns s with
  | nil =>
    cases ns <;> simp [combine] at h
    subst s
    exact Rat.le_refl
  | cons r rs ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [combine] at h
      split at h
      · rename_i hn
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [addScaled, dotRat_plus, dotRat_scale, Rat.intCast_add, Rat.intCast_mul]
        have h1 := Rat.mul_le_mul_of_nonneg_left (valid _ List.mem_cons_self)
          (show (0 : Rat) ≤ n by exact_mod_cast hn)
        have h2 := ih ns (fun u hu => valid u (List.mem_cons_of_mem _ hu)) ht
        grind
      · contradiction

private theorem dotRat_zero (as : List Int) (xs : List Rat) (ha : ∀ a ∈ as, a = 0) : dotRat as xs = 0 := by
  induction as generalizing xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dotRat, ha a List.mem_cons_self, ih ys (fun v hv => ha v (List.mem_cons_of_mem _ hv))]
      grind

/-- `farkasUnsat_implies_infeasible` over the rationals. -/
theorem farkasUnsat_implies_infeasible_rat (h : checkFarkasUnsat rs ns = true) :
    ¬ ∃ x : List Rat, ∀ r ∈ rs, dotRat r.coeff x ≤ r.bound := by
  rintro ⟨x, hx⟩
  unfold checkFarkasUnsat at h
  split at h
  · contradiction
  · rename_i s hs
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hv := combine_valid_rat rs ns hx hs
    rw [dotRat_zero _ _ h.1] at hv
    have : (s.bound : Rat) < 0 := by exact_mod_cast h.2
    grind

/-! ### Multipliers given by position

Descriptors carry one multiplier per row in a column, so their soundness proofs produce a
function `y : Nat → Int` with facts about indexed sums rather than a `combine` run. -/

/-- Row `i` of `rows`, or `0 ≤ 0` past the end. -/
def rowAt (rows : List Inequality) (i : Nat) : Inequality := rows.getD i ⟨[], 0⟩

/-- `Σ_{i < rows.length} y i · (row i).coeff[j]`. -/
def colCombination (rows : List Inequality) (y : Nat → Int) (j : Nat) : Int :=
  ((List.range rows.length).map fun i => y i * (rowAt rows i).coeff.getD j 0).sum

/-- `Σ_{i < rows.length} y i · (row i).bound`. -/
def boundCombination (rows : List Inequality) (y : Nat → Int) : Int :=
  ((List.range rows.length).map fun i => y i * (rowAt rows i).bound).sum

/-- `y` combines `rows` into `0 ≤ c` with `c < 0`: every multiplier is nonnegative, every column
of the combination vanishes and its bound is negative. -/
structure FarkasCombination (rows : List Inequality) (y : Nat → Int) : Prop where
  nonneg : ∀ i < rows.length, 0 ≤ y i
  coeff_zero : ∀ j, colCombination rows y j = 0
  bound_neg : boundCombination rows y < 0

section RatSums

private theorem ratSum_le_sum {L : List Nat} {f g : Nat → Rat} (h : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    grind

private theorem ratSum_zero {L : List Nat} {f : Nat → Rat} (h : ∀ i ∈ L, f i = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
    grind

private theorem ratMul_sum (c : Rat) (L : List Nat) (f : Nat → Rat) :
    c * (L.map f).sum = (L.map fun i => c * f i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Rat.mul_add, ih]

private theorem ratSum_mul (c : Rat) (L : List Nat) (f : Nat → Rat) :
    (L.map f).sum * c = (L.map fun i => f i * c).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Rat.add_mul, ih]

private theorem ratSum_add (L : List Nat) (f g : Nat → Rat) :
    (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => exact (Rat.add_zero 0).symm
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem ratSum_comm (L M : List Nat) (f : Nat → Nat → Rat) :
    (L.map fun i => (M.map fun j => f i j).sum).sum = (M.map fun j => (L.map fun i => f i j).sum).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (ratSum_zero fun _ _ => rfl).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← ratSum_add]

private theorem intCast_sum (L : List Nat) (f : Nat → Int) :
    (((L.map f).sum : Int) : Rat) = (L.map fun i => (f i : Rat)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Rat.intCast_add, ih]

/-- `dotRat as xs` as a sum over the coordinates of `xs`. -/
theorem dotRat_eq_sum (as : List Int) (xs : List Rat) :
    dotRat as xs = ((List.range xs.length).map fun j => (as.getD j 0 : Rat) * xs.getD j 0).sum := by
  induction xs generalizing as with
  | nil => cases as <;> rfl
  | cons x xs ih =>
    cases as with
    | nil =>
      simp only [dotRat]
      exact (ratSum_zero fun j _ => by simp).symm
    | cons a as =>
      simp only [dotRat, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.sum_cons, List.getD_cons_zero]
      rw [ih as]
      rfl

end RatSums

theorem rowAt_mem {rows : List Inequality} {i : Nat} (hi : i < rows.length) : rowAt rows i ∈ rows := by
  unfold rowAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

/-- Scaling row `i` by `y i ≥ 0` and summing keeps `≤`, against any rational right-hand side. -/
theorem weightedRows_le {rows : List Inequality} {y : Nat → Int} (hy : ∀ i < rows.length, 0 ≤ y i)
    (β : Nat → Rat) (x : List Rat) (hx : ∀ i < rows.length, dotRat (rowAt rows i).coeff x ≤ β i) :
    ((List.range rows.length).map fun i => (y i : Rat) * dotRat (rowAt rows i).coeff x).sum ≤
      ((List.range rows.length).map fun i => (y i : Rat) * β i).sum :=
  ratSum_le_sum fun i hi => Rat.mul_le_mul_of_nonneg_left (hx i (List.mem_range.mp hi))
    (by exact_mod_cast hy i (List.mem_range.mp hi))

/-- The weighted sum of the rows' values at `x` regroups by column. -/
theorem weightedRows_eq (rows : List Inequality) (y : Nat → Int) (x : List Rat) :
    ((List.range rows.length).map fun i => (y i : Rat) * dotRat (rowAt rows i).coeff x).sum =
      ((List.range x.length).map fun j => (colCombination rows y j : Rat) * x.getD j 0).sum := by
  simp only [dotRat_eq_sum, ratMul_sum]
  rw [ratSum_comm]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [colCombination, intCast_sum, ratSum_mul]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [Rat.intCast_mul]; grind

/-- **Positional multipliers refute every rational point.** -/
theorem FarkasCombination.infeasible_rat {rows : List Inequality} {y : Nat → Int}
    (h : FarkasCombination rows y) : ¬ ∃ x : List Rat, ∀ r ∈ rows, dotRat r.coeff x ≤ r.bound := by
  rintro ⟨x, hx⟩
  have hle := weightedRows_le h.nonneg (fun i => ((rowAt rows i).bound : Rat)) x
    fun i hi => hx _ (rowAt_mem hi)
  rw [weightedRows_eq, ratSum_zero fun j _ => by rw [h.coeff_zero j]; grind] at hle
  have hneg : (((boundCombination rows y : Int) : Rat)) < 0 := by exact_mod_cast h.bound_neg
  rw [boundCombination, intCast_sum] at hneg
  simp only [Rat.intCast_mul] at hneg
  grind

/-- **Positional multipliers refute every integer point.** -/
theorem FarkasCombination.infeasible {rows : List Inequality} {y : Nat → Int}
    (h : FarkasCombination rows y) : ¬ ∃ x : List Int, ∀ r ∈ rows, dot r.coeff x ≤ r.bound := by
  rintro ⟨x, hx⟩
  refine h.infeasible_rat ⟨x.map (fun v : Int => (v : Rat)), fun r hr => ?_⟩
  rw [dotRat_intCast]
  exact_mod_cast hx r hr

/-! ## Lower bounds on a linear objective

`LpBoundCertificate rows obj claim y y0` is a Farkas combination of the system
`rows ∪ {obj · x ≤ claim}` in which the objective row has multiplier `y0 > 0`. It shows that
`claim < obj · x` at every rational solution of `rows` (`lower_bound_rat`).

That conclusion holds for `y0 = 0` too: a combination that leaves out the objective row shows
that `rows` has no solution at all, and then every claim is vacuously a lower bound. Requiring
`y0 > 0` does not exclude this case (an infeasible system whose objective is bounded below on
every other right-hand side still admits certificates for every claim). What it buys is a
statement about the objective: `-(y / y0)` is a feasible point of the dual, so `obj · x` is
bounded below on the solutions of every right-hand side `β` (`dual_bound`,
`objective_bounded`). A combination with `y0 = 0` says nothing about `obj`. -/

/-- A lower-bound certificate for `obj · x` on the solutions of `rows`: multipliers `y ≥ 0` for
the rows and `y0 > 0` for the objective row `obj · x ≤ claim`, with
`Σ_i y i · rows[i] + y0 · obj = 0` columnwise and `Σ_i y i · bound i + y0 · claim < 0`. -/
structure LpBoundCertificate (rows : List Inequality) (obj : List Int) (claim : Int) (y : Nat → Int)
    (y0 : Int) : Prop where
  nonneg : ∀ i < rows.length, 0 ≤ y i
  obj_pos : 0 < y0
  coeff : ∀ j, colCombination rows y j + y0 * obj.getD j 0 = 0
  bound : boundCombination rows y + y0 * claim < 0

/-- **Weak duality with the certificate's dual point.** For every right-hand side `β` and every
rational `x` with `rows[i] · x ≤ β i`, `-Σ_i y i · β i ≤ y0 · (obj · x)`. -/
theorem LpBoundCertificate.dual_bound {rows : List Inequality} {obj : List Int} {claim : Int}
    {y : Nat → Int} {y0 : Int} (h : LpBoundCertificate rows obj claim y y0) (β : Nat → Rat)
    (x : List Rat) (hx : ∀ i < rows.length, dotRat (rowAt rows i).coeff x ≤ β i) :
    -((List.range rows.length).map fun i => (y i : Rat) * β i).sum ≤ (y0 : Rat) * dotRat obj x := by
  have hle := weightedRows_le h.nonneg β x hx
  have hcol : ∀ j, (colCombination rows y j : Rat) = -((y0 : Rat) * (obj.getD j 0 : Rat)) := by
    intro j
    have := h.coeff j
    have : colCombination rows y j = -(y0 * obj.getD j 0) := by omega
    rw [this, Rat.intCast_neg, Rat.intCast_mul]
  rw [weightedRows_eq] at hle
  simp only [hcol] at hle
  have hobj : ((List.range x.length).map fun j => -((y0 : Rat) * (obj.getD j 0 : Rat)) * x.getD j 0).sum =
      -((y0 : Rat) * dotRat obj x) := by
    rw [dotRat_eq_sum, ratMul_sum]
    have : ∀ L : List Nat, (L.map fun j => -((y0 : Rat) * (obj.getD j 0 : Rat)) * x.getD j 0).sum =
        -(L.map fun j => (y0 : Rat) * ((obj.getD j 0 : Rat) * x.getD j 0)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; grind
    exact this _
  rw [hobj] at hle
  grind

/-- **The claim is a lower bound.** Every rational solution of `rows` has `claim < obj · x`. -/
theorem LpBoundCertificate.lower_bound_rat {rows : List Inequality} {obj : List Int} {claim : Int}
    {y : Nat → Int} {y0 : Int} (h : LpBoundCertificate rows obj claim y y0) (x : List Rat)
    (hx : ∀ r ∈ rows, dotRat r.coeff x ≤ r.bound) : (claim : Rat) < dotRat obj x := by
  have hd := h.dual_bound (fun i => ((rowAt rows i).bound : Rat)) x fun i hi => hx _ (rowAt_mem hi)
  have hb : (((boundCombination rows y + y0 * claim : Int)) : Rat) < 0 := by exact_mod_cast h.bound
  rw [Rat.intCast_add, Rat.intCast_mul, boundCombination, intCast_sum] at hb
  simp only [Rat.intCast_mul] at hb
  have hlt : (y0 : Rat) * claim < (y0 : Rat) * dotRat obj x := by grind
  exact Rat.lt_of_mul_lt_mul_left hlt (by exact_mod_cast Int.le_of_lt h.obj_pos)

/-- **The objective is bounded below for every right-hand side.** This is the content of
`y0 > 0`; without it the certificate may only show that `rows` is infeasible. -/
theorem LpBoundCertificate.objective_bounded {rows : List Inequality} {obj : List Int} {claim : Int}
    {y : Nat → Int} {y0 : Int} (h : LpBoundCertificate rows obj claim y y0) (β : Nat → Rat) :
    ∃ m : Rat, ∀ x : List Rat, (∀ i < rows.length, dotRat (rowAt rows i).coeff x ≤ β i) →
      m ≤ dotRat obj x := by
  have hy0 : (0 : Rat) < y0 := by exact_mod_cast h.obj_pos
  refine ⟨-((List.range rows.length).map fun i => (y i : Rat) * β i).sum / y0, fun x hx => ?_⟩
  refine Rat.le_of_mul_le_mul_left ?_ hy0
  rw [Rat.mul_comm (y0 : Rat), Rat.div_mul_cancel (Rat.ne_of_gt hy0)]
  exact h.dual_bound β x hx

end Dsig.CertCheckers

import Dsig.Datalog.Positive
import Dsig.Datalog.SccStratification

/-! # Stratified Datalog with negation over a finite domain

The relation a `stratified` certificate proves: a fact is in the perfect model of a stratified
program with negation over a public EDB, every value ranging over the domain `[0, N)`.

A clause `head :- pos₁, …, !neg₁, …` with `nvars` variables is grounded at every environment in
`[0, N)^nvars` (`groundProgram`), and the EDB facts become bodiless rules. The perfect model is
`Dsig.Datalog.SccStratification.evalStrat` of that ground program under the program's stratum
assignment; `perfect_unique` (from `evalStrat_perfect`) says it is the one stable model whenever
the assignment passes `checkSccStratification`, and `stratOk_ground` lifts the clause-level check
`Program.stratOk` to the ground program.

The Herbrand base `herbrand` lists every fact a circuit can carry (each declared relation with
every argument tuple over the domain, padded with zeros to `width`), without repetition
(`herbrand_nodup`); a fact's key is its position. -/
namespace Dsig.Datalog.Strat

open Dsig.Datalog.Positive
open Dsig.Datalog.SccStratification

set_option autoImplicit false

structure Clause where
  head : Atom
  pos : List Atom
  neg : List Atom
  /-- Variables `0 .. nvars - 1`. -/
  nvars : Nat
  deriving Repr, DecidableEq

structure Program where
  /-- Every fact carries exactly `width` arguments. -/
  width : Nat
  /-- Arity of relation `i + 1`. -/
  arity : List Nat
  clauses : List Clause
  /-- Values range over `[0, domain)`. -/
  domain : Nat
  /-- Stratum of relation `i + 1`. -/
  stratum : List Nat
  deriving Repr, DecidableEq

/-! ### The Herbrand base -/

/-- All lists of length `n` over `[0, N)`, lexicographically (first entry most significant). -/
def tuples (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range N).flatMap fun v => (tuples N n).map (v :: ·)

theorem mem_tuples {N : Nat} : ∀ {n : Nat} {xs : List Nat}, xs ∈ tuples N n ↔ xs.length = n ∧ ∀ x ∈ xs, x < N
  | 0, xs => by cases xs <;> simp [tuples]
  | n + 1, [] => by simp [tuples]
  | n + 1, x :: xs => by
    simp only [tuples, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
      List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨v, hv, ys, hys, rfl, rfl⟩
      exact ⟨(mem_tuples.mp hys).1, hv, (mem_tuples.mp hys).2⟩
    · rintro ⟨hl, hx, hxs⟩
      exact ⟨x, hx, xs, mem_tuples.mpr ⟨hl, hxs⟩, rfl, rfl⟩

/-- `map` keeps distinctness when `f` is injective on the list. -/
theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hinj, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hnd.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb ▸ hb)

theorem tuples_nodup (N : Nat) : ∀ n, (tuples N n).Nodup
  | 0 => by simp [tuples]
  | n + 1 => by
    unfold tuples
    refine List.pairwise_flatMap.mpr ⟨fun v _ => nodup_map_on (fun _ _ _ _ h => (List.cons.inj h).2)
      (tuples_nodup N n), ?_⟩
    refine List.nodup_range.imp fun {a b} hab => ?_
    intro xs hxa ys hyb hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hyb
    exact hab (List.cons.inj hxy).1

/-- `xs` padded with zeros to length `w`. -/
def padTo (w : Nat) (xs : List Nat) : List Nat := (List.range w).map fun j => xs.getD j 0

/-- The facts of relation `i + 1`. -/
def relFacts (P : Program) (i : Nat) : List Fact :=
  (tuples P.domain (P.arity.getD i 0)).map fun xs => (i + 1, padTo P.width xs)

def herbrand (P : Program) : List Fact :=
  (List.range P.arity.length).flatMap (relFacts P)

/-- Every relation fits the width. -/
def Program.arityOk (P : Program) : Bool := P.arity.all (· ≤ P.width)

theorem padTo_inj {w : Nat} {xs ys : List Nat} (hx : xs.length ≤ w) (hy : ys.length = xs.length)
    (h : padTo w xs = padTo w ys) : xs = ys := by
  apply List.ext_getElem hy.symm
  intro j hjx hjy
  have hj : j < w := Nat.lt_of_lt_of_le hjx hx
  have := congrArg (fun l => l[j]?) h
  simp only [padTo, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem hjy,
    Option.getD_some] at this
  exact this

theorem herbrand_nodup (P : Program) (hw : P.arityOk = true) : (herbrand P).Nodup := by
  unfold herbrand
  refine List.pairwise_flatMap.mpr ⟨fun i hi => ?_, ?_⟩
  · have hai : P.arity.getD i 0 ≤ P.width := by
      have := List.all_eq_true.mp hw (P.arity.getD i 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]
        exact List.getElem_mem _)
      exact of_decide_eq_true this
    refine nodup_map_on (fun xs hxs ys hys hxy => ?_) (tuples_nodup _ _)
    have hlx := (mem_tuples.mp hxs).1
    have hly := (mem_tuples.mp hys).1
    exact padTo_inj (hlx ▸ hai) (hly.trans hlx.symm) (Prod.mk.inj hxy).2
  · refine List.nodup_range.imp fun {i j} hij => ?_
    intro f hfi g hgj hfg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hfi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hgj
    exact hij (by have := congrArg Prod.fst hfg; simp only at this; omega)

/-! ### Well-formedness -/

def Program.relCount (P : Program) : Nat := P.arity.length

def Program.termWf (P : Program) (nvars : Nat) : Term → Bool
  | .const c => decide (c < P.domain)
  | .var v => decide (v < nvars)

def Program.atomWf (P : Program) (nvars : Nat) (a : Atom) : Bool :=
  decide (1 ≤ a.rel ∧ a.rel ≤ P.relCount) && decide (a.args.length = P.arity.getD (a.rel - 1) 0) &&
    a.args.all (P.termWf nvars)

def Program.clauseWf (P : Program) (c : Clause) : Bool :=
  (c.head :: c.pos ++ c.neg).all (P.atomWf c.nvars)

def Program.wf (P : Program) : Bool :=
  P.arityOk && P.clauses.all P.clauseWf && decide (P.stratum.length = P.relCount)

/-! ### Grounding -/

instance : Inhabited Clause := ⟨⟨⟨0, []⟩, [], [], 0⟩⟩

def envFn (env : List Nat) : Nat → Nat := fun v => env.getD v 0

def Clause.ground (w : Nat) (env : List Nat) (c : Clause) : Rule Fact :=
  ⟨c.head.ground w (envFn env), c.pos.map (·.ground w (envFn env)), c.neg.map (·.ground w (envFn env))⟩

/-- Every ground instance: clause by clause, environments in `tuples` order. -/
def instances (P : Program) : List (Nat × List Nat) :=
  (List.range P.clauses.length).flatMap fun i => (tuples P.domain (P.clauses.getD i default).nvars).map (i, ·)

def instRule (P : Program) (ie : Nat × List Nat) : Rule Fact :=
  (P.clauses.getD ie.1 default).ground P.width ie.2

/-- The EDB facts as bodiless rules, then every ground instance. -/
def groundProgram (P : Program) (edb : List Fact) : List (Rule Fact) :=
  edb.map (fun f => ⟨f, [], []⟩) ++ (instances P).map (instRule P)

theorem mem_instances {P : Program} {i : Nat} {env : List Nat} :
    (i, env) ∈ instances P ↔ i < P.clauses.length ∧ env ∈ tuples P.domain (P.clauses.getD i default).nvars := by
  simp only [instances, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, e, he, rfl, rfl⟩; exact ⟨hj, he⟩
  · rintro ⟨hi, he⟩; exact ⟨i, hi, env, he, rfl, rfl⟩

/-! ### Ground atoms lie in the Herbrand base -/

theorem ground_args (w : Nat) (env : Nat → Nat) (a : Atom) :
    (a.ground w env).2 = padTo w (a.args.map (Term.eval env)) := by
  unfold Atom.ground padTo Atom.termAt
  refine List.map_congr_left fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a.args[j]? <;> rfl

theorem ground_mem_herbrand {P : Program} {nvars : Nat} {a : Atom} (ha : P.atomWf nvars a = true)
    {env : List Nat} (henv : env ∈ tuples P.domain nvars) : a.ground P.width (envFn env) ∈ herbrand P := by
  simp only [Program.atomWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨⟨⟨hr1, hr2⟩, hlen⟩, hterms⟩ := ha
  have hxs := mem_tuples.mp henv
  unfold herbrand
  refine List.mem_flatMap.mpr ⟨a.rel - 1, List.mem_range.mpr (by unfold Program.relCount at hr2; omega), ?_⟩
  refine List.mem_map.mpr ⟨a.args.map (Term.eval (envFn env)), mem_tuples.mpr ⟨by rw [List.length_map, hlen], ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := hterms t ht
    cases t with
    | const c => exact of_decide_eq_true this
    | var v =>
      show env.getD v 0 < P.domain
      have hv : v < env.length := by rw [hxs.1]; exact of_decide_eq_true this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
      exact hxs.2 _ (List.getElem_mem hv)
  · show (a.rel - 1 + 1, padTo P.width (a.args.map (Term.eval (envFn env)))) = (a.rel, (a.ground P.width (envFn env)).2)
    rw [ground_args]; congr 1; omega

/-! ### Strata -/

/-- Relation numbers as predicates; relation `0` and undeclared numbers map to `0`, which no
well-formed atom uses. -/
def predOf (P : Program) (f : Fact) : PredId (P.relCount + 1) :=
  if h : f.1 < P.relCount + 1 then ⟨f.1, h⟩ else 0

def relStratum (P : Program) (r : Nat) : Nat := P.stratum.getD (r - 1) 0

def stratumOf (P : Program) (p : PredId (P.relCount + 1)) : Nat := relStratum P p.val

def maxStratum (P : Program) : Nat := P.stratum.foldl max 0

/-- The clause-level check: positive premises at most the head's stratum, negated premises
strictly below it. -/
def Program.clauseStratOk (P : Program) (c : Clause) : Bool :=
  c.pos.all (fun a => decide (relStratum P a.rel ≤ relStratum P c.head.rel)) &&
    c.neg.all (fun a => decide (relStratum P a.rel < relStratum P c.head.rel))

def Program.stratOk (P : Program) : Bool := P.clauses.all P.clauseStratOk

theorem stratumOf_ground {P : Program} {a : Atom} (ha : 1 ≤ a.rel ∧ a.rel ≤ P.relCount) (w : Nat)
    (env : Nat → Nat) : stratumOf P (predOf P (a.ground w env)) = relStratum P a.rel := by
  unfold stratumOf predOf
  rw [dif_pos (show (a.ground w env).1 < P.relCount + 1 from by show a.rel < _; omega)]
  rfl

private theorem foldl_max_ge (l : List Nat) : ∀ (acc : Nat), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l with
  | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

theorem relStratum_le_max (P : Program) (r : Nat) : relStratum P r ≤ maxStratum P := by
  unfold relStratum maxStratum
  rw [List.getD_eq_getElem?_getD]
  cases h : P.stratum[r - 1]? with
  | none => exact Nat.zero_le _
  | some x => exact (foldl_max_ge P.stratum 0).2 x (List.mem_of_getElem? h)

theorem wf_clause {P : Program} (hwf : P.wf = true) {c : Clause} (hc : c ∈ P.clauses) :
    ∀ a ∈ c.head :: c.pos ++ c.neg, P.atomWf c.nvars a = true := by
  simp only [Program.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  exact List.all_eq_true.mp (hwf.1.2 c hc)

theorem atomWf_rel {P : Program} {n : Nat} {a : Atom} (h : P.atomWf n a = true) :
    1 ≤ a.rel ∧ a.rel ≤ P.relCount := by
  simp only [Program.atomWf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem clauses_getD_mem {P : Program} {i : Nat} (hi : i < P.clauses.length) :
    P.clauses.getD i default ∈ P.clauses := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

/-- The clause-level check lifts to the ground program. -/
theorem stratOk_ground {P : Program} (hwf : P.wf = true) (hs : P.stratOk = true) (edb : List Fact) :
    checkSccStratification (predOf P) (stratumOf P) (groundProgram P edb) = true := by
  rw [checkSccStratification_iff]
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · obtain ⟨⟨i, env⟩, hie, rfl⟩ := List.mem_map.mp hr
    have hi := (mem_instances.mp hie).1
    have hc := clauses_getD_mem hi
    have hcw := wf_clause hwf hc
    have hco := List.all_eq_true.mp hs _ hc
    simp only [Program.clauseStratOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hco
    have hrel := fun a (h : a ∈ _) => atomWf_rel (hcw a h)
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      show stratumOf P (predOf P (a.ground _ _)) ≤ stratumOf P (predOf P ((P.clauses.getD i default).head.ground _ _))
      rw [stratumOf_ground (hrel a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))),
        stratumOf_ground (hrel _ List.mem_cons_self)]
      exact hco.1 a ha
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      show stratumOf P (predOf P (a.ground _ _)) < stratumOf P (predOf P ((P.clauses.getD i default).head.ground _ _))
      rw [stratumOf_ground (hrel a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))),
        stratumOf_ground (hrel _ List.mem_cons_self)]
      exact hco.2 a ha

theorem strata_bounded (P : Program) (edb : List Fact) :
    ∀ r ∈ groundProgram P edb, stratumOf P (predOf P r.head) ≤ maxStratum P :=
  fun _ _ => relStratum_le_max P _

/-- An input relation: no clause has it as its head. EDB facts are facts of input relations. -/
def Program.isInput (P : Program) (r : Nat) : Bool := P.clauses.all (·.head.rel != r)

/-! ### The perfect model -/

def perfectModel (P : Program) (edb : List Fact) : DB Fact :=
  evalStrat (predOf P) (stratumOf P) (groundProgram P edb) (maxStratum P)

/-- A stratified, well-formed program's perfect model is its one stable model. -/
theorem perfect_unique {P : Program} (hwf : P.wf = true) (hs : P.stratOk = true) (edb : List Fact)
    (M : DB Fact) (hM : Stable (groundProgram P edb) M) : ∀ a, M a = perfectModel P edb a :=
  (evalStrat_perfect (predOf P) (stratumOf P) (groundProgram P edb) (stratOk_ground hwf hs edb)
    (maxStratum P) (strata_bounded P edb)).2 M hM

/-! ### Derived facts of a stable model -/

theorem instRule_head_rel {P : Program} {ie : Nat × List Nat} (h : ie ∈ instances P) :
    ¬ P.isInput (instRule P ie).head.1 = true := by
  obtain ⟨i, env⟩ := ie
  have hc := clauses_getD_mem (mem_instances.mp h).1
  unfold Program.isInput
  intro hall
  have := List.all_eq_true.mp hall _ hc
  have h2 : (instRule P (i, env)).head.1 = (P.clauses.getD i default).head.rel := rfl
  rw [h2, bne_self_eq_false] at this
  cases this

/-- In a stable model of the ground program over an EDB of input facts, a fact of a defined
relation holds iff some ground instance with that head fires. -/
theorem stable_derived_iff {P : Program} {edb : List Fact} (hedb : ∀ f ∈ edb, P.isInput f.1 = true)
    {M : DB Fact} (hM : Stable (groundProgram P edb) M) {f : Fact} (hf : P.isInput f.1 = false) :
    M f = true ↔ ∃ ie ∈ instances P, (instRule P ie).head = f ∧ fires (instRule P ie) M = true := by
  constructor
  · intro h
    cases (hM f).mp h with
    | fire r hr hneg hpos =>
      rcases List.mem_append.mp hr with he | hi
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        have := hedb g hg
        simp only at hf
        rw [hf] at this; cases this
      · obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp hi
        refine ⟨ie, hie, rfl, (fires_iff _ _).mpr ⟨fun b hb => (hM b).mpr (hpos b hb), fun b hb => ?_⟩⟩
        cases hb' : M b
        · rfl
        · exact absurd hb' (hneg b hb)
  · rintro ⟨ie, hie, rfl, hfire⟩
    obtain ⟨hp, hn⟩ := (fires_iff _ _).mp hfire
    exact (hM _).mpr (.fire _ (List.mem_append_right _ (List.mem_map.mpr ⟨ie, hie, rfl⟩))
      (fun b hb h' => by rw [hn b hb] at h'; cases h') (fun b hb => (hM b).mp (hp b hb)))

/-- The same statement for the perfect model of a well-formed, stratified program. -/
theorem perfect_derived_iff {P : Program} (hwf : P.wf = true) (hs : P.stratOk = true) {edb : List Fact}
    (hedb : ∀ f ∈ edb, P.isInput f.1 = true) {f : Fact} (hf : P.isInput f.1 = false) :
    perfectModel P edb f = true ↔
      ∃ ie ∈ instances P, (instRule P ie).head = f ∧ fires (instRule P ie) (perfectModel P edb) = true :=
  stable_derived_iff hedb (evalStrat_perfect (predOf P) (stratumOf P) (groundProgram P edb)
    (stratOk_ground hwf hs edb) (maxStratum P) (strata_bounded P edb)).1 hf

end Dsig.Datalog.Strat

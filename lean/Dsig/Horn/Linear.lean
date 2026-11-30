import Dsig.Datalog.Positive

/-! # Linear Horn clauses: multiset rewriting

Positive Datalog has contraction and weakening: a derived fact can be used any number of times
and never goes away. Resources (heap cells, ownership, session endpoints) need the opposite. A
*linear rule* `!e₁, …, cons₁, … ⊸ prod₁, …` reads persistent facts `eᵢ` from a public EDB,
consumes the linear facts `consᵢ` from the current state and adds `prodᵢ`. The state is a multiset,
here a list up to `List.Perm`.

`LRun M es M'`: firing the events `es` (consumed, produced) in order takes `M` to exactly `M'`.
`Reaches P E M M'`: some sequence of ground rule instances does.

## Balance with births

A circuit cannot replay a run step by step cheaply; it checks a multiset equality (a LinMem bus)
between everything pushed (the initial state and each step's products) and everything popped
(each step's consumption and the final state). Balance alone is the Petri-net marking equation,
which does not imply reachability: `a ⊸ b` and `b ⊸ a, c` balance from the empty state to `c`
(`balance_without_births_admits_cycle`). So every token carries its birth: initial tokens are
born at `0`, tokens produced by step `k` at `k + 1`, and step `k` may only consume tokens born at
`≤ k`. `lrun_of_balanced` proves that birth-ordered balance gives a run in step order. -/
namespace Dsig.Horn.Linear

open Dsig.Datalog.Positive

set_option autoImplicit false

/-! ## Runs -/

/-- A run: each event consumes its first list from the state and adds its second. -/
inductive LRun {α : Type} : List α → List (List α × List α) → List α → Prop where
  | done {M M' : List α} : M.Perm M' → LRun M [] M'
  | fire {M R M' c p : List α} {es : List (List α × List α)} :
      M.Perm (c ++ R) → LRun (p ++ R) es M' → LRun M ((c, p) :: es) M'

theorem LRun.perm_left {α : Type} {M N M' : List α} {es : List (List α × List α)}
    (h : M.Perm N) (hr : LRun N es M') : LRun M es M' := by
  cases hr with
  | done h' => exact .done (h.trans h')
  | fire h' hr' => exact .fire (h.trans h') hr'

theorem LRun.perm_right {α : Type} {M M' M'' : List α} {es : List (List α × List α)}
    (h : LRun M es M') (hp : M'.Perm M'') : LRun M es M'' := by
  induction h with
  | done h => exact .done (h.trans hp)
  | fire h _ ih => exact .fire h (ih hp)

theorem LRun.append {α : Type} {M M' M'' : List α} {es fs : List (List α × List α)}
    (h1 : LRun M es M') (h2 : LRun M' fs M'') : LRun M (es ++ fs) M'' := by
  induction h1 with
  | done h => exact h2.perm_left h
  | fire h _ ih => exact .fire h (ih h2)

/-- Events that consume and produce nothing can be dropped. -/
theorem LRun.filter_nonempty {α : Type} :
    ∀ {M M' : List α} {es : List (List α × List α)}, LRun M es M' →
      LRun M (es.filter fun e => !(e.1.isEmpty && e.2.isEmpty)) M'
  | _, _, [], h => h
  | _, _, (c, p) :: es, .fire (R := R) h hr => by
    by_cases he : c.isEmpty && p.isEmpty
    · have hc : c = [] := by simp at he; exact he.1
      have hp : p = [] := by simp at he; exact he.2
      subst hc hp
      simp only [List.filter_cons, List.isEmpty_nil, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact (LRun.filter_nonempty hr).perm_left (by simpa using h)
    · have he' : (!(c.isEmpty && p.isEmpty)) = true := by
        cases hc : c.isEmpty <;> cases hp : p.isEmpty <;> simp_all
      rw [List.filter_cons]
      simp only [he', ↓reduceIte]
      exact .fire h (LRun.filter_nonempty hr)

/-! ## Linear programs -/

structure LRule where
  /-- Persistent premises: facts of the public EDB, read and kept. -/
  pers : List Atom
  /-- Linear premises: consumed from the state. -/
  cons : List Atom
  /-- Conclusions: added to the state. -/
  prod : List Atom
  deriving Repr, DecidableEq

structure LProgram where
  width : Nat
  rules : List LRule
  deriving Repr, DecidableEq

/-- The event of rule `r` under `env`. -/
def LRule.event (w : Nat) (env : Nat → Nat) (r : LRule) : List Fact × List Fact :=
  (r.cons.map (Atom.ground w env), r.prod.map (Atom.ground w env))

/-- `e` is a ground instance of a rule of `P` whose persistent premises are in `E`. -/
def Fires (P : LProgram) (E : List Fact) (e : List Fact × List Fact) : Prop :=
  ∃ r ∈ P.rules, ∃ env : Nat → Nat, (∀ a ∈ r.pers, a.ground P.width env ∈ E) ∧ r.event P.width env = e

/-- `M` rewrites to exactly `M'` under `P` with persistent facts `E`. -/
def Reaches (P : LProgram) (E : List Fact) (M M' : List Fact) : Prop :=
  ∃ es : List (List Fact × List Fact), (∀ e ∈ es, Fires P E e) ∧ LRun M es M'

/-! ## Birth-ordered balance -/

section
variable {α : Type}

/-- Tokens pushed by the steps `es`, the first at time `k`: its products are born at `k + 1`. -/
def pushesFrom : Nat → List (List (α × Nat) × List α) → List (α × Nat)
  | _, [] => []
  | k, (_, p) :: es => p.map (fun a => (a, k + 1)) ++ pushesFrom (k + 1) es

/-- Tokens popped by the steps. -/
def popsOf : List (List (α × Nat) × List α) → List (α × Nat)
  | [] => []
  | (c, _) :: es => c ++ popsOf es

/-- The step at time `k` consumes only tokens born at `≤ k`. -/
def BirthsOk : Nat → List (List (α × Nat) × List α) → Prop
  | _, [] => True
  | k, (c, _) :: es => (∀ x ∈ c, x.2 ≤ k) ∧ BirthsOk (k + 1) es

/-- The run's events, births forgotten. -/
def strip (es : List (List (α × Nat) × List α)) : List (List α × List α) :=
  es.map fun e => (e.1.map Prod.fst, e.2)

theorem pushesFrom_birth : ∀ (k : Nat) (es : List (List (α × Nat) × List α)) (x : α × Nat),
    x ∈ pushesFrom k es → k + 1 ≤ x.2
  | _, [], _, h => by simp [pushesFrom] at h
  | k, (_, p) :: es, x, h => by
    simp only [pushesFrom, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, -, rfl⟩ | h
    · exact Nat.le_refl _
    · have := pushesFrom_birth (k + 1) es x h
      omega

/-- **Birth-ordered balance is a run.** If the state `S` holds tokens born at `≤ k`, each step
consumes only tokens born no later than its own time, and the tokens of `S` plus every step's
products equal (as a multiset) every step's consumption plus `F`, then the steps, fired in order,
take `S` to `F`. -/
theorem lrun_of_balanced : ∀ (es : List (List (α × Nat) × List α)) (k : Nat) (S F : List (α × Nat)),
    (∀ x ∈ S, x.2 ≤ k) → BirthsOk k es → (S ++ pushesFrom k es).Perm (popsOf es ++ F) →
    LRun (S.map Prod.fst) (strip es) (F.map Prod.fst)
  | [], _, S, F, _, _, h => .done (by simpa [pushesFrom, popsOf] using h.map Prod.fst)
  | (c, p) :: es, k, S, F, hS, ⟨hc, hes⟩, h => by
    let q : α × Nat → Bool := fun x => decide (x.2 ≤ k)
    let R := (popsOf es ++ F).filter q
    -- the tokens born by time `k` on each side
    have hf := h.filter q
    have hl : (S ++ pushesFrom k ((c, p) :: es)).filter q = S := by
      rw [List.filter_append, List.filter_eq_self.2 (fun x hx => by simpa [q] using hS x hx),
        List.filter_eq_nil_iff.2 (fun x hx => by
          have := pushesFrom_birth k _ x hx
          simp [q]; omega), List.append_nil]
    have hr : (popsOf ((c, p) :: es) ++ F).filter q = c ++ R := by
      simp only [popsOf, List.append_assoc, List.filter_append, R]
      rw [List.filter_eq_self.2 (fun x hx => by simpa [q] using hc x hx)]
    rw [hl, hr] at hf
    -- what is left after step `k`, as a balance for the remaining steps
    have hrest : (R ++ pushesFrom k ((c, p) :: es)).Perm (popsOf es ++ F) := by
      have h2 : (c ++ (R ++ pushesFrom k ((c, p) :: es))).Perm (c ++ (popsOf es ++ F)) := by
        have := (hf.append_right (pushesFrom k ((c, p) :: es))).symm.trans h
        simpa [popsOf, List.append_assoc] using this
      exact (List.perm_append_left_iff c).1 h2
    have hnext : ((p.map fun a => (a, k + 1)) ++ R ++ pushesFrom (k + 1) es).Perm (popsOf es ++ F) := by
      refine List.Perm.trans ?_ hrest
      simp only [pushesFrom, List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    have ih := lrun_of_balanced es (k + 1) ((p.map fun a => (a, k + 1)) ++ R) F
      (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact Nat.le_refl _
        · have := (List.mem_filter.1 hx).2; simp [q] at this; omega)
      hes (by simpa [List.append_assoc] using hnext)
    have hmap : ((p.map fun a => (a, k + 1)) ++ R).map Prod.fst = p ++ R.map Prod.fst := by
      simp [List.map_append, List.map_map, Function.comp_def]
    rw [hmap] at ih
    exact .fire (by simpa using hf.map Prod.fst) ih

end

/-! ## Balance alone is not enough -/

/-- `a ⊸ b` then `b ⊸ a, c`, from the empty state: the pushes `b, a, c` and the pops `a, b, c`
(with `c` in the final state) balance, but no run exists: the first step needs an `a`. With
births, the first step would consume `a` born at `2`, after its own time `0`. -/
theorem balance_without_births_admits_cycle :
    let es : List (List Nat × List Nat) := [([0], [1]), ([1], [0, 2])]
    ((es.flatMap Prod.snd).Perm ((es.flatMap Prod.fst) ++ [2])) ∧ ¬ LRun [] es [2] := by
  refine ⟨by decide, fun h => ?_⟩
  cases h with
  | fire h _ => simpa using h.length_eq

end Dsig.Horn.Linear

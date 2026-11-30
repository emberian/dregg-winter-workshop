/-! # Positive Datalog with variables

The relation a `datalog` certificate proves: a fact is in the least model of a positive program
over an extensional database (EDB).

A fact is a relation number and exactly `width` natural arguments; an atom with fewer arguments
is padded with zeros. The parser gives every relation one declared arity, so padding identifies
no two well-typed facts. Variables are numbered; an environment assigns every variable a value,
and `Derives` quantifies over all environments, so a rule whose head variable is absent from the
body derives its head for every value of that variable (the parser rejects such rules).

`derives_iff_least_model` characterises `Derives` as membership in every EDB-containing set
closed under the rules. -/
namespace Dsig.Datalog.Positive

set_option autoImplicit false

inductive Term where
  | const (value : Nat)
  | var (index : Nat)
  deriving Repr, DecidableEq

structure Atom where
  rel : Nat
  args : List Term
  deriving Repr, DecidableEq

structure Rule where
  head : Atom
  body : List Atom
  deriving Repr, DecidableEq

structure Program where
  /-- Every fact carries exactly this many arguments. -/
  width : Nat
  rules : List Rule
  deriving Repr, DecidableEq

abbrev Fact := Nat × List Nat

def Term.eval (env : Nat → Nat) : Term → Nat
  | .const c => c
  | .var v => env v

/-- The `j`-th argument term of an atom, `0` past its arity. -/
def Atom.termAt (a : Atom) (j : Nat) : Term := a.args.getD j (.const 0)

def Atom.ground (width : Nat) (env : Nat → Nat) (a : Atom) : Fact :=
  (a.rel, (List.range width).map fun j => (a.termAt j).eval env)

/-- Finite derivation trees from the EDB. -/
inductive Derives (P : Program) (edb : List Fact) : Fact → Prop where
  | edb {f : Fact} : f ∈ edb → Derives P edb f
  | fire {r : Rule} (env : Nat → Nat) : r ∈ P.rules →
      (∀ a ∈ r.body, Derives P edb (a.ground P.width env)) →
      Derives P edb (r.head.ground P.width env)

/-- A set of facts closed under every ground instance of every rule. -/
def Closed (P : Program) (M : Fact → Prop) : Prop :=
  ∀ r ∈ P.rules, ∀ env : Nat → Nat,
    (∀ a ∈ r.body, M (a.ground P.width env)) → M (r.head.ground P.width env)

theorem derives_closed (P : Program) (edb : List Fact) : Closed P (Derives P edb) :=
  fun _ hr env hb => .fire env hr hb

/-- `Derives` is the least model: a fact is derivable iff it lies in every closed set that
contains the EDB. -/
theorem derives_iff_least_model (P : Program) (edb : List Fact) (f : Fact) :
    Derives P edb f ↔ ∀ M : Fact → Prop, (∀ g ∈ edb, M g) → Closed P M → M f := by
  constructor
  · intro h M hedb hcl
    induction h with
    | edb hg => exact hedb _ hg
    | fire env hr _ ih => exact hcl _ hr env ih
  · intro h
    exact h (Derives P edb) (fun _ hg => .edb hg) (derives_closed P edb)

end Dsig.Datalog.Positive

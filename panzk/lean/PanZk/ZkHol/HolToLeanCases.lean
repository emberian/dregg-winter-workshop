-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEmit

/-!
# `hol_to_lean_cases.txt`: sequents and what `trSeq` makes of them

`HolToLeanBridge.hol4Run_admits` is about the declaration of `trSeq baseKit (withBase A).val hyps concl`. The receiver
`panzk_zkvm::zolean::hol_to_lean` computes that expression with a translation of its own, `translate`, and nothing proves the two
equal. This file writes the cases on which its test compares them: every clause of `trTy`, `trConst`, `baseCn`, `Carriers.wit`,
`trTm` and `trSeq` is reached, at each of the types `types`, and each constant of the base also at types that are not its own,
where it is a constant like any other.

`name` lines say what `A` reads the other names as; the numbers are the constants of `Expr`. A `case` line has the hypotheses, `|-`,
the conclusion, `=>` and the expression, in the notation of `HolBaseEmit` (`f` for a free variable).
-/

namespace PanZk.ZkHol.HolToLeanCases

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.HolMeta.BaseTerms
open PanZk.ZkLean
open PanZk.ZkHol.HolToLean
open PanZk.ZkHol.HolBase
open PanZk.ZkHol.HolBaseEnv

set_option autoImplicit false

def num : HolType := .mk 0 (.op ⟨["num"]⟩ .undef [])
def list (a : HolType) : HolType := .mk 0 (.op ⟨["list", "list"]⟩ .undef [a])
def prod (a b : HolType) : HolType := .mk 0 (.op ⟨["pair", "prod"]⟩ .undef [a, b])

def types : List HolType :=
  [bo, tv "A", tv "B", num, list (tv "B"), prod num bo, prod bo num, ar (tv "A") (tv "B"), ar bo num,
    ar (ar num bo) (list bo), list (prod (ar bo bo) (tv "A")), prod (list num) (ar num (ar bo (tv "B")))]

/-! ## What the names stand for -/

/-- The type variables and operators: name, arguments, its constant and that of an element. -/
def tyNames : List (OTName × Nat × Nat × Nat) :=
  [(⟨["num"]⟩, 0, 120, 130), (⟨["list", "list"]⟩, 1, 121, 131), (⟨["pair", "prod"]⟩, 2, 122, 132)]
def tyVars : List (String × Nat × Nat) := [("A", 100, 110), ("B", 101, 111)]

/-- Constants and free variables: a name, a type, and its constant. The names of the base are here at types that are not the
base's, and `=` where it is no equality. -/
def baseAt : List (OTName × HolType) :=
  let b2 := fun a b c => ar a (ar b c)
  [(tName, num), (fName, ar bo bo), (notName, ar num bo), (notName, ar bo num), (impName, b2 bo bo num), (andName, b2 num bo bo),
    (orName, b2 bo num bo), (allName, ar (ar num bo) num), (allName, ar bo bo), (exName, ar (ar num num) bo),
    (HolBase.selName, ar (ar num bo) bo), (HolBase.selName, ar (ar num num) num), (⟨["="]⟩, b2 num bo bo), (⟨["="]⟩, b2 num num num),
    (⟨["="]⟩, ar num bo), (⟨["bool", "T"]⟩, bo)]
def consts : List (OTName × HolType × Nat) :=
  ((types ++ types.map fun t => ar t (ar bo t)).map (fun t => ((⟨["c"]⟩ : OTName), t)) ++ baseAt).zipIdx.map fun ((n, t), i) => (n, t, 200 + i)
def fvars : List (OTName × HolType × Nat) := types.zipIdx.map fun (t, i) => (⟨["c"]⟩, t, 300 + i)

private def find (l : List (OTName × HolType × Nat)) (n : OTName) (t : HolType) : Option Expr :=
  (l.find? fun (m, s, _) => m = n ∧ s = t).map fun (_, _, i) => .const i []

/-- A name that has no line reads as constant `0`, which `emit` refuses to write. -/
def carriers : Carriers where
  tv s := .const (((tyVars.find? (·.1 = s)).map (·.2.1)).getD 0) []
  tw s := .const (((tyVars.find? (·.1 = s)).map (·.2.2)).getD 0) []
  op n _ k := .const (((tyNames.find? fun x => x.1 = n ∧ x.2.1 = k).map (·.2.2.1)).getD 0) []
  ow n _ k := .const (((tyNames.find? fun x => x.1 = n ∧ x.2.1 = k).map (·.2.2.2)).getD 0) []
  cn n _ t := some ((find consts n t).getD (.const 0 []))
  fv n t := some ((find fvars n t).getD (.const 0 []))

/-! ## The cases -/

def eqAt (t : HolType) (x y : Term) : Term := ap (ap (cn ⟨["="]⟩ (ar t (ar t bo))) x (ar t bo)) y bo
def c (t : HolType) : Term := cn ⟨["c"]⟩ t
def v (t : HolType) : Term := fv ⟨["c"]⟩ t
def two (n : OTName) (x y : Term) : Term := ap (ap (cn n (ar bo (ar bo bo))) x (ar bo bo)) y bo

/-- At one type: constants, variables, equality, the quantifiers and choice, under one binder and under two. -/
def atType (t : HolType) : List (List Term × Term) :=
  let p := ar t bo
  let all := fun b => ap (cn allName (ar p bo)) (lm t b bo) bo
  let ex := fun b => ap (cn exName (ar p bo)) (lm t b bo) bo
  [([], eqAt t (c t) (v t)), ([], all (eqAt t (bv 0 t) (c t))), ([], ex (all (eqAt t (bv 0 t) (bv 1 t)))),
    ([], eqAt t (ap (cn HolBase.selName (ar p t)) (lm t (eqAt t (bv 0 t) (v t)) bo) t) (c t)),
    ([], eqAt (ar t (ar bo t)) (lm t (lm bo (bv 1 t) t) (ar bo t)) (c (ar t (ar bo t)))),
    ([], eqAt p (ap (cn ⟨["="]⟩ (ar t p)) (c t) p) (lm t (cn tName bo) bo))]

/-- Hypotheses keep their order, and each connective its place. -/
def rest : List (List Term × Term) :=
  let T := cn tName bo
  let F := cn fName bo
  let q := fun x => ap (cn notName (ar bo bo)) x bo
  [([T, F, c bo], v bo), ([c bo, F, T], v bo), ([v bo, v bo], two impName T F), ([q F], two andName (c bo) T),
    ([two orName T (c bo)], q (two impName (v bo) F)), ([two andName F T], two orName (two andName T F) (q (c bo)))] ++
  baseAt.map fun (n, t) => ([], eqAt t (cn n t) (cn n t))

def cases : List (List Term × Term) :=
  HolBase.axioms.map ([], ·) ++ types.flatMap atType ++ rest

/-! ## The text -/

def term : Term → List String
  | .mk _ (.fvar n t) => ["f", HolBaseEmit.name n] ++ HolBaseEmit.ty t
  | .mk _ (.app f x _) => "@" :: term f ++ term x
  | .mk _ (.abs t b _) => "\\" :: HolBaseEmit.ty t ++ term b
  | t => HolBaseEmit.term t

def caseLine (s : List Term × Term) : List String :=
  "case" :: (s.1.flatMap term ++ "|-" :: term s.2 ++ "=>" :: HolBaseEmit.expr (trSeq baseKit (withBase carriers).val s.1 s.2))

def lines : List (List String) :=
  (tyVars.map fun (s, t, w) => ["name", "v", s, toString t, toString w]) ++
  (tyNames.map fun (n, k, t, w) => ["name", "o", HolBaseEmit.name n, toString k, toString t, toString w]) ++
  (consts.map fun (n, t, i) => ["name", "c", toString i, HolBaseEmit.name n] ++ HolBaseEmit.ty t) ++
  (fvars.map fun (n, t, i) => ["name", "f", toString i, HolBaseEmit.name n] ++ HolBaseEmit.ty t) ++
  cases.map caseLine

def text : String := String.join (lines.map fun l => " ".intercalate l ++ "\n")

def emit (outDir : String) : IO Unit := do
  if lines.any (·.contains "?") || (cases.map caseLine).any (fun l => (l.zip l.tail).contains ("c", "0")) then
    throw (IO.userError "hol_to_lean_cases: a name without a constant")
  IO.FS.createDirAll outDir
  IO.FS.writeFile s!"{outDir}/hol_to_lean_cases.txt" text
  IO.println s!"HOLCASES {outDir}/hol_to_lean_cases.txt ({cases.length} cases)"

end PanZk.ZkHol.HolToLeanCases

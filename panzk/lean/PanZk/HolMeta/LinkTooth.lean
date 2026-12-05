import PanZk.HolMeta.BoolDefsTrue

/-!
Teeth for the verified link check.

`defC` records the definition `c := \x. x : bool -> bool`; `useC` uses `c`,
undefined there, at `bool`. Relabeling would give that `c` the definition,
at a type that is not an instance of the definition's, where the model of
definitions reads it as an arbitrary element. `linkValidate` refuses the
pair; the same check without the instance condition accepts it. The two
pair `defC` with itself as a control.
-/

namespace PanZk.HolMeta.LinkTooth

open PanZk.OpenTheory PanZk.HolMeta BaseTerms

def cName : OTName := ⟨["c"]⟩

/-- `\x. x : bool -> bool`. -/
def idB : Term := lm bo (bv 0 bo) (ar bo bo)

def cDef : Term := .mk 0 (.const cName (.def idB) (ar bo bo))

def mkReport (ths : List Thm) : Report :=
  { version := 6, commands := 0, stackSize := 0, termCount := 0, typeCount := 0, exports := ths }

/-- `|- c = \x. x`, recording the definition. -/
def defC : Report := mkReport
  [{ hyps := [], concl := semEqTerm cDef idB (ar bo bo), axioms := [], defs := [.cdef cName idB] }]

/-- `|- c = c` with `c : bool`, undefined. -/
def useC : Report := mkReport
  [{ hyps := [], concl := semEqTerm (cn cName bo) (cn cName bo) bo, axioms := [], defs := [] }]

def L : List (OTName × Term) := [(cName, forgetC (eraseTm idB))]

/-- `linkValidate` without the instance condition. -/
def linkValidateWeak (L : List (OTName × Term)) (rs : List Report) : Option (List Ax) :=
  if envOkB L && recordedB L rs then valArts L [] rs else none

#guard (linkValidate L [defC, useC]).isNone
#guard (linkValidateWeak L [defC, useC]).isSome
#guard (linkValidate L [defC]).isSome

end PanZk.HolMeta.LinkTooth

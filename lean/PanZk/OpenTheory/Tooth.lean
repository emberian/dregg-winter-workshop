import PanZk.OpenTheory.Check

/-!
Teeth for the article checker.

`badEqMp` is an `eqMp` whose equality is `T = T` and whose second theorem is
`F |- F`. The checker rejects it. `CheckOptions.weakEqMp` skips that
side-condition and derives `F |- T`, which is not the conclusion of either
premise. `openDef` is `defineConst` of a term with a free variable.
-/

namespace PanZk.OpenTheory

def example1 : String :=
  "nil\n\"T\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\n1\ndef\naxiom\nnil\n1\nremove\nthm\n"

def badEqMp : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\n\"T\"\nconst\n0\nref\nconstTerm\nrefl\n\"F\"\nconst\n0\nref\nconstTerm\nassume\neqMp\n\"F\"\nconst\n0\nref\nconstTerm\nnil\ncons\n\"T\"\nconst\n0\nref\nconstTerm\nthm\n"

def goodEqMp : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\n\"T\"\nconst\n0\nref\nconstTerm\nrefl\n\"T\"\nconst\n0\nref\nconstTerm\nassume\neqMp\n\"T\"\nconst\n0\nref\nconstTerm\nnil\ncons\n\"T\"\nconst\n0\nref\nconstTerm\nthm\n"

def openDef : String :=
  "\"c\"\n\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\ndefineConst\n"

def closedDef : String :=
  "\"c\"\n\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\n\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\nabsTerm\ndefineConst\n"

def okPp (text : String) (opt : CheckOptions := {}) : Option (List String) :=
  match checkText text opt with
  | .ok r => some (r.exports.map ppThm)
  | .error _ => none

def errHas (text frag : String) (opt : CheckOptions := {}) : Bool :=
  match checkText text opt with
  | .error e => (e.splitOn frag).length > 1
  | .ok _ => false

#guard okPp example1 == some ["|- T"]
#guard errHas badEqMp "not alpha-equivalent"
#guard okPp badEqMp { weakEqMp := true } == some ["F |- T"]
#guard okPp goodEqMp == some ["T |- T"]
#guard errHas openDef "not closed"
#guard okPp closedDef == some []

end PanZk.OpenTheory

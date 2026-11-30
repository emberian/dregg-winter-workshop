import PanZk.OpenTheory.Check

/-!
Teeth for the article checker.

`badEqMp` is an `eqMp` whose equality is `T = T` and whose second theorem is
`F |- F`. The checker rejects it. `CheckOptions.weakEqMp` skips that
side-condition and derives `F |- T`, which is not the conclusion of either
premise. `openDef` is `defineConst` of a term with a free variable.

`offInstance` defines `c` at `bool -> bool` and then uses it at `bool`. HOL4's
`mk_thy_const` refuses that, and so does `constTerm` now.
`CheckOptions.weakConstTerm` accepts it.

`selAtBool` uses HOL's choice constant `@` at `bool`, which is not an
instance of `(a -> bool) -> a`; `selAtChoice` uses it at
`(bool -> bool) -> bool`, which is. Choice is undefined in every article, and
`primPat` gives it its generic type anyway. `tAtArrow` uses `T` at
`bool -> bool` and `allAtBool` uses `!` at `bool`; both are rejected.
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

def badAbs : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"x\"\n0\nref\nvar\n1\ndef\npop\n1\nref\nvarTerm\n2\ndef\npop\n1\nref\n2\nref\nassume\n2\nref\nrefl\ndeductAntisym\nabsThm\n"

def fakeEq : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n\"->\"\ntypeOp\n1\nref\n0\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n\"->\"\ntypeOp\n2\nref\n0\nref\nnil\ncons\ncons\nopType\n3\ndef\npop\n\"->\"\ntypeOp\n1\nref\n3\nref\nnil\ncons\ncons\nopType\n4\ndef\npop\n\"->\"\ntypeOp\n0\nref\n2\nref\nnil\ncons\ncons\nopType\n5\ndef\npop\n\"f\"\n1\nref\nvar\nvarTerm\n10\ndef\npop\n\"g\"\n2\nref\nvar\nvarTerm\n11\ndef\npop\n\"a\"\n0\nref\nvar\nvarTerm\n12\ndef\npop\n\"k\"\n1\nref\nvar\nvarTerm\n13\ndef\npop\n\"=\"\nconst\n4\nref\nconstTerm\n10\nref\nappTerm\n11\nref\nappTerm\nassume\n\"=\"\nconst\n5\nref\nconstTerm\n12\nref\nappTerm\n13\nref\nappTerm\nassume\nappThm\n"

/-- `c` is defined as `\\x. x : bool -> bool`, then used at `bool`, which
is not an instance of its type. -/
def offInstance : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n\"c\"\n\"x\"\n0\nref\nvar\n2\ndef\n2\nref\nvarTerm\nabsTerm\ndefineConst\npop\n3\ndef\npop\n3\nref\n0\nref\nconstTerm\nrefl\n"

/-- The same definition used at its own type. -/
def onInstance : String :=
  "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n\"c\"\n\"x\"\n0\nref\nvar\n2\ndef\n2\nref\nvarTerm\nabsTerm\ndefineConst\npop\n3\ndef\npop\n3\nref\n1\nref\nconstTerm\nrefl\npop\n"

/-- `HOL4.min.@` at `bool`. -/
def selAtBool : String :=
  "\"HOL4.min.@\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\nrefl\n"

/-- `HOL4.min.@` at `(bool -> bool) -> bool`. -/
def selAtChoice : String :=
  "\"HOL4.min.@\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"->\"\ntypeOp\n1\ndef\npop\n1\nref\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n1\nref\n2\nref\n0\nref\nnil\ncons\ncons\nopType\nconstTerm\nrefl\n"

/-- `HOL4.bool.T` at `bool -> bool`. -/
def tAtArrow : String :=
  "\"HOL4.bool.T\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\nconstTerm\nrefl\n"

/-- `HOL4.bool.T` at `bool`. -/
def tAtBool : String :=
  "\"HOL4.bool.T\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\nrefl\n"

/-- `HOL4.bool.!` at `bool`. -/
def allAtBool : String :=
  "\"HOL4.bool.!\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\nrefl\n"

/-- The theorem on top of the stack after the article has run. -/
def topThm (text : String) (opt : CheckOptions := {}) : Option String :=
  match tokenize text with
  | .error _ => none
  | .ok toks =>
    match consumeVersion toks with
    | .error _ => none
    | .ok (version, toks) =>
      match EStateM.run (drive version toks) (Store.empty opt) with
      | .ok _ s =>
        match s.stack with
        | .thm th :: _ => some (ppThm th)
        | _ => none
      | .error _ _ => none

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
#guard errHas badAbs "free in a hypothesis"
#guard topThm badAbs { weakAbs := true } ==
  some "x |- ((= (\\x0. x0)) (\\x0. ((= x0) x0)))"
#guard errHas fakeEq "not an instance of the constant's type"
#guard errHas fakeEq "not at an equality type" { weakConstTerm := true }
#guard topThm fakeEq { weakConstTerm := true, weakEq := true } ==
  some "((= f) g), ((= a) k) |- ((= (f a)) (g k))"
#guard errHas offInstance "not an instance of the constant's type"
#guard topThm offInstance { weakConstTerm := true } == some "|- ((= c) c)"
#guard okPp onInstance == some []
#guard errHas openDef "not closed"
#guard okPp closedDef == some []

#guard errHas selAtBool "not an instance of the constant's type"
#guard (topThm selAtBool { weakConstTerm := true }).isSome
#guard (topThm selAtChoice).isSome

#guard errHas tAtArrow "not an instance of the constant's type"
#guard (topThm tAtBool).isSome
#guard errHas allAtBool "not an instance of the constant's type"
#guard (topThm allAtBool { weakConstTerm := true }).isSome

end PanZk.OpenTheory

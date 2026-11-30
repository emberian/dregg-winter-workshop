import PanZk.OpenTheory.Link
import PanZk.OpenTheory.Tooth

/-!
Teeth for the article linker.

`example1` exports `|- T` from the axiom `|- T`. Linked after itself, the
second copy's axiom is the first copy's export, so it is resolved. `axF`
exports `|- F` from the axiom `|- F`, which no earlier article exports; it
stays open, and only `LinkOptions.weakResolveAll` hides it. `defC` defines
`c` as `\x. x` and exports the definition; linked twice, the second
definition is the same one and is accepted, but `defCT`, which defines `c`
as `\x. T`, is rejected after it. `twoDefs` defines `c` twice, differently, in one article, and
`defEq` defines a constant named `=`; both are rejected. `importC` takes
`defC`'s theorem as an axiom about an undefined `c`, as an importing article
does, and linked after `defC` its axiom is resolved. Every rejection is let
through by `LinkOptions.weakAllowRedef`.
-/

namespace PanZk.OpenTheory.Link

open PanZk.OpenTheory

def axF : String :=
  "nil\n\"F\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\n1\ndef\naxiom\nnil\n1\nremove\nthm\n"

/-- `c := \x:bool. x`, exporting `|- c = (\x. x)`. -/
def defC : String :=
  String.intercalate "\n" [
    "\"bool\"", "typeOp", "nil", "opType", "0", "def", "pop",
    "\"->\"", "typeOp", "0", "ref", "0", "ref", "nil", "cons", "cons", "opType", "1", "def", "pop",
    "\"->\"", "typeOp", "1", "ref", "0", "ref", "nil", "cons", "cons", "opType", "2", "def", "pop",
    "\"->\"", "typeOp", "1", "ref", "2", "ref", "nil", "cons", "cons", "opType", "3", "def", "pop",
    "\"x\"", "0", "ref", "var", "4", "def", "pop",
    "4", "ref", "4", "ref", "varTerm", "absTerm", "5", "def", "pop",
    "\"c\"", "5", "ref", "defineConst", "6", "def", "pop", "7", "def", "pop",
    "6", "ref", "nil",
    "\"=\"", "const", "3", "ref", "constTerm", "7", "ref", "1", "ref", "constTerm", "appTerm",
    "5", "ref", "appTerm", "thm", ""]

/-- The prefix of `defC` that builds the types, `x` and `\x. x`. -/
def preamble : List String := [
    "\"bool\"", "typeOp", "nil", "opType", "0", "def", "pop",
    "\"->\"", "typeOp", "0", "ref", "0", "ref", "nil", "cons", "cons", "opType", "1", "def", "pop",
    "\"->\"", "typeOp", "1", "ref", "0", "ref", "nil", "cons", "cons", "opType", "2", "def", "pop",
    "\"->\"", "typeOp", "1", "ref", "2", "ref", "nil", "cons", "cons", "opType", "3", "def", "pop",
    "\"x\"", "0", "ref", "var", "4", "def", "pop",
    "4", "ref", "4", "ref", "varTerm", "absTerm", "5", "def", "pop"]

/-- `|- c = (\x. x)` taken as an axiom, with `c` undefined: what an article
importing `defC` records. -/
def importC : String :=
  String.intercalate "\n" (preamble ++ [
    "nil", "\"=\"", "const", "3", "ref", "constTerm", "\"c\"", "const", "1", "ref", "constTerm",
    "appTerm", "5", "ref", "appTerm", "6", "def", "axiom",
    "nil", "6", "ref", "thm", ""])

/-- `defC`, then a second `c := \x. T` in the same article; both definitions
are exported. -/
def twoDefs : String :=
  String.intercalate "\n" (preamble ++ [
    "\"c\"", "5", "ref", "defineConst", "6", "def", "pop", "7", "def", "pop",
    "6", "ref", "nil",
    "\"=\"", "const", "3", "ref", "constTerm", "7", "ref", "1", "ref", "constTerm", "appTerm",
    "5", "ref", "appTerm", "thm",
    "4", "ref", "\"T\"", "const", "0", "ref", "constTerm", "absTerm", "10", "def", "pop",
    "\"c\"", "10", "ref", "defineConst", "8", "def", "pop", "9", "def", "pop",
    "8", "ref", "nil",
    "\"=\"", "const", "3", "ref", "constTerm", "9", "ref", "1", "ref", "constTerm", "appTerm",
    "10", "ref", "appTerm", "thm", ""])

/-- A constant named `=` defined as `\x. x`, with its definition exported. -/
def defEq : String :=
  String.intercalate "\n" (preamble ++ [
    "\"=\"", "5", "ref", "defineConst", "6", "def", "pop", "7", "def", "pop",
    "6", "ref", "nil",
    "\"=\"", "const", "3", "ref", "constTerm", "7", "ref", "1", "ref", "constTerm", "appTerm",
    "5", "ref", "appTerm", "thm", ""])

/-- `c := \x. T` on its own, exporting its definition. -/
def defCT : String :=
  String.intercalate "\n" (preamble ++ [
    "4", "ref", "\"T\"", "const", "0", "ref", "constTerm", "absTerm", "10", "def", "pop",
    "\"c\"", "10", "ref", "defineConst", "8", "def", "pop", "9", "def", "pop",
    "8", "ref", "nil",
    "\"=\"", "const", "3", "ref", "constTerm", "9", "ref", "1", "ref", "constTerm", "appTerm",
    "10", "ref", "appTerm", "thm", ""])

def summary (r : Except String (List ArticleLink)) : Option (List (Nat × Nat × Nat)) :=
  match r with
  | .ok ls => some (ls.map fun a => (a.exports, a.axioms, a.open_.length))
  | .error _ => none

def failsWith (r : Except String (List ArticleLink)) (frag : String) : Bool :=
  match r with
  | .error e => (e.splitOn frag).length > 1
  | .ok _ => false

#guard okPp defC == some ["|- ((= c) (\\x0. x0))"]
#guard summary (linkTexts [("a", example1), ("b", example1)]) == some [(1, 1, 1), (1, 1, 0)]
#guard summary (linkTexts [("a", example1), ("f", axF)]) == some [(1, 1, 1), (1, 1, 1)]
#guard summary (linkTexts [("a", example1), ("f", axF)] { weakResolveAll := true }) ==
  some [(1, 1, 0), (1, 1, 0)]
#guard summary (linkTexts [("c", defC)]) == some [(1, 0, 0)]
-- the same definition in a later article is the same constant
#guard summary (linkTexts [("c", defC), ("c2", defC)]) == some [(1, 0, 0), (1, 0, 0)]
-- a different one is not
#guard (okPp defCT).map List.length == some 1
#guard failsWith (linkTexts [("c", defC), ("ct", defCT)])
  "constant c is already defined differently by c"
#guard summary (linkTexts [("c", defC), ("ct", defCT)] { weakAllowRedef := true }) ==
  some [(1, 0, 0), (1, 0, 0)]
#guard summary (linkTexts [("c", defC), ("c2", defC)] { weakAllowRedef := true }) ==
  some [(1, 0, 0), (1, 0, 0)]

-- an imported constant is matched against its ancestor's definition
#guard okPp importC == some ["|- ((= c) (\\x0. x0))"]
#guard summary (linkTexts [("c", defC), ("i", importC)]) == some [(1, 0, 0), (1, 1, 0)]
#guard summary (linkTexts [("i", importC)]) == some [(1, 1, 1)]
-- one name, two definitions, in one article
#guard (okPp twoDefs).map List.length == some 2
#guard failsWith (linkTexts [("t", twoDefs)]) "constant c has two different definitions"
#guard summary (linkTexts [("t", twoDefs)] { weakAllowRedef := true }) == some [(2, 0, 0)]
-- the primitive equality cannot be defined
#guard (okPp defEq).map List.length == some 1
#guard failsWith (linkTexts [("e", defEq)]) "defines the primitive constant ="
#guard summary (linkTexts [("e", defEq)] { weakAllowRedef := true }) == some [(1, 0, 0)]

end PanZk.OpenTheory.Link

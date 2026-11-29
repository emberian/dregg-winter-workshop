import PanZk.OpenTheory.Link
import PanZk.OpenTheory.Tooth

/-!
Teeth for the article linker.

`example1` exports `|- T` from the axiom `|- T`. Linked after itself, the
second copy's axiom is the first copy's export, so it is resolved. `axF`
exports `|- F` from the axiom `|- F`, which no earlier article exports; it
stays open, and only `LinkOptions.weakResolveAll` hides it. `defC` defines
`c` as `\x. x` and exports the definition; linking it twice is a
redefinition, which only `LinkOptions.weakAllowRedef` lets through.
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
#guard failsWith (linkTexts [("c", defC), ("c2", defC)]) "constant c is already defined by c"
#guard summary (linkTexts [("c", defC), ("c2", defC)] { weakAllowRedef := true }) ==
  some [(1, 0, 0), (1, 0, 0)]

end PanZk.OpenTheory.Link

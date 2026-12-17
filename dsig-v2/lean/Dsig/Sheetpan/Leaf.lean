import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.Leaf`: what a cycle's leaf key fixes besides its work

A cycle's Base key proves a leaf: no child, kind zero, size zero and the
neutral line carry. `Dsig.Sheetpan.Work.Base.template` fixes the work part
(the registered start and the empty digest); this template fixes the rest,
over two piece-local segments, `0` the counter segment and `1` the line
segment (`cycle::base_bind` installs it at `[counter, line]`):

* the counter segment's kind word and its five size words are zero;
* the first `width` extension slots of the line segment (eight words each)
  are zero;
* the statement publishes, from position `p0`, the kind word, the seven
  words of the Step key digest held in the counter segment (with `tree`,
  then the seven words of each Join key digest), the five size words, and
  the first five words of each of the `width` line slots.

Parameter words: `0` the counter segment's word variables (one lane), `1`
the kind word, `2` the first size word, `3` the line segment's lane
variables (one word to a lane), `4` width, `5` p0, `6` tree (0 or 1), `7`
the Join key digest's first word, `8` the shared Join key digest's first
word. `Dsig.Sheetpan.LeafSound.leaf_holds` states what a satisfying table
publishes.
-/

namespace Dsig.Sheetpan.Leaf

open Dsig.Sheetpan Dsig.Sheetpan.Gen

set_option autoImplicit false

def P (i : Nat) : Ex := .param (.lit i)

def counterVars : Ex := P 0
def kind : Ex := P 1
def size : Ex := P 2
def lineVars : Ex := P 3
def width : Ex := P 4
def p0 : Ex := P 5
def tree : Ex := P 6
def joinDigest : Ex := P 7
def sharedDigest : Ex := P 8

/-- The statement position of the first size word. -/
def sizeAt : Ex := p0 + 8 + 14 * tree
/-- The statement position of the first carry word. -/
def carryAt : Ex := sizeAt + 5

/-- `word = 0` on lane 0. -/
def zero (word : Ex) : TWRow := { start := 0, count := 1, c := { terms := .one { word } } }

def counterT : TWRegion :=
  { seg := 0, laneVars := 0, wordVars := counterVars,
    rows := .app (.one (zero kind)) (.range 5 (.one (zero (size + .var 0)))) }

/-- Word 0 of each of the first `8 width` one-word lanes. -/
def lineT : TWRegion :=
  { seg := 1, laneVars := lineVars, wordVars := 0,
    rows := .one { start := 0, count := 8 * width, c := { terms := .one { word := 0 } } } }

def counterPublishT : TPublish :=
  { seg := 0,
    pairs := .app (.app (.app (.one (p0, kind)) (.range 7 (.one (p0 + 1 + .var 0, .var 0))))
               (.when tree (.app (.range 7 (.one (p0 + 8 + .var 0, joinDigest + .var 0)))
                                 (.range 7 (.one (p0 + 15 + .var 0, sharedDigest + .var 0))))))
             (.range 5 (.one (sizeAt + .var 0, size + .var 0))) }

def linePublishT : TPublish :=
  { seg := 1,
    pairs := .range width (.range 5 (.one (carryAt + 5 * .var 1 + .var 0, 8 * .var 1 + .var 0))) }

def template : Tmpl :=
  .app (.app (.one (.word counterT)) (.one (.word lineT)))
    (.app (.one (.publish counterPublishT)) (.one (.publish linePublishT)))

end Dsig.Sheetpan.Leaf

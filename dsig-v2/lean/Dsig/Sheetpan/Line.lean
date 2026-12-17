import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Line`: one line fold of a cycle key, and how a child is bound to it

A cycle key carries one claim per receipt and folds the claim a child
carries with the fresh claim of the child's verification along an affine
line (`PanZk.Zkvm.LineFold`). The fold lives in a line segment of
`2 ^ laneVars` lanes of one extension slot each (eight words, five limbs):

* lanes `old + j`, `fresh + j` and `out + j`, `j < n`: the carried claim,
  the fresh claim and the folded claim, each a point followed by the
  projection challenge `b` and the answer `s` (`n` fields in all);
* lanes `quot + i`, `i < q`: the quotient's coefficients, low first;
* lane `chal` the fold challenge `t`, `corr` the proposed correction,
  `weight` the proposed weight, `line` the interpolated answer, and lanes
  `horner + i` the Horner accumulators of the quotient at `t`.

`template` is the six rows of one fold (`line_gate.rs` installs it at
`[n, q]`, piece-local segment `0` the line segment):

    b_fresh * correction = s_fresh + weight
    t (old_j + fresh_j) = old_j + out_j           for j < n - 1
    t (old_s + fresh_s) = old_s + line
    h_q = 0
    t h_(i+1) = h_i + q_i                         for i < q
    (t + t^2) h_0 = out_s + line

`bind` ties a child slot to the fold (`cycle::prepare`, piece-local
segments `0` the child's main segment, `1` the counter segment, `2` the
line segment): the child's kind, carried digests and size, read from its
pins, are the gate's words; its carried claim is the old claim; the fresh
point's first coordinates are the child verifier's query slots, three
Frobenius ladders of the tapped coordinates follow at `taps`, each as long
as the registration's parameters say (`Bind.sq`), and the coordinates from
the last queried one up to `taps` are zero; each selector coordinate is the gate's selector
word with four zero limbs. `answers` ties the two proposed answers to the
child verifier's static correction and weight (piece-local `0` the pin
segment, `1` the claims segment, `2` the line segment). `Merge` ties a
merge fold of a Join to the two claims it folds: the folded claims of
piece-local segments `0` (child 0's line or the previous merge's) and `1`
(the next child's line) are the old and fresh claims of segment `2`, the
merge's line (`cycle::publish`). `publish` is the
head and carry of a Step or Join statement (`cycle::publish`, piece-local
`0` the counter segment, `1` the line segment): its kind, carried
digests and size from the counter segment, its carry from the folded
claim. `Fixed` is what a key fixes in its counter segment besides its
gate's rows (`cycle_key::build`, piece-local `0` the counter segment): the
gate's Base digest words are the registered Base digest, and every word
past the gate's is zero.

`Dsig.Sheetpan.LineSound` states what a table satisfying each holds.
-/

namespace Dsig.Sheetpan.Line

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Gates (ofList)

set_option autoImplicit false

/-! ## Geometry of the line segment -/

/-- Variables of a line segment. -/
def vars : Nat := 20
/-- One extension slot per lane. -/
def laneVars : Nat := vars - 9
/-- The widest claim a fold takes, and the longest quotient. -/
def cap : Nat := 256
def old : Nat := 0
def fresh : Nat := cap
def out : Nat := 2 * cap
def quot : Nat := 3 * cap
def chal : Nat := 4 * cap
def corr : Nat := chal + 1
def weight : Nat := chal + 2
def line : Nat := chal + 3
def horner : Nat := chal + 4

#guard horner + cap ≤ 2 ^ laneVars

def P (i : Nat) : Ex := .param (.lit i)

/-- Slot 0 of the row's own lane. -/
def me : TTerm := { slot := 0 }
/-- Slot 0 of lane `e`, after `k` squarings. -/
def fx (e : Ex) (k : Ex := 0) : TTerm := { slot := 0, frob := k, lane := .fixed e }
/-- Slot 0 of lane `l + pos - neg`. -/
def sh (pos neg : Nat) : TTerm := { slot := 0, lane := .shift (.lit pos) (.lit neg) }
/-- A form from terms, in canonical order. -/
def L (ts : List TTerm) : TLin := { terms := ts, sort := true }

/-! ## The fold -/

/-- The width `n` of the claims (point, `b`, `s`). -/
def n : Ex := P 0
/-- The number `q` of quotient coefficients. -/
def q : Ex := P 1

def rows : List TRow :=
  [{ start := .lit fresh + n - 1, count := 1, a := L [fx (.lit fresh + n - 2)], b := L [fx (.lit corr)],
     c := L [me, fx (.lit weight)] },
   { start := 0, count := n - 1, a := L [fx (.lit chal)], b := L [me, sh cap 0], c := L [me, sh (2 * cap) 0] },
   { start := n - 1, count := 1, a := L [fx (.lit chal)], b := L [me, sh cap 0], c := L [me, fx (.lit line)] },
   { start := .lit horner + q, count := 1, c := L [me] },
   { start := .lit horner, count := q, a := L [fx (.lit chal)], b := L [sh 1 0], c := L [me, sh quot horner] },
   { start := .lit out + n - 1, count := 1, a := L [fx (.lit chal), fx (.lit chal) 1], b := L [fx (.lit horner)],
     c := L [me, fx (.lit line)] }]

def region : TRegion := { seg := 0, laneVars := .lit laneVars, slotVars := 0, rows := ofList rows }

def template : Tmpl := .one (.region region)

/-! ## Binding a child -/

namespace Bind

def pinWord : Ex := P 0
/-- The statement position of the child's kind word. -/
def base : Ex := P 1
/-- Statement words from the kind word to the carried claim. -/
def head : Ex := P 2
/-- Fields of a carried claim. -/
def width : Ex := P 3
/-- 1 in a tree registration: two selectors, three carried digests. -/
def tree : Ex := P 4
/-- Counter words of the child's slot: kind, first size word, selectors. -/
def kindSlot : Ex := P 5
def oldSlot : Ex := P 6
def loSlot : Ex := P 7
def hiSlot : Ex := P 8
/-- The selector coordinates of the fresh point. -/
def lo : Ex := P 9
def hi : Ex := P 10
/-- Counter words of the carried Step, Join and Shared digests. -/
def stepWord : Ex := P 11
def joinWord : Ex := P 12
def sharedWord : Ex := P 13
/-- The first ladder coordinate, and the three tapped coordinates. -/
def taps : Ex := P 14
def tap (i : Nat) : Ex := P (15 + i)
/-- Coordinates the child verifier queries, and the main slot of each. -/
def qlen : Ex := P 18
/-- Squarings ladder `i` holds after its tapped coordinate: the scale's,
    the transcript's and the squeeze's, each one less than the binary powers
    the registration's fresh point carries of that coordinate. -/
def sq (i : Nat) : Ex := P (19 + i)
def slot (j : Ex) : Ex := .param (.lit 22 + j)

/-- `pinAt`: the main word of child statement word `i`. -/
def pin (i : Ex) : Ex := pinWord + i / 5 * 8 + i % 5

/-- The first coordinate of ladder `i`: the ladders follow one another from `taps`. -/
def first : Nat → Ex
  | 0 => taps
  | i + 1 => first i + sq i

/-- Fresh coordinate `first i + k` is tapped coordinate `i` after `k + 1` squarings. -/
def square (i : Nat) : TRow :=
  { start := .lit fresh + first i + .var 0, count := 1, c := L [me, fx (.lit fresh + tap i) (.var 0 + 1)] }

def ladder (i : Nat) : Many TRow := .range (sq i) (.one (square i))

/-- Coordinates from the last queried one to the ladders are zero. -/
def zeros : TRow := { start := .lit fresh + qlen, count := taps - qlen, c := L [me] }

/-- The ladders, then zero coordinates from the last queried one to the ladders. -/
def ladderRegion : TRegion :=
  { seg := 2, laneVars := .lit laneVars, slotVars := 0, tailEnd := some 0,
    rows := .app (.app (ladder 0) (ladder 1))
      (.app (ladder 2)
        (.when (.lt qlen taps) (.one zeros))) }

/-- Limbs one to four of each selector coordinate are zero. -/
def limb : TWRow := { start := .lit fresh + lo, count := 1 + tree, c := { terms := .one { word := .var 0 + 1 } } }

def flag : TWRegion := { seg := 2, laneVars := .lit laneVars, wordVars := 3, rows := .range 4 (.one limb) }

/-- Limb zero of each selector coordinate is the gate's selector word. -/
def selectors : TLink :=
  { srcSeg := 1, dstSeg := 2, copy := false,
    pairs := .app (.one (loSlot, (.lit fresh + lo) * 8)) (.when tree (.one (hiSlot, (.lit fresh + hi) * 8))) }

/-- The child's kind, carried digests and size into the gate. -/
def counter : TLink :=
  { srcSeg := 0, dstSeg := 1, copy := false,
    pairs := .app (.app (.one (pin base, kindSlot)) (.range 7 (.one (pin (base + 1 + .var 0), stepWord + .var 0))))
      (.app (.when tree (.app (.range 7 (.one (pin (base + 8 + .var 0), joinWord + .var 0)))
                              (.range 7 (.one (pin (base + 15 + .var 0), sharedWord + .var 0)))))
        (.range 5 (.one (pin (base + head - 5 + .var 0), oldSlot + .var 0)))) }

/-- Pairs into the line segment: first the carried claim's `5 width`
    words, then the `5 qlen` words of the queried coordinates. -/
def carried : Ex := 5 * width
def count : Ex := carried + 5 * qlen

/-- Source and destination of pair `m` of the main-to-line pairs. -/
def src (m : Ex) : Ex := .ite (.lt m carried) (pin (base + head + m)) (8 * slot ((m - carried) / 5) + (m - carried) % 5)
def dst (m : Ex) : Ex :=
  .ite (.lt m carried) (8 * (m / 5) + m % 5) (.lit (8 * fresh) + 8 * ((m - carried) / 5) + (m - carried) % 5)

/-- The main-to-line pairs in links of at most 240 pairs (`cycle::copy`). -/
def chunk : Nat := 240

/-- Pair `chunk k + i` of link `k`. -/
def piece : TLink :=
  { srcSeg := 0, dstSeg := 2, copy := false,
    pairs := .range (.min (.lit chunk) (count - .lit chunk * .var 0))
      (.one (src (.lit chunk * .var 1 + .var 0), dst (.lit chunk * .var 1 + .var 0))) }

def toLine : Many TItem := .range ((count + .lit (chunk - 1)) / .lit chunk) (.one (.link piece))

def template : Tmpl :=
  .app (.app (.one (.region ladderRegion)) (.one (.word flag)))
    (.app (.app (.one (.link selectors)) (.one (.link counter))) toLine)

end Bind

namespace Answers

/-- The child verifier's static correction (pin segment) and weight (claims segment). -/
def staticWord : Ex := P 0
def weightWord : Ex := P 1

def correction : TLink :=
  { srcSeg := 0, dstSeg := 2, copy := false, pairs := .range 5 (.one (staticWord + .var 0, .lit (8 * corr) + .var 0)) }

def weighted : TLink :=
  { srcSeg := 1, dstSeg := 2, copy := false, pairs := .range 5 (.one (weightWord + .var 0, .lit (8 * weight) + .var 0)) }

def template : Tmpl := .app (.one (.link correction)) (.one (.link weighted))

end Answers

namespace Fixed

/-- Word variables of the counter segment (one lane). -/
def wordVars : Ex := P 0
/-- The gate's first Base digest word. -/
def baseWord : Ex := P 1
/-- The gate's words: every word from here on is unused. -/
def words : Ex := P 2
/-- Word `m` of the registered Base digest. -/
def digest (m : Ex) : Ex := .param (3 + m)

/-- Base digest word `m` is the registered one. -/
def fixed : TWRow := { start := 0, count := 1, c := { terms := .one { word := baseWord + .var 0 }, const := digest (.var 0) } }

/-- A word past the gate's is zero. -/
def unused : TWRow := { start := 0, count := 1, c := { terms := .one { word := words + .var 0 } } }

def region : TWRegion :=
  { seg := 0, laneVars := 0, wordVars := wordVars,
    rows := .app (.range 7 (.one fixed)) (.range (.shl 1 wordVars - words) (.one unused)) }

def template : Tmpl := .one (.word region)

end Fixed

namespace Merge

/-- The fields of the claims a Join merges. -/
def width : Ex := P 0

/-- Words of `width` lanes, five limbs each. -/
def count : Ex := 5 * width

/-- Word of limb `m % 5` of lane `base + m / 5`. -/
def limb (base : Nat) (m : Ex) : Ex := .lit (8 * base) + 8 * (m / 5) + m % 5

/-- Pair `chunk k + i` of link `k` from the folded claim of piece-local
    segment `src` into lanes `dst` of segment `2`. -/
def piece (src dst : Nat) : TLink :=
  { srcSeg := .lit src, dstSeg := 2, copy := false,
    pairs := .range (.min (.lit Bind.chunk) (count - .lit Bind.chunk * .var 0))
      (.one (limb out (.lit Bind.chunk * .var 1 + .var 0), limb dst (.lit Bind.chunk * .var 1 + .var 0))) }

def links (src dst : Nat) : Many TItem :=
  .range ((count + .lit (Bind.chunk - 1)) / .lit Bind.chunk) (.one (.link (piece src dst)))

/-- The folded claim of segment `0` is the merge's old claim, that of
    segment `1` its fresh claim. -/
def template : Tmpl := .app (links 0 old) (links 1 fresh)

end Merge

namespace Publish

/-- The statement position of the kind word, the gate's kind and first new
    size word, the statement words from the kind word to the carry, and the
    carry's fields. -/
def p0 : Ex := P 0
def kindWord : Ex := P 1
def newWord : Ex := P 2
def head : Ex := P 3
def width : Ex := P 4
/-- 1 in a tree registration: three carried digests. -/
def tree : Ex := P 5
/-- Counter words of the carried Step, Join and Shared digests. -/
def stepWord : Ex := P 6
def joinWord : Ex := P 7
def sharedWord : Ex := P 8

def counterT : TPublish :=
  { seg := 0, pairs := .app (.one (p0, kindWord)) (.range 5 (.one (p0 + head - 5 + .var 0, newWord + .var 0))) }

def lineT : TPublish :=
  { seg := 1, pairs := .range width (.range 5 (.one (p0 + head + 5 * .var 1 + .var 0, .lit (8 * out) + 8 * .var 1 + .var 0))) }

/-- The carried digests, from the counter words the gate selects among. -/
def digestT : TPublish :=
  { seg := 0,
    pairs := .app (.range 7 (.one (p0 + 1 + .var 0, stepWord + .var 0)))
      (.when tree (.app (.range 7 (.one (p0 + 8 + .var 0, joinWord + .var 0)))
        (.range 7 (.one (p0 + 15 + .var 0, sharedWord + .var 0))))) }

def template : Tmpl := .app (.one (.publish counterT)) (.app (.one (.publish lineT)) (.one (.publish digestT)))

end Publish

end Dsig.Sheetpan.Line

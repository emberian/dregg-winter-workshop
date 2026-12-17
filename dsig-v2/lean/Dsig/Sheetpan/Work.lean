import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Work`: the work segment of a cycle key

A cycle registers one word program `c` (the rows of a Lean-emitted
`WPRG`) with ports: which trace words hold the state it starts from, the
state it ends in, the words it publishes, words fixed to constants, and
hash ports whose output words are a Keccak sponge of their input words.
`dsig-sheetpan/src/transition/prefix/work.rs` installs one of these two
templates at registration; it has no rows of its own.

`Work.template` is a Step key, or with `join` a Join key. Lane `l` of the
work segment (`2 ^ wordVars` words) is the trace of application `l` of
`copies` consecutive applications:

* every program row and fixed word holds in every lane, the words from
  `words` (four digest words, then the statement's padding) are zero in
  lane 0, and each state-in word of lane `l + 1` is the state-out word of
  lane `l`;
* the state-in words of lane 0 are the children's state, read from their
  pins (a Join's left child's state, then its right child's);
* the rolling digest is a chain of Keccak instances in the tree segment:
  `blocks` columns of `copies` instances below the first instance `base`
  of the rest of the key, column-major (block `j` of application `c` is
  instance `first + j * copies + c`). Each block absorbs sixteen message
  words after the four carried digest words, under domain byte `0x1f`
  (`0x1e` for a Join) and the final rate bit at word 20; the message is a
  Join's right digest, then the published words, then the new state. The
  first block of application 0 carries the (left) child's digest; the
  first block of application `c + 1` carries the last block of `c`;
* each hash port of each lane is one Keccak instance above the digest's,
  its input words linked from the lane, its padding constant and its
  output words linked back;
* the statement publishes the last lane's state and words, zero padding,
  and the last digest.

`Work.Base.template` is the Base key: the first state is a registered
constant or the anchor tip from the child's pins, and the published words,
padding and digest are zero.

The parameters are `Reg.params`: a header and a directory of word lists
(`encode`), with every program row as two lists per form, the term words
and their `ShiftOp::pack` codes. `Dsig.Sheetpan.WorkSound` states what a
table satisfying the template holds.
-/

namespace Dsig.Sheetpan.Work

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Gates (eqE manyDepth)

set_option autoImplicit false

/-! ## Parameter words -/

/-- Directory entries of lists `ls` stored from `start`: where each list
    starts and its length. -/
def starts (start : Nat) : List (List Nat) → List Nat
  | [] => []
  | l :: ls => start :: l.length :: starts (start + l.length) ls

/-- `hdr`, then for list `i` its start and its length at parameter words
    `hdr.length + 2 i` and the next, then the lists. -/
def encode (hdr : List Nat) (ls : List (List Nat)) : List Nat :=
  hdr ++ starts (hdr.length + 2 * ls.length) ls ++ ls.flatten

/-- Header word `i`. -/
def hd (i : Nat) : Ex := .param (.lit i)

/-- The length of list `i` after a header of `h` words. -/
def len (h : Nat) (i : Ex) : Ex := .param (.lit h + 2 * i + 1)

/-- Word `j` of list `i` after a header of `h` words. -/
def el (h : Nat) (i j : Ex) : Ex := .param (.param (.lit h + 2 * i) + j)

/-- The pin position of statement word `i` (`standard_unified::compact_pin_word`). -/
def compact (pinWord i : Ex) : Ex := pinWord + i / 5 * 8 + i % 5

/-- `st` unless at most one position is linked (`work.rs` `link_each`). -/
def strideIf (count st : Ex) : Ex := .ite (.lt 1 count) st 0

/-- One form `const ⊕ Σ op(word)` of a program row: its constant and its
    terms `(word, ShiftOp::pack)`. -/
structure Form where
  const : Nat
  terms : List (Nat × Nat)

structure Row where
  a : Form
  b : Form
  c : Form

/-- What a Step or Join registration fixes. `pos` is the first work word in
    the children's statements and in the new one, `base` the first Keccak
    instance of the tree segment above this key's, `instances` the tree
    segment's instances, `pinWord` the first pin word of a child's main
    segment, `words` the program's trace length and `pad` the statement
    words after the published ones that are fixed to zero. -/
structure Reg where
  copies : Nat
  wordVars : Nat
  laneVars : Nat
  join : Bool
  pos : Nat
  base : Nat
  instances : Nat
  treeLaneVars : Nat
  pinWord : Nat
  words : Nat
  pad : Nat
  stateIn : List Nat
  stateOut : List Nat
  pub : List Nat
  fixed : List (Nat × Nat)
  hashes : List (List Nat × List Nat)
  rows : List Row

def Reg.header (r : Reg) : List Nat :=
  [r.copies, r.wordVars, r.laneVars, if r.join then 1 else 0, r.pos, r.base, r.instances,
    r.treeLaneVars, r.pinWord, r.words, r.pad, r.hashes.length, r.rows.length]

def Form.lists (f : Form) : List (List Nat) := [f.terms.map (·.1), f.terms.map (·.2)]

/-- Lists 0 to 5: state-in, state-out, published words, fixed words, their
    values, the three constants of each row. Then each hash port's input
    and output words, then the six term lists of each row. -/
def Reg.lists (r : Reg) : List (List Nat) :=
  [r.stateIn, r.stateOut, r.pub, r.fixed.map (·.1), r.fixed.map (·.2),
    r.rows.flatMap fun x => [x.a.const, x.b.const, x.c.const]] ++
  r.hashes.flatMap (fun h => [h.1, h.2]) ++
  r.rows.flatMap fun x => x.a.lists ++ x.b.lists ++ x.c.lists

def Reg.params (r : Reg) : List Nat := encode r.header r.lists

namespace Reg
variable (r : Reg)

/-- The layout numbers the template computes from the parameters. -/
def s : Nat := r.stateOut.length
def own : Nat := r.pub.length
def lead : Nat := if r.join then 4 else 0
def mlen : Nat := r.lead + r.own + r.s
def blocks : Nat := (r.mlen + 15) / 16
def first : Nat := r.base - r.copies * (r.blocks + r.hashes.length)
def hash0 : Nat := r.first + r.blocks * r.copies
def pinned : Nat := r.pos + r.s + r.own + r.pad
def dom : Nat := 0x1f - (if r.join then 1 else 0)

end Reg

/-! ## The Step and Join template -/

def H : Nat := 13

def copies : Ex := hd 0
def wordVars : Ex := hd 1
def laneVars : Ex := hd 2
def join : Ex := hd 3
def pos : Ex := hd 4
def base : Ex := hd 5
def instances : Ex := hd 6
def treeLaneVars : Ex := hd 7
def pinWord : Ex := hd 8
def words : Ex := hd 9
def pad : Ex := hd 10
def hashes : Ex := hd 11
def rows : Ex := hd 12

def stateIn (j : Ex) : Ex := el H 0 j
def stateOut (j : Ex) : Ex := el H 1 j
def pub (j : Ex) : Ex := el H 2 j
def fixedWord (j : Ex) : Ex := el H 3 j
def fixedValue (j : Ex) : Ex := el H 4 j
def rowConst (r : Ex) (side : Nat) : Ex := el H 5 (3 * r + .lit side)
def hashIn (q j : Ex) : Ex := el H (6 + 2 * q) j
def hashInLen (q : Ex) : Ex := len H (6 + 2 * q)
def hashOut (q j : Ex) : Ex := el H (7 + 2 * q) j
def hashOutLen (q : Ex) : Ex := len H (7 + 2 * q)
/-- The term-word list of form `side` of row `r`; the next list holds the shifts. -/
def termList (r : Ex) (side : Nat) : Ex := 6 + 2 * hashes + 6 * r + .lit (2 * side)

def state : Ex := len H 1
def pubWords : Ex := len H 2
def fixedCount : Ex := len H 3
/-- Message words before the published ones: a Join's right digest. -/
def lead : Ex := 4 * join
def message : Ex := lead + pubWords + state
def blocks : Ex := (message + 15) / 16
def first : Ex := base - copies * (blocks + hashes)
def hash0 : Ex := first + blocks * copies
def full : Ex := message / 16
def rem : Ex := message % 16
def domain : Ex := 0x1f - join
/-- The statement word where a child's digest starts. -/
def pinned : Ex := pos + state + pubWords + pad
def input (i : Ex) : Ex := i * 32
def output (i : Ex) : Ex := (instances + i) * 32
/-- Message word `t ≥ lead`: a published word, then the new state. -/
def msgWord (t : Ex) : Ex :=
  .ite (.lt (t - lead) pubWords) (pub (t - lead)) (stateOut (t - lead - pubWords))
def inMessage (t : Ex) : Ex := .ite (.lt t lead) 0 (.lt t message)
/-- Input word `i` of a digest block with `n` message words. -/
def padConst (n i : Ex) : Ex := .ite (eqE i (4 + n)) domain 0 + .ite (eqE i 20) (.lit (2 ^ 63)) 0
/-- Input word `i` of a hash port (`HashPort::padded`). -/
def portConst (i : Ex) : Ex := .ite (eqE i 8) 0x1f (.ite (eqE i 16) (.lit (2 ^ 63)) 0)

/-- Form `side` of row `var 0`. -/
def form (side : Nat) : TWLin :=
  { const := rowConst (.var 0) side,
    terms := .range (len H (termList (.var 0) side))
      (.one { word := el H (termList (.var 1) side) (.var 0),
              op := el H (termList (.var 1) side + 1) (.var 0) }) }

/-- Program row `var 0` in every lane. -/
def progRow : TWRow := { start := 0, count := copies, a := form 0, b := form 1, c := form 2 }

/-- Fixed word `var 0` in every lane. -/
def fixedRow : TWRow :=
  { start := 0, count := copies,
    c := { terms := .one { word := fixedWord (.var 0) }, const := fixedValue (.var 0) } }

/-- Word `words + var 0` of lane 0 is zero. -/
def zeroRow : TWRow := { start := 0, count := 1, c := { terms := .one { word := words + .var 0 } } }

/-- State-in word `var 0` of each lane after the first is the state-out word
    of the lane before. -/
def carryRow : TWRow :=
  { start := 1, count := copies - 1,
    c := { terms := .app (.one { word := stateIn (.var 0) })
                         (.one { word := stateOut (.var 0), lane := .shift 0 1 }) } }

def workRows : Many TWRow :=
  .app (.app (.app (.range rows (.one progRow)) (.range fixedCount (.one fixedRow)))
    (.range (4 + pad) (.one zeroRow))) (.when (.lt 1 copies) (.range state (.one carryRow)))

def workRegion : TItem := .word { seg := 0, laneVars, wordVars, rows := workRows }

/-- Each child's state into lane 0, at most 240 pairs to a link. -/
def stateLinks : Tmpl :=
  .range (1 + join)
    (.range ((state + 239) / 240)
      (.one (.link {
        srcSeg := 2 + .var 1, dstSeg := 0, copy := false,
        pairs := .range (.min 240 (state - 240 * .var 0))
          (.one (compact pinWord (pos + (240 * .var 1 + .var 0)),
                 stateIn (.var 2 * state + (240 * .var 1 + .var 0)))) })))

def padRows : Many TWRow :=
  .app
    (.when full (.range 12 (.one {
      start := first, count := full * copies, dst := some 0,
      c := { terms := .one { word := 20 + .var 0 }, const := padConst 16 (20 + .var 0) } })))
    (.when (.lt full blocks) (.range (28 - rem) (.one {
      start := first + full * copies, count := copies, dst := some 0,
      c := { terms := .one { word := 4 + rem + .var 0 }, const := padConst rem (4 + rem + .var 0) } })))

def portRows : Many TWRow :=
  .when hashes (.range 24 (.one {
    start := hash0, count := hashes * copies, dst := some 0,
    c := { terms := .one { word := 8 + .var 0 }, const := portConst (8 + .var 0) } }))

def constants : TItem :=
  .word { seg := 1, laneVars := treeLaneVars, wordVars := 5, rows := .app padRows portRows }

/-- The message words of block `j` of every application. -/
def messageLinks : Tmpl :=
  .range blocks (.one (.link {
    srcSeg := 0, srcStride := strideIf copies wordVars,
    dstSeg := 1, dstBase := input (first + .var 0 * copies), dstStride := strideIf copies 5,
    count := copies,
    pairs := .range 16 (.when (inMessage (16 * .var 1 + .var 0))
      (.one (msgWord (16 * .var 1 + .var 0), 4 + .var 0))) }))

/-- Each child's digest into the first block: the (left) child's carried,
    a Join's right child's as the first message words. -/
def digestLinks : Tmpl :=
  .range (1 + join) (.one (.link {
    srcSeg := 2 + .var 0, dstSeg := 1, dstBase := input first,
    pairs := .range 4 (.one (compact pinWord (pinned + .var 0), 4 * .var 1 + .var 0)) }))

def carried : Many (Ex × Ex) := .range 4 (.one (.var 0, .var 0))

/-- Block `j + 1` carries block `j`; the first block of application `c + 1`
    carries the last block of application `c`. -/
def carryLinks : Tmpl :=
  .app
    (.when (.lt 1 copies) (.one (.link {
      srcSeg := 1, srcBase := output (first + (blocks - 1) * copies),
      srcStride := strideIf (copies - 1) 5,
      dstSeg := 1, dstBase := input (first + 1), dstStride := strideIf (copies - 1) 5,
      count := copies - 1, pairs := carried, copy := false })))
    (.range (blocks - 1) (.one (.link {
      srcSeg := 1, srcBase := output (first + .var 0 * copies), srcStride := strideIf copies 5,
      dstSeg := 1, dstBase := input (first + (.var 0 + 1) * copies), dstStride := strideIf copies 5,
      count := copies, pairs := carried, copy := false })))

/-- The digest instance of block `var 0` of application `var 1`. -/
def chainInstance : Ex := first + .var 0 * copies + .var 1

/-- The block a digest instance carries: the block before it, or for the
    first block of an application the last block of the one before. -/
def carriedFrom : Ex :=
  .ite (.var 0) (chainInstance - copies) (first + (blocks - 1) * copies + .var 1 - 1)

/-- The digest instances in the order their inputs become known. -/
def chain : Tmpl :=
  .range copies (.range blocks (.app
    (.when (.var 0 + .var 1) (.one (.fill {
      srcSeg := 1, srcBase := output carriedFrom,
      dstSeg := 1, dstBase := input chainInstance, pairs := carried })))
    (.one (.perm { seg := 1, src := input chainInstance, dst := output chainInstance }))))

def hashItems : Tmpl :=
  .range hashes (.app
    (.one (.link {
      srcSeg := 0, srcStride := strideIf copies wordVars,
      dstSeg := 1, dstBase := input (hash0 + .var 0 * copies), dstStride := strideIf copies 5,
      count := copies,
      pairs := .range (hashInLen (.var 0)) (.one (hashIn (.var 1) (.var 0), .var 0)) }))
    (.app
      (.one (.perm {
        seg := 1, src := input (hash0 + .var 0 * copies),
        dst := output (hash0 + .var 0 * copies), stride := 5, count := copies }))
      (.one (.link {
        srcSeg := 1, srcBase := output (hash0 + .var 0 * copies), srcStride := strideIf copies 5,
        dstSeg := 0, dstStride := strideIf copies wordVars, count := copies, copy := false,
        pairs := .range (hashOutLen (.var 0)) (.one (.var 0, hashOut (.var 1) (.var 0))) }))))

/-- The first word of the last lane. -/
def last : Ex := .shl (copies - 1) wordVars

def publish : Tmpl :=
  .app
    (.one (.publish {
      seg := 0,
      pairs := .app (.app (.range state (.one (pos + .var 0, last + stateOut (.var 0))))
                          (.range pubWords (.one (pos + state + .var 0, last + pub (.var 0)))))
                    (.range pad (.one (pos + state + pubWords + .var 0, words + 4 + .var 0))) }))
    (.one (.publish {
      seg := 1, pairs := .range 4 (.one (pinned + .var 0, output (hash0 - 1) + .var 0)) }))

/-- The Step and Join template. Piece-local segments: 0 the work segment,
    1 the tree segment, 2 the (left) child's main segment, 3 a Join's right
    child's. -/
def template : Tmpl :=
  .app (.app (.app (.app (.app (.app (.app (.app (.one workRegion) stateLinks) (.one constants))
    messageLinks) digestLinks) carryLinks) chain) hashItems) publish

#guard manyDepth template ≤ 16

/-! ## The Base template -/

namespace Base

/-- What a Base registration fixes: the step program's state-out and
    published words, its trace length and padding, the statement word
    `pos` where the work words start, the work segment's word variables
    (one lane), and the start: `start` words, or with `tip` the four pins
    of the anchor tip from `tipPin`. -/
structure Reg where
  tip : Bool
  tipPin : Nat
  pinWord : Nat
  words : Nat
  pad : Nat
  pos : Nat
  wordVars : Nat
  stateOut : List Nat
  pub : List Nat
  start : List Nat

def Reg.params (r : Reg) : List Nat :=
  encode [if r.tip then 1 else 0, r.tipPin, r.pinWord, r.words, r.pad, r.pos, r.wordVars]
    [r.stateOut, r.pub, r.start]

def H : Nat := 7

def tip : Ex := hd 0
def tipPin : Ex := hd 1
def pinWord : Ex := hd 2
def words : Ex := hd 3
def pad : Ex := hd 4
def pos : Ex := hd 5
def wordVars : Ex := hd 6
def stateOut (j : Ex) : Ex := el H 0 j
def pub (j : Ex) : Ex := el H 1 j
def start (j : Ex) : Ex := el H 2 j
def state : Ex := len H 0
def pubWords : Ex := len H 1

/-- Writes `word`, fixed to `const`. -/
def assign (word const : Ex) : Many TWRow :=
  .one { start := 0, count := 1, dst := some 0, c := { terms := .one { word }, const } }

def regionT : TWRegion := {
  seg := 0, laneVars := 0, wordVars,
  rows := .app (.app (.when (1 - tip) (.range state (assign (stateOut (.var 0)) (start (.var 0)))))
                     (.range pubWords (assign (pub (.var 0)) 0)))
               (.range (4 + pad) (assign (words + .var 0) 0)) }

def region : TItem := .word regionT

def tipLinkT : TLink := {
  srcSeg := 1, dstSeg := 0,
  pairs := .range state (.one (compact pinWord (tipPin + .var 0), stateOut (.var 0))) }

def tipLink : TItem := .link tipLinkT

def publishT : TPublish := {
    seg := 0,
    pairs := .app (.app (.app (.range state (.one (pos + .var 0, stateOut (.var 0))))
                              (.range pubWords (.one (pos + state + .var 0, pub (.var 0)))))
                        (.range pad (.one (pos + state + pubWords + .var 0, words + 4 + .var 0))))
                  (.range 4 (.one (pos + state + pubWords + pad + .var 0, words + .var 0))) }

def publish : TItem := .publish publishT

/-- The Base template. Piece-local segments: 0 the work segment, 1 the
    child's main segment. -/
def template : Tmpl := .app (.app (.one region) (.when tip (.one tipLink))) (.one publish)

end Base

end Dsig.Sheetpan.Work

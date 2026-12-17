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
`copies` consecutive applications. A Step key has one child; a Join key
has `copies + 1` children and its applications are a left comb over them:
application 0 joins children 0 and 1, application `l + 1` joins the result
of application `l` with child `l + 2` (`CycleSound.Comb`).

* every program row and fixed word holds in every lane, the words from
  `words` (four digest words, then the statement's padding) are zero in
  lane 0, and each state-in word of lane `l + 1` is the state-out word of
  lane `l` (for a Join, the left state of lane `l + 1`);
* the state-in words of lane 0 are child 0's state, read from its pins; a
  Join's right state of lane `l` is child `l + 1`'s;
* the rolling digest is a `Chain` of Keccak instances in the tree segment (`chainK`):
  `blocks` columns of `copies` instances below the first instance `base`
  of the rest of the key, column-major (block `j` of application `c` is
  instance `first + j * copies + c`). Each block absorbs sixteen message
  words after the four carried digest words, under domain byte `0x1f`
  (`0x1e` for a Join) and the final rate bit at word 20; the message of
  application `c` is a Join's right digest (child `c + 1`'s), then the
  published words, then the new state. The first block of application 0
  carries child 0's digest; the first block of application `c + 1`
  carries the last block of `c`;
* each hash port of each lane is one Keccak instance above the digest's,
  its input words linked from the lane, its padding constant and its
  output words linked back;
* the statement publishes the last lane's state and words, zero padding,
  and the last digest.

`Work.Base.template` is the Base key: the leaf states its first state `s`
(a registered constant or free),
its published words and padding are zero, and its digest is `L s`, one
`Chain` of `s` from the zero digest under the leaf domain byte `0x1d`,
fixed to a registered checkpoint when there is one.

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

/-- Keccak blocks of a hash port with `n` input words: a rate of seventeen
    words, with room for the domain byte after the last input word. -/
def portBlocks (n : Nat) : Nat := n / 17 + 1

/-- Port `q`'s first block among all ports' blocks. -/
def Reg.portOffset (r : Reg) (q : Nat) : Nat :=
  ((r.hashes.take q).map fun h => portBlocks h.1.length).sum

/-- The ports' blocks. -/
def Reg.portTotal (r : Reg) : Nat := (r.hashes.map fun h => portBlocks h.1.length).sum

def Reg.header (r : Reg) : List Nat :=
  [r.copies, r.wordVars, r.laneVars, if r.join then 1 else 0, r.pos, r.base, r.instances,
    r.treeLaneVars, r.pinWord, r.words, r.pad, r.hashes.length, r.rows.length, r.portTotal]

def Form.lists (f : Form) : List (List Nat) := [f.terms.map (·.1), f.terms.map (·.2)]

/-- Lists 0 to 5: state-in, state-out, published words, fixed words, their
    values, the three constants of each row. Then each hash port's input
    words, output words and first block, then the six term lists of each row. -/
def Reg.lists (r : Reg) : List (List Nat) :=
  [r.stateIn, r.stateOut, r.pub, r.fixed.map (·.1), r.fixed.map (·.2),
    r.rows.flatMap fun x => [x.a.const, x.b.const, x.c.const]] ++
  (List.range r.hashes.length).flatMap (fun q =>
    [(r.hashes.getD q ([], [])).1, (r.hashes.getD q ([], [])).2, [r.portOffset q]]) ++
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
def first : Nat := r.base - r.copies * (r.blocks + r.portTotal)
def hash0 : Nat := r.first + r.blocks * r.copies
def pinned : Nat := r.pos + r.s + r.own + r.pad
def dom : Nat := 0x1f - (if r.join then 1 else 0)
/-- The children: one for a Step, `copies + 1` for a Join. -/
def children : Nat := 1 + if r.join then r.copies else 0

end Reg

/-- The first input word of Keccak instance `i` (32 words per instance). -/
def input (i : Ex) : Ex := i * 32

/-! ## A rolling digest -/

/-- A rolling digest over the Keccak instances of segment `seg`, whose
    instance `i` reads its input words from word `32 i` and writes its
    output words from word `32 (instances + i)`. `copies` chains run side
    by side: block `j` of chain `c` is instance `first + j copies + c`.
    Each block absorbs four carried words and sixteen message words, with
    domain byte `domain` after the message and the final rate bit at word
    20. Chain `c` absorbs `len` message words: word `u ≥ lead` is word
    `msgWord u` of segment `msgSeg`, `c * 2 ^ msgStride` further for chain
    `c`; the `lead` words below are the input words `4 + u` of the first
    block of chain `c`, which the user links. The first block of chain 0 carries its input words 0 to 3,
    which the user links too; the first block of chain `c + 1` carries the
    last block of chain `c`.

    The user places `padRows` in a word region of `seg` with `wordVars := 5`
    and `items` (message links, carry links, the instances) after it.
    `Dsig.Sheetpan.WorkSound.ChainAt.chain_holds` states what a table
    satisfying them holds, for every chain. -/
structure Chain where
  seg : Ex
  instances : Ex
  first : Ex
  copies : Ex
  len : Ex
  domain : Ex
  lead : Ex
  msgSeg : Ex
  msgStride : Ex
  msgWord : Ex → Ex

namespace Chain
variable (K : Chain)

def blocks : Ex := (K.len + 15) / 16
def full : Ex := K.len / 16
def rem : Ex := K.len % 16
def output (i : Ex) : Ex := (K.instances + i) * 32
/-- Message word `t` comes from `msgSeg`. -/
def inMessage (t : Ex) : Ex := .ite (.lt t K.lead) 0 (.lt t K.len)
/-- Input word `i` of a block with `n` message words. -/
def padConst (n i : Ex) : Ex := .ite (eqE i (4 + n)) K.domain 0 + .ite (eqE i 20) (.lit (2 ^ 63)) 0

/-- The padding of every block: words 20 to 31 of the full blocks, words
    `4 + rem` to 31 of a last partial block. -/
def padRows : Many TWRow :=
  .app
    (.when K.full (.range 12 (.one {
      start := K.first, count := K.full * K.copies, dst := some 0,
      c := { terms := .one { word := 20 + .var 0 }, const := K.padConst 16 (20 + .var 0) } })))
    (.when (.lt K.full K.blocks) (.range (28 - K.rem) (.one {
      start := K.first + K.full * K.copies, count := K.copies, dst := some 0,
      c := { terms := .one { word := 4 + K.rem + .var 0 }, const := K.padConst K.rem (4 + K.rem + .var 0) } })))

/-- The message words of block `j` of every chain. -/
def messageLinks : Tmpl :=
  .range K.blocks (.one (.link {
    srcSeg := K.msgSeg, srcStride := strideIf K.copies K.msgStride,
    dstSeg := K.seg, dstBase := input (K.first + .var 0 * K.copies), dstStride := strideIf K.copies 5,
    count := K.copies,
    pairs := .range 16 (.when (K.inMessage (16 * .var 1 + .var 0))
      (.one (K.msgWord (16 * .var 1 + .var 0), 4 + .var 0))) }))

def carried : Many (Ex × Ex) := .range 4 (.one (.var 0, .var 0))

/-- Block `j + 1` carries block `j`; the first block of chain `c + 1`
    carries the last block of chain `c`. -/
def carryLinks : Tmpl :=
  .app
    (.when (.lt 1 K.copies) (.one (.link {
      srcSeg := K.seg, srcBase := K.output (K.first + (K.blocks - 1) * K.copies),
      srcStride := strideIf (K.copies - 1) 5,
      dstSeg := K.seg, dstBase := input (K.first + 1), dstStride := strideIf (K.copies - 1) 5,
      count := K.copies - 1, pairs := carried, copy := false })))
    (.range (K.blocks - 1) (.one (.link {
      srcSeg := K.seg, srcBase := K.output (K.first + .var 0 * K.copies), srcStride := strideIf K.copies 5,
      dstSeg := K.seg, dstBase := input (K.first + (.var 0 + 1) * K.copies), dstStride := strideIf K.copies 5,
      count := K.copies, pairs := carried, copy := false })))

/-- The instance of block `var 0` of chain `var 1`. -/
def inst : Ex := K.first + .var 0 * K.copies + .var 1

/-- The block an instance carries: the block before it, or for the first
    block of a chain the last block of the one before. -/
def carriedFrom : Ex :=
  .ite (.var 0) (K.inst - K.copies) (K.first + (K.blocks - 1) * K.copies + .var 1 - 1)

/-- The instances in the order their inputs become known. -/
def perms : Tmpl :=
  .range K.copies (.range K.blocks (.app
    (.when (.var 0 + .var 1) (.one (.fill {
      srcSeg := K.seg, srcBase := K.output K.carriedFrom,
      dstSeg := K.seg, dstBase := input K.inst, pairs := carried })))
    (.one (.perm { seg := K.seg, src := input K.inst, dst := K.output K.inst }))))

def items : Tmpl := .app (.app K.messageLinks K.carryLinks) K.perms

end Chain

/-! ## The Step and Join template -/

def H : Nat := 14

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
def portTotal : Ex := hd 13

def stateIn (j : Ex) : Ex := el H 0 j
def stateOut (j : Ex) : Ex := el H 1 j
def pub (j : Ex) : Ex := el H 2 j
def fixedWord (j : Ex) : Ex := el H 3 j
def fixedValue (j : Ex) : Ex := el H 4 j
def rowConst (r : Ex) (side : Nat) : Ex := el H 5 (3 * r + .lit side)
def hashIn (q j : Ex) : Ex := el H (6 + 3 * q) j
def hashInLen (q : Ex) : Ex := len H (6 + 3 * q)
def hashOut (q j : Ex) : Ex := el H (7 + 3 * q) j
def hashOutLen (q : Ex) : Ex := len H (7 + 3 * q)
def portOffset (q : Ex) : Ex := el H (8 + 3 * q) 0
def portBlocksE (q : Ex) : Ex := hashInLen q / 17 + 1
/-- The term-word list of form `side` of row `r`; the next list holds the shifts. -/
def termList (r : Ex) (side : Nat) : Ex := 6 + 3 * hashes + 6 * r + .lit (2 * side)

def state : Ex := len H 1
def pubWords : Ex := len H 2
def fixedCount : Ex := len H 3
/-- Message words before the published ones: a Join's right digest. -/
def lead : Ex := 4 * join
def message : Ex := lead + pubWords + state
def blocks : Ex := (message + 15) / 16
def first : Ex := base - copies * (blocks + portTotal)
def hash0 : Ex := first + blocks * copies
def domain : Ex := 0x1f - join
/-- The statement word where a child's digest starts. -/
def pinned : Ex := pos + state + pubWords + pad
def output (i : Ex) : Ex := (instances + i) * 32
/-- Message word `t ≥ lead`: a published word, then the new state. -/
def msgWord (t : Ex) : Ex :=
  .ite (.lt (t - lead) pubWords) (pub (t - lead)) (stateOut (t - lead - pubWords))

/-- The rolling digest of the work segment (`Chain`): one chain per
    application in the tree segment, absorbing a Join's right digest, then
    the published words, then the new state of its lane. -/
def chainK : Chain :=
  { seg := 1, instances, first, copies, len := message, domain, lead, msgSeg := 0,
    msgStride := wordVars, msgWord }

/-- The instance of block `t` of port `q` in application 0; application `c`
    is `c` instances further. -/
def portInst (q t : Ex) : Ex := hash0 + (portOffset q + t) * copies

/-- Rate word `i` of block `t` of port `q` past the input words: the domain
    byte `0x1f` right after them, the final bit in word 16 of the last block. -/
def portPad (q t i : Ex) : Ex :=
  .ite (eqE (17 * t + i) (hashInLen q)) 0x1f 0 +
    .ite (eqE i 16 * eqE t (portBlocksE q - 1)) (.lit (2 ^ 63)) 0

/-- Rate word `i` of block `t` of port `q` is an input word. -/
def inPortMsg (q t i : Ex) : Ex := .ite (.lt i 17) (.lt (17 * t + i) (hashInLen q)) 0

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

/-- The children: one for a Step, `copies + 1` for a Join. -/
def children : Ex := 1 + join * copies

/-- Each child's state into the work segment, at most 240 pairs to a link:
    child 0's into the (left) state-in words of lane 0, child `ch ≥ 1`'s
    into the right state-in words of lane `ch - 1`. -/
def stateLinks : Tmpl :=
  .range children
    (.range ((state + 239) / 240)
      (.one (.link {
        srcSeg := 2 + .var 1, dstSeg := 0, dstBase := .shl (.var 1 - 1) wordVars, copy := false,
        pairs := .range (.min 240 (state - 240 * .var 0))
          (.one (compact pinWord (pos + (240 * .var 1 + .var 0)),
                 stateIn (.min (.var 2) 1 * state + (240 * .var 1 + .var 0)))) })))

/-- Words `min L 17 + j` of block 0 of port `q` (`L` input words): padding,
    then zero capacity and zero words 25 to 31. -/
def portFirstRow (q j : Ex) : TWRow :=
  { start := portInst q 0, count := copies, dst := some 0,
    c := { terms := .one { word := .min (hashInLen q) 17 + j },
           const := .ite (.lt (.min (hashInLen q) 17 + j) 17) (portPad q 0 (.min (hashInLen q) 17 + j)) 0 } }

/-- Word `i` of a block and word `i` of the instance `instances - copies`
    lanes further, the previous block's output. -/
def portCarry (i : Ex) : Many TWTerm :=
  .app (.one { word := i }) (.one { word := i, lane := .shift instances copies })

/-- Word `i` of block `t ≥ 1` of port `q` that holds an input word: the
    previous block's output word XOR the input word, a cross word of the
    work lane. -/
def portMsgRow (q t i : Ex) (dst : Option Ex) : TWRow :=
  { start := portInst q t, count := copies, dst,
    a := { const := .lit (2 ^ 64 - 1) },
    cross := some { seg := 0, word := hashIn q (17 * t + i), wordVars, laneVars },
    c := { terms := portCarry i } }

/-- Word `i < 25` of block `t ≥ 1` of port `q` past the input words: the
    previous block's output word XOR the padding (zero from word 17). -/
def portPadRow (q t i : Ex) (dst : Option Ex) : TWRow :=
  { start := portInst q t, count := copies, dst,
    c := { terms := portCarry i, const := .ite (.lt i 17) (portPad q t i) 0 } }

/-- Word `i ≥ 25` of block `t` of port `q`: zero. -/
def portZeroRow (q t i : Ex) (dst : Option Ex) : TWRow :=
  { start := portInst q t, count := copies, dst, c := { terms := .one { word := i } } }

/-- Word `i` of block `t ≥ 1` of port `q`: below 25, the previous block's
    output word XOR the input word or the padding; from 25, zero. With
    `dst`, the row writes the word. -/
def portNextRows (q t i : Ex) (dst : Option Ex) : Many TWRow :=
  .app (.when (.lt i 25) (.app
      (.when (inPortMsg q t i) (.one (portMsgRow q t i dst)))
      (.when (1 - inPortMsg q t i) (.one (portPadRow q t i dst)))))
    (.when (1 - .lt i 25) (.one (portZeroRow q t i dst)))

/-- Every port's rows: block 0's padding and the later blocks' inputs. -/
def portRows : Many TWRow :=
  .range hashes (.app
    (.range (32 - .min (hashInLen (.var 0)) 17) (.one (portFirstRow (.var 1) (.var 0))))
    (.range (portBlocksE (.var 0) - 1) (.range 32 (portNextRows (.var 2) (.var 1 + 1) (.var 0) none))))

def constants : TItem :=
  .word { seg := 1, laneVars := treeLaneVars, wordVars := 5, rows := .app chainK.padRows portRows }

/-- Each child's digest into a first block: child 0's carried by the first
    block of application 0, child `ch ≥ 1`'s the first message words of
    the first block of application `ch - 1`. -/
def digestLinks : Tmpl :=
  .range children (.one (.link {
    srcSeg := 2 + .var 0, dstSeg := 1, dstBase := input (first + (.var 0 - 1)),
    pairs := .range 4 (.one (compact pinWord (pinned + .var 0), 4 * .min (.var 1) 1 + .var 0)) }))

/-- Block `t` of port `q` permutes, in every application. -/
def portPerm (q t : Ex) : TItem :=
  .perm { seg := 1, src := input (portInst q t), dst := output (portInst q t), stride := 5, count := copies }

/-- Each port: block 0's input words from the lane, its permutation, each
    later block's input (assigned after the block before it) and
    permutation, and the output words of the last block into the lane. -/
def hashItems : Tmpl :=
  .range hashes (.app (.app (.app
    (.one (.link {
      srcSeg := 0, srcStride := strideIf copies wordVars,
      dstSeg := 1, dstBase := input (portInst (.var 0) 0), dstStride := strideIf copies 5,
      count := copies,
      pairs := .range (.min (hashInLen (.var 0)) 17) (.one (hashIn (.var 1) (.var 0), .var 0)) }))
    (.one (portPerm (.var 0) 0)))
    (.range (portBlocksE (.var 0) - 1) (.app
      (.one (.assign {
        seg := 1, laneVars := treeLaneVars, wordVars := 5,
        rows := .range 32 (portNextRows (.var 2) (.var 1 + 1) (.var 0) (some 0)) }))
      (.one (portPerm (.var 1) (.var 0 + 1))))))
    (.one (.link {
      srcSeg := 1, srcBase := output (portInst (.var 0) (portBlocksE (.var 0) - 1)),
      srcStride := strideIf copies 5,
      dstSeg := 0, dstStride := strideIf copies wordVars, count := copies, copy := false,
      pairs := .range (hashOutLen (.var 0)) (.one (.var 0, hashOut (.var 1) (.var 0))) })))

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
    1 the tree segment, `2 + ch` child `ch`'s main segment. -/
def template : Tmpl :=
  .app (.app (.app (.app (.app (.app (.app (.app (.one workRegion) stateLinks) (.one constants))
    chainK.messageLinks) digestLinks) chainK.carryLinks) chainK.perms) hashItems) publish

#guard manyDepth template ≤ 16

/-! ## The Base template -/

namespace Base

/-- What a Base registration fixes: the step program's state-out and
    published words, its trace length and padding, the statement word
    `pos` where the work words start, the work segment's word variables
    (one lane), the tree segment's Keccak instances (`instances`, the first
    of the leaf's digest blocks `first`, its lane variables), the start and
    the checkpoint.

    The leaf states its start `s`: the state-out words of its one lane.
    They are fixed to `start` when it is nonempty, and otherwise free. The leaf's
    digest is `L s`, the `Chain` of `s` from the zero digest under
    `leafDomain` (`leafChain`); a nonempty `checkpoint` fixes it to those
    words. -/
structure Reg where
  words : Nat
  pad : Nat
  pos : Nat
  wordVars : Nat
  instances : Nat
  first : Nat
  treeLaneVars : Nat
  stateOut : List Nat
  pub : List Nat
  start : List Nat
  checkpoint : List Nat

def Reg.params (r : Reg) : List Nat :=
  encode [r.words, r.pad, r.pos, r.wordVars, r.instances, r.first, r.treeLaneVars]
    [r.stateOut, r.pub, r.start, r.checkpoint]

def H : Nat := 7

def words : Ex := hd 0
def pad : Ex := hd 1
def pos : Ex := hd 2
def wordVars : Ex := hd 3
def instances : Ex := hd 4
def first : Ex := hd 5
def treeLaneVars : Ex := hd 6
def stateOut (j : Ex) : Ex := el H 0 j
def pub (j : Ex) : Ex := el H 1 j
def start (j : Ex) : Ex := el H 2 j
def checkpoint (j : Ex) : Ex := el H 3 j
def state : Ex := len H 0
def pubWords : Ex := len H 1
def starts : Ex := len H 2
def checkpoints : Ex := len H 3

/-- Domain byte of a leaf's digest blocks, so that no leaf block is a
    Step block (`0x1f`) or a Join block (`0x1e`) of another message. -/
def leafDomain : Nat := 0x1d

/-- The leaf digest: one chain over the stated start in the tree segment
    (piece-local segment 1) from the zero digest. -/
def leafChain : Chain :=
  { seg := 1, instances, first, copies := 1, len := state, domain := .lit leafDomain, lead := 0,
    msgSeg := 0, msgStride := wordVars, msgWord := stateOut }

/-- The Keccak instance whose first output words are the leaf digest. -/
def last : Ex := first + leafChain.blocks - 1

/-- Writes `word`, fixed to `const`. -/
def assign (word const : Ex) : Many TWRow :=
  .one { start := 0, count := 1, dst := some 0, c := { terms := .one { word }, const } }

def regionT : TWRegion := {
  seg := 0, laneVars := 0, wordVars,
  rows := .app (.app (.range starts (assign (stateOut (.var 0)) (start (.var 0))))
                     (.range pubWords (assign (pub (.var 0)) 0)))
               (.range pad (assign (words + .var 0) 0)) }

def region : TItem := .word regionT

/-- Input word `i < 4` of the first leaf block: the zero digest. -/
def enterRow : Many TWRow :=
  .range 4 (.one { start := first, count := 1, dst := some 0, c := { terms := .one { word := .var 0 } } })

/-- The leaf chain's padding and its zero entering digest. -/
def treeT : TWRegion := {
  seg := 1, laneVars := treeLaneVars, wordVars := 5, rows := .app leafChain.padRows enterRow }

def tree : TItem := .word treeT

/-- Output word `i` of the last leaf block equals checkpoint word `i`. -/
def checkT : TWRegion := {
  seg := 1, laneVars := treeLaneVars, wordVars := 5,
  rows := .range checkpoints (.one {
    start := instances + last, count := 1,
    c := { terms := .one { word := .var 0 }, const := checkpoint (.var 0) } }) }

def check : TItem := .word checkT

def publishT : TPublish := {
    seg := 0,
    pairs := .app (.app (.range state (.one (pos + .var 0, stateOut (.var 0))))
                        (.range pubWords (.one (pos + state + .var 0, pub (.var 0)))))
                  (.range pad (.one (pos + state + pubWords + .var 0, words + .var 0))) }

def publish : TItem := .publish publishT

/-- The leaf digest after the published words and padding. -/
def digestT : TPublish := {
    seg := 1,
    pairs := .range 4 (.one (pos + state + pubWords + pad + .var 0, leafChain.output last + .var 0)) }

def digest : TItem := .publish digestT

/-- The Base template. Piece-local segments: 0 the work segment, 1 the
    tree segment. -/
def template : Tmpl :=
  .app (.app (.app (.app (.app (.one region) (.one tree)) leafChain.items) (.one check))
    (.one publish)) (.one digest)

end Base

end Dsig.Sheetpan.Work

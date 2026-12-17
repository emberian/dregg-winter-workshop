import PanZk.Bushel.ClassCell
import PanZk.Layerless.ChainWords

/-!
# `PanZk.Layerless.ChainProg` — the chain's block step as a program of the class kit

The cell is the chain: its state words are the chain's parameters, the 7-word digest of the ledger,
the last block's hash, time and the last eleven times, the ASERT anchor, the next block's required
target and era, the trailing burn, the cumulative work and the spine tip. It has two operations.

* tag `0`, `open`: the genesis call writes the chain's parameters and genesis values into a vacant
  cell (`Class::kit` registers the class at the start of all-zero words, where `opened = 0`).
  Its guards check the parameter ranges below and refuse a second open.
* tag `1`, `block`: one block, `ChainBlock.blockStep`. Context words `1 .. 7` follow the kit's
  convention and are unused; operand `i` is call word `8 + i` (`Kit.opnd`).

## Layout

This section is the interface the host reads (`chain_step.layout` lists every name with its slot):
the block's operands, the open call's operands, the state words, the hash ports, the quotient
hints and the refusal codes.

The ledger step is a leaf claim, as the ticket is: the ledger leaf proves that `spineStep` takes
the ledger with digest `ledgerPre` and the block's body to the ledger with digest `ledgerPost`,
and publishes, of the ledger before, its era, its decoded weight-registry root, the fee the body
burns, the body's work, the turns root and the post nullifier root. The cell compares `ledgerPre`
with its ledger digest, the era and the registry with the ticket's, and stores `ledgerPost`. It
keeps no era ring, registry or ledger beyond that digest.

Hashes are hash ports (`Kit.Port`): the caller writes each port's output words, and the cycle
states on every call that they are the first words of the image of its input words. Each port's
first input word is a domain word, which the block arm compares with its constant.

* `content` = port(`domContent`, `turnsRoot` 7, `postNftRoot` 7, `fee`), 4 words: the block's
  content commitment.
* `sigma` = port(`domSigma`, `prev` 4, `height`, `target`, `jobId`, `payload` 4, `coinbase` 4),
  4 words: the job's sigma at the ticket's template, which is the chain's tip, count and required
  target once the parent, height and target checks pass.
* `bound` = port(`domBound`, `sigma` 4, `content` 4), 4 words: the content bound through the sigma.
* `spineTip` = port(`domTip`, `hash` 4, `ledgerPost` 7), 7 words: the next spine tip. The cell
  keeps word 6 masked to its low 16 bits, the 50-byte digest's last two bytes
  (`words_to_digest50`).

No port reads a hint word and no hint reads a port output, so the host may fill them in either
order. A digest of 32 bytes is 4 words and one of 50 bytes 7 words, little-endian
(`digest50_to_words`).

Quotient hints. Divisions are operands the program checks: hint `q` of numerator `N` and divisor
`D` passes when `q * D ≤ N < q * D + D`, all products exact over several words, which holds of
`N / D` and of no other value. The emitter writes, for each hint in order, its operand slots and
the word expressions of `N` and `D` over the call's and the state's words (`chain_step.hints`).

* `hintQ` (2 words): `|δ| · 2^16 / halflife` for the ASERT drift `δ` of the next block.
* `hintW` (2 words): `2^96 / required`, `target_work` of the required target.
* `hintI` (2 words): `W · gammaNum / gammaDen`, the idle work before its floor of `1`.
* `hintPB` (2 words): `idle · safetyBps · 2^16 / (burnRef · 10000)`, the governed rate.
* `hintEM` (2 words): `(burnEma · (window - 1) + fee · 2^16) / window`, the next trailing burn.

The recipes have a sixth entry, the leaf's `work` words: the governed work of the block, a quotient
by `1`, so the host fills the work the program checks from the same recipe.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit
open PanZk.Layerless.ChainWords

set_option autoImplicit false

/-! ## Operands of `block` (operand `i` is call word `8 + i`) -/

namespace Op

/-- The ticket: chain id, the template's parent, height and target, the coinbase and the
transaction root, the pass count, the time, the kind (`useful = 0` for an idle ticket, `1` for a
useful one with its job id and payload), the block hash, the registry root and the era its leaf
checked the weight and the bond against. -/
def chainId : Nat := 0
def prev : Nat := 4
def height : Nat := 8
def target : Nat := 9
def coinbase : Nat := 10
def txRoot : Nat := 14
def eta : Nat := 18
def time : Nat := 19
def useful : Nat := 20
def jobId : Nat := 21
def payload : Nat := 22
def hash : Nat := 26
def registry : Nat := 30
def era : Nat := 34
/-- The ledger leaf's statement: the digests before and after, the era and the decoded registry
root of the ledger before, the fee the body burns, the body's work (two words, low first), the
turns root and the post nullifier root. -/
def ledgerPre : Nat := 35
def ledgerPost : Nat := 42
def preEra : Nat := 49
def regRoot : Nat := 50
def fee : Nat := 54
def work : Nat := 55
def turnsRoot : Nat := 57
def postNftRoot : Nat := 64
/-- The hash ports' domain words and output words. -/
def domContent : Nat := 71
def content : Nat := 72
def domSigma : Nat := 76
def sigma : Nat := 77
def domBound : Nat := 81
def bound : Nat := 82
def domTip : Nat := 86
def spineTip : Nat := 87
/-- The quotient hints, two words each, low first. -/
def hintQ : Nat := 94
def hintW : Nat := 96
def hintI : Nat := 98
def hintPB : Nat := 100
def hintEM : Nat := 102

/-- Operands of a call. -/
def count : Nat := 104

end Op

/-! ## Operands of `open` -/

namespace OpenOp

def chainId : Nat := 0
def spacing : Nat := 4
def halflife : Nat := 5
def minTarget : Nat := 6
def maxTarget : Nat := 7
def gammaNum : Nat := 8
def gammaDen : Nat := 9
def emaWindow : Nat := 10
def minBurnRef : Nat := 11
def safetyBps : Nat := 12
def genesisEra : Nat := 13
def eraLength : Nat := 14
/-- The genesis ledger's digest, the genesis parent hash, the genesis time, the initial target,
the genesis ledger's cumulative work (two words) and the genesis spine tip. -/
def ledger : Nat := 15
def tip : Nat := 22
def time : Nat := 26
def target : Nat := 27
def cumWork : Nat := 28
def spineTip : Nat := 30

end OpenOp

/-- Argument words: the tag, seven context words and the operands. -/
def nargs : Nat := 8 + Op.count

/-! ## State words (cell `j` is slot `nargs + j`) -/

namespace Cell

def opened : Nat := 0
def chainId : Nat := 1
def spacing : Nat := 5
def halflife : Nat := 6
def minTarget : Nat := 7
def maxTarget : Nat := 8
def gammaNum : Nat := 9
def gammaDen : Nat := 10
def emaWindow : Nat := 11
def minBurnRef : Nat := 12
def safetyBps : Nat := 13
def genesisEra : Nat := 14
def eraLength : Nat := 15
def ledger : Nat := 16
def tip : Nat := 23
def count : Nat := 27
def tipTime : Nat := 28
/-- The last eleven times, newest first; entries at or beyond `min count 11` are zero. -/
def recent : Nat := 29
def anchorTarget : Nat := 40
def anchorTime : Nat := 41
/-- The trailing burn per block in 16-bit fixed point, two words, low first. -/
def burnEma : Nat := 42
/-- The ledger's cumulative work, two words, low first. -/
def cumWork : Nat := 44
/-- The era of the next block, and the next height's place in its era. -/
def era : Nat := 46
def eraPos : Nat := 47
/-- The target the next block must carry (`ChainBlock.required`). -/
def required : Nat := 48
def spineTip : Nat := 49

/-- State words. -/
def count_ : Nat := 56

/-- The refusal code: the one result word after the state. -/
def why : Nat := 56

end Cell

/-- The cells: the state words and the refusal code. -/
def ncells : Nat := Cell.count_ + 1

/-- The program's signature. -/
def sg : ProgSig := ⟨nargs, ncells, 8192#64⟩

/-- Operand `i`. -/
abbrev o (i : Nat) : BExp := opnd i

/-- State word `j`. -/
abbrev c (j : Nat) : BExp := .var (nargs + j)

/-- The slot of the refusal code. -/
def whySlot : Nat := nargs + Cell.why

/-- The first slot a program's bound words take: after the arguments, the cells and the accept
flag. -/
def letBase : Nat := nargs + ncells + 1

/-! ## Hash ports and domain constants -/

/-- The domain words of the four ports (`"chn/cont"`, `"chn/sigm"`, `"chn/bind"`, `"chn/tip_"`
as little-endian bytes). -/
def domContentW : Nat := 0x746e6f632f6e6863
def domSigmaW : Nat := 0x6d6769732f6e6863
def domBoundW : Nat := 0x646e69622f6e6863
def domTipW : Nat := 0x5f7069742f6e6863

/-- Argument words `8 + at .. 8 + at + n - 1`. -/
def args (at_ n : Nat) : List Src := (List.range n).map fun i => .arg (8 + at_ + i)

/-- The same, as output slots. -/
def outs (at_ n : Nat) : List Nat := (List.range n).map fun i => 8 + at_ + i

def contentPort : Port where
  input := args Op.domContent 1 ++ args Op.turnsRoot 7 ++ args Op.postNftRoot 7 ++ args Op.fee 1
  output := outs Op.content 4

def sigmaPort : Port where
  input := args Op.domSigma 1 ++ args Op.prev 4 ++ args Op.height 1 ++ args Op.target 1 ++
    args Op.jobId 1 ++ args Op.payload 4 ++ args Op.coinbase 4
  output := outs Op.sigma 4

def boundPort : Port where
  input := args Op.domBound 1 ++ args Op.sigma 4 ++ args Op.content 4
  output := outs Op.bound 4

def tipPort : Port where
  input := args Op.domTip 1 ++ args Op.hash 4 ++ args Op.ledgerPost 7
  output := outs Op.spineTip 7

def ports : List Port := [contentPort, sigmaPort, boundPort, tipPort]

/-! ## Refusal codes -/

/-- Why a call is refused. The block's reasons are `ChainBlock.Why`'s, the ledger's own checks
aside (the ledger leaf decides them), and those of the words: a vacant cell, an input out of the
ranges the arithmetic is exact in, a port's domain word, a ledger digest that is not the cell's,
and a quotient hint that is not its quotient. -/
inductive Why where
  | occupied | badParams | vacant | range | port | ledger | eraDesync | otherChain
  | otherRegistry | otherEra | badTime | otherParent | otherHeight | otherTarget | secondPass
  | unbound | hint | otherWork
  deriving DecidableEq

def Why.toNat : Why → Nat
  | .occupied => 1 | .badParams => 2 | .vacant => 3 | .range => 4 | .port => 5 | .ledger => 6
  | .eraDesync => 7 | .otherChain => 8 | .otherRegistry => 9 | .otherEra => 10 | .badTime => 11
  | .otherParent => 12 | .otherHeight => 13 | .otherTarget => 14 | .secondPass => 15
  | .unbound => 16 | .hint => 17 | .otherWork => 18

def Why.code (y : Why) : W := BitVec.ofNat 64 y.toNat

def Why.name : Why → String
  | .occupied => "occupied" | .badParams => "badParams" | .vacant => "vacant" | .range => "range"
  | .port => "port" | .ledger => "ledger" | .eraDesync => "eraDesync"
  | .otherChain => "otherChain" | .otherRegistry => "otherRegistry" | .otherEra => "otherEra"
  | .badTime => "badTime" | .otherParent => "otherParent" | .otherHeight => "otherHeight"
  | .otherTarget => "otherTarget" | .secondPass => "secondPass" | .unbound => "unbound"
  | .hint => "hint" | .otherWork => "otherWork"

def Why.all : List Why :=
  [.occupied, .badParams, .vacant, .range, .port, .ledger, .eraDesync, .otherChain,
   .otherRegistry, .otherEra, .badTime, .otherParent, .otherHeight, .otherTarget, .secondPass,
   .unbound, .hint, .otherWork]

/-! ## The layout as names and slots -/

/-- `name slot` for every word the host writes or reads: the block's operands, the open call's
operands, the state words, the refusal code, the domain constants and the refusal codes. -/
def layout : List (String × Nat) :=
  let many (p : String) (at_ n : Nat) : List (String × Nat) :=
    if n = 1 then [(p, at_)] else (List.range n).map fun i => (s!"{p}{i}", at_ + i)
  let op (p : String) (at_ n : Nat) := many s!"block.{p}" (8 + at_) n
  let oo (p : String) (at_ n : Nat) := many s!"open.{p}" (8 + at_) n
  let st (p : String) (at_ n : Nat) := many s!"state.{p}" (nargs + at_) n
  [("tag", 0), ("tag.open", 0), ("tag.block", 1), ("nargs", nargs), ("ncells", ncells),
   ("k", Cell.count_)] ++
  op "chainId" Op.chainId 4 ++ op "prev" Op.prev 4 ++ op "height" Op.height 1 ++
  op "target" Op.target 1 ++ op "coinbase" Op.coinbase 4 ++ op "txRoot" Op.txRoot 4 ++
  op "eta" Op.eta 1 ++ op "time" Op.time 1 ++ op "useful" Op.useful 1 ++ op "jobId" Op.jobId 1 ++
  op "payload" Op.payload 4 ++ op "hash" Op.hash 4 ++ op "registry" Op.registry 4 ++
  op "era" Op.era 1 ++ op "ledgerPre" Op.ledgerPre 7 ++ op "ledgerPost" Op.ledgerPost 7 ++
  op "preEra" Op.preEra 1 ++ op "regRoot" Op.regRoot 4 ++ op "fee" Op.fee 1 ++
  op "work" Op.work 2 ++ op "turnsRoot" Op.turnsRoot 7 ++ op "postNftRoot" Op.postNftRoot 7 ++
  op "domContent" Op.domContent 1 ++ op "content" Op.content 4 ++
  op "domSigma" Op.domSigma 1 ++ op "sigma" Op.sigma 4 ++
  op "domBound" Op.domBound 1 ++ op "bound" Op.bound 4 ++
  op "domTip" Op.domTip 1 ++ op "spineTip" Op.spineTip 7 ++
  op "hintQ" Op.hintQ 2 ++ op "hintW" Op.hintW 2 ++ op "hintI" Op.hintI 2 ++
  op "hintPB" Op.hintPB 2 ++ op "hintEM" Op.hintEM 2 ++
  oo "chainId" OpenOp.chainId 4 ++ oo "spacing" OpenOp.spacing 1 ++
  oo "halflife" OpenOp.halflife 1 ++ oo "minTarget" OpenOp.minTarget 1 ++
  oo "maxTarget" OpenOp.maxTarget 1 ++ oo "gammaNum" OpenOp.gammaNum 1 ++
  oo "gammaDen" OpenOp.gammaDen 1 ++ oo "emaWindow" OpenOp.emaWindow 1 ++
  oo "minBurnRef" OpenOp.minBurnRef 1 ++ oo "safetyBps" OpenOp.safetyBps 1 ++
  oo "genesisEra" OpenOp.genesisEra 1 ++ oo "eraLength" OpenOp.eraLength 1 ++
  oo "ledger" OpenOp.ledger 7 ++ oo "tip" OpenOp.tip 4 ++ oo "time" OpenOp.time 1 ++
  oo "target" OpenOp.target 1 ++ oo "cumWork" OpenOp.cumWork 2 ++ oo "spineTip" OpenOp.spineTip 7 ++
  st "opened" Cell.opened 1 ++ st "chainId" Cell.chainId 4 ++ st "spacing" Cell.spacing 1 ++
  st "halflife" Cell.halflife 1 ++ st "minTarget" Cell.minTarget 1 ++
  st "maxTarget" Cell.maxTarget 1 ++ st "gammaNum" Cell.gammaNum 1 ++
  st "gammaDen" Cell.gammaDen 1 ++ st "emaWindow" Cell.emaWindow 1 ++
  st "minBurnRef" Cell.minBurnRef 1 ++ st "safetyBps" Cell.safetyBps 1 ++
  st "genesisEra" Cell.genesisEra 1 ++ st "eraLength" Cell.eraLength 1 ++
  st "ledger" Cell.ledger 7 ++ st "tip" Cell.tip 4 ++ st "count" Cell.count 1 ++
  st "tipTime" Cell.tipTime 1 ++ st "recent" Cell.recent 11 ++
  st "anchorTarget" Cell.anchorTarget 1 ++ st "anchorTime" Cell.anchorTime 1 ++
  st "burnEma" Cell.burnEma 2 ++ st "cumWork" Cell.cumWork 2 ++ st "era" Cell.era 1 ++
  st "eraPos" Cell.eraPos 1 ++ st "required" Cell.required 1 ++ st "spineTip" Cell.spineTip 7 ++
  [("why", whySlot),
   ("const.domContent", domContentW), ("const.domSigma", domSigmaW),
   ("const.domBound", domBoundW), ("const.domTip", domTipW)] ++
  Why.all.map fun y => (s!"why.{y.name}", y.toNat)

/-! ## The block's arithmetic -/

/-- The coefficients of `ChainBlock.asertPoly`. -/
def A1 : Nat := 195766423245049
def A2 : Nat := 971821376
def A3 : Nat := 5127

/-- A guard that a bit is set. -/
def gbit (x : BExp) : G := G.ne x (.lit 0)

/-- Word `i` of a result of several words. -/
def wd (l : List BExp) (i : Nat) : BExp := l.getD i (.lit 0)

/-- A quotient hint's recipe: its operand slots, and the words of its numerator and divisor. -/
structure Recipe where
  slots : List Nat
  num : List BExp
  den : List BExp

/-- The ASERT exponent's magnitude for the next state, from its hint, and its check. -/
structure ExpOut where
  /-- The next anchor time. -/
  aT : BExp
  /-- The bit `b ≤ t`: the drift `δ = t - b` of the next state is not negative. -/
  pos : BExp
  okQ : BExp
  /-- `m = Q + [δ < 0 and Q · halflife ≠ |δ| · 2^16]`, two words: `|e|` for the floored exponent
  `e = δ · 2^16 / halflife`. -/
  m0 : BExp
  m1 : BExp
  /-- `|δ| · 2^16`, two words: the hint's numerator. -/
  nq : List BExp

/-- The ASERT exponent of the next state: `δ = t - (anchorTime' + spacing · count)`, its
magnitude from the hint `Q` of `|δ| · 2^16 / halflife`, and the hint's check. -/
def expProg : M ExpOut := do
  let t := o Op.time
  let n := c Cell.count
  let aT ← emit (sel (.cmp .Equal n (.lit 0)) t (c Cell.anchorTime))
  let sn ← emit (mulN 32 n (c Cell.spacing))
  let b ← emit (.add aT sn)
  let pos ← emit (.cmp .NotLower t b)
  let d ← emit (sel pos (.sub t b) (.sub b t))
  let nl ← emit (.shl d 16)
  let nh ← emit (.shr d 48)
  let q := [o Op.hintQ, o (Op.hintQ + 1)]
  let pq ← rowN 32 q (c Cell.halflife)
  let okQ ← divBit pq [c Cell.halflife] [nl, nh]
  let inc ← emit (.and (.xor pos (.lit 1)) (.xor (eqL pq [nl, nh, .lit 0]) (.lit 1)))
  let m ← addL q [inc, .lit 0] (.lit 0)
  pure ⟨aT, pos, okQ, wd m.1 0, wd m.1 1, [nl, nh]⟩

/-- The next required target from the exponent's sign `pos` and magnitude `(m0, m1)`:
`anchorTarget · (2^16 + asertPoly frac) / 2^16` shifted by the exponent's integer part,
saturated and clamped. -/
def targetProg (pos m0 m1 : BExp) : M BExp := do
  let satP ← emit (.or (.cmp .NotEqual m1 (.lit 0)) (.cmp .NotLower m0 (.lit (2 ^ 22))))
  let satN ← emit (.or (.cmp .NotEqual m1 (.lit 0)) (.cmp .Lower (.lit (127 * 65536)) m0))
  let fr ← emit (sel pos (.and m0 (.lit 65535)) (.and (.sub (.lit 0) m0) (.lit 65535)))
  let f2 ← emit (mulN 16 fr fr)
  let f3 ← emit (mulN 16 fr f2)
  let poly ← emit (.shr (.add (.add (.add (mulN 16 fr (.lit A1)) (mulN 30 (.lit A2) f2))
    (mulN 13 (.lit A3) f3)) (.lit (2 ^ 47))) 48)
  let factor ← emit (.add (.lit 65536) poly)
  let (x0, x1) ← mulWide 0 17 factor (c Cell.anchorTarget)
  let scLo ← emit (.add (.shr x0 16) (.shl x1 48))
  let scHi ← emit (.shr x1 16)
  let sP ← emit (.and (.shr m0 16) (.lit 63))
  let mx ← shrB sP 6 (c Cell.maxTarget)
  let up ← shlB sP 6 scLo
  let posRes ← emit (sel (.or satP (.or (.cmp .NotEqual scHi (.lit 0)) (.cmp .Lower mx scLo)))
    (c Cell.maxTarget) up)
  let sN ← emit (.add (.shr m0 16) (.cmp .NotEqual (.and m0 (.lit 65535)) (.lit 0)))
  let (dn, _) ← shr2B sN 7 (scLo, scHi)
  let negRes ← emit (sel satN (.lit 0) dn)
  let shifted ← emit (sel pos posRes negRes)
  emit (sel (.cmp .Lower shifted (c Cell.minTarget)) (c Cell.minTarget)
    (sel (.cmp .Lower (c Cell.maxTarget) shifted) (c Cell.maxTarget) shifted))

/-- The work of the block. -/
structure WorkOut where
  okW : BExp
  ni : List BExp
  okI : BExp
  den : List BExp
  num : List BExp
  okPB : BExp
  work : List BExp
  cumWork : List BExp

/-- The bit of a useful ticket. -/
def usefulB : BExp := .cmp .NotEqual (o Op.useful) (.lit 0)

/-- The block's work at the required target: `W = 2^96 / required` (hint `W`), the idle work
`max(W · gammaNum / gammaDen, 1)` (hint `I`), the reference burn, the governed rate
`idle · safetyBps · 2^16 / (burnRef · 10000)` (hint `PB`), the bonus
`min(fee · rate, W - idle)` of a useful ticket, and the cumulative work after. -/
def workProg : M WorkOut := do
  let rq := c Cell.required
  let wq := [o Op.hintW, o (Op.hintW + 1)]
  let pw ← rowW wq rq
  let okW ← divBit pw [rq] [.lit 0, .lit (2 ^ 32)]
  let ni ← rowN 32 wq (c Cell.gammaNum)
  let iq := [o Op.hintI, o (Op.hintI + 1)]
  let pi ← rowN 32 iq (c Cell.gammaDen)
  let okI ← divBit pi [c Cell.gammaDen] ni
  let id0 ← emit (sel (eqL iq [.lit 0, .lit 0]) (.lit 1) (o Op.hintI))
  let id1 := o (Op.hintI + 1)
  let mr ← emit (.shl (c Cell.minBurnRef) 16)
  let big ← emit (ltL [mr, .lit 0] [c Cell.burnEma, c (Cell.burnEma + 1)])
  let r0 ← emit (sel big (c Cell.burnEma) mr)
  let r1 ← emit (sel big (c (Cell.burnEma + 1)) (.lit 0))
  let den ← rowN 14 [r0, r1] (.lit 10000)
  let num ← rowN 29 [id0, id1] (.shl (c Cell.safetyBps) 16)
  let pbq := [o Op.hintPB, o (Op.hintPB + 1)]
  let pp ← mulL2 (rowW pbq (wd den 0)) (rowN 30 pbq (wd den 1))
  let okPB ← divBit pp [wd den 0, wd den 1] num
  let fp ← rowW pbq (o Op.fee)
  let (cap, _) ← addL wq [.sub (.const maxW) id0, .sub (.const maxW) id1] (.lit 1)
  let over ← emit (ltL (cap ++ [.lit 0]) fp)
  let b0 ← emit (sel over (wd cap 0) (wd fp 0))
  let b1 ← emit (sel over (wd cap 1) (wd fp 1))
  let bz0 ← emit (sel usefulB b0 (.lit 0))
  let bz1 ← emit (sel usefulB b1 (.lit 0))
  let (work, _) ← addL [id0, id1] [bz0, bz1] (.lit 0)
  let (cw, _) ← addL [c Cell.cumWork, c (Cell.cumWork + 1)] [o Op.work, o (Op.work + 1)] (.lit 0)
  pure ⟨okW, ni, okI, den, num, okPB, work, cw⟩

/-- The trailing burn after the block: hint `EM` of `(burnEma · (window - 1) + fee' · 2^16) /
window`, `fee'` the fee of a useful ticket and `0` of an idle one; its numerator and check. -/
def emaProg : M (List BExp × BExp) := do
  let feeU ← emit (sel usefulB (o Op.fee) (.lit 0))
  let ne0 ← rowN 32 [c Cell.burnEma, c (Cell.burnEma + 1)] (.sub (c Cell.emaWindow) (.lit 1))
  let (ne, _) ← addL ne0 [.shl feeU 16, .shr feeU 48, .lit 0] (.lit 0)
  let pe ← rowN 32 [o Op.hintEM, o (Op.hintEM + 1)] (c Cell.emaWindow)
  let okEM ← divBit pe [c Cell.emaWindow] ne
  pure (ne, okEM)

/-- How many of the recent times are below the block's, and how many are recent. -/
def countProg : M (BExp × BExp) := do
  let cnt ← emit ((List.range 11).foldl (fun acc i => .add acc
    (.and (.cmp .Lower (.lit i) (c Cell.count)) (.cmp .Lower (c (Cell.recent + i)) (o Op.time))))
    (.lit 0))
  let len ← emit (sel (.cmp .Lower (c Cell.count) (.lit 11)) (c Cell.count) (.lit 11))
  pure (cnt, len)

/-- The next height's place in its era, and its era. -/
def eraProg : M (BExp × BExp) := do
  let p1 ← emit (.add (c Cell.eraPos) (.lit 1))
  let wrap ← emit (.cmp .Equal p1 (c Cell.eraLength))
  let eraPos ← emit (sel wrap (.lit 0) p1)
  let era ← emit (.add (c Cell.era) wrap)
  pure (eraPos, era)

/-- What the block's bound words give the guards and the body. -/
structure BlockOut where
  e : ExpOut
  req : BExp
  w : WorkOut
  ne : List BExp
  okEM : BExp
  cnt : BExp
  len : BExp
  eraPos : BExp
  era : BExp

/-- The block's bound words. -/
def blockProg : M BlockOut := do
  let e ← expProg
  let req ← targetProg e.pos e.m0 e.m1
  let w ← workProg
  let (ne, okEM) ← emaProg
  let (cnt, len) ← countProg
  let (eraPos, era) ← eraProg
  pure ⟨e, req, w, ne, okEM, cnt, len, eraPos, era⟩

/-! ## The operations -/

/-- The block's bound words from the first slot after the environment. -/
@[irreducible] def blockOut : BlockOut := blockProg.out letBase

/-- Operand words `at ..` equal operand words `at' ..`. -/
def eqO (n at_ at' : Nat) : G := G.all ((List.range n).map fun i => G.eq (o (at_ + i)) (o (at' + i)))

/-- The block's guards, in order, each with its reason. -/
def blockGs (b : BlockOut) : List (G × Why) :=
  let t := o Op.time
  let n := c Cell.count
  let useful := o Op.useful
  [(G.ne (c Cell.opened) (.lit 0), .vacant),
   (G.all [G.ltu t (.lit (2 ^ 62)), G.ltu n (.lit (2 ^ 32 - 1))], .range),
   (G.all [G.eq (o Op.domContent) (.lit domContentW), G.eq (o Op.domSigma) (.lit domSigmaW),
      G.eq (o Op.domBound) (.lit domBoundW), G.eq (o Op.domTip) (.lit domTipW)], .port),
   (isE 7 Op.ledgerPre (nargs + Cell.ledger), .ledger),
   (G.eq (c Cell.era) (o Op.preEra), .eraDesync),
   (isE 4 Op.chainId (nargs + Cell.chainId), .otherChain),
   (eqO 4 Op.registry Op.regRoot, .otherRegistry),
   (G.eq (o Op.era) (c Cell.era), .otherEra),
   (G.all [G.le (c Cell.tipTime) t,
      G.le t (.add (c Cell.tipTime) (mulN 3 (.lit 6) (c Cell.spacing))),
      G.any [G.eq b.len (.lit 0), G.le (.add (.shr b.len 1) (.lit 1)) b.cnt]], .badTime),
   (isE 4 Op.prev (nargs + Cell.tip), .otherParent),
   (G.eq (o Op.height) n, .otherHeight),
   (G.eq (o Op.target) (c Cell.required), .otherTarget),
   (G.any [G.eq useful (.lit 0), G.eq (o Op.eta) (.lit 0)], .secondPass),
   (G.any [G.all [G.eq useful (.lit 0), eqO 4 Op.txRoot Op.content],
      G.all [G.ne useful (.lit 0), eqO 4 Op.txRoot Op.bound]], .unbound),
   (G.all [gbit b.e.okQ, gbit b.w.okW, gbit b.w.okI, gbit b.w.okPB, gbit b.okEM], .hint),
   (G.eq (eqL b.w.work [o Op.work, o (Op.work + 1)]) (.lit 1), .otherWork)]

/-- Cell `j`'s slot. -/
def cs (j : Nat) : Nat := nargs + j

/-- The state after an accepted block. The recent times move down one place, from the oldest,
so that each is read before it is overwritten. -/
def blockList (b : BlockOut) : List (Nat × BExp) :=
  (((List.range 10).reverse.map fun i => (cs (Cell.recent + i + 1), c (Cell.recent + i))) ++
    [(cs Cell.recent, o Op.time)] ++
    load 4 Op.hash (cs Cell.tip) ++
    [(cs Cell.count, .add (c Cell.count) (.lit 1)), (cs Cell.tipTime, o Op.time),
     (cs Cell.anchorTime, b.e.aT),
     (cs Cell.burnEma, o Op.hintEM), (cs (Cell.burnEma + 1), o (Op.hintEM + 1)),
     (cs Cell.cumWork, wd b.w.cumWork 0), (cs (Cell.cumWork + 1), wd b.w.cumWork 1),
     (cs Cell.era, b.era), (cs Cell.eraPos, b.eraPos), (cs Cell.required, b.req)] ++
    load 7 Op.ledgerPost (cs Cell.ledger) ++
    load 6 Op.spineTip (cs Cell.spineTip) ++
    [(cs (Cell.spineTip + 6), .and (o (Op.spineTip + 6)) (.lit 65535))])

/-- The state after an accepted block, written in the order of `blockList`. -/
def blockBody (b : BlockOut) : BBody := sets (blockList b)

def blockP : PArm Why where
  tag := 1
  lets := blockProg.lets letBase
  gs := blockGs blockOut
  body := blockBody blockOut

/-- The open call's guards: the cell is vacant, and the parameters are in the ranges the block's
arithmetic is exact in. -/
def openGs : List (G × Why) :=
  let p (i : Nat) := o i
  [(G.eq (c Cell.opened) (.lit 0), .occupied),
   (G.all [G.ltu (p OpenOp.spacing) (.lit (2 ^ 30)),
      G.ne (p OpenOp.halflife) (.lit 0), G.ltu (p OpenOp.halflife) (.lit (2 ^ 32)),
      G.ne (p OpenOp.minTarget) (.lit 0), G.le (p OpenOp.minTarget) (p OpenOp.maxTarget),
      G.ltu (p OpenOp.gammaNum) (p OpenOp.gammaDen), G.ltu (p OpenOp.gammaDen) (.lit (2 ^ 32)),
      G.ne (p OpenOp.emaWindow) (.lit 0), G.ltu (p OpenOp.emaWindow) (.lit (2 ^ 32)),
      G.ne (p OpenOp.minBurnRef) (.lit 0), G.ltu (p OpenOp.minBurnRef) (.lit (2 ^ 48)),
      G.ne (p OpenOp.safetyBps) (.lit 0), G.le (p OpenOp.safetyBps) (.lit 5000),
      G.ltu (p OpenOp.genesisEra) (.lit (2 ^ 63)), G.ne (p OpenOp.eraLength) (.lit 0),
      G.ltu (p OpenOp.time) (.lit (2 ^ 62)), G.ne (p OpenOp.target) (.lit 0)], .badParams)]

/-- The genesis state: every state word is written. -/
def openList : List (Nat × BExp) :=
  ([(cs Cell.opened, .lit 1)] ++ load 4 OpenOp.chainId (cs Cell.chainId) ++
    load 11 OpenOp.spacing (cs Cell.spacing) ++ load 7 OpenOp.ledger (cs Cell.ledger) ++
    load 4 OpenOp.tip (cs Cell.tip) ++
    [(cs Cell.count, .lit 0), (cs Cell.tipTime, o OpenOp.time)] ++ clear 11 (cs Cell.recent) ++
    [(cs Cell.anchorTarget, o OpenOp.target), (cs Cell.anchorTime, o OpenOp.time)] ++
    clear 2 (cs Cell.burnEma) ++ load 2 OpenOp.cumWork (cs Cell.cumWork) ++
    [(cs Cell.era, o OpenOp.genesisEra), (cs Cell.eraPos, .lit 0),
     (cs Cell.required, o OpenOp.target)] ++
    load 6 OpenOp.spineTip (cs Cell.spineTip) ++
    [(cs (Cell.spineTip + 6), .and (o (OpenOp.spineTip + 6)) (.lit 65535))])

/-- The genesis state, written in the order of `openList`. -/
def openBody : BBody := sets openList

def openP : PArm Why where
  tag := 0
  gs := openGs
  body := openBody

/-- The hint recipes, in the order the host fills them; the last is the body's work, which the
ledger leaf states and `otherWork` compares with the governed work, as a quotient by `1`. -/
def recipes : List Recipe :=
  let b := blockOut
  [⟨[8 + Op.hintQ, 9 + Op.hintQ], b.e.nq, [c Cell.halflife]⟩,
   ⟨[8 + Op.hintW, 9 + Op.hintW], [.lit 0, .lit (2 ^ 32)], [c Cell.required]⟩,
   ⟨[8 + Op.hintI, 9 + Op.hintI], b.w.ni, [c Cell.gammaDen]⟩,
   ⟨[8 + Op.hintPB, 9 + Op.hintPB], b.w.num, [wd b.w.den 0, wd b.w.den 1]⟩,
   ⟨[8 + Op.hintEM, 9 + Op.hintEM], b.ne, [c Cell.emaWindow]⟩,
   ⟨[8 + Op.work, 9 + Op.work], b.w.work, [.lit 1]⟩]

/-! ## The class's two sides -/

/-- A call: its words. -/
structure Call where
  w : List W
  len : w.length = nargs

/-- A state: its words. -/
structure St where
  w : List W
  len : w.length = Cell.count_

/-- A result: the state after and the refusal code, `0` when the call was accepted. -/
structure Res where
  st : St
  why : W

def Call.ofFn (g : Nat → W) : Call := ⟨(List.range nargs).map g, by simp⟩

def St.ofFn (g : Nat → W) : St := ⟨(List.range Cell.count_).map g, by simp⟩

theorem St.ext' {s t : St} (h : s.w = t.w) : s = t := by
  cases s; cases t; cases h; rfl

/-- The environment a call starts from: its words, the state, a zero refusal code and the
accept flag. -/
def env (x : Call) (s : St) : List W := opEnv x.w (s.w ++ [0])

def resCells (r : Res) : List W := r.st.w ++ [r.why]

def refuse (s : St) (y : Why) : Res := ⟨s, y.code⟩

/-- The result whose cells are `l`. -/
def resOf (l : List W) : Res :=
  ⟨⟨(l ++ List.replicate Cell.count_ 0).take Cell.count_, by simp⟩, l.getD Cell.count_ 0⟩

theorem resOf_cells (l : List W) (h : l.length = ncells) : resCells (resOf l) = l := by
  have h' : l.length = Cell.count_ + 1 := h
  simp only [resCells, resOf]
  rw [List.take_append_of_le_length (by omega)]
  conv => rhs; rw [← List.take_append_drop Cell.count_ l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show Cell.count_ < l.length by omega)]

private theorem cellsOf_mid (a b t : List W) (ha : a.length = nargs) (hb : b.length = ncells) :
    cellsOf sg (a ++ b ++ t) = b := by
  apply List.ext_getElem
  · simp [cellsOf, hb, sg]
  · intro i h1 h2
    simp only [cellsOf, sg, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    simp [ha, List.getElem?_eq_getElem h2]

/-- A refusal code written into an environment with words bound after it gives the state and the
code. -/
theorem cellsOf_refused (x : Call) (s : St) (t : List W) (v : W) :
    cellsOf sg ((env x s ++ t).set whySlot v) = s.w ++ [v] := by
  have hx := x.len
  have hs := s.len
  have e : (env x s ++ t).set whySlot v = x.w ++ (s.w ++ [v]) ++ ([0] ++ t) := by
    have e1 : env x s ++ t = x.w ++ (s.w ++ ([0] ++ ([0] ++ t))) := by
      simp [env, opEnv]
    have n1 : whySlot = nargs + Cell.count_ := rfl
    rw [e1, List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
    rw [show whySlot - x.w.length - s.w.length = 0 by omega]
    simp
  rw [e, cellsOf_mid _ _ _ hx (by simp [hs, ncells])]

/-- An operation of the program as an operation of the class: its checks are its guards' values
in the environment with its bound words, and its result is the cells its body writes. -/
def armOf (pa : PArm Why) : Arm Call St Res Why where
  checks := fun x s => checksOf pa.gs (bound pa.lets (env x s))
  ok := fun x s => resOf (cellsOf sg (pa.body.run (bound pa.lets (env x s))).1)

def shape : Shape Call St Res Why where
  sg := sg
  why := whySlot
  code := Why.code
  env := env
  cells := resCells
  refuse := refuse
  tag := fun x => x.w.getD 0 0
  tag_env := fun x s => by
    have := x.len
    simp only [env, opEnv, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [nargs, Op.count] at this ⊢; omega)]
  refuse_cells := fun x s y => by
    have e := cellsOf_refused x s [] y.code
    rw [List.append_nil] at e
    exact e

/-- The program's operations, in order of their tags. -/
def parms : List (PArm Why) := [openP, blockP]

/-- The class's operations. -/
def arms : List (W × Arm Call St Res Why) := [(0, armOf openP), (1, armOf blockP)]

theorem openP_tag : BitVec.ofNat 64 openP.tag = 0 := rfl
theorem blockP_tag : BitVec.ofNat 64 blockP.tag = 1 := rfl

theorem armOf_run (pa : PArm Why) (x : Call) (s : St) :
    ((pa.prog shape).run shape.sg (shape.env x s)).1 =
      some (shape.cells ((armOf pa).run shape.refuse x s)) := by
  refine arm_run shape pa (armOf pa) x s rfl ?_ fun y => ?_
  · show cellsOf sg (pa.body.run (bound pa.lets (env x s))).1 = resCells (resOf _)
    rw [resOf_cells _ (by simp [cellsOf, sg])]
  · obtain ⟨t, ht⟩ := ChainWords.bound_prefix pa.lets (env x s)
    show cellsOf sg ((bound pa.lets (env x s)).set whySlot y.code) = resCells (refuse s y)
    rw [ht, cellsOf_refused]
    rfl

/-- **The program computes the class's step**, for every call and every state: it accepts
exactly the calls whose tag names an operation, and commits the cells of `step`'s result. -/
theorem run_words (x : Call) (s : St) :
    ((dispatch shape parms).run shape.sg (shape.env x s)).1 =
      (step shape.tag shape.refuse arms x s).map shape.cells :=
  dispatch_run shape parms arms x s
    (.cons ⟨openP_tag, armOf_run openP x s⟩ (.cons ⟨blockP_tag, armOf_run blockP x s⟩ .nil))

/-- The program. -/
def chainProg : BushelProg := dispatch shape parms

#assert_std_axioms run_words

end PanZk.Layerless.ChainProg

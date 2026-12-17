import PanZk.Bushel.ClassCell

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
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit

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

end PanZk.Layerless.ChainProg

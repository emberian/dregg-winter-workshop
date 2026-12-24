-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Program
import SolanaLift.Vault.StmRun
import SolanaLift.Asm.Tower

/-!
# The check of a binary proof: its words, its prices, and what the program keeps in the heap

A proof of the ledger's steps is checked by the vault itself, in as many calls as it takes (`dsig_solana_wire::semvm::machine`). An account holds the proof and how far its check has come; a key says
what the check is, and a book has the rows of the circuits that keys run over. This file names the words of a key (`k*`) and of a check (`c*`), says what each piece of work is priced at (`p*`), and lays
out the heap: the numbers of the call that runs, from `M` on, and for each function a block of words of its own.

Handlers are of two kinds. One is a `Stm`, whose state is the memory. The other is `Code`, which keeps what it works on in registers: the products, the sums, and the loops over values. `Fn` is either.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## A key, in words -/

def keyMagic : UInt64 := word "SSQSVK07"
def bookMagic : UInt64 := word "SSQROWS1"
def kAbsorbed := 1
def kHeader := 2
def kStatement := 3
def kRoot := 4
def kHeaderAt := 5
/-- A table's place, and after it how many entries it has. -/
def kTurns := 6
def kConsts := 8
def kScalars := 10
def kOps := 12
def kRegs := 14
def kDraws := 15
def kFrobX := 16
def kFrobY := 17
def kDomain := 18
def kStages := 19
def kQueries := 20
def kFinalVars := 21
def kQueryDraws := 22
def kFinalAt := 23
def kSteps := 24
def kFolds := 25
def kStageVars := 26
def kStageRoots := 34
def kStatementLen := 42
def kBook := 43
def kStart := 47
def keyWords := 48

/-! ## A sealed key's account: the tag, who wrote it, the digest, the phase, the payload's length -/

def sealTag : UInt64 := word "WPRGVK01"
def sDigest := 40
def sPhase := 72
def sTotal := 76
def sHeader := 84
/-- The words begin four bytes into the payload, at a multiple of eight. -/
def sWords := 88

/-! ## A check, in words -/

def cPayer := 1
def cKey := 5
def cPhase := 9
def cProof := 10
/-- Where the current phase is, by its own use: nine words. -/
def cAt := 11
def cChain := 20
def cConsumed := 28
def cAbsorbed := 29
def cId := 30
def cFrom := 31
def cMarks := 32
def cLen := 40

def phUpload := 0
def phProgram := 1
def phFactors := 2
def phLeaves := 3
def phTree := 4
def phFinal := 5
def phDone := 6

-- `cAt` while the program runs.
def tTurn := 0
def tBlock := 1
def tTaken := 2
def tDrawn := 3
def tTimes := 4
def tPc := 5
def tPiece := 6
def tCalled := 7

/-- Bytes of a piece of a proof. -/
def piece := 3600
/-- Pieces there are marks for. -/
def maxPieces := 512

def maxQueries := 128
def factorVars := 40
/-- Words of a check's scratch: the ring switch's, the queries', the factors of the folds. -/
def frobWords := 3 * (64 + 3 + 2 * 32 + 1)
def queryWords := maxQueries * (3 + 6 + 4)
def factorWords := 3 * factorVars * factorVars
def statementWords := 32
/-- Words that a finished check has after its statement (`dsig_solana_wire::semvm::settle::Batch`). -/
def toldWords := 62

/-- An operand from here on is a constant. -/
def constFrom := 0xC000
/-- No register: the value is zero, or the proof is refused. -/
def none_ := 0xBFFF

/-! ## Prices (`machine::price`) -/

def pCall := 12000
def pBlock := 900
def pBlockWord := 5
def pHeaderWord := 12
def pOp := 160
def pRead := 60
def pHash := 450
def pPlaceBit := 90
def pLoad := 300
def pMul := 1300
def pAdd := 110
def pTerm := 35
def pProduct := 1330
def pSquare := 330
def pScaled := 800
def pPre := 1060

/-! ## The heap -/

/-- Where a value goes that must be zero. -/
def nil_ := own
def M := own + 64
def mKey := M
def mKeyN := M + 8
def mBook := M + 16
def mBookN := M + 24
/-- The first word of the check, the first word of its proof, and the end of it. -/
def mC := M + 32
def mProof := M + 40
def mEnd := M + 48
def mDraws := M + 56
/-- The registers, how many there are, and where they end, which is where the ring switch's scratch begins. -/
def mRegs := M + 64
def mNregs := M + 72
def mFrob := M + 80
def mQuery := M + 88
def mFactors := M + 96
def mOps := M + 104
def mOpsEnd := M + 112
def mConsts := M + 120
def mNconsts := M + 128
def mScalars := M + 136
def mNscalars := M + 144
/-- Words of the proof that are there. -/
def mThere := M + 152
def mLeft := M + 160
/-- Whether the operation that runs lays words for the transcript, where, and how many bytes. -/
def mLaying := M + 168
def mLayAt := M + 176
def mLayN := M + 184
/-- What the places of the code that runs are counted from. -/
def mAbs := M + 192
def mDrw := M + 200
/-- The operation that runs, and where to go on after it: zero when the units, or the words that are there, do not suffice. -/
def mO := M + 208
def mNext := M + 216
/-- The phase that ran is over and the call goes on with the next. -/
def mGo := M + 224
/-- What `turnF` and `reachF` say: whether the transcript went on. -/
def mOk := M + 232
def mPhase := M + 240
def mState := M + 248
/-- What the functions on values take: two places, a word, a place for the result. -/
def pA := M + 256
def pB := M + 264
def pS := M + 272
def pD := M + 280
/-- A price. -/
def tC := M + 288
/-- What `reachF` takes. -/
def rcT := M + 296
def rcD := M + 304
/-- An operand's unit, and where its value is. -/
def oU := M + 312
def oP := M + 320
/-- A word, and how many bits it has. -/
def bW := M + 328
def bN := M + 336
/-- A word in the one basis, and in the other. -/
def twI := M + 344
def twO := M + 352
/-- What the loops over values take: two places that go forward, how many are left, two that stay. -/
def eP := M + 360
def eQ := M + 368
def eN := M + 376
def eX := M + 384
def eY := M + 392
def eZ := M + 400
/-- A list of numbers, how many, the values they number, and where their sum goes. -/
def saL := M + 408
def saN := M + 416
def saX := M + 424
def saD := M + 432

/-- Word `i` of the block of function `f`. -/
def V (f i : Nat) : Nat := own + 640 + 256 * f + 8 * i

def bufs := own + 640 + 256 * 24
/-- Values: `eq` along a path, `eq` of the first coordinates, the values of a fiber, the factors of a fold. -/
def pth := bufs
def pfx := bufs + 24 * 17
def vbuf := pfx + 24 * 17
def fbuf := vbuf + 24 * 32
/-- Words of a fiber as they are hashed; 64 words to transpose; a node's header; two digests. -/
def raws := fbuf + 24 * 16
def lanes64 := raws + 8 * 64
def hdr := lanes64 + 8 * 64
def dig := hdr + 32
/-- Three values. -/
def v1 := dig + 64
def v2 := v1 + 24
def v3 := v2 + 24
/-- A factor prepared for many products (`Tower.cook`). -/
def cooked := v3 + 24

example : cooked + 160 ≤ heap + 32768 := by decide

/-! ## Expressions and statements -/

def shl (a b : E) : E := .bin .lsh a b
def shr (a b : E) : E := .bin .rsh a b
def band (a b : E) : E := .bin .and a b
def bor (a b : E) : E := .bin .or a b
def bxor (a b : E) : E := .bin .xor a b
def ge (a b : E) : Test := ⟨.ge, a, b⟩
def gt (a b : E) : Test := ⟨.gt, a, b⟩

/-- Word `i` of the key, of the check, and of the check's place in its phase. -/
def k (i : Nat) : E := w8 (at_ mKey) (8 * i)
def ck (i : Nat) : E := w8 (at_ mC) (8 * i)
def setCk (i : Nat) (v : E) : Stm := .st .b8 (at_ mC) (8 * i) v
def pl (i : Nat) : E := ck (cAt + i)
def setPl (i : Nat) (v : E) : Stm := setCk (cAt + i) v

/-- The words `n` from `at'` on are among the first `all`. -/
def inside (r : Nat) (at' n all : E) : Stm := must r (le at' all) ++ must r (le n (all - at'))

/-- The smaller. `d` has it. -/
def minTo (d : Nat) (a b : E) : Stm := put d a ++ .unless (le (at_ d) b) (put d b)
/-- `a - b`, or zero. -/
def subTo (d : Nat) (a b : E) : Stm := put d 0 ++ .unless (le a b) (put d (a - b))

/-- Do `s` if `n` units are left for it, and take them. -/
def take (n : E) (s : Stm) : Stm := put tC n ++ when (le (at_ tC) (at_ mLeft)) (put mLeft (at_ mLeft - at_ tC) ++ s)

/-- `body` again and again, as long as the test holds and the units suffice. `g` is a word of its own. -/
def eachWhile (g : Nat) (t : Test) (n : E) (body : Stm) : Stm := .loop (put g 0 ++ when t (take n (body ++ put g 1))) (ne (at_ g) 0)

/-- `body` for `i` from `a` up to `b`, which it does not change. -/
def forTo (i : Nat) (a b : E) (body : Stm) : Stm := put i a ++ when (lt (at_ i) b) (.loop (body ++ put i (at_ i + 1)) (lt (at_ i) b))
/-- `body` for `i` from `b - 1` down to zero. -/
def forDown (i : Nat) (b : E) (body : Stm) : Stm := put i b ++ when (ne (at_ i) 0) (.loop (put i (at_ i - 1) ++ body) (ne (at_ i) 0))

/-- A value goes to `a`; the sum of two; one more is added. -/
def cp (a b : E) : Stm := copy 24 a b
def add3 (d a b : E) : Stm := .all <| [0, 8, 16].map fun o => .st .b8 d o (bxor (w8 a o) (w8 b o))
def zero3 (a : E) : Stm := zero 24 a
def one3 (a : E) : Stm := zero 24 a ++ .st .b8 a 0 1
/-- One is added to the value. -/
def flip3 (a : E) : Stm := .st .b8 a 0 (bxor (w8 a) 1)

/-- The `i`-th value from `a` on. -/
def nth (a i : E) : E := a + i * 24

/-! ## Functions -/

/-- A function of the program: a statement, whose state is the memory, or instructions that use the registers as they like. -/
inductive Fn where
  | stm (s : Stm)
  | asm (c : Code)
  deriving Inhabited

/-- The code of function `i`. A `Code` finds in `r9` what a statement does, the start of the heap, and as one it returns zero in `r0`, or the number of the check that failed. -/
def Fn.code (i : Nat) : Fn → Code
  | .stm s => s.fn i
  | .asm c => c

def Fn.ok : Fn → Bool
  | .stm s => s.ok
  | .asm _ => true

-- The functions by their numbers. Those before are the vault's.
def fCook := fHandlers
def fMul := fCook + 1
def fProd := fCook + 2
def fProdAcc := fCook + 3
def fMulM := fCook + 4
def fMulAccM := fCook + 5
def fScaleM := fCook + 6
def fScaleAccM := fCook + 7
def fToM := fCook + 8
def fFromM := fCook + 9
def fToW := fCook + 10
def fTotal := fCook + 11
def fOpndM := fCook + 12
def fBits := fCook + 13
def fSumAt := fCook + 14
def fBitSum := fCook + 15
def fMarks := fCook + 16
def fHeader := fCook + 17
def fTurn := fCook + 18
def fReach := fCook + 19
def fReachM := fCook + 20
def fRead := fCook + 21
def fLay := fCook + 22
def fCookM := fCook + 23
def fTranspose := fCook + 24
def fSound := fCook + 25
def fLoop := fCook + 26
def fSort := fCook + 27
/-- An operation's function is this and its number. -/
def fOps := fCook + 28
def ops_ := 37
def fTableRun := fOps + ops_
def fHalveRun := fTableRun + 1
def fHornerRun := fTableRun + 2
def fScaleRun := fTableRun + 3
def fInnerRun := fTableRun + 4
def fIndexRun := fTableRun + 5
def fCovers := fTableRun + 6
def fPrefixes := fTableRun + 7
def fEntry := fTableRun + 8
def fProgram := fTableRun + 9
def fFactors := fTableRun + 10
def fLeaves := fTableRun + 11
def fLeaf := fTableRun + 12
def fTree := fTableRun + 13
def fFinal := fTableRun + 14
def fEvaluate := fTableRun + 15
def fPoint := fTableRun + 16
def fFrobPiece := fTableRun + 17
def fPhases := fTableRun + 18
def fSquareM := fTableRun + 19
def fRingStep := fTableRun + 20

/-! ## Calls of the functions on values -/

/-- `d := a b`; `d := d + a b`; `d := a s` and `d := d + a s` for a word `s` of the base field; `d := a a`. -/
def mulS (d a b : E) : Stm := put pA a ++ put pB b ++ put pD d ++ .call fMulM
def mulAccS (d a b : E) : Stm := put pA a ++ put pB b ++ put pD d ++ .call fMulAccM
def scaleS (d a s : E) : Stm := put pA a ++ put pS s ++ put pD d ++ .call fScaleM
def scaleAccS (d a s : E) : Stm := put pA a ++ put pS s ++ put pD d ++ .call fScaleAccM
def squareS (d a : E) : Stm := put pA a ++ put pD d ++ .call fSquareM
/-- The value of three words of the proof, or drawn, and the other way. -/
def valueS (d a : E) : Stm := put pA a ++ put pD d ++ .call fToM
def wordsS (d a : E) : Stm := put pA a ++ put pD d ++ .call fFromM
/-- `twO := ` the word `w` in the tower's basis. -/
def toTowerS (w : E) : Stm := put twI w ++ .call fToW
/-- `oP := ` where the operand `u` is. -/
def operandS (u : E) : Stm := put oU u ++ .call fOpndM
/-- `mOk := ` whether the transcript has taken `t` words and drawn `d`, once it has gone on as far as it may. -/
def reachS (t d : E) : Stm := put rcT t ++ put rcD d ++ .call fReachM
/-- `bN := ` how many bits `w` has. -/
def bitsS (w : E) : Stm := put bW w ++ .call fBits

/-! ## An operation's units -/

/-- Unit `i` of the operation. -/
def o (i : Nat) : E := w2 (at_ mO) (2 * i)
/-- The number beside the operation. -/
def count : E := w1 (at_ mO) 1
/-- The operation has `n` units before the program ends. -/
def units (n : E) : Stm := must 720 (le (at_ mO + shl n 1) (at_ mOpsEnd))
/-- It is done, and the next is `n` units on. -/
def next (n : E) : Stm := put mNext (at_ mO + shl n 1)
/-- `d := ` where the registers `r .. r + n` are, which the check has. -/
def row (d : Nat) (r n : E) : Stm := must 721 (le (r + n) (at_ mNregs)) ++ put d (nth (at_ mRegs) r)
/-- `d := ` where the `i`-th value of the registers from `x` on is. -/
def nthReg (d : Nat) (x i : E) : Stm := put d (nth x i) ++ must 722 (le (at_ d + 24) (at_ mFrob))
/-- `d := ` where the units of the key's program from `at'` on are, `n` of them. -/
def listAt (d : Nat) (at' n : E) : Stm := put d (at_ mOps + shl at' 1) ++ must 723 (le (at_ d + shl n 1) (at_ mOpsEnd))

end SolanaLift.Crank

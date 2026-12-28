-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SealedQueue

/-!
# An account of claims, and how the claims program is written

The claims program establishes on Solana what the proof of a batch leaves to be claimed (`dsig_solana_wire::claim_run`). An account of claims begins with the words of `claim_run::Head`; the message, the
stack, the heap, the accounts' data and the input of a run follow. Each call shows one statement and chains its digest (`holds`).

What a message does is found by carrying it out, and an entry of the queue may be one that does not run: then that it stops *is* the statement. So what carries a message out does not refuse by ending the
program. It says so in a word, `gErr`, and does no more: `steps` writes such a text, in which everything after a test is done only where the test held.
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## The head, in words -/

def tag : UInt64 := word "SSQCLM02"
def programTag : UInt64 := word "SSQPROG1"
def recordTag : UInt64 := word "SSQPRGRC"

def hPayer := 1
def hVault := 5
def hInst := 9
def hClaims := 13
def hCount := 17
def hPhase := 18
def hForeign := 19
/-- The call in question while its message is carried out: whether there is one, the state's root, that of its accounts, whom it is for, its salt, lamports and kind. -/
def hStuck := 20
def hRoot := 21
def hAcc := 25
def hTo := 29
def hWhat := 33
def hLamports := 37
def hKind := 38
def hChain := 39
def hFloors := 46
def hChecker := 47
def hEnv := 51
def hIds := 57
def ids := 18
/-- The digests of the constants, of the indices, how many of those are made, the numbers kept, and how many were. -/
def hConsts := 75
def hIndex := hConsts + 4 * ids
def maxIndex := 64
def hIndices := hIndex + 4 * (maxIndex + 1)
def hKept := hIndices + 1
def kept := 4
def hKeptN := hKept + 5 * kept
def hSolana := hKeptN + 1
def hRent := hSolana + 1
def hPrograms := hRent + 3
def hProgram := hPrograms + 1
def maxPrograms := 4
def hSealed := hProgram + 4 * maxPrograms
def hMessage := hSealed + 4 * maxPrograms
def hSlot := hMessage + 1
def hFee := hSlot + 1
def hOrdered := hFee + 1
def hNext := hOrdered + 1
def hLeft := hNext + 1
def hCalls := hLeft + 1
def hImages := hCalls + 1
def hAt := hImages + 1
def hTrace := hAt + 1
def hCall := hTrace + 1
def maxCalls := 8
/-- Words of a leg: the account's key, its commitment after, the lamports it takes in and those that the message moved. -/
def callWords := 10
def hImage := hCall + callWords * maxCalls
def maxImages := 16
def imageWords := 24
def hStack := hImage + imageWords * maxImages
def hHeap := hStack + 1
def hData := hHeap + 1
def hInput := hData + 1
def hInputLen := hInput + 1
def hStart := hInputLen + 1
def hRegs := hStart + 2
def hPc := hRegs + 11
def hSpent := hPc + 1
def hDepth := hSpent + 1
def hFrame := hDepth + 1
def frames := 64
/-- The pool's order of the claims on notes, which no handler here reads. -/
def hOrder := hFrame + 6 * frames
/-- The transaction and the child whose leg waits for its evidence, which `CLAIMS_STEP` alone sets. No handler here takes that instruction, so both stay zero, and `idle` refuses the phase
that goes with them. -/
def hAwaits := hOrder + 13
def hChild := hAwaits + 4
def headWords := hChild + 4
def headLen := 8 * headWords

example : headWords = 1366 := rfl

/-! Words of an account that a transaction writes. -/
def iIndex := 0
def iLamports := 1
def iOwner := 2
def iAt := 6
def iLen := 7
def iCap := 8
def iThere := 9
def iMark := 10
def iLaid := 11
def iWas := 12
def iAside := 14
def iOld := 16
def iNew := 20

-- What the account is doing.
def pIdle := 0
def pBefore := 1
def pWalk := 2
def pRun := 3
def pAfter := 4
def pOpens := 5

def messageLen := 1280
def maxStack := 64 * 4096
def maxHeap := 32 * 1024

/-! ## Words of the program -/

def g := own
def gClaims := g
def gPayer := g + 8
/-- What became of a piece of work: it was done, the message does not run, or the units are spent. -/
def gErr := g + 16
def gMore := g + 24
def gUnits := g + 32
/-- The sealed program that was given, its header; or zero. -/
def gProg := g + 40
def gFrom := g + 48
def gEnd := g + 56
/-- A chain of blocks, one block, a digest, a key's digest and zeros. -/
def gChain := g + 64
def gBlock := g + 96
def gDig := g + 128
def gVk := g + 160
def gZero := g + 192

def claims : E := at_ gClaims
def hw (i : Nat) : Nat := aData + 8 * i
def hd (i : Nat) : E := w8 claims (hw i)
def setHd (i : Nat) (v : E) : Stm := .st .b8 claims (hw i) v
/-- Where word `i` of the head is. -/
def hp (i : Nat) : E := claims + lit (hw i)
/-- The memory after the head. -/
def mem : E := claims + lit (aData + headLen)
def memLen : E := w8 claims aLen - lit headLen
def dat (o : Nat) : E := ixd + lit o

/-! ## Writes into the memory

Each asks right before it that its place is in the account, whatever was asked before: so that no handler writes outside its account is read off its text (`Safe`). `off` is so far into the memory. -/

def inside (off n : E) : Stm := must 698 (le n memLen) ++ must 699 (le off (memLen - n))
/-- Words of some widths, at offsets of `off`, `n` bytes of them. -/
def into (off : E) (n : Nat) (l : List (MemWidth × Nat × E)) : Stm := inside off (lit n) ++ .all (l.map fun (w, o, v) => .st w (mem + off) o v)
def intoCopy (off : E) (n : Nat) (b : E) (ob : Nat := 0) : Stm := into off n ((pieces n).map fun (w, o) => (w, o, .ld w b (ob + o)))
/-- `n` bytes by a function of the runtime. -/
def intoBy (name : UInt32) (off b n : E) : Stm := inside off n ++ .sys name [mem + off, b, n]
def sysMemmove : UInt32 := 0x434371f8
/-- `sol_curve_validate_point`: zero says that the point is on the curve. -/
def sysOnCurve_ : UInt32 := 0xaa2607ca

/-! ## Refusing without ending -/

inductive Step where
  | run (s : Stm)
  /-- Written by `steps` itself: it leaves `gErr`, and nothing after it is done when that is not zero. -/
  | sub (s : Stm)
  /-- Go on only where the test holds; else it is the message that is refused (1), or the units are spent (2). -/
  | ask (e : Nat) (t : Test)

instance : Coe Stm Step := ⟨.run⟩

def fails := 1
def spentAll := 2

/-- What `gErr` has here, where that is known, and what is left to do. -/
def goOn : Option Nat → List Step → Stm
  | some 0, [] => .skip
  | _, [] => put gErr 0
  | e, .run s :: r => s ++ goOn e r
  | _, .sub s :: r => s ++ when (eq (at_ gErr) 0) (goOn (some 0) r)
  | e, .ask e' t :: r => (if e = some e' then .skip else put gErr (lit e')) ++ when t (goOn (some e') r)

/-- One after another, and nothing after a test that does not hold. `gErr` is zero after all of them. -/
def steps (l : List Step) : Stm := goOn none l

/-- Rounds of `body` as long as `t` holds after one and nothing failed. -/
def rounds (body : List Step) (t : Test) : Step :=
  .sub <| .loop (put gMore 0 ++ steps (body ++ [.run (when t (put gMore 1))])) (ne (at_ gMore) 0)

/-- `s` where the test holds, else nothing. -/
def only (t : Test) (s : List Step) : Step := .sub <| put gErr 0 ++ when t (steps s)

/-- The first of these that the word is, and what is done then; else the last. -/
def choose (v : E) : List (Nat × Stm) → Stm → Stm
  | [], d => d
  | (k, s) :: r, d => .ite (eq v (lit k)) s (choose v r d)
def pick (v : E) (l : List (Nat × List Step)) (d : List Step) : Step := .sub (choose v (l.map fun (k, s) => (k, steps s)) (steps d))

/-- A function that `steps` wrote. -/
def callF (f : Nat) : Step := .sub (.call f)

end SolanaLift.Shown

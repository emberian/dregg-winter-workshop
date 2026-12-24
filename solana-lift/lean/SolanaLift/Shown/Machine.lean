-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Walk

/-!
# The bytecode of a program, run on Solana

An interpreter of sBPF (`claim_run::Tx::run`, Lean `SbpfWordSem`), the runtime's functions that the execution book has, and an invocation of the System program or the bridge from inside a run. The
registers are in the account's head, and so a run goes on in the next call where this one stops. Every store of the program checks that its place is in the account's memory, whatever the head says.
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def fPlace := fBase + 29
def fRun := fBase + 30
def fAlu := fBase + 31
def fCompare := fBase + 32
def fPush := fBase + 33
def fSyscall := fBase + 34
def fAddress := fBase + 35
def fInvoke := fBase + 36
def fUtf8 := fBase + 37
def fAluTo := fBase + 38

def i0 := g + 6400
/-- Of the instruction: its word, code, registers' numbers, offset, immediate and that with its sign; the values of the two operands and what comes out. -/
def nRaw := i0
def nOp := i0 + 8
def nDst := i0 + 16
def nSrc := i0 + 24
def nOff := i0 + 32
def nImm := i0 + 40
def nSimm := i0 + 48
def nA := i0 + 56
def nB := i0 + 64
def nR := i0 + 72
def nKind := i0 + 80
def nPc := i0 + 88
def nSpent := i0 + 96
def nDone := i0 + 104
/-- A place in the program's memory, how many bytes, whether they are written, and where they are here: so far into the memory of the account, or in the read-only data. -/
def aAt := i0 + 112
def aN := i0 + 120
def aW := i0 + 128
def aPtr := i0 + 136
def aOff := i0 + 144
def aLenv := i0 + 152
def aMost := i0 + 160
def aBase := i0 + 168
def aLo := i0 + 176
def nT := i0 + 184
def nU := i0 + 192
def nCost := i0 + 200
/-- The class of the instruction. -/
def nCls := i0 + 376
def maxUnits := 200000

def reg (i : E) : E := w8 (hp hRegs + .bin .lsh i 3)
def setReg (i v : E) : Stm := .st .b8 (hp hRegs + .bin .lsh (.bin .and i 15) 3) 0 v
/-- The words of a half, and of 16 bits, with their sign. -/
def signed32 (e : E) : E := .bin .xor e (.lit 0x80000000) - .lit 0x80000000
def low32 (e : E) : E := .bin .and e (.lit 0xffffffff)

/-! ## The program's memory -/

/-- Where the `aN` bytes at `aAt` are. They are in one region: the stack, the heap, the input or, to be read, the read-only data. -/
def placeF : Stm :=
  let region := .bin .rsh (at_ aAt) 32
  steps [
    .run (put aLo (low32 (at_ aAt))), .run (put aMost 0),
    .run (when (eq region 4) <| .all [put aBase (hd hInput), put aLenv (hd hInputLen), put aMost (hd hInputLen)]),
    .run (when (eq region 2) <| .all [put aBase (lit messageLen), put aLenv (hd hStack), put aMost (lit maxStack)]),
    .run (when (eq region 3) <| .all [put aBase (lit messageLen + hd hStack), put aLenv (hd hHeap), put aMost (lit maxHeap)]),
    .run (put nT (region - 2)),
    only (le (at_ nT) 2) [
      .run (put nU 0), .run (.unless (lt (at_ aLenv) (at_ aN)) <| .unless (lt (at_ aLenv - at_ aN) (at_ aLo)) <| put nU 1),
      only (eq (at_ nU) 0) [
        -- One that the region could have, where the account keeps less, is not the message's fault.
        .run (.unless (lt (at_ aMost) (at_ aN)) <| .unless (lt (at_ aMost - at_ aN) (at_ aLo)) <| .refuse 830), .ask fails (eq (at_ nU) 1)],
      .run (.all [put aOff (at_ aBase + at_ aLo), put aPtr (mem + at_ aOff)])],
    only (lt 2 (at_ nT)) [
      .ask fails (eq (at_ aW) 0), .run (put aBase 0), .run (.unless (eq (at_ pgVer) 3) <| put aBase (.lit 0x100000000)), .ask fails (le (at_ aBase) (at_ aAt)), .ask fails (le (at_ aN) (at_ pgRoN)),
      .ask fails (le (at_ aAt - at_ aBase) (at_ pgRoN - at_ aN)), .run (put aPtr (at_ pgRo + (at_ aAt - at_ aBase)))]]

/-- The place of `n` bytes at `a` to be read or written comes to `aPtr`. -/
def toRead (a n : E) : List Step := [.run (put aAt a), .run (put aN n), .run (put aW 0), callF fPlace]
def toWrite (a n : E) : List Step := [.run (put aAt a), .run (put aN n), .run (put aW 1), callF fPlace]
/-- A word of the program's memory, to `out`. -/
def readWord (a : E) (out : Nat) : List Step := toRead a 8 ++ [.run (put out (w8 (at_ aPtr)))]

/-! ## One instruction -/

/-- The operation of an instruction of class 4 or 7, on `nA` and `nB`: `nR`. -/
def aluF : Stm :=
  let k := at_ nKind
  let a := at_ nA
  let b := at_ nB
  let r (v : E) : Stm := put nR v
  let quotient (op : Bop) : Stm := .ite (eq b 0) (put nU 0) (divOp op nR nA nB)
  steps [
    .run (put nKind (.bin .rsh (at_ nOp) 4)), .run (put nU 1),
    only (eq (.bin .and (at_ nOp) 7) 7) [
      .run (choose k [
        (0, r (a + b)), (11, r b), (5, r (.bin .and a b)), (7, r (.bin .rsh a b)), (6, r (.bin .lsh a b)), (1, r (a - b)), (4, r (.bin .or a b)), (10, r (.bin .xor a b)), (2, r (a * b)),
        (12, r (.bin .arsh a b)), (8, r (0 - a) ++ when (ne (.bin .and (at_ nOp) 8) 0) (put nU 0)), (3, quotient .div), (9, quotient .mod)] (put nU 0))],
    only (eq (.bin .and (at_ nOp) 7) 4) [
      .run (put nT a), .run (put nA (low32 a)),
      -- The bytes' order.
      only (eq k 13) [
        .run (.all [
          put nU 0,
          when (eq (.bin .and (at_ nOp) 8) 0) <| .all [
            when (eq (at_ nImm) 16) <| r (.bin .and a 0xffff) ++ put nU 1, when (eq (at_ nImm) 32) <| r a ++ put nU 1, when (eq (at_ nImm) 64) <| r (at_ nT) ++ put nU 1],
          .unless (eq (.bin .and (at_ nOp) 8) 0) <| .all [
            when (eq (at_ nImm) 16) <| r (.bin .rsh (be64 (lit nT)) 48) ++ put nU 1, when (eq (at_ nImm) 32) <| r (.bin .rsh (be64 (lit nT)) 32) ++ put nU 1,
            when (eq (at_ nImm) 64) <| r (be64 (lit nT)) ++ put nU 1]])],
      only (ne k 13) [
        .run (put nB (low32 b)), .run (put nCost (.bin .and b 31)),
        .run (choose k [
          (0, r (signed32 (low32 (a + b)))), (11, r b), (1, r (signed32 (low32 (a - b)))), (2, r (signed32 (low32 (a * b)))), (4, r (.bin .or a b)), (5, r (.bin .and a b)),
          (6, r (low32 (.bin .lsh a (at_ nCost)))), (7, r (.bin .rsh a (at_ nCost))), (10, r (.bin .xor a b)),
          (12, r (low32 (.bin .arsh (signed32 a) (at_ nCost)))),
          (8, r (low32 (0 - a)) ++ when (ne (.bin .and (at_ nOp) 8) 0) (put nU 0)), (3, quotient .div), (9, quotient .mod)] (put nU 0))]],
    .ask fails (eq (at_ nU) 1)]

/-- Whether the test `nKind` holds of `nA` and `nB`, in `nR`. -/
def compareF : Stm :=
  let k := at_ nKind
  let a := at_ nA
  let b := at_ nB
  let on (i : Nat) (t : Test) : Nat × Stm := (i, when t (put nR 1))
  steps [
    .run (.all [
      put nR 0, put nU 1, choose k [on 1 (eq a b), on 5 (ne a b), on 2 (lt b a), on 3 (le b a), on 10 (lt a b), on 11 (le a b), on 4 (ne (.bin .and a b) 0), on 6 ⟨.sgt, a, b⟩, on 7 ⟨.sge, a, b⟩, on 12 ⟨.slt, a, b⟩,
      on 13 ⟨.sle, a, b⟩] (put nU 0)]),
    .ask fails (eq (at_ nU) 1)]

/-- Go on at the offset, where the test held, or at the next. -/
def jump : List Step := [callF fCompare, .run (put nPc (at_ nPc + 1)), .run (.unless (eq (at_ nR) 0) <| put nPc (at_ nPc + at_ nOff))]

/-- A frame more. -/
def pushF : Stm :=
  let f : E := hp hFrame + .bin .and (hd hDepth) 63 * 48
  steps [
    .ask fails (lt (hd hDepth + 1) (lit frames)),
    .run (.all [copy 40 f (hp (hRegs + 6)), .st .b8 f 40 (at_ nPc + 1), setHd hDepth (hd hDepth + 1), .unless (eq (at_ pgVer) 1) <| setHd (hRegs + 10) (hd (hRegs + 10) + 4096)])]

/-! ## The runtime's functions -/

/-- The run has so many units more to pay. -/
def pays (n : E) : List Step := [.run (put nCost n), .ask fails (le (at_ nCost) (lit maxUnits)), .run (put nSpent (at_ nSpent + at_ nCost)), .ask fails (le (at_ nSpent) (lit maxUnits))]
def r_ (i : Nat) : E := hd (hRegs + i)
def nDiv := i0 + 208
def nQ := i0 + 216
/-- `max(10, n / 250)`, to `nQ`. -/
def bulk (n : E) : Stm := .all [put nDiv 250, put nQ n, divOp .div nQ nQ nDiv, .unless (le 10 (at_ nQ)) <| put nQ 10]

/-- Whether the bytes from `tAt` to `tEnd` are UTF-8, in `tGood`: a first byte says how many follow and between which two the second is. -/
def tAt := i0 + 224
def tEnd := i0 + 232
def tGood := i0 + 240
def tFollow := i0 + 248
def tLo := i0 + 256
def tHi := i0 + 264
def tB := i0 + 272
def utf8F : Stm := .all [
  put tGood 1, put tFollow 0, put tLo 0x80, put tHi 0xbf,
  .unless (.mk .ge (at_ tAt) (at_ tEnd)) <| .loop (.all [
    put tB (w1 (at_ tAt)), put tAt (at_ tAt + 1),
    .unless (eq (at_ tFollow) 0) <| .all [
      .unless (le (at_ tLo) (at_ tB)) <| put tGood 0, .unless (le (at_ tB) (at_ tHi)) <| put tGood 0, put tLo 0x80, put tHi 0xbf, put tFollow (at_ tFollow - 1), put tB 0],
    .unless (lt (at_ tB) 0x80) <| .all [
      when (lt (at_ tB) 0xc2) <| put tGood 0, when (lt 0xf4 (at_ tB)) <| put tGood 0, put tFollow 1, .unless (lt (at_ tB) 0xe0) <| put tFollow 2, .unless (lt (at_ tB) 0xf0) <| put tFollow 3,
      when (eq (at_ tB) 0xe0) <| put tLo 0xa0, when (eq (at_ tB) 0xed) <| put tHi 0x9f, when (eq (at_ tB) 0xf0) <| put tLo 0x90, when (eq (at_ tB) 0xf4) <| put tHi 0x8f]]) (lt (at_ tAt) (at_ tEnd)),
  .unless (eq (at_ tFollow) 0) <| put tGood 0]

def sysNames : List Nat := [0x207559bd, 0x5c2a3178, 0x52ba5096, 0x717cc4a3, 0x434371f8, 0x3770fb22, 0x5fdcde31, 0x85532d94, 0xa22b9c85, 0xd7449092, 0xbf7188f6, 0x13c1b505, 0x9377323c, 0x48504a38]
def isName (i : Nat) : Test := eq (at_ nImm) (.lit (.ofNat (sysNames.getD i 0)))
def qP := i0 + 280
def rentKey : List UInt64 := [0x5c2c1917c9d5a706, 0xd2d6b12dc4c98c21, 0xa29b08eed8587ff1, 0x000000008ad9dbe3]

/-- What a function costs here (`syscall_price`), at `nT`. Whoever asks for more than any run may is refused when it is made. -/
def sysPrice : Stm :=
  let n (i out : Nat) : Stm := put out (r_ i) ++ .unless (le (r_ i) 0x10000) (put out 0x10000)
  .all [
    n 3 nQ, put nDiv 100, divOp .div nQ nQ nDiv, put nT (at_ nQ + lit prSyscall),
    when (isName 0) <| n 2 nQ ++ put nT (at_ nQ * 20 + lit prSyscall), when (isName 6) <| n 3 nQ ++ put nT (at_ nQ * 10 + lit prSyscall),
    when (isName 8) <| put nT (lit (60000 + prSyscall)), when (isName 9) <| put nT (lit (60000 + prSyscall))]

/-- The function named by the immediate, on the registers. Its result is at `nR`. -/
def syscallF : Stm :=
  let n := r_ 3
  steps [
    .run (put nR 0), .run (put nU 0), .run (.all <| (List.range 12).map fun i => when (isName i) <| put nU 1), .ask fails (eq (at_ nU) 1),
    only (isName 0) <| [.run (put nT (r_ 2)), .run (.unless (le 100 (at_ nT)) <| put nT 100)] ++ pays (at_ nT) ++ [
      only (ne (r_ 2) 0) <| toRead (r_ 1) (r_ 2) ++ [.run (put tAt (at_ aPtr)), .run (put tEnd (at_ aPtr + r_ 2)), .run (.call fUtf8), .ask fails (eq (at_ tGood) 1)]],
    only (isName 1) (pays 100), only (isName 2) (pays 100), only (isName 7) (pays 100 ++ [.run (put nR 1)]),
    .run (put nU 0), .run (when (isName 3) <| put nU 1), .run (when (isName 4) <| put nU 1),
    only (eq (at_ nU) 1) <| [.run (bulk n)] ++ pays (at_ nQ) ++ [
      only (ne n 0) <| [
        only (isName 3) [.run (put nT (r_ 1 - r_ 2)), .run (when (lt (r_ 1) (r_ 2)) <| put nT (r_ 2 - r_ 1)), .ask fails (le n (at_ nT))]] ++
        toRead (r_ 2) n ++ [.run (put qP (at_ aPtr))] ++ toWrite (r_ 1) n ++ [.run (intoBy sysMemmove (at_ aOff) (at_ qP) n)]],
    only (isName 5) <| [.run (bulk n)] ++ pays (at_ nQ) ++ [only (ne n 0) <| toWrite (r_ 1) n ++ [.run (intoBy Vault.sysMemset (at_ aOff) (.bin .and (r_ 2) 0xff) n)]],
    only (isName 6) <| [.run (bulk n)] ++ pays (at_ nQ) ++ [
      .run (put tCmp 0),
      only (ne n 0) <| toRead (r_ 1) n ++ [.run (put qP (at_ aPtr))] ++ toRead (r_ 2) n ++ [.run (.sys Vault.sysMemcmp [at_ qP, at_ aPtr, n, lit tCmp])],
      .ask fails (eq (.bin .and (r_ 4) 3) 0)] ++ toWrite (r_ 4) 4 ++ [.run (into (at_ aOff) 4 [(.b4, 0, w4 (lit tCmp))])],
    only (isName 10) <| pays 124 ++ [.ask fails (eq (.bin .and (r_ 1) 7) 0)] ++ toWrite (r_ 1) 24 ++ [.run (intoCopy (at_ aOff) 24 claims (hw hRent))],
    only (isName 11) <| [.run (bulk (r_ 4))] ++ pays (at_ nQ + 100) ++ toRead (r_ 1) 32 ++ [
      .ask fails (eq (keyIs (at_ aPtr) rentKey) 0), .ask fails (ne (r_ 4) 0), .ask fails (le (r_ 4) 17), .ask fails (le n (17 - r_ 4))] ++ toWrite (r_ 2) (r_ 4) ++ [
      .run (intoBy Vault.sysMemcpy (at_ aOff) (hp hRent + n) (r_ 4))]]

/-! ### Addresses -/

def dN := i0 + 288
def dI := i0 + 296
def dA := i0 + 304
def dLenv := i0 + 312
def dProg := i0 + 320

/-- The seeds of the `dN` descriptions at `dA` in the program's memory, each a place and a length of at most 32 bytes, as slices here. -/
def seedsAt_ : List Step := [
  .run (put dI 0),
  only (ne (at_ dN) 0) [rounds (
    toRead (at_ dA + .bin .lsh (at_ dI) 4) 16 ++ [.run (put qP (w8 (at_ aPtr))), .run (put dLenv (w8 (at_ aPtr) 8)), .ask fails (le (at_ dLenv) 32), .run (put aPtr (lit heap)),
      only (ne (at_ dLenv) 0) (toRead (at_ qP) (at_ dLenv)),
      .run (.st .b8 (lit slices + .bin .lsh (.bin .and (at_ dI) 15) 4) 0 (at_ aPtr)), .run (.st .b8 (lit slices + .bin .lsh (.bin .and (at_ dI) 15) 4) 8 (at_ dLenv)), .run (put dI (at_ dI + 1))]) (lt (at_ dI) (at_ dN))]]

/-- The program asks for an address of some seeds, or looks for one: the first of the seeds with 255, 254 and so on after them that is no point of the curve. The runtime's own function finds it here;
the units are taken for its trials when it has been found, and where they do not reach this is begun again by the next call. -/
def addressF : Stm := steps <| [
  .run (put dN (r_ 2)), .run (put dA (r_ 1)), .run (put nT 16), .run (when (isName 13) <| put nT 15), .ask fails (le (at_ dN) (at_ nT)),
  .run (put nU (.bin .and (r_ 1) 7)), .run (when (eq (at_ dN) 0) <| put nU 0), .ask fails (eq (at_ nU) 0)] ++ seedsAt_ ++ toRead (r_ 3) 32 ++ [
  .run (copy 32 (lit dKey) (at_ aPtr)), .ask spentAll (le (lit (prTrial * 16)) (at_ gUnits)),
  only (isName 12) <| [.run (derive (at_ dN) (lit dKey))] ++ pays 1500 ++ [
    .run (put gUnits (at_ gUnits - lit prTrial)), .run (put nR 1),
    only (eq (at_ uAns) 0) <| toWrite (r_ 4) 32 ++ [.run (intoCopy (at_ aOff) 32 (lit pdaAt)), .run (put nR 0)]],
  only (isName 13) <| [
    .run (.sys Vault.sysFindPda [lit slices, at_ dN, lit dKey, lit pdaAt, lit bumpAt]), .run (put nT (256 - w1 (lit bumpAt))), .ask spentAll (le (at_ nT * lit prTrial) (at_ gUnits))] ++ pays (at_ nT * 1500) ++ [
    .run (put gUnits (at_ gUnits - at_ nT * lit prTrial))] ++ toWrite (r_ 5) 1 ++ [
    -- The runtime compares the places in their regions, whatever the regions.
    .run (put nU 1), .run (.unless (lt (low32 (r_ 5)) (low32 (r_ 4))) <| .unless (le (low32 (r_ 4) + 32) (low32 (r_ 5))) <| put nU 0), .ask fails (eq (at_ nU) 1), .run (put qP (at_ aOff))] ++
    toWrite (r_ 4) 32 ++ [.run (intoCopy (at_ aOff) 32 (lit pdaAt)), .run (into (at_ qP) 1 [(.b1, 0, w1 (lit bumpAt))]), .run (put nR 0)]]
where dKey := i0 + 328

/-! ### An invocation -/

def j0 := g + 6800
def jC := j0
def jTo := j0 + 8
def jMetas := j0 + 40
def jMetasN := j0 + 48
def jData := j0 + 56
def jDataN := j0 + 64
def jInfos := j0 + 72
def jInfosN := j0 + 80
def jSize := j0 + 88
def jI := j0 + 96
def jP := j0 + 104
def jCost := j0 + 112
def jKey := j0 + 120
def jIdx := j0 + 152
def jImg := j0 + 160
def jInput := j0 + 168
def jInfo := j0 + 176
def jLenAt := j0 + 184
def jLenv := j0 + 192
def jX := j0 + 200
def jY := j0 + 208
def jW := j0 + 216
def jS := j0 + 224
def jOwner := j0 + 232
def jK := j0 + 264
def jN := j0 + 272
/-- The addresses that the seeds sign for, at most four; and of each role where its account is in the input, where the length that the program believes in is, and that length. -/
def jSigns := j0 + 280
def jSeen := jSigns + 128
def maxInfos := 64

/-- The place in the message of the key at `k`, of those that the instruction names, to `jIdx`. -/
def placeOf (k : E) : List Step := [
  .run (put acAt 0), .run (put jIdx (.lit maxWord)),
  .run (.unless (eq (at_ xNa) 0) <| .loop (.all [
    .unless (ne (at_ jIdx) (.lit maxWord)) <| .unless (ne (keyDiff (mKey (acc (at_ acAt))) k) 0) <| put jIdx (acc (at_ acAt)), put acAt (at_ acAt + 1)]) (lt (at_ acAt) (at_ xNa))),
  .ask fails (ne (at_ jIdx) (.lit maxWord))]

/-- Where the account at place `jIdx` begins in the input, as the program has it: `jInput`. -/
def inputOf : List Step := [
  .run (put jInput (.lit 0x400000008)), .run (put zN 0), .run (put jX 0),
  .run (.loop (.all [
    put acJ (at_ zN), .call fEarlier,
    .unless (eq (at_ jX) 1) <| .all [
      .unless (eq (at_ acAt) (at_ zN)) <| put jInput (at_ jInput + 8),
      .unless (ne (at_ acAt) (at_ zN)) <| .all [
        put jX 2, .unless (ne (acc (at_ zN)) (at_ jIdx)) <| put jX 1,
        .unless (eq (at_ jX) 1) <| .all [find (acc (at_ zN)), put jY 0, .unless (eq (at_ fiP) 0) <| put jY (im fiP iLaid), put jInput (at_ jInput + 96 + padded (at_ jY) + lit growth)]]],
    put zN (at_ zN + 1)]) (lt (at_ zN) (at_ xNa))),
  .ask fails (eq (at_ jX) 1)]

def seen (i : E) (o : Nat) : E := w8 (lit jSeen + i * 24) o

/-- The running program invokes the System program or the ledger's bridge, by either of the runtime's two calls: what it changed so far is the accounts', the instruction is carried out on them, and the
program finds in its input what they are then. -/
def invokeF : Stm :=
  let c : Test := eq (at_ jC) 1
  let rust : Test := eq (at_ jC) 0
  let ro (o : Nat) : E := w8 (roleAt (at_ jI)) o
  let info := at_ jInfo
  steps <| [
    .run (put jC 0), .run (when (isName 8) <| put jC 1), .run (put jSize 48), .run (when c <| put jSize 56),
    only c <| readWord (r_ 1) qP ++ toRead (at_ qP) 32 ++ [.run (copy 32 (lit jTo) (at_ aPtr))] ++ readWord (r_ 1 + 8) jMetas ++ readWord (r_ 1 + 16) jMetasN ++ readWord (r_ 1 + 24) jData ++ readWord (r_ 1 + 32) jDataN,
    only rust <| toRead (r_ 1 + 48) 32 ++ [.run (copy 32 (lit jTo) (at_ aPtr))] ++ readWord (r_ 1) jMetas ++ readWord (r_ 1 + 16) jMetasN ++ readWord (r_ 1 + 24) jData ++ readWord (r_ 1 + 40) jDataN,
    .run (put jInfos (r_ 2)), .run (put jInfosN (r_ 3)),
    .run (put nU (.bin .or (.bin .or (r_ 1) (r_ 2)) (r_ 4))), .run (when c <| put nU (.bin .or (at_ nU) (at_ jMetas))), .ask fails (eq (.bin .and (at_ nU) 7) 0),
    .ask fails (le (at_ jInfosN) (lit maxInfos)), .ask fails (le (r_ 5) 4), .ask fails (le (at_ jMetasN) (lit maxRoles)), .ask fails (le (at_ jDataN) (lit growth)),
    .ask fails (lt (at_ jInfos) (.lit 0x400000000)), .ask fails (lt (at_ jInfos + at_ jInfosN * at_ jSize) (.lit 0x400000000)),
    .run (put uBridge 0), .run (when (eq (keyIs (lit jTo) bridgeKey) 0) <| put uBridge 1), .run (put nU (at_ uBridge)), .run (when (eq (keyIs (lit jTo) systemKey) 0) <| put nU 1), .ask fails (eq (at_ nU) 1)] ++
  placeOf (lit jTo) ++ [
    -- Whom its seeds sign for.
    .run (put jS 0),
    only (ne (r_ 5) 0) [rounds (
      readWord (r_ 4 + .bin .lsh (at_ jS) 4) jX ++ readWord (r_ 4 + .bin .lsh (at_ jS) 4 + 8) dN ++ [.run (put dA (at_ jX)), .ask fails (le (at_ dN) 16), .ask fails (eq (.bin .and (at_ dA) 7) 0)] ++ seedsAt_ ++ [
        .run (derive (at_ dN) (mKey (at_ xProg))), .ask fails (eq (at_ uAns) 0), .run (copy 32 (lit jSigns + .bin .lsh (.bin .and (at_ jS) 3) 5) (lit pdaAt)), .run (put jS (at_ jS + 1))]) (lt (at_ jS) (r_ 5))],
    -- Its accounts, with no more than the program's own rights.
    .run (put uN (at_ jMetasN)), .run (put jI 0),
    only (ne (at_ jMetasN) 0) [rounds ([
      only c <| readWord (at_ jMetas + .bin .lsh (at_ jI) 4) qP ++ toRead (at_ qP) 32 ++ [.run (copy 32 (lit jKey) (at_ aPtr))] ++ toRead (at_ jMetas + .bin .lsh (at_ jI) 4 + 8) 2 ++ [
        .run (put jW (w1 (at_ aPtr))), .run (put jK (w1 (at_ aPtr) 1))],
      only rust <| toRead (at_ jMetas + at_ jI * 34) 32 ++ [.run (copy 32 (lit jKey) (at_ aPtr))] ++ toRead (at_ jMetas + at_ jI * 34 + 32) 2 ++ [
        .run (put jW (w1 (at_ aPtr) 1)), .run (put jK (w1 (at_ aPtr)))],
      .ask fails (le (at_ jW) 1), .ask fails (le (at_ jK) 1)] ++ placeOf (lit jKey) ++ [
      only (eq (at_ jW) 1) [.run (writable tMay (at_ jIdx)), .ask fails (eq (at_ tMay) 1)],
      only (eq (at_ jK) 1) [
        .run (put nU 0), .run (when (lt (at_ jIdx) (at_ mSign)) <| put nU 1),
        .run (.all ((List.range 4).map fun i => .unless (le (r_ 5) (lit i)) <| .unless (ne (keyDiff (lit (jSigns + 32 * i)) (lit jKey)) 0) <| put nU 1)), .ask fails (eq (at_ nU) 1)],
      .run (setRole (at_ jI) (at_ jIdx) (at_ jW) (at_ jK)), .run (put jI (at_ jI + 1))]) (lt (at_ jI) (at_ jMetasN)),
      -- One that is named twice has the rights of both.
      .run (put jI 0), .run (.loop (.all [
        put jX 0, .loop (.all [
          .unless (ne (w8 (roleAt (at_ jX))) (ro 0)) <| .all [
            put jW (.bin .or (w8 (roleAt (at_ jX)) 8) (ro 8)), put jK (.bin .or (w8 (roleAt (at_ jX)) 16) (ro 16)), .st .b8 (roleAt (at_ jI)) 8 (at_ jW), .st .b8 (roleAt (at_ jI)) 16 (at_ jK)],
          put jX (at_ jX + 1)]) (lt (at_ jX) (at_ uN)),
        put jI (at_ jI + 1)]) (lt (at_ jI) (at_ uN)))],
    .run (.all [
      put nDiv 250, put jX (at_ jDataN), divOp .div jX jX nDiv, put jCost (946 + at_ jX), put jX (at_ jMetasN * 34), divOp .div jX jX nDiv, put jCost (at_ jCost + at_ jX), put jX (at_ jInfosN * 80),
      divOp .div jX jX nDiv, put jCost (at_ jCost + at_ jX), zero (24 * maxRoles) (lit jSeen), put jI 0]),
    -- What the program changed of them, as it finds them in its input.
    only (ne (at_ uN) 0) [rounds [
      .run (put jX 0), .run (put jN 0), .run (.unless (eq (at_ jI) 0) <| .loop (.all [.unless (ne (w8 (roleAt (at_ jX))) (ro 0)) <| put jN 1, put jX (at_ jX + 1)]) (lt (at_ jX) (at_ jI))),
      .run (find (ro 0)), .run (put jImg (at_ fiP)), .run (when (eq (at_ fiP) 0) <| put jN 1), .run (put jIdx (ro 0)),
      only (eq (at_ jN) 0) <| inputOf ++ [
        -- What it says of the account: the first that has its key.
        .run (put jInfo 0), .run (put jP (at_ jInfos)), .run (put jX 0), .ask fails (ne (at_ jInfosN) 0),
        rounds [
          .run (put jW 0),
          -- A place that is none is no key, and no fault.
          .sub (steps (readWord (at_ jP) qP ++ toRead (at_ qP) 32 ++ [.run (when (eq (keyDiff (at_ aPtr) (mKey (at_ jIdx))) 0) <| put jW 1)]) ++ put gErr 0),
          .run (when (eq (at_ jW) 1) <| put jInfo (at_ jP)), .run (put jP (at_ jP + at_ jSize)), .run (put jX (at_ jX + 1)), .run (when (ne (at_ jInfo) 0) <| put jX (at_ jInfosN))] (lt (at_ jX) (at_ jInfosN)),
        .ask fails (ne (at_ jInfo) 0),
        only c <| readWord (info + 8) jX ++ readWord (info + 24) jY ++ readWord (info + 32) jK ++ [.run (put jLenAt (info + 16))],
        only rust <| readWord (info + 8) jX ++ readWord (info + 16) jY ++ [
          .run (put jX (at_ jX + 24)), .run (put jY (at_ jY + 24)), .ask fails (eq (.bin .and (.bin .or (at_ jX) (at_ jY)) 7) 0), .ask fails (lt (at_ jX) (.lit 0x400000000)), .ask fails (lt (at_ jY) (.lit 0x400000000)),
          .run (put jLenAt (at_ jY + 8))] ++ readWord (at_ jX) jX ++ readWord (at_ jY) jY ++ readWord (info + 24) jK,
        .ask fails (eq (at_ jX) (at_ jInput + 72)), .ask fails (eq (at_ jY) (at_ jInput + 88)), .ask fails (eq (at_ jK) (at_ jInput + 40))] ++ readWord info jX ++ [.ask fails (eq (at_ jX) (at_ jInput + 8))] ++
        readWord (at_ jLenAt) jLenv ++ toWrite (at_ jLenAt) 8 ++ [
        .ask fails (le (at_ jLenv) (im jImg iLaid + lit growth)), .run (put nDiv 250), .run (divOp .div jX jLenv nDiv), .run (put jCost (at_ jCost + at_ jX))] ++
        readWord (at_ jInput + 72) tLam ++ toRead (at_ jInput + 40) 32 ++ [.run (copy 32 (lit jOwner) (at_ aPtr)), .run (put aPtr (lit heap)), only (ne (at_ jLenv) 0) (toRead (at_ jInput + 88) (at_ jLenv)),
        .run (put tNew (at_ aPtr)), .run (put tNewN (at_ jLenv)), .run (put tOwn (lit jOwner)), .run (put tImg (at_ jImg)), .run (writable tMay (at_ jIdx)), callF fPut,
        .run (.st .b8 (lit jSeen + .bin .and (at_ jI) 15 * 24) 0 (at_ jInput)), .run (.st .b8 (lit jSeen + .bin .and (at_ jI) 15 * 24) 8 (at_ jLenAt)), .run (.st .b8 (lit jSeen + .bin .and (at_ jI) 15 * 24) 16 (at_ jLenv))],
      .run (put jI (at_ jI + 1))] (lt (at_ jI) (at_ uN))],
    -- All that the running instruction has adds up to what it had.
    .run (put zSum 0), .run (put zSumHi 0),
    eachAccount [] [.run (put zLam 1), .run (.unless (eq (at_ fiP) 0) <| put zLam (im fiP iLamports)), .run (addSum (at_ zLam))],
    .ask fails (eq (at_ zSum) (hd hStart)), .ask fails (eq (at_ zSumHi) (hd (hStart + 1)))] ++ traced ++ [
    .run (put aPtr (lit heap)), only (ne (at_ jDataN) 0) (toRead (at_ jData) (at_ jDataN)), .run (put uDat (at_ aPtr)), .run (put uLen (at_ jDataN)), callF fRule, .run (put jCost (at_ jCost + at_ uCost))] ++
  pays (at_ jCost) ++ [
    -- The program finds what became of those that could change.
    .run (put jI 0),
    only (ne (at_ uN) 0) [rounds [
      .run (put jInput (seen (at_ jI) 0)), .run (put jLenAt (seen (at_ jI) 8)), .run (put jLenv (seen (at_ jI) 16)), .run (put jN (ro 8)), .run (when (eq (at_ jInput) 0) <| put jN 0),
      only (eq (at_ jN) 1) <| [.run (find (ro 0)), .run (put jImg (at_ fiP)), .ask fails (ne (at_ jImg) 0), .ask fails (le (im jImg iLen) (im jImg iLaid + lit growth))] ++
        toWrite (at_ jInput + 72) 8 ++ [.run (into (at_ aOff) 8 [(.b8, 0, im jImg iLamports)])] ++ toWrite (at_ jInput + 40) 32 ++ [.run (intoCopy (at_ aOff) 32 (at_ jImg) (8 * iOwner)),
        only (lt (im jImg iLen) (at_ jLenv)) <| toWrite (at_ jInput + 88 + im jImg iLen) (at_ jLenv - im jImg iLen) ++ [.run (intoBy Vault.sysMemset (at_ aOff) 0 (at_ jLenv - im jImg iLen))]] ++
        toWrite (at_ jInput + 80) 8 ++ [.run (into (at_ aOff) 8 [(.b8, 0, im jImg iLen)])] ++ toWrite (at_ jLenAt) 8 ++ [.run (into (at_ aOff) 8 [(.b8, 0, im jImg iLen)]),
        only (ne (im jImg iLen) 0) <| toWrite (at_ jInput + 88) (im jImg iLen) ++ [.run (intoBy Vault.sysMemcpy (at_ aOff) (mem + im jImg iAt) (im jImg iLen))]],
      .run (put jI (at_ jI + 1))] (lt (at_ jI) (at_ uN))],
    .run (put nR 0)]

/-! ## The run -/

/-- The word of the memory at a register's place, to another. -/
def loads : List Step :=
  let op := at_ nOp
  let next : Stm := put nPc (at_ nPc + 1)
  [
      .ask fails (lt (at_ nDst) 10), .run (put aAt (reg (at_ nSrc) + at_ nOff)), .run (put aW 0), .run (put aN 0),
      .run (.all [when (eq op 0x79) <| put aN 8, when (eq op 0x71) <| put aN 1, when (eq op 0x61) <| put aN 4, when (eq op 0x69) <| put aN 2]), .ask fails (ne (at_ aN) 0), callF fPlace,
      .run (.all [
        when (eq op 0x79) <| put nR (w8 (at_ aPtr)), when (eq op 0x71) <| put nR (w1 (at_ aPtr)), when (eq op 0x61) <| put nR (w4 (at_ aPtr)), when (eq op 0x69) <| put nR (w2 (at_ aPtr)),
        setReg (at_ nDst) (at_ nR), next])]

/-- A register or a constant, to the memory. -/
def stores : List Step :=
  let op := at_ nOp
  let next : Stm := put nPc (at_ nPc + 1)
  [
      .ask fails (le 0x60 op), .ask fails (lt op 0x80),
      .run (.all [
        when (eq (at_ nCls) 3) <| put nB (reg (at_ nSrc)), when (eq (at_ nCls) 2) <| put nB (at_ nSimm), put aAt (at_ nA + at_ nOff), put aW 1, put nT (.bin .and op 0x18), put nQ (at_ nT),
        when (eq (at_ nT) 0x18) <| put aN 8, when (eq (at_ nT) 0) <| put aN 4, when (eq (at_ nT) 8) <| put aN 2, when (eq (at_ nT) 0x10) <| put aN 1]), callF fPlace,
      .run (.all [
        when (eq (at_ aN) 8) <| into (at_ aOff) 8 [(.b8, 0, at_ nB)], when (eq (at_ aN) 4) <| into (at_ aOff) 4 [(.b4, 0, at_ nB)], when (eq (at_ aN) 2) <| into (at_ aOff) 2 [(.b2, 0, at_ nB)],
        when (eq (at_ aN) 1) <| into (at_ aOff) 1 [(.b1, 0, at_ nB)], next])]

/-- A constant of 64 bits, in two places of the code. -/
def constant : List Step :=
  let op := at_ nOp
  [
      .ask fails (eq op 0x18), .ask fails (lt (at_ nPc + 1) (at_ pgN)), .ask fails (ne (at_ nDst) 10), .run (put nT (w8 (at_ pgCode + .bin .lsh (at_ nPc) 3) 8)), .ask fails (eq (.bin .and (at_ nT) 0xff) 0),
      .run (setReg (at_ nDst) (.bin .or (at_ nImm) (.bin .lsh (.bin .rsh (at_ nT) 32) 32))), .run (put nPc (at_ nPc + 2))]

/-- A jump by the low halves of its operands, which the third version has. -/
def halves : List Step :=
  let op := at_ nOp
  [
      .ask fails (eq (at_ pgVer) 3), .run (put nKind (.bin .rsh op 4)), .run (put nU 0), .run (.all ([6, 7, 12, 13].map fun k => when (eq (at_ nKind) (lit k)) <| put nU 1)),
      .run (put nA (low32 (at_ nA))), .run (put nB (low32 (at_ nB))), .run (when (eq (at_ nU) 1) <| put nA (signed32 (at_ nA)) ++ put nB (signed32 (at_ nB)))] ++ jump

def jKind := i0 + 360
/-- Jumps, calls, the runtime's functions and the end. -/
def jumps : List Step :=
  let op := at_ nOp
  let next : Stm := put nPc (at_ nPc + 1)
  [
      .run (put nT 0), .run (when (eq op 0x95) <| put nT 1), .run (when (eq op 0x8d) <| put nT 2),
      .run (when (eq op 0x85) <| .all [put nT 5, .unless (eq (at_ pgVer) 3) <| put nT 4, when (eq (at_ nSrc) 0) <| put nT 4, when (eq (at_ nSrc) 1) <| put nT 3]), .run (when (eq op 5) <| put nT 6),
      .run (put nQ (at_ nT)),
      only (eq (at_ nQ) 0) <| .run (put nKind (.bin .rsh op 4)) :: jump,
      only (eq (at_ nQ) 6) [.run (put nPc (at_ nPc + 1 + at_ nOff))],
      -- A jump of the one other form is none.
      .ask fails (ne (at_ nQ) 5),
      only (eq (at_ nQ) 1) [
        .run (put nDone 1),
        .run (.unless (eq (hd hDepth) 0) <| .all [
          put nDone 0, setHd hDepth (hd hDepth - 1), copy 40 (hp (hRegs + 6)) (hp hFrame + hd hDepth * 48), put nPc (w8 (hp hFrame + hd hDepth * 48) 40)])],
      only (eq (at_ nQ) 3) [callF fPush, .run (put nPc (at_ nPc + 1 + at_ nSimm))],
      only (eq (at_ nQ) 2) [
        .run (put nT (at_ nImm)), .run (when (eq (at_ pgVer) 3) <| put nT (at_ nDst)), .ask fails (lt (at_ nT) 10), .run (put nA (reg (at_ nT))), .ask fails (le (.lit 0x100000000) (at_ nA)), callF fPush,
        .run (put nPc (.bin .rsh (at_ nA - .lit 0x100000000) 3))],
      only (eq (at_ nQ) 4) <| [
        .run sysPrice, .ask spentAll (le (at_ nT) (at_ gUnits)), .run (put gUnits (at_ gUnits - at_ nT)), .run (put nQ 1), .run (when (isName 8) <| put nQ 2), .run (when (isName 9) <| put nQ 2),
        .run (when (isName 12) <| put nQ 3), .run (when (isName 13) <| put nQ 3), .run (put jKind (at_ nQ)),
        only (eq (at_ jKind) 1) [callF fSyscall], only (eq (at_ jKind) 2) [callF fInvoke], only (eq (at_ jKind) 3) [callF fAddress], .run (setHd hRegs (at_ nR)), .run next]]

/-- One instruction, or a call of the runtime. `nDone` is 1 when the program came to its end. -/
def oneStep : List Step :=
  let op := at_ nOp
  take (lit prStep) ++ [
    .ask fails (lt (at_ nSpent) (lit maxUnits)), .ask fails (lt (at_ nPc) (at_ pgN)), .run (.all [
      put nRaw (w8 (at_ pgCode + .bin .lsh (at_ nPc) 3)), put nOp (.bin .and (at_ nRaw) 0xff), put nDst (.bin .and (.bin .rsh (at_ nRaw) 8) 15), put nSrc (.bin .and (.bin .rsh (at_ nRaw) 12) 15),
      put nOff (.bin .xor (.bin .and (.bin .rsh (at_ nRaw) 16) 0xffff) 0x8000 - 0x8000), put nImm (.bin .rsh (at_ nRaw) 32), put nSimm (signed32 (at_ nImm))]),
    .ask fails (le (at_ nDst) 10), .ask fails (le (at_ nSrc) 10),
    .run (.all [put nSpent (at_ nSpent + 1), put nA (reg (at_ nDst)), put nB (at_ nSimm), .unless (eq (.bin .and op 8) 0) <| put nB (reg (at_ nSrc)), put nCls (.bin .and op 7)]),
    pick (at_ nCls) [(7, [callF fAluTo]), (1, loads), (3, stores), (2, stores), (5, jumps), (4, [callF fAluTo]), (6, halves)] constant]

/-- An operation, and its register. -/
def aluToF : Stm := steps [
  .run (put nU 0), .run (when (ne (at_ nDst) 10) <| put nU 1),
  .run (when (eq (at_ pgVer) 1) <| when (eq (at_ nOp) 7) <| when (eq (.bin .and (at_ nImm) 63) 0) <| put nU 1), .ask fails (eq (at_ nU) 1),
  callF fAlu, .run (setReg (at_ nDst) (at_ nR)), .run (put nPc (at_ nPc + 1))]

/-- The state is kept when the units are spent: nothing of the instruction that did not fit was done but its count. -/
def runF : Stm := steps [
  .run (put xPos (hd hNext)), callF fInstr, .run (must 832 (ne (at_ pgAt) 0)), .run (must 832 (eq (keyDiff (at_ pgAt) (mKey (at_ xProg)) 8 0) 0)),
  .run (put nPc (hd hPc)), .run (put nSpent (hd hSpent)), .run (put nDone 0),
  .sub (steps [rounds (.run (put nKept (at_ nSpent)) :: oneStep) (eq (at_ nDone) 0)] ++ .unless (eq (at_ gErr) (lit spentAll)) (put nKept (at_ nSpent)) ++ setHd hPc (at_ nPc) ++ setHd hSpent (at_ nKept)),
  .ask fails (eq (hd hRegs) 0), callF fLeave]
where nKept := i0 + 368

def machineParts : List Stm := [placeF, runF, aluF, compareF, pushF, syscallF, addressF, invokeF, utf8F, aluToF]

end SolanaLift.Shown

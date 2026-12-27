-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Message

/-!
# A message is carried out

From the accounts as they were to those it leaves (`dsig_solana_wire::claim_run::Tx`): the fee, then its instructions one after another, then the claim. An instruction of the System program or of the
ledger's bridge is a rule here (`moved`, `rule`), and any other runs its program's bytecode (`Shown.Machine`) on an input that is laid out as the loader does (`enter`); what the program leaves in it is
what the accounts are, where the runtime allows that (`put`, `leave`).

`gErr` says what became of each piece: it was done, the message does not run, or the units of this call are spent and the next call goes on.
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def fFind := fBase + 16
def fMoved := fBase + 17
def fKept := fBase + 18
def fPay := fBase + 19
def fRule := fBase + 20
def fPut := fBase + 21
def fEnter := fBase + 22
def fLeave := fBase + 23
def fExit := fBase + 24
def fFinish := fBase + 25
def fWalk := fBase + 26
def fLeaves := fBase + 27
def fEarlier := fBase + 28

/-! ## The units of a call (`claim_run::price`) -/

def prCall := 12000
def prBlock := 6600
def prStep := 190
def prSyscall := 900
def prTrial := 2500
def prInstruction := 20000

/-- Take so many units, or stop for now. -/
def take (n : E) : List Step := [.ask spentAll (le n (at_ gUnits)), .run (put gUnits (at_ gUnits - n))]


def w0 := g + 4800
/-- The place of an account in the message; its words, or zero where the message does not write it. -/
def fiI := w0
def fiP := w0 + 8
def fiJ := w0 + 16

def findF : Stm := .all [
  put fiP 0, put fiJ 0, .unless (eq (hd hImages) 0) <| .loop (.all [
    .unless (ne (w8 (imageAt (at_ fiJ))) (at_ fiI)) <| put fiP (imageAt (at_ fiJ)), put fiJ (at_ fiJ + 1)]) (lt (at_ fiJ) (hd hImages))]
def find (i : E) : Stm := put fiI i ++ .call fFind

/-- The key at `fiI` has a leg: its words, or zero. -/
def findCall (k : E) : Stm := .all [
  put fiP 0, put fiJ 0, .unless (eq (hd hCalls) 0) <| .loop (.all [
    .unless (ne (keyDiff (callAt (at_ fiJ)) k) 0) <| put fiP (callAt (at_ fiJ)), put fiJ (at_ fiJ + 1)]) (lt (at_ fiJ) (hd hCalls))]

/-- Of the instruction's accounts, the first that is the one numbered `acJ`: `acAt` is its number there. -/
def acJ := w0 + 24
def acAt := w0 + 32
def earlierF : Stm := .all [
  put acAt 0, .unless (eq (w1 (at_ xAcc)) (w1 (at_ xAcc + at_ acJ))) <|
    .loop (put acAt (at_ acAt + 1)) (ne (w1 (at_ xAcc + at_ acAt)) (w1 (at_ xAcc + at_ acJ)))]

/-! ## What the System program and the bridge move -/

/-- Whether the instruction moves lamports; how many; whether out of the ledger, and to whom. -/
def vIs := w0 + 40
def vAmt := w0 + 48
def vEx := w0 + 56
def vTo := w0 + 64
def vI := w0 + 72
def vOk := w0 + 80
/-- The phase that a walk over the accounts began in. -/
def lPhase := w0 + 88

/-- An instruction for a program above (`bridge_vault::Call`), of the bytes from `d` to the data's end: whether it is one, in `vOk`. -/
def asked (d n : E) : Stm := .all [
  put vOk 0, .unless (lt n 34) <| .unless (lt 1 (w1 d 32)) <| .unless (lt 16 (w1 d 33)) <| .unless (lt n (34 + w1 d 33 * 33)) <| .unless (lt 512 (n - (34 + w1 d 33 * 33))) <| .all [
    put vOk 1, put vI 0, .unless (eq (w1 d 33) 0) <| .loop (.all [.unless (le (w1 (d + 34 + at_ vI * 33) 32) 1) <| put vOk 0, put vI (at_ vI + 1)]) (lt (at_ vI) (w1 d 33))]]

/-- `moved`, of the instruction that was read. Those that make an account or take an empty address are `rule`'s. -/
def movedF : Stm :=
  let k := mKey (at_ xProg)
  let d := at_ xDat
  let n := at_ xNd
  let out : Stm := .all [put vIs 1, put vAmt (w8 d 1), put vEx 1, put vTo (d + 9), put vOk 1]
  steps [
    .run (put vIs 0), .run (put vEx 0),
    .run (when (eq (keyIs k systemKey) 0) <| when (eq n 12) <| when (eq (w4 d) 2) <| put vIs 1 ++ put vAmt (w8 d 4)),
    only (eq (keyIs k bridgeKey) 0) [
      .run (put vOk 0),
      .run (when (eq n 1) <| need_ [70, 77] (w1 d) (put vOk 1)),
      .run (when (eq n 59) <| when (eq (w1 d) 0) <| .all [put vIs 1, put vAmt (w8 d 1), put vOk 1]),
      .run (when (eq n 41) <| need_ [1, 4] (w1 d) out),
      .run (when (lt 41 n) <| when (eq (w1 d) 2) <| when (ne (w8 d 1) 0) <| .all [asked (d + 41) (n - 41), when (eq (at_ vOk) 1) out]),
      .ask fails (eq (at_ vOk) 1)]]
where
  need_ (l : List Nat) (v : E) (s : Stm) : Stm := .all <| l.map fun x => when (eq v (lit x)) s

/-! ## Accounts that stay -/

/-- The words of the account in question. -/
def kImg := w0 + 96
def kPer := w0 + 104
def kA := w0 + 112
def kB := w0 + 120
def kOk := w0 + 128

/-- Whether an account of the owner at `o` without lamports is gone (`crossing::ends`): `out` is set to 0 where it is not. -/
def mayOwn (o : E) (out : Nat) : Stm := .all [
  .unless (ne (keyIs o belowKey) 0) <| put out 0, .unless (ne (tokenDiff o 0 0) 0) <| put out 0, .unless (ne (tokenDiff o 0 1) 0) <| put out 0]
def ends (p out : Nat) : Stm := .all [
  put out 1, .unless (eq (im p iLamports) 0) <| put out 0, .unless (ne (keyIs (at_ p + lit (8 * iOwner)) bridgeKey) 0) <| put out 0, mayOwn (at_ p + lit (8 * iOwner)) out]

/-- An account that came down has what it needs to be home again (`crossing::kept`). -/
def keptF : Stm :=
  let lo (e : E) : E := .bin .and e (.lit 0xffffffff)
  steps [
    -- The rent of this ledger is one of two forms.
    .run (put kPer (hd hRent)),
    .run (.unless (eq (hd (hRent + 1)) (.lit 0x3FF0000000000000)) <| .all [
      must 820 (eq (hd (hRent + 1)) (.lit 0x4000000000000000)), must 820 (lt (hd hRent) (.lit 0x8000000000000000)), put kPer (hd hRent + hd hRent)]),
    only (ne (im kImg iMark) 0) [
      .run (put nOwn (at_ kImg + lit (8 * iOwner))), .run (put nDat (mem + im kImg iAt)), .run (put nLenv (im kImg iLen)), .run (.call fContent),
      only (ne (at_ nRes) 0) [
        .run (ends kImg kOk),
        .run (.all [
          -- 128 bytes more than it has, each at its price: a product by halves.
          put kA (at_ nRes + 127), put kB (lo (at_ kPer) * at_ kA), put kA (.bin .rsh (at_ kPer) 32 * at_ kA + .bin .rsh (at_ kB) 32),
          .unless (lt (.lit 0xffffffff) (at_ kA)) <| .unless (lt (im kImg iLamports) (.bin .or (.bin .lsh (at_ kA) 32) (lo (at_ kB)))) <| put kOk 1,
          when (eq (im kImg iWas) (at_ nRes)) <| .unless (lt (im kImg iLamports) (im kImg (iWas + 1))) <| put kOk 1]),
        .ask fails (eq (at_ kOk) 1)]]]

/-- `x + y` or `x - y` of a signed `x`, both small, at `p`. -/
def signedAdd (p : E) (y : E) (away : Bool) : List Step :=
  let z : E := if away then w8 p 72 - y else w8 p 72 + y
  [.ask fails (lt y (.lit limit_)), .ask fails (lt (z + .lit limit_) (.lit 0x8000000000000000)), .run (.st .b8 p 72 z)]

/-- `yAmt` lamports out of the account at place `yI`: a key's, which its leg has to answer for, or a Solana account without data that the System program owns. -/
def yI := w0 + 136
def yAmt := w0 + 144
def payF : Stm := steps [
  .run (findCall (mKey (at_ yI))),
  only (ne (at_ fiP) 0) (signedAdd (at_ fiP) (at_ yAmt) true),
  .run (put kOk (at_ fiP)),
  only (eq (at_ kOk) 0) [
    .run (find (at_ yI)), .ask fails (ne (at_ fiP) 0), .ask fails (eq (keyIs (at_ fiP + lit (8 * iOwner)) systemKey) 0), .ask fails (eq (im fiP iLen) 0),
    .ask fails (le (at_ yAmt) (im fiP iLamports)), .run (setIm fiP iLamports (im fiP iLamports - at_ yAmt))]]

/-! ## The rules -/

/-- The accounts of an instruction of the System program or the bridge: for each its place in the message, and whether it may write it and signs. How many; whose instruction, and its data. -/
def uR := w0 + 160
def maxRoles := 16
def uN := uR + 24 * maxRoles
def uBridge := uN + 8
def uDat := uN + 16
def uLen := uN + 24
def uA := uN + 32
def uAr := uN + 40
def uB := uN + 48
def uBr := uN + 56
def uOk := uN + 64
def uAns := uN + 72
def uSpace := uN + 80
def uNew := uN + 88
def uAmt := uN + 96
def uCost := uN + 104

def role (i : Nat) : E := lit (uR + 24 * i)
def roleAt (i : E) : E := lit uR + .bin .and i 15 * 24
def setRole (i idx w s : E) : Stm := .all [.st .b8 (roleAt i) 0 idx, .st .b8 (roleAt i) 8 w, .st .b8 (roleAt i) 16 s]

/-- The address of the seeds that are in `slices` under the program at `p`, at `pdaAt`: `uAns` is zero where there is one. -/
def derive (n p : E) : Stm := .ask Vault.sysCreatePda [lit slices, n, p, lit pdaAt] uAns

/-- Role `i` and its account's words. -/
def named_ (i r p : Nat) : List Step := [.ask fails (lt (lit i) (at_ uN)), .run (put r (role i)), .run (find (w8 (role i))), .run (put p (at_ fiP)), .ask fails (ne (at_ p) 0)]

def bridgeRule : List Step :=
  let a (i : Nat) : E := im uA i
  let own : E := at_ uA + lit (8 * iOwner)
  let held : E := mem + a iAt
  let byKey : E := mKey (w8 (role 1))
  named_ 0 uAr uA ++ [
    .ask fails (le 5 (at_ uN)), .run (put uOk 2),
    .run (when (eq (at_ uLen) 1) <| when (eq (w1 (at_ uDat)) 70) <| .all [
      put uOk 1, .unless (eq (keyIs own systemKey) 0) <| put uOk 0, .unless (eq (a iLen) 0) <| put uOk 0, .unless (eq (w8 (role 1)) (w8 (role 0))) <| put uOk 0]),
    -- A token account is for its owner to send.
    .run (when (eq (at_ uLen) 1) <| when (eq (w1 (at_ uDat)) 77) <| .all [
      put uOk 0, .unless (ne (tokenDiff own 0 0) 0) <| put uOk 1, .unless (ne (tokenDiff own 0 1) 0) <| put uOk 1, .unless (eq (a iLen) 165) <| put uOk 0,
      when (eq (at_ uOk) 1) <| .all [
        .unless (eq (w1 held 108) 1) <| put uOk 0, .unless (eq (w4 held 109) 0) <| put uOk 0, .unless (eq (w4 held 72) 0) <| put uOk 0, .unless (eq (keyDiff held byKey 32 0) 0) <| put uOk 0]]),
    -- A program signs for its account with its own address.
    .run (when (eq (at_ uLen) 2) <| when (eq (w1 (at_ uDat)) 70) <| .all [
      putName 0 "crossing", slicesOf [(lit (nameAt 0), 8), (at_ uDat + 1, 1)], derive 2 own, put uOk 0,
      when (eq (at_ uAns) 0) <| when (eq (keyDiff (lit pdaAt) byKey) 0) <| put uOk 1]),
    .ask fails (eq (at_ uOk) 1), .ask fails (eq (w8 (role 1) 16) 1), .ask fails (eq (w8 (role 0) 8) 1), .ask fails (ne (a iMark) 0), .ask fails (le (a iLen) (lit Crossing.maxData)),
    .run (must 821 (le (a iLen + lit sealedLen) (a iCap))), .run (intoBy sysMemmove (a iAt + lit sealedLen) held (a iLen)),
    .run (intoCopy (a iAt) 32 (mKey (w8 (role 4)))), .run (intoCopy (a iAt + 32) 32 own), .run (copyKey own bridgeKey), .run (setIm uA iLen (a iLen + lit sealedLen)), .run (put uCost 1500)]
where
  copyKey (a : E) (k : List UInt64) : Stm := .all <| k.zipIdx.map fun (w, i) => .st .b8 a (8 * i) (.lit w)

/-- The role `r` signs for and may write the empty address `p`, which came down. -/
def empty (r p : Nat) : List Step := [
  .ask fails (eq (w8 (at_ r) 16) 1), .ask fails (eq (w8 (at_ r) 8) 1), .ask fails (eq (keyIs (at_ p + lit (8 * iOwner)) systemKey) 0), .ask fails (ne (im p iMark) 0)]
def allocate (r p : Nat) : List Step := empty r p ++ [
  .ask fails (eq (im p iLen) 0), .ask fails (le (at_ uSpace) (lit (10 * 2 ^ 20))), .run (must 822 (le (at_ uSpace) (im p iCap))), .run (intoBy Vault.sysMemset (im p iAt) 0 (at_ uSpace)), .run (setIm p iLen (at_ uSpace))]
def assign (r p : Nat) : Step := only (ne (keyDiff (at_ p) (at_ uNew) (8 * iOwner) 0) 0) <| empty r p ++ [
  .run (put uOk 1), .run (.unless (ne (keyIs (at_ uNew) bridgeKey) 0) <| put uOk 0), .run (mayOwn (at_ uNew) uOk), .ask fails (eq (at_ uOk) 1), .run (copy 32 (at_ p) (at_ uNew) (8 * iOwner) 0)]
def transfer_ (r p t q : Nat) : List Step := [
  .ask fails (eq (w8 (at_ r) 16) 1), .ask fails (eq (w8 (at_ r) 8) 1), .ask fails (eq (w8 (at_ t) 8) 1), .ask fails (ne (at_ p) (at_ q)), .ask fails (eq (keyIs (at_ p + lit (8 * iOwner)) systemKey) 0),
  .ask fails (eq (im p iLen) 0), .ask fails (le (at_ uAmt) (im p iLamports)), .run (setIm p iLamports (im p iLamports - at_ uAmt)),
  .ask fails (le (im q iLamports) (.lit maxWord - at_ uAmt)), .run (setIm q iLamports (im q iLamports + at_ uAmt))]

def systemRule : List Step :=
  let d := at_ uDat
  let n := at_ uLen
  [ .ask fails (le 4 n), .run (put uOk 0), .run (put uCost 150),
    only (eq (w4 d) 0) <| [.ask fails (le 52 n), .run (put uOk 1), .run (put uAmt (w8 d 4)), .run (put uSpace (w8 d 12)), .run (put uNew (d + 20))] ++ named_ 1 uAr uA ++ named_ 0 uBr uB ++ [
      .ask fails (eq (im uA iLamports) 0)] ++ allocate uAr uA ++ [assign uAr uA] ++ transfer_ uBr uB uAr uA,
    only (eq (w4 d) 13) <| [.ask fails (le 52 n), .run (put uOk 1), .run (put uAmt (w8 d 4)), .run (put uSpace (w8 d 12)), .run (put uNew (d + 20))] ++ named_ 0 uAr uA ++ [
      only (ne (at_ uAmt) 0) (named_ 1 uBr uB)] ++ allocate uAr uA ++ [assign uAr uA, only (ne (at_ uAmt) 0) (transfer_ uBr uB uAr uA)],
    only (eq (w4 d) 1) <| [.ask fails (le 36 n), .run (put uNew (d + 4))] ++ named_ 0 uAr uA ++ [assign uAr uA],
    only (eq (w4 d) 2) <| [.ask fails (le 12 n), .run (put uAmt (w8 d 4))] ++ named_ 0 uAr uA ++ named_ 1 uBr uB ++ transfer_ uAr uA uBr uB,
    only (eq (w4 d) 8) <| [.ask fails (le 12 n), .run (put uSpace (w8 d 4))] ++ named_ 0 uAr uA ++ allocate uAr uA,
    .run (put uOk 0), .run (.all <| [0, 1, 2, 8, 13].map fun k => when (eq (w4 d) (lit k)) <| put uOk 1), .ask fails (eq (at_ uOk) 1)]

/-- Carry out the instruction of the System program or the bridge with the data at `uDat`, on the accounts of the roles. What it charges is at `uCost`. -/
def ruleF : Stm := steps [only (eq (at_ uBridge) 1) bridgeRule, only (eq (at_ uBridge) 0) systemRule]

/-- One more of the instructions that a message may run. -/
def traced : List Step := [.run (setHd hTrace (hd hTrace + 1)), .ask fails (le (hd hTrace) 64)]

/-! ## What a program leaves -/

/-- The account's words, whether the message writes it, its lamports now, its bytes and how many, its owner. -/
def tImg := w0 + 672
def tMay := w0 + 680
def tLam := w0 + 688
def tNew := w0 + 696
def tNewN := w0 + 704
def tOwn := w0 + 712
def tOwned := w0 + 720
def tCmp := w0 + 728
def tJ := w0 + 736
def tOk := w0 + 744

/-- The running program leaves an account so, with what the runtime lets it change (`cpi::Txn`): lamports out of its own alone, and its own data and owner. An account is given to a program only
at an address that came down. -/
def putF : Stm :=
  let held : E := mem + im tImg iAt
  let own : E := at_ tImg + lit (8 * iOwner)
  let to : E := at_ tOwn
  steps [
    .run (put tOwned 0), .run (when (eq (keyDiff own (mKey (at_ xProg))) 0) <| put tOwned 1),
    only (ne (at_ tLam) (im tImg iLamports)) [
      .ask fails (eq (at_ tMay) 1), only (eq (at_ tOwned) 0) [.ask fails (lt (im tImg iLamports) (at_ tLam))]],
    .run (setIm tImg iLamports (at_ tLam)),
    .run (put tOk (.bin .and (at_ tMay) (at_ tOwned))),
    only (eq (at_ tOk) 1) [.run (must 823 (le (at_ tNewN) (im tImg iCap))), .run (intoBy Vault.sysMemcpy (im tImg iAt) (at_ tNew) (at_ tNewN)), .run (setIm tImg iLen (at_ tNewN))],
    only (eq (at_ tOk) 0) [.ask fails (eq (im tImg iLen) (at_ tNewN)), .run (.sys Vault.sysMemcmp [held, at_ tNew, at_ tNewN, lit tCmp]), .ask fails (eq (w4 (lit tCmp)) 0)],
    only (ne (keyDiff own to) 0) [
      .ask fails (eq (at_ tOk) 1),
      .run (.all [
        -- A token account that came down stays one, or goes to the bridge.
        put tJ 1, when (eq (tokenDiff own 0 0) 0) <| put tJ 0, when (eq (tokenDiff own 0 1) 0) <| put tJ 0, when (eq (im tImg iMark) 0) <| put tJ 1, when (eq (keyIs to bridgeKey) 0) <| put tJ 1,
        put tOk 1, mayOwn to tOk, when (eq (im tImg iMark) 0) <| put tOk 0, when (eq (keyIs to systemKey) 0) <| put tOk 1, when (eq (keyIs to bridgeKey) 0) <| put tOk 1]),
      .ask fails (eq (at_ tJ) 1), .ask fails (eq (at_ tOk) 1),
      -- It has nothing but zeros.
      .run (.all [
        put tJ (at_ tNew), put tCmp 0, .loop (.all [
          .unless (lt (at_ tNew + at_ tNewN) (at_ tJ + 8)) <| put tCmp (.bin .or (at_ tCmp) (w8 (at_ tJ))) ++ put tJ (at_ tJ + 8),
          .unless (le (at_ tJ + 8) (at_ tNew + at_ tNewN)) <| .unless (le (at_ tNew + at_ tNewN) (at_ tJ)) <| put tCmp (.bin .or (at_ tCmp) (w1 (at_ tJ))) ++ put tJ (at_ tJ + 1)])
          (lt (at_ tJ) (at_ tNew + at_ tNewN))]),
      .ask fails (eq (at_ tCmp) 0), .run (copy 32 own to)]]

/-! ## A program's instruction begins and ends -/

/-- The sealed program that was given: its words' place, version, entry, code and how many instructions, read-only data and its bytes, and text virtual address. -/
def pgAt := w0 + 768
def pgVer := w0 + 776
def pgEntry := w0 + 784
def pgCode := w0 + 792
def pgN := w0 + 800
def pgRo := w0 + 808
def pgRoN := w0 + 816
def pgText := w0 + 824

def zN := w0 + 832
def zAt := w0 + 840
def zLen := w0 + 848
def zSum := w0 + 856
def zSumHi := w0 + 864
def zKey := w0 + 872
def zI := w0 + 880
def zFlags := w0 + 888
def zHeld := w0 + 896
def zHeldN := w0 + 904
def zLam := w0 + 912
def zOwn := w0 + 920
def zTwos := w0 + 928
def zHund := w0 + 960
/-- The words of the account that a program leaves. -/
def zImg := w0 + 968

def padded (n : E) : E := .bin .and (n + 7) (.lit 0xfffffffffffffff8)
def acc (n : E) : E := w1 (at_ xAcc + n)
/-- A sum of lamports, in two words. -/
def addSum (v : E) : Stm := .all [put zSum (at_ zSum + v), when (lt (at_ zSum) v) <| put zSumHi (at_ zSumHi + 1)]
/-- A word more of the input, which is written at `zAt` of the memory. -/
def out8 (v : E) : Stm := into (at_ zAt) 8 [(.b8, 0, v)] ++ put zAt (at_ zAt + 8)
def twos : Stm := .all <| (List.range 4).map fun i => put (zTwos + 8 * i) (.lit 0x0202020202020202)

/-- Of each account of the instruction that was not there before, `s`; of one that was, `d`. `zN` is its number. -/
def eachAccount (d s : List Step) : Step := only (ne (at_ xNa) 0) [
  .run (put zN 0), rounds [
    .run (put acJ (at_ zN)), .run (.call fEarlier), .run (put zI (acc (at_ zN))), .run (find (at_ zI)), .run (put zKey (mKey (at_ zI))),
    only (ne (at_ acAt) (at_ zN)) d, only (eq (at_ acAt) (at_ zN)) s, .run (put zN (at_ zN + 1))] (lt (at_ zN) (at_ xNa))]

/-- Lay out the input of the instruction as the loader does, and start.

A program is not told that nothing is at a derived address unless the address came down: the account may be above. So such an instruction is refused, but for the one such address that the crossing's own
instruction has to name, the running program's signing address: the program is told that the bridge has it. -/
def enterF : Stm :=
  let img (i : Nat) : E := im fiP i
  let sign : E := .bin .xor (w8 (at_ xDat)) (.lit (word "SSQcross"))
  steps <| traced ++ [
    .run (put zLen (48 + at_ xNd)),
    eachAccount [.run (put zLen (at_ zLen + 8))] [
      .run (put zHeldN 0), .run (.unless (eq (at_ fiP) 0) <| put zHeldN (img iLen)), .run (put zLen (at_ zLen + 96 + padded (at_ zHeldN) + lit growth))],
    .run (must 824 (le (at_ zLen) memLen)), .run (must 824 (le (hd hInput) (memLen - at_ zLen))),
    .run (put zHund 100), .run (divOp .div zHund zLen zHund),
    .run (.unless (le (at_ zHund + lit prInstruction) (at_ gUnits)) <| setHd hTrace (hd hTrace - 1))] ++ take (at_ zHund + lit prInstruction) ++ [
    .run (intoBy Vault.sysMemset (lit messageLen) 0 (hd hStack + hd hHeap)), .run (intoBy Vault.sysMemset (hd hInput) 0 (at_ zLen)), .run twos,
    .run (put zAt (hd hInput)), .run (out8 (at_ xNa)), .run (put zSum 0), .run (put zSumHi 0),
    eachAccount [.run (out8 (at_ acAt))] [
      .run (writable tMay (at_ zI)), .run (put zFlags (.bin .or 0xff (.bin .lsh (at_ tMay) 16))), .run (when (lt (at_ zI) (at_ mSign)) <| put zFlags (.bin .or (at_ zFlags) 0x100)),
      only (ne (at_ fiP) 0) [
        .run (setIm fiP iLaid (img iLen)),
        .run (put tOk (.bin .or (.bin .or (img iMark) (img iLen)) (keyIs (at_ fiP + lit (8 * iOwner)) systemKey))),
        .run (when (eq (at_ tOk) 0) <| .ask sysOnCurve_ [0, at_ zKey, 0] uAns ++ when (eq (at_ uAns) 0) (put tOk 1)),
        only (eq (at_ tOk) 0) [
          .ask fails (eq (at_ zN) 1), .ask fails (eq (at_ tMay) 0), .ask fails (eq (at_ xNd) 10), .ask fails (eq sign 0), .ask fails (eq (w1 (at_ xDat) 8) 0),
          .run (putName 0 "crossing"), .run (slicesOf [(lit (nameAt 0), 8), (at_ xDat + 9, 1)]), .run (derive 2 (at_ pgAt + 8)), .ask fails (eq (at_ uAns) 0), .ask fails (eq (keyDiff (lit pdaAt) (at_ zKey)) 0),
          .run (setIm fiP iAside 1), .run (setIm fiP (iAside + 1) (img iLamports)), .run (setIm fiP iLamports 0), .run (bridgeRule.copyKey (at_ fiP + lit (8 * iOwner)) bridgeKey)],
        .run (.all [put zOwn (at_ fiP + lit (8 * iOwner)), put zLam (img iLamports), put zHeld (mem + img iAt), put zHeldN (img iLen)])],
      only (eq (at_ fiP) 0) [
        -- A program, as the walk off chain has it.
        .run (put zFlags (.bin .or (at_ zFlags) 0x1000000)), .run (put zOwn (lit zTwos)), .run (put zLam 1), .run (put zHeld (at_ zKey)), .run (put zHeldN 0),
        .run (programOf (at_ zKey)), .run (when (eq (keyIs (at_ zKey) systemKey) 0) <| put wIx 1), .run (when (eq (keyIs (at_ zKey) bridgeKey) 0) <| put wIx 1), .ask fails (ne (at_ wIx) 0)],
      .run (.all [
        addSum (at_ zLam), out8 (at_ zFlags), intoCopy (at_ zAt) 32 (at_ zKey), put zAt (at_ zAt + 32), intoCopy (at_ zAt) 32 (at_ zOwn), put zAt (at_ zAt + 32), out8 (at_ zLam), out8 (at_ zHeldN),
        intoBy Vault.sysMemcpy (at_ zAt) (at_ zHeld) (at_ zHeldN), put zAt (at_ zAt + padded (at_ zHeldN) + lit growth), out8 (.lit maxWord)])],
    .run (.all [
      out8 (at_ xNd), intoBy Vault.sysMemcpy (at_ zAt) (at_ xDat) (at_ xNd), intoCopy (at_ zAt + at_ xNd) 32 (at_ pgAt) 8,
      setHd hStart (at_ zSum), setHd (hStart + 1) (at_ zSumHi), setHd hInputLen (at_ zLen), zero 88 (hp hRegs), setHd (hRegs + 1) (.lit 0x400000000),
      put tOk 4096, when (eq (at_ pgVer) 1) <| put tOk (lit (64 * 4096)), setHd (hRegs + 10) (.lit 0x200000000 + at_ tOk),
      setHd hPc (at_ pgEntry), setHd hSpent 0, setHd hDepth 0, setHd hPhase (lit pRun)])]

/-- What the program left in its input is what the accounts are (`cpi::deserialize`, `Txn::pop`). -/
def leaveF : Stm :=
  let a := at_ zAt
  steps [
    .run (put zAt (mem + hd hInput + 8)), .run (put zSum 0), .run (put zSumHi 0), .run twos,
    eachAccount [.run (put zAt (a + 8))] [
      .run (put zLam (w8 a 72)), .run (addSum (at_ zLam)), .run (put zHeldN (w8 a 80)), .run (put zImg (at_ fiP)),
      only (eq (at_ zImg) 0) [
        -- A program's account stays as it is.
        .ask fails (eq (keyDiff a (lit zTwos) 40 0) 0), .ask fails (eq (at_ zLam) 1), .ask fails (eq (at_ zHeldN) 0), .run (put zAt (a + lit (88 + growth + 8)))],
      only (ne (at_ zImg) 0) [
        .run (put tImg (at_ zImg)), .ask fails (le (at_ zHeldN) (lit (10 * 2 ^ 20))), .ask fails (le (at_ zHeldN) (im tImg iLaid + lit growth)),
        .run (writable tMay (at_ zI)), .run (put tLam (at_ zLam)), .run (put tNew (a + 88)), .run (put tNewN (at_ zHeldN)), .run (put tOwn (a + 40)),
        .run (put zAt (a + 88 + padded (im tImg iLaid) + lit (growth + 8))), callF fPut,
        .run (when (eq (im tImg iAside) 1) <| .all [setIm tImg iLamports (im tImg (iAside + 1)), zero 32 (at_ tImg) (8 * iOwner), zero 16 (at_ tImg) (8 * iAside)])]],
    .ask fails (eq (at_ zSum) (hd hStart)), .ask fails (eq (at_ zSumHi) (hd (hStart + 1))),
    .run (setHd hNext (at_ xNext)), .run (setHd hLeft (hd hLeft - 1)), .run (setHd hPhase (lit pWalk))]

/-! ## The claim of a transaction -/

/-- An exit that the message asks for: to whom, lamports, the kind, the data; and where the instructions are that ask for one. -/
def oTo := w0 + 976
def oN := w0 + 1008
def oKind := w0 + 1016
def oData := w0 + 1024
def oList := w0 + 1056
def maxExits := 32
def oCount := oList + 8 * maxExits
def oBlocks := oCount + 8
def oI := oCount + 16
def oX := oCount + 24
def oTx := oCount + 32
def oOwed := oCount + 64
def oSalt := oCount + 96
def oDiv := oCount + 128

/-- The exit of the instruction at `xPos`. A call is asked for by the account that pays its lamports. -/
def exitF : Stm := steps [
  callF fInstr, callF fMoved, .run (.all [copy 32 (lit oTo) (at_ vTo), put oN (at_ vAmt), put oKind 0, zero 32 (lit oData)]),
  only (eq (w1 (at_ xDat)) 4) [.ask fails (ne (at_ xNa) 0), .run (.all [copy 32 (lit oData) (lit oTo), copy 32 (lit oTo) (mKey (acc 0)), put oKind 2])],
  only (eq (w1 (at_ xDat)) 2) [
    .ask fails (ne (at_ xNa) 0), .run (framedTo (lit oData) "solana-squared.call/v1" [(mKey (acc 0), 32), (at_ xDat + 41, at_ xNd - 41)]), .run (put oKind 1)]]

/-- The places of the instructions that ask for an exit, and the blocks that hashing them all takes. -/
def exits : List Step := [
  .run (put oCount 0), .run (put oBlocks 0), .run (put xPos (at_ mBody)), .run (put oI 0),
  only (ne (at_ mIxs) 0) [rounds [
    callF fInstr, callF fMoved,
    only (eq (at_ vEx) 1) [
      .run (must 825 (lt (at_ oCount) (lit maxExits))), .run (.st .b8 (lit oList + .bin .lsh (.bin .and (at_ oCount) 31) 3) 0 (at_ xPos)), .run (put oCount (at_ oCount + 1)), .run (put oBlocks (at_ oBlocks + 6)),
      .run (when (eq (w1 (at_ xDat)) 2) <| .all [
        put oX (lit (8 + 22 + 8 + 32 + 8) + (at_ xNd - 41)), put oDiv 136, divOp .div oX oX oDiv, put oBlocks (at_ oBlocks + 2 * (at_ oX + 1))])],
    .run (put xPos (at_ xNext)), .run (put oI (at_ oI + 1))] (lt (at_ oI) (at_ mIxs))]]

/-- The digest of the transaction, from its salt at `oSalt`: what it owes, then what it writes and whose legs it has. `each` is whether to go over the accounts it writes. -/
def owedOf : List Step := [
  .run (zero 32 (lit oOwed)), .run (put oI (at_ oCount)),
  only (ne (at_ oI) 0) [rounds [
    .run (put oI (at_ oI - 1)), .run (put xPos (w8 (lit oList + .bin .lsh (at_ oI) 3))), callF fExit,
    .run (.all [
      words4 8 (at_ oN) (at_ oKind) 0, comp (lit oOwed) (lit gBlock) (lit oOwed), comp (lit oOwed) (lit oData) (lit oOwed), comp (lit oOwed) (lit oTo) (lit oOwed)])] (ne (at_ oI) 0)],
  .run (.all [comp (lit oTx) (lit oSalt) (lit oOwed), comp (lit oTx) (lit gZero) (lit oTx)])]

/-- Every write's digests, every leg and every exit, in order. -/
def finishF : Stm :=
  let i := imageAt (at_ oI)
  let c := callAt (at_ oI)
  let mix (b : E) (o : Nat := 0) : Stm := comp (lit oClaim) (lit oClaim) b 0 0 o
  let mixW (a b d e : E) : Stm := words4 a b d e ++ mix (lit gBlock)
  steps <| [.run (must 826 (eq (hd hStuck) 0))] ++ exits ++ [
    .ask spentAll (le ((8 + hd hImages * 3 + hd hCalls * 7 + at_ oBlocks) * lit prBlock) (at_ gUnits)),
    .run (framedTo (lit oSalt) "solana-squared.tx/v1" [(at_ mAt, at_ mLen)])] ++ owedOf ++ [
    .run (.all [
      put oI 0, .unless (eq (hd hImages) 0) <| .loop (.all [comp (lit oTx) (lit oTx) (mKey (w8 i)), put oI (at_ oI + 1)]) (lt (at_ oI) (hd hImages)),
      put oI 0, .unless (eq (hd hCalls) 0) <| .loop (.all [comp (lit oTx) (lit oTx) c, put oI (at_ oI + 1)]) (lt (at_ oI) (hd hCalls)),
      comp (lit oClaim) (lit gZero) (lit oTx), when (eq (hd hOrdered) 1) <| mixW 10 0 0 0,
      put oI 0, .unless (eq (hd hImages) 0) <| .loop (.all [
        mixW 6 0 0 0, chain0, link_ i (8 * iOld), link_ i (8 * iNew), mix (lit gChain), put oI (at_ oI + 1)]) (lt (at_ oI) (hd hImages)),
      put oI 0, .unless (eq (hd hCalls) 0) <| .loop (.all [
        mixW 7 0 0 0, chain0, link_ (lit oTx), link_ c, link_ c 32, linkW (w8 c 64) 0 0 0, mix (lit gChain), put oI (at_ oI + 1)]) (lt (at_ oI) (hd hCalls)),
      put oI 0]),
    only (ne (at_ oCount) 0) [rounds [
      .run (put xPos (w8 (lit oList + .bin .lsh (at_ oI) 3))), callF fExit, .run (.all [mixW 8 (at_ oN) (at_ oKind) 0, mix (lit oTo), mix (lit oData), put oI (at_ oI + 1)])] (lt (at_ oI) (at_ oCount))],
    .run (.all [
      mixW 9 (hd hFee) (hd hSlot) 0, comp claims claims (lit oClaim) (hw hClaims) (hw hClaims) 0, setHd hCount (hd hCount + 1),
      put tOk 1, when (eq (hd hOrdered) 1) <| when (eq (hd hCalls) 0) <| put tOk 0, setHd hForeign (hd hForeign + at_ tOk), setHd hPhase (lit pIdle)])]
where oClaim := oCount + 136

/-! ## From one step to the next -/

/-- The digests of the accounts, as they were or as they are left; then the fee, or the claim. -/
def leavesF : Stm :=
  let i := imageAt (hd hAt)
  steps [
    only (lt (hd hAt) (hd hImages)) [rounds ([
      .run (put oDiv 136), .run (put oX (w8 i (8 * iLen))), .run (divOp .div oX oX oDiv)] ++ take ((11 + at_ oX) * lit prBlock) ++ [
      .run (zero 32 (lit eOut_)), .run (put tOk (w8 i (8 * iThere))), .run (when (eq (hd hPhase) (lit pAfter)) <| put tOk 1),
      only (eq (at_ tOk) 1) [.run (put eImg i), .run (put eKey (mKey (w8 i))), callF fLeaf],
      .run (when (eq (hd hPhase) (lit pAfter)) <| copy 32 i (lit eOut_) (8 * iNew)), .run (when (eq (hd hPhase) (lit pBefore)) <| copy 32 i (lit eOut_) (8 * iOld)),
      .run (setHd hAt (hd hAt + 1))]) (lt (hd hAt) (hd hImages))],
    .run (put lPhase (hd hPhase)),
    only (eq (at_ lPhase) (lit pAfter)) [callF fFinish],
    only (eq (at_ lPhase) (lit pBefore)) [.run (put yI 0), .run (put yAmt (hd hFee)), callF fPay, .run (setHd hPhase (lit pWalk))]]

/-- The account at place `acc 0`, which its program gave to the bridge to go home, leaves with its lamports, as the digest at `vTo` says it is. Its place is free after. -/
def release : List Step :=
  let i (k : Nat) : E := im kImg k
  let d : E := mem + i iAt
  [ .ask fails (eq (at_ xNa) 1), .run (writable tMay (acc 0)), .ask fails (eq (at_ tMay) 1), .run (find (acc 0)), .run (put kImg (at_ fiP)), .ask fails (ne (at_ kImg) 0),
    .ask fails (le 64 (i iLen)), .ask fails (ne (i iMark) 0), .ask fails (eq (keyIs (at_ kImg + lit (8 * iOwner)) bridgeKey) 0), .ask fails (eq (keyIs d bridgeKey) 0),
    .run (put eMark (i iMark - 1)), .run (Crossing.marked (at_ eMark) (d + 32) (d + 64) (i iLen - 64)), .ask fails (eq (keyDiff (lit lanes) (at_ vTo)) 0), .ask fails (eq (i iLamports) (at_ vAmt)),
    callF fKept, .run (.all [setIm kImg iLamports 0, zero 32 (at_ kImg) (8 * iOwner), setIm kImg iLen 0, setIm kImg iMark 0])]

/-- Lamports go from the first account to the second, or above. Whoever pays signs, or has a leg that names this transaction. -/
def moves : List Step := [
  .ask fails (ne (at_ xNa) 0),
  only (eq (at_ vEx) 0) [.ask fails (le 2 (at_ xNa)), .run (writable tMay (acc 1)), .ask fails (eq (at_ tMay) 1), .ask fails (ne (acc 1) (acc 0))],
  .run (findCall (mKey (acc 0))),
  only (eq (at_ fiP) 0) [.ask fails (lt (acc 0) (at_ mSign)), .run (writable tMay (acc 0)), .ask fails (eq (at_ tMay) 1)],
  .run (put yI (acc 0)), .run (put yAmt (at_ vAmt)), callF fPay,
  only (eq (at_ vEx) 0) [
    .run (findCall (mKey (acc 1))), .run (put kOk (at_ fiP)), only (ne (at_ kOk) 0) (signedAdd (at_ fiP) (at_ vAmt) false),
    only (eq (at_ kOk) 0) [
      .ask fails (ne (keyIs (mKey (at_ xProg)) bridgeKey) 0), .run (find (acc 1)), .ask fails (ne (at_ fiP) 0), .ask fails (le (im fiP iLamports) (.lit maxWord - at_ vAmt)),
      .run (setIm fiP iLamports (im fiP iLamports + at_ vAmt))]]]

/-- The next instruction, or the end of them. -/
def walkF : Stm :=
  let k := mKey (at_ xProg)
  let next : Stm := setHd hNext (at_ xNext) ++ setHd hLeft (hd hLeft - 1)
  steps [
    .run (put zFlags (hd hLeft)),
    only (eq (at_ zFlags) 0) [
      -- Every leg moves what the message moved.
      only (ne (hd hCalls) 0) [.run (put zN 0), rounds [.ask fails (eq (w8 (callAt (at_ zN)) 64) (w8 (callAt (at_ zN)) 72)), .run (put zN (at_ zN + 1))] (lt (at_ zN) (hd hCalls))],
      only (ne (hd hImages) 0) [.run (put zN 0), rounds [
        .run (put kImg (imageAt (at_ zN))), callF fKept, .run (ends kImg kOk), .run (when (eq (at_ kOk) 1) <| zero 32 (at_ kImg) (8 * iOwner) ++ setIm kImg iLen 0), .run (put zN (at_ zN + 1))]
        (lt (at_ zN) (hd hImages))],
      .run (setHd hPhase (lit pAfter)), .run (setHd hAt 0)],
    only (ne (at_ zFlags) 0) <| take (lit prInstruction) ++ [
      .run (put xPos (hd hNext)), callF fInstr, callF fMoved, .run (put zFlags 0),
      .run (when (eq (at_ vIs) 1) <| put zFlags 1),
      .run (when (eq (at_ zFlags) 1) <| when (eq (at_ vEx) 1) <| when (eq (w1 (at_ xDat)) 4) <| put zFlags 2),
      .run (when (eq (at_ vIs) 0) <| .all [put uBridge 0, when (eq (keyIs k systemKey) 0) <| put zFlags 3, when (eq (keyIs k bridgeKey) 0) <| put zFlags 3 ++ put uBridge 1, when (eq (keyIs k budgetKey) 0) <| put zFlags 4]),
      only (eq (at_ zFlags) 2) (release ++ [.run next]),
      only (eq (at_ zFlags) 1) (moves ++ [.run next]),
      only (eq (at_ zFlags) 3) ([.ask fails (le (at_ xNa) (lit maxRoles)), .run (put uN 0),
        .run (.unless (eq (at_ xNa) 0) <| .loop (.all [
          put zI (acc (at_ uN)), writable tMay (at_ zI), put tOk 0, when (lt (at_ zI) (at_ mSign)) <| put tOk 1, setRole (at_ uN) (at_ zI) (at_ tMay) (at_ tOk), put uN (at_ uN + 1)]) (lt (at_ uN) (at_ xNa)))] ++
        traced ++ [.run (put uDat (at_ xDat)), .run (put uLen (at_ xNd)), callF fRule, .run next]),
      only (eq (at_ zFlags) 4) [.run next],
      only (eq (at_ zFlags) 0) [
        .run (programOf k), .ask fails (ne (at_ wIx) 0),
        -- Whoever goes on has to bring the program.
        .ask spentAll (ne (at_ pgAt) 0), .ask spentAll (eq (keyDiff (at_ pgAt) k 8 0) 0), callF fEnter]]]

def walkParts : List Stm := [findF, movedF, keptF, payF, ruleF, putF, enterF, leaveF, exitF, finishF, walkF, leavesF, earlierF]

end SolanaLift.Shown

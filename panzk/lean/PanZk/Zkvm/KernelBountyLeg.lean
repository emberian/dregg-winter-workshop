-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMosaicLeg
import PanZk.Zkvm.MlDsaBook.Program
import PanZk.Zkvm.ProofFission.Program

/-!
# Lane-18 SemVM books for `(SLBC, SLRN)` kernel bounty accounts

Four `ClosingBook` lane-18 entries (`StateAbi ⟨4, 17⟩`, registered under `ProvenKey::bound_vk`)
for a `KernelContract` account whose commitment matches `KernelContract::commitment_at_weight`:

* `ssq_kernel_fund` (3 regions): adds `(principal, bounty)` with `< LIMIT` checks and
  TurboShake256 `KernelTerms::digest()` authentication against `args[0..4]`.
* `ssq_kernel_improve` (7 regions): authenticates `KernelTerms::digest()`, both TurboShake256
  `solana-squared.kernel/v1` digests (`old_slbc || old_slrn`, `new_slbc || new_slrn`),
  parses both call-free/table-free `SLBC` and `SLRN` binaries, checks `new_weight < old_weight`,
  `new_words <= old_words`, `new_defs <= old_defs <= max_steps`, `new_nodes <= max_nodes`,
  input-prompt binding, topological `run_ok` directness (`Row`/`Carry`/`Sum`/`Mul`) with
  authenticated new-order definition offsets (`newDefOffW > 0`), algebraic `Pass` equivalence
  (`Dead`, `DeadMul`, `Factor`, monotone compaction with exact 1-to-1 row/mul coverage,
  unique per-factor private wire ownership, and public-wire preservation), 128-bit saturating
  `prize`, and `tx_of` finder payout binding (`Above` L1 exit or `Here` L2 account).
* `ssq_kernel_pay` (3 regions): takes `lamports <= principal` out of the principal.
* `ssq_kernel_refund` (3 regions): takes `lamports` out of the bounty and leaves in it `reward` for
  each unit of the weight of the kernel in force, all that prizes can still ask.

Pay and Refund check no signature themselves. They require that the transaction touches, right after
this account, the signer account of the owner (of the sponsor) whom the terms name (`consented`). The
ledger settles no transaction without the leg of every account it touches, and that account's leg
carries its signature over the transaction's digest, so over its exits too.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open SemVmRegionsEmit SemVmState SemDsl SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire packOutsGo)
open MlDsaBook (sameL xorL permW cellsW fromW shiftL)
open ProofFission.Book (mulW)

set_option autoImplicit false

def lit (n : Nat) : SemM Wire := constW (w64 n)
def plus (x : Wire) (n : Nat) : SemM Wire := addKW x (w64 n)
def pack (xs : List Wire) : SemM Wire := do packOutsGo (← lit 0) xs.reverse

def unpack (p : Wire) : Nat → SemM (List Wire)
  | 0 => pure []
  | n + 1 => do
    let (x, next) ← consReadW p.toConsPtr
    return x :: (← unpack next n)

def load (i : Wire) : SemM Wire := do
  let (lo, hi) ← consReadW (← shrW i 1).toConsPtr
  muxW (← bit0W i) hi lo

def shiftList (bit : W .mask) (k : Nat) (xs : List Wire) : SemM (List Wire) := do
  let ys ← shiftL k xs
  (xs.zip ys).mapM fun (x, y) => muxW bit y x

/-- Read `n` contiguous little-endian 64-bit words starting at unaligned `byteAddr` using
one shared `(c0, c1, c2)` byte-shift network with linear `^w` combines (`shiftL`).
Caller's tape must provide at least 2 guard words past `byteAddr + 8 * n`. -/
def readWords (byteAddr : Wire) (n : Nat) : SemM (List Wire) := do
  let i ← shrW byteAddr 3
  let cells ← cellsW (← shrW i 1) 0 ((n + 3) / 2)
  let mut xs ← fromW (← bit0W i) cells (n + 1)
  xs ← shiftList (← bit0W byteAddr) 8 xs
  xs ← shiftList (← bit0W (← shrW byteAddr 1)) 16 xs
  let c2 ← bit0W (← shrW byteAddr 2)
  let ys ← shiftL 32 xs
  ((xs.take n).zip (ys.take n)).mapM fun (x, y) => muxW c2 y x

def wordAt (byteAddr : Wire) (off := 0) : SemM Wire := do
  let addr ← if off == 0 then pure byteAddr else plus byteAddr off
  let ws ← readWords addr 1
  pure (ws[0]?.getD (← lit 0))

def u32At (byteAddr : Wire) (off := 0) : SemM Wire := do
  andW (← wordAt byteAddr off) (← lit 0xffffffff)

def packChunksLE (bs : List UInt8) : List (Nat × Nat) :=
  let nChunks := (bs.length + 7) / 8
  (List.range nChunks).map fun ci =>
    let chunk := (bs.drop (8 * ci)).take 8
    let val := chunk.zipIdx.foldl (fun acc (b, k) => acc + b.toNat * 2 ^ (8 * k)) 0
    let mask := if chunk.length == 8 then (2 ^ 64) - 1 else (2 ^ (8 * chunk.length)) - 1
    (val, mask)

/-- Check an exact ASCII literal at `p + off` in 64-bit word chunks (`readWords`). -/
def expectAscii (p : Wire) (off : Nat) (s : String) : SemM Unit := do
  let chunks := packChunksLE s.toUTF8.toList
  let ws ← readWords (← plus p off) chunks.length
  for (w, (val, mask)) in ws.zip chunks do
    if mask == (2 ^ 64) - 1 then
      requireEqW w (← lit val)
    else
      requireEqW (← andW w (← lit mask)) (← lit val)

/-- Check an exact 8-byte-aligned ASCII literal starting at word offset `wordOff`. -/
def expectAlignedAscii (wordOff : Wire) (s : String) : SemM Unit := do
  let chunks := packChunksLE s.toUTF8.toList
  for ((val, mask), ci) in chunks.zipIdx do
    let w ← load (← plus wordOff ci)
    if mask == (2 ^ 64) - 1 then
      requireEqW w (← lit val)
    else
      requireEqW (← andW w (← lit mask)) (← lit val)

def dwOfList (xs : List Wire) (z : Wire) : DW :=
  ⟨xs[0]?.getD z, xs[1]?.getD z, xs[2]?.getD z, xs[3]?.getD z⟩

def loadRoot (wordOff : Wire) : SemM DW := do
  pure ⟨← load wordOff, ← load (← plus wordOff 1), ← load (← plus wordOff 2), ← load (← plus wordOff 3)⟩

def dwEqMask (a b : DW) : SemM (W .mask) := do
  let e0 ← a.a === b.a
  let e1 ← a.b === b.b
  let e2 ← a.c === b.c
  let e3 ← a.d === b.d
  let m01 ← andW e0 e1
  let m23 ← andW e2 e3
  andW m01 m23

def packResult (post : DW) (gain : Wire) (placeWords : List Wire) (z : Wire) : SemM Wire := do
  let postPtr ← allocD post
  let outs ← packOutsGo z ([z, gain, z] ++ placeWords).reverse
  let ret ← consAllocW postPtr.fromHashPtr outs
  pure ret.fromConsPtr

/-! ## Regions 1 & 2: TurboShake12 (`digest50_framed`, domain `0x1F`) -/

/-- Region 1: one 12-round Keccak-p[1600, 12] permutation via the native hash port. -/
def perm12 : SemM Wire := do
  let res ← permW (MlDsaBook.carried 0 25)
  pack res

/-- Region 2: variable-length TurboShake256 (`0x1F` domain, `0x80` final bit at byte 135).
Reads `p` (word index) and `n` (byte length). Tape must provide 18 zero guard words after
the message. Returns a 4-word little-endian digest (`short(&digest50_framed(...))`). -/
def sponge12 : SemM Wire := do
  let p ← arg0W
  let n ← arg1W
  let z ← lit 0
  let one ← lit 1
  let mut unit := one
  for k in List.range 3 do
    unit ← muxW (← bit0W (← shrW n k.toUInt8)) (← shlW unit (8 * 2 ^ k : Nat).toUInt8) unit
  let mask ← subW unit one
  let pad ← subW (← shlW unit 5) unit
  let stop ← shrW n 3
  let more ← (← lit 136) <=w n
  let raw ← fromW (← bit0W p) (← cellsW (← shrW p 1) 0 9) 17
  let input ← raw.zipIdx.mapM fun (x, k) => do
    let i ← lit k
    let last ← i === stop
    let tail ← orW pad (← andW mask x)
    let v ← muxW last tail (← muxW (← i <w stop) x z)
    if k == 16 then muxW more v (← orW v (← lit (2 ^ 63))) else pure v
  let args ← xorL input (MlDsaBook.carried 0 25)
  let state ← unpack (← callW (← lit 1) z z args) 25
  let ret ← pack (state.take 4)
  MlDsaBook.loopW 2#64 more (← plus p 17) (← subKW n 136#64) state ret

def hashFrame (wordOff byteLen : Wire) : SemM DW := do
  let z ← lit 0
  let ptr ← callW (← lit 2) wordOff byteLen (List.replicate 25 z)
  let ws ← unpack ptr 4
  pure (dwOfList ws z)

/-- Authenticate the 202-byte `KernelTerms` frame against `args[0..4]` (`dwAt 6`), check
`terms.fits()`, and return `[reward, given, w_mul, w_and, w_shifted, w_shout, max_steps, max_nodes]`. -/
def checkTerms (termsWordOff : Wire) : SemM (List Wire) := do
  let p ← shlW termsWordOff 3
  requireEqW (← load termsWordOff) (← lit 34)
  expectAlignedAscii (← plus termsWordOff 1) "solana-squared.vk.kernel-bounty/v1"
  requireEqW (← wordAt p 42) (← lit 32)
  requireEqW (← wordAt p 82) (← lit 32)
  requireEqW (← wordAt p 122) (← lit 72)
  let dg ← hashFrame termsWordOff (← lit 202)
  sameD (dwAt 6) dg
  let ns ← readWords (← plus p 130) 8
  let z ← lit 0
  let reward := ns[0]?.getD z
  let given := ns[1]?.getD z
  let wMul := ns[2]?.getD z
  let wAnd := ns[3]?.getD z
  let wShifted := ns[4]?.getD z
  let wShout := ns[5]?.getD z
  let maxSteps := ns[6]?.getD z
  let maxNodes := ns[7]?.getD z
  let anyW ← orW (← orW wMul wAnd) (← orW wShifted wShout)
  requireLtW z anyW
  requireLtW z maxSteps
  requireLtW z maxNodes
  pure [reward, given, wMul, wAnd, wShifted, wShout, maxSteps, maxNodes]

/-- Authenticate `digest50("solana-squared.kernel/v1", &[slbc, slrn])` packed at `frameW`.
Returns `(innerDigest, slbcByteAddr, slrnByteAddr)`. -/
def checkKernelFrame (frameW slbcLen slrnLen : Wire) : SemM (DW × Wire × Wire) := do
  let p ← shlW frameW 3
  requireEqW (← load frameW) (← lit 24)
  expectAlignedAscii (← plus frameW 1) "solana-squared.kernel/v1"
  requireEqW (← load (← plus frameW 4)) slbcLen
  let slbcByte ← plus p 40
  let slrnLenOff ← addW slbcByte slbcLen
  requireEqW (← wordAt slrnLenOff 0) slrnLen
  let slrnByte ← plus slrnLenOff 8
  let totalLen ← plus (← addW slbcLen slrnLen) 48
  let inner ← hashFrame frameW totalLen
  pure (inner, slbcByte, slrnByte)

def kernelCommitment (inner : DW) (weight principal bounty z : Wire) : SemM DW := do
  let name ← hashD inner ⟨weight, z, z, z⟩
  hashD name ⟨z, principal, bounty, z⟩

/-! ## Book 0: `ssq_kernel_fund` (3 regions) -/

def fundEntry : SemM Wire := do
  let z ← lit 0
  let placeWords ← (List.range 14).mapM fun i => do load (← lit i)
  let inner ← loadRoot (← lit 14)
  let weight ← load (← lit 18)
  let principal ← load (← lit 19)
  let bounty ← load (← lit 20)
  let addP ← load (← lit 21)
  let addB ← load (← lit 22)
  let _ ← checkTerms (← lit 24)
  amountM principal
  amountM bounty
  amountM addP
  amountM addB
  let pre ← kernelCommitment inner weight principal bounty z
  sameD (dwAt 2) pre
  let principal' ← addW principal addP
  let bounty' ← addW bounty addB
  let gain ← addW addP addB
  amountM principal'
  amountM bounty'
  amountM gain
  let post ← kernelCommitment inner weight principal' bounty' z
  packResult post gain placeWords z

/-- The account that the ed25519 signer `pk` makes with the commitment `first`
(`home_of(&vk_of(&VkDesc::Signer(pk)), None, &first, 0)`), whose 75-byte key frame is at word `frameW`. -/
def signerHome (frameW : Wire) (pk first : DW) (z : Wire) : SemM DW := do
  let zeroD : DW := ⟨z, z, z, z⟩
  let sp ← shlW frameW 3
  requireEqW (← load frameW) (← lit 27)
  expectAlignedAscii (← plus frameW 1) "solana-squared.vk.signer/v1"
  requireEqW (← wordAt sp 35) (← lit 32)
  let fws ← readWords (← plus sp 43) 4
  sameD (dwOfList fws z) pk
  let signerVk ← hashFrame frameW (← lit 75)
  chainM zeroD [signerVk, zeroD, first, ⟨← lit 5, z, z, z⟩]

/-- The transaction `tx` touches the account `key` and right after it `holder`, whatever leaves
above by it (`due`). In `tx_of` the accounts that are only written come before those with legs, so in
the transaction of a leg of `key` the account `holder` has a leg too. -/
def consented (tx key holder salt due : DW) (z : Wire) : SemM Unit := do
  let named ← chainM ⟨z, z, z, z⟩ [← hashD salt due, key, holder]
  sameD tx named

/-! ## Books `ssq_kernel_pay` and `ssq_kernel_refund` (3 regions each)

The tape: 14 words of the place, the kernel's digest (4), weight, principal, bounty, the lamports
that leave, the transaction's salt (4) and what it owes above (4); the terms' frame at word 32; the
holder's key frame at word 76; at word 96 the commitment the holder's account was made with. -/

/-- The principal and the bounty after `lamports` are paid to the owner. -/
def payOut (principal bounty lamports : Wire) : SemM (Wire × Wire) := do
  requireLeW lamports principal
  pure (← subW principal lamports, bounty)

/-- The principal and the bounty after the sponsor takes `lamports` back: `reward` for each unit of
`weight` stays. -/
def refundOut (reward weight principal bounty lamports z : Wire) : SemM (Wire × Wire) := do
  requireLeW lamports bounty
  let rest ← subW bounty lamports
  let (lo, hi) ← mulW reward weight
  requireEqW hi z
  requireLeW lo rest
  pure (principal, rest)

def releaseEntry (sponsor : Bool) : SemM Wire := do
  let z ← lit 0
  let placeWords ← (List.range 14).mapM fun i => do load (← lit i)
  let inner ← loadRoot (← lit 14)
  let weight ← load (← lit 18)
  let principal ← load (← lit 19)
  let bounty ← load (← lit 20)
  let lamports ← load (← lit 21)
  let salt ← loadRoot (← lit 22)
  let due ← loadRoot (← lit 26)
  let terms ← checkTerms (← lit 32)
  let holder ← readWords (← lit (8 * 32 + if sponsor then 90 else 50)) 4
  amountM principal
  amountM bounty
  amountM lamports
  let pre ← kernelCommitment inner weight principal bounty z
  sameD (dwAt 2) pre
  let (principal', bounty') ← if sponsor
    then refundOut (terms[0]?.getD z) weight principal bounty lamports z
    else payOut principal bounty lamports
  let home ← signerHome (← lit 76) (dwOfList holder z) (← loadRoot (← lit 96)) z
  consented (dwOfList (placeWords.take 4) z) (dwOfList ((placeWords.drop 6).take 4) z) home salt due z
  let gain ← subW z lamports
  let post ← kernelCommitment inner weight principal' bounty' z
  packResult post gain placeWords z

/-! ## Book 1 (`ssq_kernel_improve`) Region 3: unified Form term walker -/

/-- Region 3: walk `left` terms of a `Form` starting at byte `p`.
Modes:
* `0` (`scanTerms`): `a0 = maxW, c0 = shAcc`. Validates `w < maxW` & `ShiftOp`, sums shifted terms.
  Returns `pack [endByte, shTotal]`.
* `1` (`inspectFormTerms` birth): `a0 = targetW, a1 = birthW, a2 = step`. Counts `Id`/`Sll(1)`/other
  occurrences of `targetW`, tracks `prev`/`last`, enforces `birth[w] <= step` for `w != targetW`.
  Returns `pack [endByte, idCnt, sllCnt, othCnt, prevW, prevTA, lastW, lastTA]`.
* `2` (`inspectFormTerms` dead): `a0 = targetW, a1 = wordInfoW, a2 = dr`. Same counts, enforces
  `live[w] == 1 || dead_rank[w] > dr` for `w != targetW`.
* `3` (`checkRemapTerms`): `a0 = pNew, a1 = wordInfoW`. Compares old term at `p` with new term
  at `pNew`, checking `live[u]==1, factor_priv[u]==0, remap[u]==v` and identical shift op.
  Returns `pack [endOld, endNew]`. -/
def termWalk : SemM Wire := do
  let p ← arg0W
  let left ← arg1W
  let mode ← carryInW 0
  let a0 ← carryInW 1
  let a1 ← carryInW 2
  let a2 ← carryInW 3
  let c0 ← carryInW 4
  let c1 ← carryInW 5
  let c2 ← carryInW 6
  let c3 ← carryInW 7
  let c4 ← carryInW 8
  let c5 ← carryInW 9
  let c6 ← carryInW 10
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let three ← lit 3
  let more ← z <w left
  let isScan ← mode === z
  let isBirth ← mode === one
  let isDead ← mode === two
  let isInsp ← orW isBirth isDead
  let isRemap ← mode === three
  let (nextP, a0', c0', c1', c2', c3', c4', c5', c6') ← withGuard more do
    let ws ← readWords p 2
    let w0 := ws[0]?.getD z
    let w1 := ws[1]?.getD z
    let w ← andW w0 (← lit 0xffffffff)
    let hi32 ← shrW w0 32
    let tag ← andW hi32 (← lit 0xff)
    let arg ← andW (← shrW hi32 8) (← lit 0xff)
    let isRsm ← tag === (← lit 0x80)
    let tlen ← muxW isRsm (← lit 10) (← lit 6)
    let nextP ← addW p tlen
    -- Mode 0: scanTerms
    let shDelta ← withGuard isScan do
      requireLtW w a0
      let isPlain ← notW isRsm
      let isId ← tag === z
      requireW (← orW isRsm (← andW (← tag <w (← lit 8)) (← orW (← notW isId) (← arg === z))))
      let ash ← andW (← shrW hi32 16) (← lit 0xff)
      let kk ← shrW hi32 24
      let start ← andW w1 (← lit 0xff)
      let lenm1 ← andW (← shrW w1 8) (← lit 0xff)
      let rsmOk ← andW (← andW (← arg <w (← lit 64)) (← ash <w (← lit 64)))
        (← andW (← kk <w (← lit 7)) (← andW (← start <w (← lit 64)) (← lenm1 <w (← lit 64))))
      requireW (← orW isPlain rsmOk)
      muxW isId z one
    -- Mode 1 & 2: inspectFormTerms
    let (idAdd, sllAdd, othAdd, ta) ← withGuard isInsp do
      let ta ← (← shlW tag 8) ^w arg
      let isT ← w === a0
      let isId ← andW isT (← ta === z)
      let isSll1 ← andW isT (← ta === (← lit 0x0101))
      let isOth ← andW isT (← notW (← orW isId isSll1))
      let notT ← notW isT
      let _ ← withGuard (← andW notT isBirth) do
        let b ← load (← addW a1 (← shlW w 1))
        requireLeW b a2
        pure z
      let _ ← withGuard (← andW notT isDead) do
        let base ← addW a1 (← shlW w 2)
        let lv ← load base
        let dr ← load (← plus base 2)
        requireW (← orW (← lv === one) (← a2 <w dr))
        pure z
      pure (← muxW isId one z, ← muxW isSll1 one z, ← muxW isOth one z, ta)
    -- Mode 3: checkRemapTerms
    let nextNew ← withGuard isRemap do
      let nws ← readWords a0 2
      let nw0 := nws[0]?.getD z
      let nw1 := nws[1]?.getD z
      let v ← andW nw0 (← lit 0xffffffff)
      let base ← addW a1 (← shlW w 2)
      requireEqW (← load base) one
      requireEqW (← load (← plus base 1)) v
      requireEqW (← load (← plus base 3)) z
      let nhi32 ← shrW nw0 32
      requireEqW (← andW nhi32 (← lit 0xffff)) (← andW hi32 (← lit 0xffff))
      let _ ← withGuard isRsm do
        requireEqW (← shrW nhi32 16) (← shrW hi32 16)
        requireEqW (← andW nw1 (← lit 0xffff)) (← andW w1 (← lit 0xffff))
        pure z
      addW a0 tlen
    let a0Next ← muxW isRemap nextNew a0
    let c0Next ← addW c0 (← muxW isScan shDelta (← muxW isInsp idAdd z))
    let c1Next ← addW c1 (← muxW isInsp sllAdd z)
    let c2Next ← addW c2 (← muxW isInsp othAdd z)
    pure (nextP, a0Next, c0Next, c1Next, c2Next, c5, c6, w, ta)
  let done ← notW more
  let retScan ← withGuard (← andW done isScan) (pack [p, c0])
  let retInsp ← withGuard (← andW done isInsp) (pack [p, c0, c1, c2, c3, c4, c5, c6])
  let retRemap ← withGuard (← andW done isRemap) (pack [p, a0])
  let ret ← muxW isScan retScan (← muxW isInsp retInsp retRemap)
  MlDsaBook.loopW 3#64 more nextP (← subKW left 1#64)
    [mode, a0', a1, a2, c0', c1', c2', c3', c4', c5', c6'] ret

def scanOneForm (p maxW : Wire) : SemM (Wire × Wire × Wire) := do
  let nTerms ← u32At p 8
  let z ← lit 0
  let res ← callW (← lit 3) (← plus p 12) nTerms [z, maxW, z, z, z, z, z, z, z, z, z]
  let ws ← unpack res 2
  pure (ws[0]?.getD z, ws[1]?.getD z, ← plus nTerms 1)

def inspectForm (p targetW inspMode tableW bound : Wire) : SemM (List Wire) := do
  let z ← lit 0
  let fws ← readWords p 2
  let k := fws[0]?.getD z
  let nTerms ← andW (fws[1]?.getD z) (← lit 0xffffffff)
  let res ← callW (← lit 3) (← plus p 12) nTerms [inspMode, targetW, tableW, bound, z, z, z, z, z, z, z]
  let ws ← unpack res 8
  pure ([ws[0]?.getD z, k, nTerms] ++ ws.drop 1)

def checkRemapForm (pOld pNew wordInfoW : Wire) : SemM (Wire × Wire) := do
  let z ← lit 0
  let ows ← readWords pOld 2
  let nws ← readWords pNew 2
  requireEqW (ows[0]?.getD z) (nws[0]?.getD z)
  let nt ← andW (ows[1]?.getD z) (← lit 0xffffffff)
  requireEqW (← andW (nws[1]?.getD z) (← lit 0xffffffff)) nt
  let res ← callW (← lit 3) (← plus pOld 12) nt [← lit 3, ← plus pNew 12, wordInfoW, z, z, z, z, z, z, z, z]
  let ws ← unpack res 2
  pure (ws[0]?.getD z, ws[1]?.getD z)

/-! ## Shared inline helpers (bare mul, kind defines, sum row) -/

/-- Decode a 72-byte bare product mul `[a, b, lo, hi]` (four 18-byte bare forms `k=0, n=1, tag=0, arg=0`)
in a single `readWords mulByte 9`, checking `lo != hi` and `lo, hi ∉ {a, b}`. -/
def readBareMul (mulByte : Wire) : SemM (List Wire) := do
  let z ← lit 0
  let ws ← readWords mulByte 9
  let w0 := ws[0]?.getD z; let w1 := ws[1]?.getD z; let w2 := ws[2]?.getD z
  let w3 := ws[3]?.getD z; let w4 := ws[4]?.getD z; let w5 := ws[5]?.getD z
  let w6 := ws[6]?.getD z; let w7 := ws[7]?.getD z; let w8 := ws[8]?.getD z
  -- Form 0 (`a`, bytes 0..18): k0=0, n0=1, a, tag0=arg0=0; Form 1 k1[0..6]=0.
  requireEqW w0 z
  requireEqW (← andW w1 (← lit 0xffffffff)) (← lit 1)
  let a ← shrW w1 32
  requireEqW w2 z
  -- Form 1 (`b`, bytes 18..36): k1[6..8]=0, n1=1, b, tag1=arg1=0; Form 2 k2[0..4]=0.
  requireEqW (← andW w3 (← lit 0xffffffffffff)) (← lit 0x10000)
  let bLo ← shrW w3 48
  let bHi ← andW w4 (← lit 0xffff)
  let b ← bLo ^w (← shlW bHi 16)
  requireEqW (← shrW w4 16) z
  -- Form 2 (`lo`, bytes 36..54): k2[4..8]=0, n2=1, lo, tag2=arg2=0; Form 3 k3[0..2]=0.
  requireEqW w5 (← lit 0x100000000)
  let lo ← andW w6 (← lit 0xffffffff)
  requireEqW (← shrW w6 32) z
  -- Form 3 (`hi`, bytes 54..72): k3[2..8]=0, n3=1, hi, tag3=arg3=0.
  requireEqW w7 (← lit 0x1000000000000)
  requireEqW (← andW w8 (← lit 0xffff00000000ffff)) z
  let hi ← andW (← shrW w8 16) (← lit 0xffffffff)
  requireW (← notW (← lo === hi))
  requireW (← notW (← lo === a))
  requireW (← notW (← lo === b))
  requireW (← notW (← hi === a))
  requireW (← notW (← hi === b))
  pure [a, b, lo, hi]

/-- Check `kind.defines(x, row)` at `rowByte` (`kind`: `0=Row, 1=Carry, 2=Sum`) using `termWalk`
`inspMode` (`1=birth`, `2=dead`). -/
def checkKindDefines (rowByte x kind inspMode tableW bound : Wire) : SemM Unit := do
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let f0 ← inspectForm rowByte x inspMode tableW bound
  let f1 ← inspectForm (f0[0]?.getD z) x inspMode tableW bound
  let f2 ← inspectForm (f1[0]?.getD z) x inspMode tableW bound
  let g (f : List Wire) (i : Nat) := f[i]?.getD z
  let isRow ← kind === z
  let isCarry ← kind === one
  let isSum ← kind === two
  requireW (← orW isRow (← orW isCarry isSum))
  let _ ← withGuard isRow do
    let cnt0 ← addW (← addW (g f0 3) (g f0 4)) (g f0 5)
    let cnt1 ← addW (← addW (g f1 3) (g f1 4)) (g f1 5)
    requireEqW cnt0 z
    requireEqW cnt1 z
    requireEqW (g f2 3) one
    requireEqW (g f2 4) z
    requireEqW (g f2 5) z
    pure z
  let _ ← withGuard isSum do
    requireEqW (g f0 3) z
    requireEqW (g f0 4) one
    requireEqW (g f0 5) z
    requireEqW (g f1 3) z
    requireEqW (g f1 4) one
    requireEqW (g f1 5) z
    requireEqW (g f2 3) one
    requireEqW (g f2 4) one
    requireEqW (g f2 5) z
    pure z
  let _ ← withGuard isCarry do
    let f2Byte := g f1 0
    let f2N := g f2 2
    let noCin ← f2N === two
    let hasCin ← f2N === (← lit 3)
    requireW (← orW noCin hasCin)
    let cws ← readWords (← plus f2Byte 12) 3
    let c0 := cws[0]?.getD z
    let c1 := cws[1]?.getD z
    let c2 := cws[2]?.getD z
    -- Bytes 12..18: (x, tag=0, arg=0); bytes 18..24: (x, tag=1, arg=1).
    requireEqW (← andW c0 (← lit 0xffffffffffff)) x
    requireEqW (← shrW c0 48) (← andW x (← lit 0xffff))
    requireEqW (← andW c1 (← lit 0xffffffff)) (← (← shrW x 16) ^w (← lit 0x01010000))
    requireW (← orW hasCin (← (g f2 1) <=w one))
    let cinW ← shrW c1 32
    let cinTA_le ← andW c2 (← lit 0xffff)
    let _ ← withGuard hasCin do
      requireEqW (g f2 1) z
      requireW (← notW (← cinW === x))
      -- Byte 28 = tag 0x02 (Srl), byte 29 = arg 0x3f (63) -> LE u16 0x3f02.
      requireEqW cinTA_le (← lit 0x3f02)
      pure z
    for f in [f0, f1] do
      requireEqW (g f 3) z
      requireEqW (g f 4) one
      requireEqW (g f 5) z
      let _ ← withGuard noCin do
        requireEqW (g f 8) x
        requireEqW (g f 9) (← lit 0x0101)
        pure z
      let _ ← withGuard hasCin do
        requireLeW two (g f 2)
        requireEqW (g f 6) x
        requireEqW (g f 7) (← lit 0x0101)
        requireEqW (g f 8) cinW
        requireEqW (g f 9) (← lit 0x023f)
        pure z
    pure z

/-! ## Region 4: unified linear scanner (SLBC forms, pubs, SLRN defs, inputs, producers, compaction) -/

/-- Region 4: lightweight linear loops over SLBC/SLRN/tables.
Modes:
* `0`: `scanFormsBlock` — `cur=curByte`, `a0=slbcByte, a1=offArrW, a2=idx, a3=nf, a4=maxW, a5=shAcc, a6=nodeAcc`.
  Returns `pack [endByte, shTotal, nodeTotal]`.
* `1`: `checkPubBounds` — `cur=curByte`, `a0=maxW`.
* `2`: `scanSlrnDefs` — `cur=curByte`, `a0=slrnByte, a1=defOffW, a2=idx`. Returns `endByte`.
* `3`: `checkInputs` — `cur=idx`, `a0=newInByte, a1=newPubByte, a2=nNewPub, a3=given, a4=newInMapW, a5=oldInPairW`.
* `4`: `checkPubs` — `cur=idx`, `a0=oldPubByte, a1=newPubByte, a2=wordInfoW`.
* `5`: `checkProducers` — `cur=w`, `a0=birthW, a1=newInByte, a2=nNewIn, a3=newSlrnByte, a4=newDefOffW, a5=nNewDefs, a6=newSlbcByte, a7=newMulOffW`.
* `6`: `checkCompaction` — `cur=u`, `a0=wordInfoW, a1=deadDefW, a2=oldRowTagW, a3=oldMulTagW, a4=nOldRows, a5=nOldMuls, a6=acc`. Returns `acc`. -/
def linearLoop : SemM Wire := do
  let cur ← arg0W
  let left ← arg1W
  let mode ← carryInW 0
  let a0 ← carryInW 1
  let a1 ← carryInW 2
  let a2 ← carryInW 3
  let a3 ← carryInW 4
  let a4 ← carryInW 5
  let a5 ← carryInW 6
  let a6 ← carryInW 7
  let a7 ← carryInW 8
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let isForms ← mode === z
  let isPubB ← mode === one
  let isSlrn ← mode === two
  let isIns ← mode === (← lit 3)
  let isPubs ← mode === (← lit 4)
  let isProd ← mode === (← lit 5)
  let isComp ← mode === (← lit 6)
  -- Sentinel offset verification for modes 0 (`scanFormsBlock`) and 2 (`scanSlrnDefs`).
  let _ ← withGuard isForms do
    requireEqW (← load (← addW a1 a2)) (← subW cur a0)
    pure z
  let _ ← withGuard (← andW isSlrn (← z <w a1)) do
    requireEqW (← load (← addW a1 a2)) (← subW cur a0)
    pure z
  let more ← z <w left
  let (nextCur, a2', a5', a6') ← withGuard more do
    -- Mode 0: scanFormsBlock
    let (fNext, fSh, fNd) ← withGuard isForms do
      let (p1, s0, n0) ← scanOneForm cur a4
      let (p2, s1, n1) ← scanOneForm p1 a4
      let (p3, s2, n2) ← scanOneForm p2 a4
      let isFour ← a3 === (← lit 4)
      let (p4, s3, n3) ← withGuard isFour (scanOneForm p3 a4)
      let pEnd ← muxW isFour p4 p3
      let s3' ← muxW isFour s3 z
      let n3' ← muxW isFour n3 z
      pure (pEnd, ← addW a5 (← addW (← addW s0 s1) (← addW s2 s3')),
        ← addW a6 (← addW (← addW n0 n1) (← addW n2 n3')))
    -- Mode 1: checkPubBounds
    let _ ← withGuard isPubB do
      requireLtW (← u32At cur 0) a0
      pure z
    -- Mode 2: scanSlrnDefs
    let sNext ← withGuard isSlrn do
      let dk ← u32At cur 0
      let isWord ← orW (← dk === z) (← orW (← dk === two) (← dk === (← lit 12)))
      let isMul ← dk === (← lit 5)
      requireW (← orW isWord isMul)
      addW cur (← muxW isMul (← lit 16) (← lit 12))
    -- Mode 3: checkInputs
    let _ ← withGuard isIns do
      let pair ← wordAt (← addW a0 (← shlW cur 3)) 0
      let w ← andW pair (← lit 0xffffffff)
      let at_ ← shrW pair 32
      requireLtW at_ a3
      requireLtW at_ a2
      requireEqW (← u32At (← addW a1 (← shlW at_ 2)) 0) w
      let oldIdx ← load (← addW a4 cur)
      let oldInByte ← load a5
      let nOldIn ← load (← plus a5 1)
      requireLtW oldIdx nOldIn
      requireEqW (← u32At (← addW oldInByte (← shlW oldIdx 3)) 4) at_
      pure z
    -- Mode 4: checkPubs
    let _ ← withGuard isPubs do
      let u ← u32At (← addW a0 (← shlW cur 2)) 0
      let v ← u32At (← addW a1 (← shlW cur 2)) 0
      let base ← addW a2 (← shlW u 2)
      requireEqW (← load base) one
      requireEqW (← load (← plus base 1)) v
      requireEqW (← load (← plus base 3)) z
      pure z
    -- Mode 5: checkProducers (every `Def::Mul` in `0..nNewDefs` has already been verified as a
    -- 72-byte bare mul by Region 5 mode 0, so `lo` is at byte 48 and `hi` is at byte 66).
    let _ ← withGuard isProd do
      let bBase ← addW a0 (← shlW cur 1)
      let b ← load bBase
      let prod ← load (← plus bBase 1)
      let isIn ← b === z
      let _ ← withGuard isIn do
        requireLtW prod a2
        requireEqW (← u32At (← addW a1 (← shlW prod 3)) 0) cur
        pure z
      let _ ← withGuard (← notW isIn) do
        let step ← subKW b 1#64
        requireLtW step a5
        let dByte ← addW a3 (← load (← addW a4 step))
        let dws ← readWords dByte 2
        let dw0 := dws[0]?.getD z
        let dw1 := dws[1]?.getD z
        let dk ← andW dw0 (← lit 0xffffffff)
        let isMul ← dk === (← lit 5)
        let _ ← withGuard (← notW isMul) do
          requireEqW (← shrW dw0 32) cur
          pure z
        let _ ← withGuard isMul do
          let mIdx ← shrW dw1 32
          let mByte ← addW a6 (← load (← addW a7 mIdx))
          let lo ← u32At mByte 48
          let hi ← u32At mByte 66
          requireW (← orW (← cur === lo) (← cur === hi))
          pure z
        pure z
      pure z
    -- Mode 6: checkCompaction
    let compAcc ← withGuard isComp do
      let base ← addW a0 (← shlW cur 2)
      let lv ← load base
      let rm ← load (← plus base 1)
      let dr ← load (← plus base 2)
      requireLeW lv one
      let isLive ← lv === one
      let _ ← withGuard isLive do
        requireEqW rm a6
        requireEqW dr z
        pure z
      let _ ← withGuard (← z <w dr) do
        requireEqW lv z
        let dBase ← addW a1 (← shlW cur 1)
        let dKind ← load dBase
        let dIdx ← load (← plus dBase 1)
        let isRow ← dKind === z
        let isMul ← dKind === one
        requireW (← orW isRow isMul)
        let _ ← withGuard isRow do
          requireLtW dIdx a4
          let tBase ← addW a2 (← addW (← shlW dIdx 1) dIdx)
          requireEqW (← load tBase) one
          requireEqW (← load (← plus tBase 1)) cur
          pure z
        let _ ← withGuard isMul do
          requireLtW dIdx a5
          let tBase ← addW a3 (← addW (← shlW dIdx 1) dIdx)
          requireEqW (← load tBase) one
          let lo ← load (← plus tBase 1)
          let hi ← load (← plus tBase 2)
          requireW (← orW (← cur === lo) (← cur === hi))
          pure z
        pure z
      addW a6 lv
    let cur' ← muxW isForms fNext (← muxW isPubB (← plus cur 4) (← muxW isSlrn sNext (← plus cur 1)))
    let a2Next ← muxW (← orW isForms isSlrn) (← plus a2 1) a2
    let a5Next ← muxW isForms fSh a5
    let a6Next ← muxW isForms fNd (← muxW isComp compAcc a6)
    pure (cur', a2Next, a5Next, a6Next)
  let done ← notW more
  let retForms ← withGuard (← andW done isForms) (pack [cur, a5, a6])
  let ret ← muxW isForms retForms (← muxW isSlrn cur (← muxW isComp a6 z))
  MlDsaBook.loopW 4#64 more nextCur (← subKW left 1#64) [mode, a0, a1, a2', a3, a4, a5', a6', a7] ret

/-- Parse & validate a call-free/table-free `SLBC` binary via Region 4 (`mode 0` & `mode 1`). -/
def parseSlbc (slbcByte slbcLen rowOffW mulOffW : Wire) : SemM (List Wire) := do
  let z ← lit 0
  let one ← lit 1
  requireLeW (← lit 32) slbcLen
  let hdr ← readWords slbcByte 4
  let h0 := hdr[0]?.getD z; let h1 := hdr[1]?.getD z
  let h2 := hdr[2]?.getD z; let h3 := hdr[3]?.getD z
  requireEqW h0 (← lit 0x0000000143424c53)
  let words ← andW h1 (← lit 0xffffffff)
  let nPub ← shrW h1 32
  let nRows ← andW h2 (← lit 0xffffffff)
  let nMuls ← shrW h2 32
  requireEqW h3 z
  let pubByte ← plus slbcByte 32
  let _ ← callW (← lit 4) pubByte nPub [one, words, z, z, z, z, z, z, z]
  let rowsByte ← addW pubByte (← shlW nPub 2)
  let rRes ← callW (← lit 4) rowsByte nRows [z, slbcByte, rowOffW, z, ← lit 3, words, z, z, z]
  let rWs ← unpack rRes 3
  let mulsByte := rWs[0]?.getD z
  let sh0 := rWs[1]?.getD z
  let nd0 := rWs[2]?.getD z
  let mRes ← callW (← lit 4) mulsByte nMuls [z, slbcByte, mulOffW, z, ← lit 4, words, sh0, nd0, z]
  let mWs ← unpack mRes 3
  let endByte := mWs[0]?.getD z
  let shTotal := mWs[1]?.getD z
  let ndTotal := mWs[2]?.getD z
  requireEqW endByte (← addW slbcByte slbcLen)
  pure [words, nPub, nRows, nMuls, shTotal, ndTotal, pubByte]

/-- Parse `SLRN` via Region 4 (`mode 2`). -/
def parseSlrn (slrnByte slrnLen defOffW : Wire) : SemM (List Wire) := do
  let z ← lit 0
  requireLeW (← lit 16) slrnLen
  let hdr ← readWords slrnByte 2
  requireEqW (hdr[0]?.getD z) (← lit 0x000000014e524c53)
  let nIn ← andW (hdr[1]?.getD z) (← lit 0xffffffff)
  let inByte ← plus slrnByte 12
  let nDefsByte ← addW inByte (← shlW nIn 3)
  let nDefs ← u32At nDefsByte 0
  let defsByte ← plus nDefsByte 4
  let endByte ← callW (← lit 4) defsByte nDefs [← lit 2, slrnByte, defOffW, z, z, z, z, z, z]
  requireEqW endByte (← addW slrnByte slrnLen)
  pure [nIn, inByte, nDefs, defsByte]

/-! ## Region 5: unified constraint & backlink checker (`new_defs`, `old_rows`, `old_muls`, `new_back`) -/

/-- Region 5: shares one `checkKindDefines`, one `checkRemapForm` (3+1), and one `readBareMul` across:
* `mode = 0`: `checkNewDefs` (`idx = step`)
* `mode = 1`: `old_rows[idx]` (`Kept`, `Dead`, `FactorSum`)
* `mode = 2`: `old_muls[idx]` (`Kept`, `DeadMul`, `FactorM`, `FactorN`)
* `mode = 3`: `new_row_back[idx]`
* `mode = 4`: `new_mul_back[idx]`
A `Dead` row and a `DeadMul` product are each the entry of `dead_def` for the words they define (mode 6 of
Region 4 checks the other direction), so a word has one deleted definition.
Carry: `[mode, metaW, newSlrnByte, newDefOffW, birthW]`. -/
def constraintLoop : SemM Wire := do
  let idx ← arg0W
  let left ← arg1W
  let mode ← carryInW 0
  let metaW ← carryInW 1
  let newSlrnByte ← carryInW 2
  let newDefOffW ← carryInW 3
  let birthW ← carryInW 4
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let three ← lit 3
  let four ← lit 4
  let more ← z <w left
  let _ ← withGuard more do
    let oldSlbcByte ← load metaW
    let newSlbcByte ← load (← plus metaW 1)
    let oldRowOffW ← load (← plus metaW 2)
    let oldMulOffW ← load (← plus metaW 3)
    let newRowOffW ← load (← plus metaW 4)
    let newMulOffW ← load (← plus metaW 5)
    let wordInfoW ← load (← plus metaW 6)
    let oldRowTagW ← load (← plus metaW 7)
    let oldMulTagW ← load (← plus metaW 8)
    let newRowBackW ← load (← plus metaW 9)
    let newMulBackW ← load (← plus metaW 10)
    let factorsW ← load (← plus metaW 11)
    let nOldRows ← load (← plus metaW 12)
    let nOldMuls ← load (← plus metaW 13)
    let nNewRows ← load (← plus metaW 14)
    let nNewMuls ← load (← plus metaW 15)
    let nFactors ← load (← plus metaW 16)
    let wOld ← load (← plus metaW 17)
    let deadDefW ← load (← plus metaW 18)
    let isDef ← mode === z
    let isORow ← mode === one
    let isOMul ← mode === two
    let isNRB ← mode === three
    let isNMB ← mode === four
    -- Mode 0: new_defs[idx]
    let (defIsWord, defRByte, defX, defKind, defIsMul, defMByte) ← withGuard isDef do
      let dByte ← addW newSlrnByte (← load (← addW newDefOffW idx))
      let dws ← readWords dByte 2
      let dw0 := dws[0]?.getD z
      let dw1 := dws[1]?.getD z
      let dk ← andW dw0 (← lit 0xffffffff)
      let isMul ← dk === (← lit 5)
      let isWord ← notW isMul
      let (rb, x, kind) ← withGuard isWord do
        let x ← shrW dw0 32
        let rIdx ← andW dw1 (← lit 0xffffffff)
        requireLtW rIdx nNewRows
        let kind ← muxW (← dk === z) z (← muxW (← dk === two) one two)
        pure (← addW newSlbcByte (← load (← addW newRowOffW rIdx)), x, kind)
      let mb ← withGuard isMul do
        let mIdx ← shrW dw1 32
        requireLtW mIdx nNewMuls
        addW newSlbcByte (← load (← addW newMulOffW mIdx))
      pure (isWord, rb, x, kind, isMul, mb)
    -- Mode 1: old_rows[idx]
    let (orKept, orOldB, orNewB, orDead, orDeadX, orDeadK, orDeadDr) ← withGuard isORow do
      let tBase ← addW oldRowTagW (← addW (← shlW idx 1) idx)
      let tag ← load tBase
      let a0 ← load (← plus tBase 1)
      let a1 ← load (← plus tBase 2)
      let rByte ← addW oldSlbcByte (← load (← addW oldRowOffW idx))
      requireLeW tag two
      let kept ← tag === z
      let dead ← tag === one
      let fsum ← tag === two
      let nrB ← withGuard kept do
        requireLtW a0 nNewRows
        let bBase ← addW newRowBackW (← shlW a0 1)
        requireEqW (← load bBase) z
        requireEqW (← load (← plus bBase 1)) idx
        addW newSlbcByte (← load (← addW newRowOffW a0))
      let dr ← withGuard dead do
        requireLtW a0 wOld
        let dr ← load (← plus (← addW wordInfoW (← shlW a0 2)) 2)
        requireLtW z dr
        -- `dead_def[a0]` names this row: no second row is deleted as a definition of the same word.
        let dd ← addW deadDefW (← shlW a0 1)
        requireEqW (← load dd) z
        requireEqW (← load (← plus dd 1)) idx
        pure dr
      let _ ← withGuard fsum do
        requireLtW a0 nFactors
        requireEqW (← load (← plus (← addW factorsW (← shlW a0 4)) 2)) idx
        pure z
      pure (kept, rByte, nrB, dead, a0, a1, dr)
    -- Mode 2: old_muls[idx]
    let (omKept, omOldB, omNewB, omDead, omLo, omHi) ← withGuard isOMul do
      let tBase ← addW oldMulTagW (← addW (← shlW idx 1) idx)
      let tag ← load tBase
      let a0 ← load (← plus tBase 1)
      let a1 ← load (← plus tBase 2)
      let mByte ← addW oldSlbcByte (← load (← addW oldMulOffW idx))
      requireLeW tag three
      let kept ← tag === z
      let dead ← tag === one
      let nmB ← withGuard kept do
        requireLtW a0 nNewMuls
        let bBase ← addW newMulBackW (← shlW a0 1)
        requireEqW (← load bBase) z
        requireEqW (← load (← plus bBase 1)) idx
        addW newSlbcByte (← load (← addW newMulOffW a0))
      let _ ← withGuard (← tag === two) do
        requireLtW a0 nFactors
        requireEqW (← load (← addW factorsW (← shlW a0 4))) idx
        pure z
      let _ ← withGuard (← tag === three) do
        requireLtW a0 nFactors
        requireEqW (← load (← plus (← addW factorsW (← shlW a0 4)) 1)) idx
        pure z
      pure (kept, mByte, nmB, dead, a0, a1)
    -- Shared `checkKindDefines` (once for both `new_defs` Word and `old_rows` Dead).
    let doDefWord ← andW isDef defIsWord
    let doOrDead ← andW isORow orDead
    let _ ← withGuard (← orW doDefWord doOrDead) do
      let kRow ← muxW doDefWord defRByte orOldB
      let kX ← muxW doDefWord defX orDeadX
      let kKind ← muxW doDefWord defKind orDeadK
      let kInsp ← muxW doDefWord one two
      let kTab ← muxW doDefWord birthW wordInfoW
      let kBnd ← muxW doDefWord idx orDeadDr
      checkKindDefines kRow kX kKind kInsp kTab kBnd
      pure z
    -- Shared `readBareMul` (once for both `new_defs` Mul and `old_muls` DeadMul).
    let doDefMul ← andW isDef defIsMul
    let doOmDead ← andW isOMul omDead
    let _ ← withGuard (← orW doDefMul doOmDead) do
      let mb ← muxW doDefMul defMByte omOldB
      let ms ← readBareMul mb
      let wa := ms[0]?.getD z; let wb := ms[1]?.getD z
      let _ ← withGuard doDefMul do
        requireLeW (← load (← addW birthW (← shlW wa 1))) idx
        requireLeW (← load (← addW birthW (← shlW wb 1))) idx
        pure z
      let _ ← withGuard doOmDead do
        requireEqW (ms[2]?.getD z) omLo
        requireEqW (ms[3]?.getD z) omHi
        let drLo ← load (← plus (← addW wordInfoW (← shlW omLo 2)) 2)
        let drHi ← load (← plus (← addW wordInfoW (← shlW omHi 2)) 2)
        requireLtW z drLo
        requireEqW drLo drHi
        -- `dead_def[lo]` and `dead_def[hi]` name this product: neither half has another deleted definition.
        for h in [omLo, omHi] do
          let dd ← addW deadDefW (← shlW h 1)
          requireEqW (← load dd) one
          requireEqW (← load (← plus dd 1)) idx
        for r in [wa, wb] do
          let rBase ← addW wordInfoW (← shlW r 2)
          requireW (← orW (← (← load rBase) === one) (← drLo <w (← load (← plus rBase 2))))
        pure z
      pure z
    -- Shared `checkRemapForm` (once for both `old_rows` Kept [3 forms] and `old_muls` Kept [4 forms]).
    let doOrKept ← andW isORow orKept
    let doOmKept ← andW isOMul omKept
    let _ ← withGuard (← orW doOrKept doOmKept) do
      let ob0 ← muxW doOrKept orOldB omOldB
      let nb0 ← muxW doOrKept orNewB omNewB
      let (o1, n1) ← checkRemapForm ob0 nb0 wordInfoW
      let (o2, n2) ← checkRemapForm o1 n1 wordInfoW
      let (o3, n3) ← checkRemapForm o2 n2 wordInfoW
      let _ ← withGuard doOmKept do
        let _ ← checkRemapForm o3 n3 wordInfoW
        pure z
      pure z
    -- Mode 3: new_row_back[idx] & Mode 4: new_mul_back[idx]
    let _ ← withGuard (← orW isNRB isNMB) do
      let bArr ← muxW isNRB newRowBackW newMulBackW
      let bBase ← addW bArr (← shlW idx 1)
      let sTag ← load bBase
      let sIdx ← load (← plus bBase 1)
      requireLeW sTag one
      let _ ← withGuard (← sTag === z) do
        let nOld ← muxW isNRB nOldRows nOldMuls
        let tArr ← muxW isNRB oldRowTagW oldMulTagW
        requireLtW sIdx nOld
        let tBase ← addW tArr (← addW (← shlW sIdx 1) sIdx)
        requireEqW (← load tBase) z
        requireEqW (← load (← plus tBase 1)) idx
        pure z
      let _ ← withGuard (← sTag === one) do
        requireLtW sIdx nFactors
        let fOff ← muxW isNRB three four
        requireEqW (← load (← addW (← addW factorsW (← shlW sIdx 4)) fOff)) idx
        pure z
      pure z
    pure z
  MlDsaBook.loopW 5#64 more (← plus idx 1) (← subKW left 1#64) [mode, metaW, newSlrnByte, newDefOffW, birthW] z

/-! ## Region 6: Factor pass checker (tiny activation budget = 4) -/

/-- Decode one term at `p`, returning `(word, isId, isSll1, nextByte)`.
Accepts both plain `Sll(1)` (`tag=1, arg=1`, 6 bytes) and `bounty_hunter::Ops::shift`'s
equivalent canonical `Rsm { rot: 63, ash: 0, mask: { k: 6, start: 1, lenm1: 62 } }` (10 bytes). -/
def readSumTerm (p : Wire) : SemM (Wire × W .mask × W .mask × Wire) := do
  let z ← lit 0
  let ws ← readWords p 2
  let w0 := ws[0]?.getD z
  let w1 := ws[1]?.getD z
  let w ← andW w0 (← lit 0xffffffff)
  let hi32 ← shrW w0 32
  let ta16 ← andW hi32 (← lit 0xffff)
  let isId ← ta16 === z
  let isPlainSll1 ← ta16 === (← lit 0x0101)
  let isRsm ← (← andW hi32 (← lit 0xff)) === (← lit 0x80)
  -- Bytes 4..8: tag=0x80, arg=63(0x3f), ash=0x00, k=6(0x06) -> LE u32 0x06003f80.
  -- Bytes 8..10: start=1(0x01), lenm1=62(0x3e) -> LE u16 0x3e01.
  let isRsmSll1 ← andW (← hi32 === (← lit 0x06003f80)) (← (← andW w1 (← lit 0xffff)) === (← lit 0x3e01))
  let isSll1 ← orW isPlainSll1 isRsmSll1
  let tlen ← muxW isRsm (← lit 10) (← lit 6)
  pure (w, isId, isSll1, ← addW p tlen)

/-- Check that `rowByte` is the exact `sumRow(u, v, zOut)` (`u + v = zOut`), independent of
term ordering or `Sll(1)` vs canonical `Rsm(63,0,6,1,62)` encoding inside each form. -/
def checkSumRow (rowByte u v zOut : Wire) : SemM Unit := do
  let z ← lit 0
  let h0 ← readWords rowByte 2
  requireEqW (h0[0]?.getD z) z
  requireEqW (← andW (h0[1]?.getD z) (← lit 0xffffffff)) (← lit 2)
  let (t0w, _, t0s, p01) ← readSumTerm (← plus rowByte 12)
  let (t1w, _, t1s, f1Byte) ← readSumTerm p01
  requireW (← andW t0s t1s)
  requireW (← orW (← andW (← t0w === v) (← t1w === zOut)) (← andW (← t0w === zOut) (← t1w === v)))
  let h1 ← readWords f1Byte 2
  requireEqW (h1[0]?.getD z) z
  requireEqW (← andW (h1[1]?.getD z) (← lit 0xffffffff)) (← lit 2)
  let (s0w, _, s0s, p11) ← readSumTerm (← plus f1Byte 12)
  let (s1w, _, s1s, f2Byte) ← readSumTerm p11
  requireW (← andW s0s s1s)
  requireW (← orW (← andW (← s0w === u) (← s1w === zOut)) (← andW (← s0w === zOut) (← s1w === u)))
  let h2 ← readWords f2Byte 2
  requireEqW (h2[0]?.getD z) z
  requireEqW (← andW (h2[1]?.getD z) (← lit 0xffffffff)) (← lit 6)
  let mut mask := z
  let mut cur ← plus f2Byte 12
  for _ in List.range 6 do
    let (tw, isId, isSll1, nextP) ← readSumTerm cur
    cur := nextP
    let m0 ← andW (← tw === u) isId
    let m1 ← andW (← tw === v) isId
    let m2 ← andW (← tw === u) isSll1
    let m3 ← andW (← tw === v) isSll1
    let m4 ← andW (← tw === zOut) isSll1
    let m5 ← andW (← tw === zOut) isId
    let bit ← muxW m0 (← lit 1) (← muxW m1 (← lit 2) (← muxW m2 (← lit 4)
      (← muxW m3 (← lit 8) (← muxW m4 (← lit 16) (← muxW m5 (← lit 32) z)))))
    requireLtW z bit
    -- XOR of 6 one-hot bits equals 63 iff all 6 distinct bits appear once each.
    mask ← mask ^w bit
  requireEqW mask (← lit 63)

/-- Region 6: verify `left` `Factor` passes starting at `idx`. Carry: `[metaW]`. -/
def factorLoop : SemM Wire := do
  let idx ← arg0W
  let left ← arg1W
  let metaW ← carryInW 0
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let three ← lit 3
  let more ← z <w left
  let _ ← withGuard more do
    let oldSlbcByte ← load metaW
    let newSlbcByte ← load (← plus metaW 1)
    let oldRowOffW ← load (← plus metaW 2)
    let oldMulOffW ← load (← plus metaW 3)
    let newRowOffW ← load (← plus metaW 4)
    let newMulOffW ← load (← plus metaW 5)
    let wordInfoW ← load (← plus metaW 6)
    let oldRowTagW ← load (← plus metaW 7)
    let oldMulTagW ← load (← plus metaW 8)
    let newRowBackW ← load (← plus metaW 9)
    let newMulBackW ← load (← plus metaW 10)
    let factorsW ← load (← plus metaW 11)
    let nOldRows ← load (← plus metaW 12)
    let nOldMuls ← load (← plus metaW 13)
    let nNewRows ← load (← plus metaW 14)
    let nNewMuls ← load (← plus metaW 15)
    let wOld ← load (← plus metaW 17)
    let fBase ← addW factorsW (← shlW idx 4)
    let mIdx ← load fBase
    let nIdx ← load (← plus fBase 1)
    let sumIdx ← load (← plus fBase 2)
    let nrIdx ← load (← plus fBase 3)
    let nmIdx ← load (← plus fBase 4)
    let fw ← load (← plus fBase 5)
    let aw ← load (← plus fBase 6)
    let bw ← load (← plus fBase 7)
    let lo1 ← load (← plus fBase 8)
    let hi1 ← load (← plus fBase 9)
    let lo2 ← load (← plus fBase 10)
    let hi2 ← load (← plus fBase 11)
    let xw ← load (← plus fBase 12)
    let swapM ← load (← plus fBase 13)
    let swapN ← load (← plus fBase 14)
    let swapS ← load (← plus fBase 15)
    requireLtW mIdx nOldMuls; requireLtW nIdx nOldMuls
    requireW (← notW (← mIdx === nIdx))
    requireLtW sumIdx nOldRows; requireLtW nrIdx nNewRows; requireLtW nmIdx nNewMuls
    requireLeW swapM one; requireLeW swapN one; requireLeW swapS one
    let mtBase ← addW oldMulTagW (← addW (← shlW mIdx 1) mIdx)
    requireEqW (← load mtBase) two; requireEqW (← load (← plus mtBase 1)) idx
    let ntBase ← addW oldMulTagW (← addW (← shlW nIdx 1) nIdx)
    requireEqW (← load ntBase) three; requireEqW (← load (← plus ntBase 1)) idx
    let stBase ← addW oldRowTagW (← addW (← shlW sumIdx 1) sumIdx)
    requireEqW (← load stBase) two; requireEqW (← load (← plus stBase 1)) idx
    let nrb ← addW newRowBackW (← shlW nrIdx 1)
    requireEqW (← load nrb) one; requireEqW (← load (← plus nrb 1)) idx
    let nmb ← addW newMulBackW (← shlW nmIdx 1)
    requireEqW (← load nmb) one; requireEqW (← load (← plus nmb 1)) idx
    let privTag ← plus idx 1
    for (u, v) in [(lo1, hi1), (lo1, lo2), (lo1, hi2), (hi1, lo2), (hi1, hi2), (lo2, hi2)] do
      requireW (← notW (← u === v))
    for u in [lo1, hi1, lo2, hi2] do
      requireLtW u wOld
      let wb ← addW wordInfoW (← shlW u 2)
      requireEqW (← load (← plus wb 3)) privTag
      for v in [fw, aw, bw, xw] do
        requireW (← notW (← u === v))
    for v in [fw, aw, bw, xw] do
      requireLtW v wOld
      let wb ← addW wordInfoW (← shlW v 2)
      requireEqW (← load (← plus wb 3)) z
    let info (w : Wire) := do addW wordInfoW (← shlW w 2)
    for w in [fw, aw, bw, xw, lo1, hi1] do
      requireLtW w wOld
      requireEqW (← load (← info w)) one
    for w in [lo2, hi2] do
      let wb ← info w
      requireEqW (← load wb) z
      requireEqW (← load (← plus wb 2)) z
    let mWs ← readBareMul (← addW oldSlbcByte (← load (← addW oldMulOffW mIdx)))
    let m0 ← muxW (← swapM === one) aw fw
    let m1 ← muxW (← swapM === one) fw aw
    requireEqW (mWs[0]?.getD z) m0; requireEqW (mWs[1]?.getD z) m1
    requireEqW (mWs[2]?.getD z) lo1; requireEqW (mWs[3]?.getD z) hi1
    let nWs ← readBareMul (← addW oldSlbcByte (← load (← addW oldMulOffW nIdx)))
    let n0 ← muxW (← swapN === one) bw fw
    let n1 ← muxW (← swapN === one) fw bw
    requireEqW (nWs[0]?.getD z) n0; requireEqW (nWs[1]?.getD z) n1
    requireEqW (nWs[2]?.getD z) lo2; requireEqW (nWs[3]?.getD z) hi2
    let su ← muxW (← swapS === one) lo2 lo1
    let sv ← muxW (← swapS === one) lo1 lo2
    checkSumRow (← addW oldSlbcByte (← load (← addW oldRowOffW sumIdx))) su sv xw
    let rF ← load (← plus (← info fw) 1)
    let rA ← load (← plus (← info aw) 1)
    let rB ← load (← plus (← info bw) 1)
    let rLo1 ← load (← plus (← info lo1) 1)
    let rHi1 ← load (← plus (← info hi1) 1)
    let rX ← load (← plus (← info xw) 1)
    checkSumRow (← addW newSlbcByte (← load (← addW newRowOffW nrIdx))) rA rB rLo1
    let nmWs ← readBareMul (← addW newSlbcByte (← load (← addW newMulOffW nmIdx)))
    requireEqW (nmWs[0]?.getD z) rF; requireEqW (nmWs[1]?.getD z) rLo1
    requireEqW (nmWs[2]?.getD z) rX; requireEqW (nmWs[3]?.getD z) rHi1
    pure z
  MlDsaBook.loopW 6#64 more (← plus idx 1) (← subKW left 1#64) [metaW] z

/-! ## Region 0 of `ssq_kernel_improve` -/

def weightedCost (wMul wAnd wShifted m r sh : Wire) : SemM Wire := do
  let z ← lit 0
  let (p0, h0) ← mulW wMul m; requireEqW h0 z
  let (p1, h1) ← mulW wAnd r; requireEqW h1 z
  let (p2, h2) ← mulW wShifted sh; requireEqW h2 z
  let s01 ← addW p0 p1
  requireLeW p0 s01
  let s012 ← addW s01 p2
  requireLeW s01 s012
  pure s012

def improveEntry : SemM Wire := do
  let z ← lit 0
  let one ← lit 1
  let placeWords ← (List.range 14).mapM fun i => do load (← lit i)
  let tx := dwOfList (placeWords.take 4) z
  let key := dwOfList ((placeWords.drop 6).take 4) z
  let salt ← loadRoot (← lit 14)
  let finder ← loadRoot (← lit 18)
  let toAcc ← loadRoot (← lit 22)
  let principal ← load (← lit 26)
  let bounty ← load (← lit 27)
  let payoutKind ← load (← lit 28)
  let oldFrameW ← load (← lit 29)
  let newFrameW ← load (← lit 30)
  let tablesW ← load (← lit 31)
  requireLeW payoutKind one
  amountM principal
  amountM bounty
  let ts ← checkTerms (← lit 32)
  let reward := ts[0]?.getD z
  let given := ts[1]?.getD z
  let wMul := ts[2]?.getD z
  let wAnd := ts[3]?.getD z
  let wShifted := ts[4]?.getD z
  let maxSteps := ts[6]?.getD z
  let maxNodes := ts[7]?.getD z
  let oldSlbcLen ← load tablesW
  let oldSlrnLen ← load (← plus tablesW 1)
  let newSlbcLen ← load (← plus tablesW 2)
  let newSlrnLen ← load (← plus tablesW 3)
  let oldRowOffW ← load (← plus tablesW 4)
  let oldMulOffW ← load (← plus tablesW 5)
  let newRowOffW ← load (← plus tablesW 6)
  let newMulOffW ← load (← plus tablesW 7)
  let newDefOffW ← load (← plus tablesW 8)
  let newInMapW ← load (← plus tablesW 9)
  let birthW ← load (← plus tablesW 10)
  let wordInfoW ← load (← plus tablesW 11)
  let oldRowTagW ← load (← plus tablesW 12)
  let oldMulTagW ← load (← plus tablesW 13)
  let newBackW ← load (← plus tablesW 14)
  let extraW ← load (← plus tablesW 15)
  let deadDefW ← load extraW
  let nFactors ← load (← plus extraW 1)
  let factorsW ← load (← plus extraW 2)
  let metaW ← load (← plus extraW 3)
  let oldInPairW ← load (← plus extraW 4)
  let (oldInner, oldSlbcByte, oldSlrnByte) ← checkKernelFrame oldFrameW oldSlbcLen oldSlrnLen
  let (newInner, newSlbcByte, newSlrnByte) ← checkKernelFrame newFrameW newSlbcLen newSlrnLen
  let oC ← parseSlbc oldSlbcByte oldSlbcLen oldRowOffW oldMulOffW
  let wOld := oC[0]?.getD z; let nOldPub := oC[1]?.getD z; let nOldRows := oC[2]?.getD z
  let nOldMuls := oC[3]?.getD z; let oldSh := oC[4]?.getD z; let oldPubByte := oC[6]?.getD z
  let nC ← parseSlbc newSlbcByte newSlbcLen newRowOffW newMulOffW
  let wNew := nC[0]?.getD z; let nNewPub := nC[1]?.getD z; let nNewRows := nC[2]?.getD z
  let nNewMuls := nC[3]?.getD z; let newSh := nC[4]?.getD z; let newFormNodes := nC[5]?.getD z
  let newPubByte := nC[6]?.getD z
  let oldWeight ← weightedCost wMul wAnd wShifted nOldMuls nOldRows oldSh
  let newWeight ← weightedCost wMul wAnd wShifted nNewMuls nNewRows newSh
  let pre ← kernelCommitment oldInner oldWeight principal bounty z
  sameD (dwAt 2) pre
  requireLtW newWeight oldWeight
  requireLeW wNew wOld
  requireEqW nOldPub nNewPub
  let oR ← parseSlrn oldSlrnByte oldSlrnLen z
  let nOldIn := oR[0]?.getD z; let oldInByte := oR[1]?.getD z; let nOldDefs := oR[2]?.getD z
  requireLtW z newDefOffW
  let nR ← parseSlrn newSlrnByte newSlrnLen newDefOffW
  let nNewIn := nR[0]?.getD z; let newInByte := nR[1]?.getD z; let nNewDefs := nR[2]?.getD z
  requireLeW nOldDefs maxSteps
  requireLeW nNewDefs nOldDefs
  requireLeW nNewDefs maxSteps
  let newNodes ← addW (← addW newFormNodes nNewIn) nNewDefs
  requireLeW newNodes maxNodes
  -- Verify `oldInPairW` and `metaW` before calling Region 4/5/6.
  requireEqW (← load oldInPairW) oldInByte
  requireEqW (← load (← plus oldInPairW 1)) nOldIn
  let newMulBackW ← addW newBackW (← shlW nNewRows 1)
  let expectedMeta := [oldSlbcByte, newSlbcByte, oldRowOffW, oldMulOffW, newRowOffW, newMulOffW,
    wordInfoW, oldRowTagW, oldMulTagW, newBackW, newMulBackW, factorsW,
    nOldRows, nOldMuls, nNewRows, nNewMuls, nFactors, wOld, deadDefW]
  for (v, i) in expectedMeta.zipIdx do
    requireEqW (← load (← plus metaW i)) v
  -- Region 4 mode 3: check `new_inputs`.
  let _ ← callW (← lit 4) z nNewIn [← lit 3, newInByte, newPubByte, nNewPub, given, newInMapW, oldInPairW, z, z]
  -- Region 5 mode 0: check `new_defs` (before producers so every Def::Mul mIdx < nNewMuls).
  let _ ← callW (← lit 5) z nNewDefs [z, metaW, newSlrnByte, newDefOffW, birthW]
  -- Region 4 mode 5: check `producers` for all `wNew`.
  let _ ← callW (← lit 4) z wNew [← lit 5, birthW, newInByte, nNewIn, newSlrnByte, newDefOffW, nNewDefs, newSlbcByte, newMulOffW]
  -- Region 4 mode 6: check `compaction` & `dead_def` backlinks.
  let countLive ← callW (← lit 4) z wOld [← lit 6, wordInfoW, deadDefW, oldRowTagW, oldMulTagW, nOldRows, nOldMuls, z, z]
  requireEqW countLive wNew
  -- Region 4 mode 4: check public wire preservation.
  let _ ← callW (← lit 4) z nOldPub [← lit 4, oldPubByte, newPubByte, wordInfoW, z, z, z, z, z]
  -- Region 5 modes 1..4: `old_rows`, `old_muls`, `new_row_back`, `new_mul_back`.
  let _ ← callW (← lit 5) z nOldRows [one, metaW, newSlrnByte, newDefOffW, birthW]
  let _ ← callW (← lit 5) z nOldMuls [← lit 2, metaW, newSlrnByte, newDefOffW, birthW]
  let _ ← callW (← lit 5) z nNewRows [← lit 3, metaW, newSlrnByte, newDefOffW, birthW]
  let _ ← callW (← lit 5) z nNewMuls [← lit 4, metaW, newSlrnByte, newDefOffW, birthW]
  -- Region 6: `Factor` passes (tiny activation room).
  let _ ← callW (← lit 6) z nFactors [metaW]
  -- Saturating prize = min(bounty, (oldWeight - newWeight) * reward).
  let saved ← subW oldWeight newWeight
  let (prodLo, prodHi) ← mulW saved reward
  let cap ← orW (← neZeroW prodHi) (← bounty <w prodLo)
  let prize ← muxW cap bounty prodLo
  let bounty' ← subW bounty prize
  amountM prize
  amountM bounty'
  let gain ← subW z prize
  -- Authenticate `tx_of` finder payout binding.
  let zeroD : DW := ⟨z, z, z, z⟩
  let isAbove ← payoutKind === z
  let isHere ← payoutKind === one
  let exitBlock ← hashD ⟨← lit 8, prize, z, z⟩ zeroD
  let exitWithData ← hashD zeroD exitBlock
  let exitDue ← hashD finder exitWithData
  let due ← muxD (← neZeroW prize) exitDue zeroD
  let txAbove ← hashD (← hashD zeroD (← hashD salt due)) key
  let txHere ← withGuard isHere do
    let home ← signerHome (← lit 76) finder zeroD z
    let okTo ← orW (← dwEqMask toAcc finder) (← dwEqMask toAcc home)
    requireW okTo
    hashD (← hashD (← hashD zeroD (← hashD salt zeroD)) key) toAcc
  let txExpected ← muxD isAbove txAbove txHere
  sameD tx txExpected
  let post ← kernelCommitment newInner newWeight principal bounty' z
  packResult post gain placeWords z

/-! ## Book assembly & emitter -/

/-- A book of one entry and the sponge. -/
def spongeBook (name : String) (entry : SemM Wire) : SemBook where
  name := name
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [
    SemM.regionCF 0 name 1 8 entry,
    SemM.regionCF 1 "perm12" 1 25 perm12,
    SemM.regionCF 2 "sponge12" 1 25 sponge12
  ]

def fundBook : SemBook := spongeBook "ssq_kernel_fund" fundEntry
def payBook : SemBook := spongeBook "ssq_kernel_pay" (releaseEntry false)
def refundBook : SemBook := spongeBook "ssq_kernel_refund" (releaseEntry true)

def improveBook : SemBook where
  name := "ssq_kernel_improve"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [
    SemM.regionCF 0 "ssq_kernel_improve" 1 8 improveEntry,
    SemM.regionCF 1 "perm12" 1 25 perm12,
    SemM.regionCF 2 "sponge12" 1 25 sponge12,
    SemM.regionCF 3 "term_walk" 1 11 termWalk,
    SemM.regionCF 4 "linear_loop" 1 9 linearLoop,
    SemM.regionCF 5 "constraint_loop" 1 5 constraintLoop,
    SemM.regionCF 6 "factor_loop" 1 1 factorLoop
  ]

def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, b) in [("ssq_kernel_fund", fundBook), ("ssq_kernel_improve", improveBook),
      ("ssq_kernel_pay", payBook), ("ssq_kernel_refund", refundBook)] do
    IO.FS.writeBinFile (dir / (name ++ ".semstate")) (encodeStateBook b ⟨4, 17⟩)

end PanZk.Zkvm.KernelBountyLeg

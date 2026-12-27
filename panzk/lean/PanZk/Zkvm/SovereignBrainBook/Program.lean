-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignRebalancer
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SovereignBook.Program
import PanZk.Zkvm.ProofFission.Program

/-!
# `SovereignBrainBook`: `Mind.vk` Hiding-Slab Child Verifier + Multi-Asset `PayVec` Lane-18 `SemBook`

A standalone bound-account state book (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`, ClosingBook lane 18)
that embeds `TransparentMachine.machineBook` at regions `0..8` (`IsMachine`) and has the full
lifecycle of a keyless `SovereignAgent` whose mind is `Mind.vk (wide brainDesc)`:

| Regions | Role |
|---|---|
| `0..8` | `TransparentMachine.machineBook.srcs` — verifies any registered hiding-slab `Descriptor` (`ZKU1`) |
| `9` | `brain_entry` — opens `Terms` (7 blocks), `before` & `after` `Agent` (10 blocks), dispatches `12..18`, returns 17 bound outputs |
| `10` | `brain_path` — Merkle climb for beacon slot openings |
| `11` | `brain_beacon` — verifies all `Terms.roots` secrets for `c.slot + 1` -> `draw` |
| `12` | `brain_mail` — `Move.mail` |
| `13` | `brain_fund` — `Move.fund` |
| `14` | `brain_cut` — multi-asset-aware `Move.cut` (resets epoch `assetVaults`, freezes `c3` and `assetPlaces`) |
| `15` | `brain_crank` — `Move.crank (some shown)` (`Mind.vk`): verifies `o3 = chain [tagD 2 0 0, brainDesc, 0]`, invokes `childM` via region `0`, pins returned descriptor digest `== brainDesc`, checks all 26 input words + 4 `seedD` context words, then enforces BOTH native `SpendOk` and multi-asset `PayVec` `AssetCap` / `trySpendAssetDeltas` / `debitVaults` / `assetDuesOf` OUTSIDE the brain |
| `16` | `brain_pass` — `Move.pass` |
| `17` | `brain_collect` — `Move.collect` |
| `18` | `brain_lapse` — `Move.lapse` |
| `19` | `brain_letters` — opens `cut.letters` chain -> `c2` and exposes first letter `(sender, w0, w1, w2)` |
| `20` | `brain_words` — opens `wordsD` chain and reads word `k` |
| `21` | `brain_without` — removes one `Due` at index `i` from `o7` -> `n7` |
| `22` | `brain_caps` — first-match lookup in `t4` (`Terms.assetCaps`), matching `Terms.boundsAt` |
| `23` | `brain_amounts` — first-match lookup in `amountsD`, matching `assocGet` |
| `24` | `brain_vaults_cut` — epoch-resets `assetVaults` and builds `aSpent` & `aBudgets` for `brain_cut` |
| `25` | `brain_vaults_debit` — applies 1- or 2-leg first-match `debitVaults` on `assetVaults` for `brain_crank` |
| `26` | `brain_adues` — hashes `s.assetDues` chain to verify `cOldADues` and count `s.assetDues.length` |

`Move.improve` (`BrainAsks`) is NOT a region of this book and stays refused on `L1ZkProof`.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (childM fourM wordM nameWords)
open PanZk.Zkvm.ProofFission.Book (mulW)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cT cTx cAt cMe cInst cOld cNew cArg cX cDraw cArg' cellM atM keepM zD tagM pow2M mailSaltM)

set_option autoImplicit false

/-! ## Region IDs -/

def rEntry : Nat := 9
def rPath : Nat := 10
def rBeacon : Nat := 11
def rMail : Nat := 12
def rFund : Nat := 13
def rCut : Nat := 14
def rCrank : Nat := 15
def rPass : Nat := 16
def rCollect : Nat := 17
def rLapse : Nat := 18
def rLetters : Nat := 19
def rWords : Nat := 20
def rWithout : Nat := 21
def rCaps : Nat := 22
def rAmounts : Nat := 23
def rVaultsCut : Nat := 24
def rVaultsDebit : Nat := 25
def rADues : Nat := 26

/-! ## Additional fixed heap cells beyond `SovereignBook` (`76..99`) -/

/-- 4-word `Descriptor` digest pinned in `o3 = Mind.dg (.vk (wide brainDesc))`. -/
def cBrainDesc : Nat := 76
/-- `⟨brainBase, preMem0, preMem1, preMemLen⟩`. -/
def cBrainPtr : Nat := 78
/-- First letter's narrow sender `Dg` (zero when `obsCount = 0`). -/
def cObsSender : Nat := 80
/-- `⟨obsCount, obsWord0, obsWord1, obsWord2⟩`. -/
def cObsWords : Nat := 82
/-- `⟨capsPtr, capsLen, aSpentPtr, aSpentLen⟩`. -/
def cAssetArg : Nat := 84
/-- `⟨aBudgetsPtr, aBudgetsLen, vaultsPtr, vaultsLen⟩`. -/
def cAssetArg2 : Nat := 86
/-- Component 1 of `o9 = pairD oldVaults oldADues`. -/
def cOldVaults : Nat := 88
/-- Component 2 of `o9 = pairD oldVaults oldADues`. -/
def cOldADues : Nat := 90
/-- Component 1 of `c3 = pairD aSpent aBudgets`. -/
def cCutASpent : Nat := 92
/-- Component 2 of `c3 = pairD aSpent aBudgets`. -/
def cCutABudgets : Nat := 94
/-- Component 1 of `n9 = pairD newVaults newADues`. -/
def cNewVaults : Nat := 96
/-- `⟨aDuesPtr, aDuesLen, 0, 0⟩` for `brain_cut`. -/
def cADuesArg : Nat := 98

/-! ## Shared helpers -/

/-- In-circuit `pairD a b = if a = 0 ∧ b = 0 then 0 else H a b`. -/
def pairDM (zero : W .u64) (a b : DW) : SemM DW := do
  let z := zD zero
  let za ← eqDM a z
  let zb ← eqDM b z
  let both ← za &&w zb
  let h ← hashD a b
  muxD both z h

/-! ## Region 9: Entry -/

def brainEntryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let terms : DW := dwAt 6
  let zero ← constW 0#64
  let z := zD zero
  let t0 ← cellM (cT 0)
  let t1 ← cellM (cT 1)
  let t2 ← cellM (cT 2)
  let t3 ← cellM (cT 3)
  let t4 ← cellM (cT 4)
  let t5 ← cellM (cT 5)
  let t6 ← cellM (cT 6)
  let tt ← tagM 4 zero zero
  let td ← chainM z [tt, t0, t1, t2, t3, t4, t5, t6]
  sameD td terms
  let ta ← tagM 3 zero zero
  let o0 ← cellM (cOld 0)
  let o1 ← cellM (cOld 1)
  let o2 ← cellM (cOld 2)
  let o3 ← cellM (cOld 3)
  let o4 ← cellM (cOld 4)
  let o5 ← cellM (cOld 5)
  let o6 ← cellM (cOld 6)
  let o7 ← cellM (cOld 7)
  let o8 ← cellM (cOld 8)
  let o9 ← cellM (cOld 9)
  let od ← chainM z [ta, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  sameD od pre
  let n0 ← cellM (cNew 0)
  let n1 ← cellM (cNew 1)
  let n2 ← cellM (cNew 2)
  let n3 ← cellM (cNew 3)
  let n4 ← cellM (cNew 4)
  let n5 ← cellM (cNew 5)
  let n6 ← cellM (cNew 6)
  let n7 ← cellM (cNew 7)
  let n8 ← cellM (cNew 8)
  let n9 ← cellM (cNew 9)
  let nd ← chainM z [ta, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]
  let at_ ← cellM cAt
  let least ← constW (BitVec.ofNat 64 rMail)
  let most ← constW (BitVec.ofNat 64 rLapse)
  requireLeW least at_.c
  requireLeW at_.c most
  let _ ← callW at_.c zero zero terms.wires
  let tx ← cellM cTx
  let me ← cellM cMe
  let inst ← cellM cInst
  let post ← allocD nd
  let l16 ← consAllocW inst.d zero
  let l15 ← consAllocW inst.c l16.fromConsPtr
  let l14 ← consAllocW inst.b l15.fromConsPtr
  let l13 ← consAllocW inst.a l14.fromConsPtr
  let l12 ← consAllocW me.d l13.fromConsPtr
  let l11 ← consAllocW me.c l12.fromConsPtr
  let l10 ← consAllocW me.b l11.fromConsPtr
  let l9 ← consAllocW me.a l10.fromConsPtr
  let l8 ← consAllocW at_.b l9.fromConsPtr
  let l7 ← consAllocW at_.a l8.fromConsPtr
  let l6 ← consAllocW tx.d l7.fromConsPtr
  let l5 ← consAllocW tx.c l6.fromConsPtr
  let l4 ← consAllocW tx.b l5.fromConsPtr
  let l3 ← consAllocW tx.a l4.fromConsPtr
  let l2 ← consAllocW zero l3.fromConsPtr
  let l1 ← consAllocW at_.d l2.fromConsPtr
  let l0 ← consAllocW at_.c l1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr l0.fromConsPtr
  pure ret.fromConsPtr

/-! ## Regions 10–11: Beacon Merkle climb & slot opening -/

def brainPathProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let v : DW := dwAt 3
  let root : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 rPath)
  let more ← neZeroW n
  let _ ← withGuard more (do
    let s ← readD p
    let odd ← bit0W idx
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    let idx' ← shrW idx 1
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' (idx' :: (v'.wires ++ root.wires)))
  let last ← ~w more
  let _ ← withGuard last (do
    requireEqW idx zero
    sameD v root)
  pure zero

def brainBeaconProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let j ← carryInW 0
  let s ← carryInW 1
  let roots : DW := dwAt 4
  let draw : DW := dwAt 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let kp ← constW (BitVec.ofNat 64 rPath)
  let self ← constW (BitVec.ofNat 64 rBeacon)
  let more ← neZeroW n
  let _ ← withGuard more (do
    let r ← readD p
    let x ← atM p 2
    let w ← atM p 4
    let roots' ← hashD roots r
    let draw' ← hashD draw x
    let t ← tagM 5 s j
    let v ← hashD x t
    let t2 ← cellM (cT 2)
    let _ ← callW kp w.a t2.b ([s] ++ (v.wires ++ r.wires))
    let p' ← addKW p 6#64
    let n' ← n -w one
    let j' ← j +w one
    callNextW self p' n' ([j', s] ++ (roots'.wires ++ draw'.wires)))
  let last ← ~w more
  let _ ← withGuard last (do
    let t3 ← cellM (cT 3)
    sameD roots t3
    let d ← cellM cDraw
    sameD draw d)
  pure zero

/-! ## Regions 19–26: List helpers -/

/-- `20`: open `wordsD` and return `ws[k]` (or `v` if out of range). -/
def brainWordsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let k ← carryInW 0
  let v ← carryInW 1
  let acc : DW := dwAt 4
  let goal : DW := dwAt 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let c ← consReadW p.toConsPtr
    let acc' ← hashD acc ⟨c.1, zero, zero, zero⟩
    let here ← isZeroW k
    let v' ← muxW here c.1 v
    let self ← constW (BitVec.ofNat 64 rWords)
    let p' ← addKW p 1#64
    let n' ← n -w one
    let k' ← k -w one
    callNextW self p' n' ([k', v'] ++ (acc'.wires ++ goal.wires)))
  let last ← ~w more
  let _ ← withGuard last (sameD acc goal)
  muxW more r v

/-- `19`: open all letters in `cut.letters` against `c2 = cellD cX 2`.
Each letter record at `p` has 4 blocks (8 cells): `[from_, more, words, ⟨wordsPtr, wordsLen, 0, 0⟩]`.
Carried: `[index, totalCount, acc(4), unused(4)]`.
On `index = 0` when `n > 0`: checks `cObsSender == from_` and `cObsWords == ⟨totalCount, w0, w1, w2⟩`
via three calls to `brain_words` (`k = 0, 1, 2`). When `n = 0 ∧ index = 0`: checks `cObsSender == 0`
and `cObsWords == 0`. At `n = 0`: checks `acc == c2`. -/
def brainLettersProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let total ← carryInW 1
  let acc : DW := dwAt 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z := zD zero
  let more ← neZeroW n
  let isFirst ← isZeroW idx
  let _ ← withGuard more (do
    let from_ ← readD p
    let hi ← atM p 2
    let words ← atM p 4
    let w ← atM p 6
    let l ← chainM z [from_, hi, words]
    let acc' ← hashD acc l
    let kw ← constW (BitVec.ofNat 64 rWords)
    let w0 ← callW kw w.a w.b ([zero, zero] ++ (z.wires ++ words.wires))
    let _ ← withGuard isFirst (do
      let w1 ← callW kw w.a w.b ([one, zero] ++ (z.wires ++ words.wires))
      let w2 ← callW kw w.a w.b ([two, zero] ++ (z.wires ++ words.wires))
      let obsS ← cellM cObsSender
      sameD obsS from_
      let obsW ← cellM cObsWords
      sameD obsW ⟨total, w0, w1, w2⟩
      pure zero)
    let self ← constW (BitVec.ofNat 64 rLetters)
    let p' ← addKW p 8#64
    let n' ← n -w one
    let idx' ← idx +w one
    callNextW self p' n' ([idx', total] ++ (acc'.wires ++ z.wires)))
  let last ← ~w more
  let _ ← withGuard last (do
    let c2 ← cellM (cX 2)
    sameD acc c2
    withGuard isFirst (do
      let obsS ← cellM cObsSender
      sameD obsS z
      let obsW ← cellM cObsWords
      sameD obsW z))
  pure zero

/-- `21`: remove one `Due` at index `i` from `o7` -> `n7`. -/
def brainWithoutProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let i ← carryInW 0
  let all : DW := dwAt 3
  let rest : DW := dwAt 7
  let it : DW := dwAt 11
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let x ← readD p
    let all' ← hashD all x
    let here ← isZeroW i
    withGuard here (sameD x it)
    let kept ← hashD rest x
    let rest' ← muxD here rest kept
    let self ← constW (BitVec.ofNat 64 rWithout)
    let p' ← addKW p 2#64
    let n' ← n -w one
    let i' ← i -w one
    callNextW self p' n' ([i'] ++ (all'.wires ++ (rest'.wires ++ it.wires))))
  let last ← ~w more
  let _ ← withGuard last (do
    let o7 ← cellM (cOld 7)
    sameD all o7
    let n7 ← cellM (cNew 7)
    sameD rest n7)
  pure zero

/-- `22`: first-match lookup of `target` in `t4` (`Terms.assetCaps`, blocks `⟨a, res, cap, 0⟩`).
Carried: `[target, found, res, cap, acc(4)]` (8 carries).
Returns a cons cell `(cap, res)` matching `Terms.boundsAt` for `target ≠ 0`. -/
def brainCapsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let target ← carryInW 0
  let found ← carryInW 1
  let res ← carryInW 2
  let cap ← carryInW 3
  let acc : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let row ← readD p
    requireEqW row.d zero
    let acc' ← hashD acc row
    let isMatch ← row.a === target
    let notFound ← isZeroW found
    let take ← isMatch &&w notFound
    let found' ← muxW take one found
    let res' ← muxW take row.b res
    let cap' ← muxW take row.c cap
    let self ← constW (BitVec.ofNat 64 rCaps)
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' ([target, found', res', cap'] ++ acc'.wires))
  let last ← ~w more
  let out ← withGuard last (do
    let t4 ← cellM (cT 4)
    sameD acc t4
    let c ← consAllocW cap res
    pure c.fromConsPtr)
  muxW more r out

/-- `23`: first-match lookup of `target` in an `amountsD` chain (blocks `⟨a, val, 0, 0⟩`).
Carried: `[target, found, val, acc(4), goal(4)]` (11 carries). Returns `val` (matching `assocGet`). -/
def brainAmountsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let target ← carryInW 0
  let found ← carryInW 1
  let val ← carryInW 2
  let acc : DW := dwAt 5
  let goal : DW := dwAt 9
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let row ← readD p
    requireEqW row.c zero
    requireEqW row.d zero
    let acc' ← hashD acc row
    let isMatch ← row.a === target
    let notFound ← isZeroW found
    let take ← isMatch &&w notFound
    let found' ← muxW take one found
    let val' ← muxW take row.b val
    let self ← constW (BitVec.ofNat 64 rAmounts)
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' ([target, found', val'] ++ acc'.wires ++ goal.wires))
  let last ← ~w more
  let _ ← withGuard last (sameD acc goal)
  muxW more r val

/-- `24`: walk `s.assetVaults` for `brain_cut` (blocks `⟨a, tr, sp, 0⟩`).
Carried: `[sameEpoch, oldAcc(4), newAcc(4), aSpentAcc(4), aBudgetsAcc(4)]` (17 carries). -/
def brainVaultsCutProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let sameEp ← carryInW 0
  let oldAcc : DW := dwAt 3
  let newAcc : DW := dwAt 7
  let spAcc : DW := dwAt 11
  let bgAcc : DW := dwAt 15
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let v ← readD p
    requireEqW v.d zero
    let oldAcc' ← hashD oldAcc v
    let keepEp ← neZeroW sameEp
    let sp' ← muxW keepEp v.c zero
    let newAcc' ← hashD newAcc ⟨v.a, v.b, sp', zero⟩
    let spAcc' ← hashD spAcc ⟨v.a, sp', zero, zero⟩
    let bgAcc' ← hashD bgAcc ⟨v.a, v.b, zero, zero⟩
    let self ← constW (BitVec.ofNat 64 rVaultsCut)
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' ([sameEp] ++ oldAcc'.wires ++ newAcc'.wires ++ spAcc'.wires ++ bgAcc'.wires))
  let last ← ~w more
  let _ ← withGuard last (do
    sameD oldAcc (← cellM cOldVaults)
    sameD newAcc (← cellM cNewVaults)
    sameD spAcc (← cellM cCutASpent)
    sameD bgAcc (← cellM cCutABudgets))
  pure zero

/-- `25`: walk `s.assetVaults` for `brain_crank` to apply 1- or 2-leg first-match `debitVaults`.
Carried: `[count, a0, n0, a1, n1, found0, found1, oldAcc(4), newAcc(4)]` (15 carries).
When `count = 1`: debits first match of `a0` by `n0` (`found0` required at end).
When `count = 2`: debits first match of `a0` by `n0` and first match of `a1` by `n1`
(if `a0 = a1`, both hit the same first matching vault element in order, matching `debitVaults`). -/
def brainVaultsDebitProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let count ← carryInW 0
  let a0 ← carryInW 1
  let n0 ← carryInW 2
  let a1 ← carryInW 3
  let n1 ← carryInW 4
  let found0 ← carryInW 5
  let found1 ← carryInW 6
  let oldAcc : DW := dwAt 9
  let newAcc : DW := dwAt 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let v ← readD p
    requireEqW v.d zero
    let oldAcc' ← hashD oldAcc v
    let want0 ← neZeroW count
    let want1 ← count === two
    let m0 ← v.a === a0
    let nf0 ← isZeroW found0
    let h0a ← want0 &&w m0
    let hit0 ← h0a &&w nf0
    let tr1s ← v.b -w n0
    let sp1s ← v.c +w n0
    withGuard hit0 (do requireLeW n0 v.b; amountM sp1s)
    let tr1 ← muxW hit0 tr1s v.b
    let sp1 ← muxW hit0 sp1s v.c
    let found0' ← muxW hit0 one found0
    let m1 ← v.a === a1
    let nf1 ← isZeroW found1
    let h1a ← want1 &&w m1
    let hit1 ← h1a &&w nf1
    let tr2s ← tr1 -w n1
    let sp2s ← sp1 +w n1
    withGuard hit1 (do requireLeW n1 tr1; amountM sp2s)
    let tr2 ← muxW hit1 tr2s tr1
    let sp2 ← muxW hit1 sp2s sp1
    let found1' ← muxW hit1 one found1
    let newAcc' ← hashD newAcc ⟨v.a, tr2, sp2, zero⟩
    let self ← constW (BitVec.ofNat 64 rVaultsDebit)
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' ([count, a0, n0, a1, n1, found0', found1'] ++ oldAcc'.wires ++ newAcc'.wires))
  let last ← ~w more
  let _ ← withGuard last (do
    let want0 ← neZeroW count
    let want1 ← count === two
    withGuard want0 (requireW (← neZeroW found0))
    withGuard want1 (requireW (← neZeroW found1))
    sameD oldAcc (← cellM cOldVaults)
    sameD newAcc (← cellM cNewVaults))
  pure zero

/-- `26`: walk `s.assetDues` digests (1 block each) to confirm `cOldADues` and count `s.assetDues.length`.
Carried: `[acc(4)]` (4 carries). -/
def brainADuesProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let x ← readD p
    let acc' ← hashD acc x
    let self ← constW (BitVec.ofNat 64 rADues)
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' acc'.wires)
  let last ← ~w more
  let _ ← withGuard last (sameD acc (← cellM cOldADues))
  pure zero

/-! ## Regions 12–18: The seven moves -/

/-- `12`: `Move.mail` (identical to `SovereignBook.mailProg`, using region `rWords`). -/
def brainMailProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let t0 ← cellM (cT 0)
  let t1 ← cellM (cT 1)
  let t2 ← cellM (cT 2)
  let arg ← cellM cArg
  let from_ ← cellM (cX 0)
  let more ← cellM (cX 1)
  let words ← cellM (cX 2)
  amountM at_.b
  let bcap ← pow2M one t2.b
  let nextSlot ← at_.b +w one
  requireLtW nextSlot bcap
  sameD ⟨more.a, more.b, more.c, zero⟩ z
  requireLeW t0.a more.d
  requireEqW at_.d more.d
  requireLeW arg.b t1.c
  let k ← constW (BitVec.ofNat 64 rWords)
  let _ ← callW k arg.a arg.b ([zero, zero] ++ (z.wires ++ words.wires))
  let l ← chainM z [from_, more, words]
  let o1 ← cellM (cOld 1)
  let o5 ← cellM (cOld 5)
  requireLtW o1.a t1.b
  let count ← o1.a +w one
  let fees ← o1.b +w more.d
  amountM more.d
  amountM fees
  let n1 ← cellM (cNew 1)
  sameD n1 ⟨count, fees, o1.c, o1.d⟩
  let inbox ← hashD o5 l
  let n5 ← cellM (cNew 5)
  sameD n5 inbox
  let me ← cellM cMe
  let salt ← mailSaltM zero arg.c me l
  let b ← hashD salt z
  let t ← chainM z [b, from_, me]
  let tx ← cellM cTx
  sameD tx t
  keepM [0, 2, 3, 4, 6, 7, 8, 9]
  pure zero

/-- `13`: `Move.fund`. -/
def brainFundProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let at_ ← cellM cAt
  let o0 ← cellM (cOld 0)
  let n0 ← cellM (cNew 0)
  amountM at_.d
  let t ← o0.a +w at_.d
  amountM t
  sameD n0 ⟨t, o0.b, o0.c, o0.d⟩
  keepM [1, 2, 3, 4, 5, 6, 7, 8, 9]
  pure zero

/-- `14`: multi-asset-aware `Move.cut`. -/
def brainCutProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let t0 ← cellM (cT 0)
  let t1 ← cellM (cT 1)
  let t2 ← cellM (cT 2)
  let o0 ← cellM (cOld 0)
  let o1 ← cellM (cOld 1)
  let o2 ← cellM (cOld 2)
  let o5 ← cellM (cOld 5)
  let o6 ← cellM (cOld 6)
  let o9 ← cellM (cOld 9)
  let n0 ← cellM (cNew 0)
  amountM at_.b
  let bcap ← pow2M one t2.b
  let nextSlot ← at_.b +w one
  requireLtW nextSlot bcap
  requireEqW at_.d zero
  sameD o6 z
  -- The epoch.
  let x ← mulW n0.b t0.d
  requireEqW x.2 zero
  requireLeW x.1 at_.b
  let r ← at_.b -w x.1
  requireLtW r t0.d
  let same ← n0.b === o0.b
  let used ← muxW same o0.c zero
  let sameW ← muxW same one zero
  -- Non-native asset vaults epoch reset + assetDues count.
  let oldV ← cellM cOldVaults
  let oldAD ← cellM cOldADues
  sameD (← pairDM zero oldV oldAD) o9
  let aArg2 ← cellM cAssetArg2
  let kv ← constW (BitVec.ofNat 64 rVaultsCut)
  let _ ← callW kv aArg2.c aArg2.d ([sameW] ++ z.wires ++ z.wires ++ z.wires ++ z.wires)
  let adArg ← cellM cADuesArg
  let kad ← constW (BitVec.ofNat 64 rADues)
  let _ ← callW kad adArg.a adArg.b z.wires
  let newV ← cellM cNewVaults
  let n9 ← cellM (cNew 9)
  sameD n9 (← pairDM zero newV oldAD)
  let cAS ← cellM cCutASpent
  let cAB ← cellM cCutABudgets
  let c3 ← pairDM zero cAS cAB
  -- The wakeup.
  let set ← neZeroW o2.a
  let come ← o2.b <=w at_.b
  let due ← set &&w come
  -- Letters, or a wakeup that the agent pays for.
  let has ← neZeroW o1.a
  let none_ ← ~w has
  let own ← muxW has zero t1.a
  let spent ← used +w own
  let left ← o0.a -w own
  withGuard none_ (do
    requireW due
    let some_ ← neZeroW t1.a
    requireW some_
    requireLeW own o0.a
    requireLeW spent t0.c
    requireLeW t0.b left)
  let over ← t1.b <w o1.c
  let free ← t1.b -w o1.c
  let places ← muxW over zero free
  let aOver ← t1.b <w adArg.b
  let aFree ← t1.b -w adArg.b
  let aPlaces ← muxW aOver zero aFree
  let woke ← muxW due one zero
  let reward ← muxW has o1.b t1.a
  let c ← chainM z [⟨at_.b, woke, reward, left⟩, ⟨places, aPlaces, zero, zero⟩, o5, c3]
  let n6 ← cellM (cNew 6)
  sameD n6 c
  sameD n0 ⟨left, n0.b, spent, o0.d⟩
  let n1 ← cellM (cNew 1)
  sameD n1 ⟨zero, zero, o1.c, o1.d⟩
  let n5 ← cellM (cNew 5)
  sameD n5 z
  keepM [2, 3, 4, 7, 8]
  pure zero

/-- Part 1 of `brainCrankProg`: open `Cut`, crank window, beacon draw, `seedD`, `Mind.vk brainDesc`
(`hi = 0`), `preMemory` (`len ≤ 2`), `cut.letters` (`c2`), and `obsRoot = H c2 draw`. -/
def brainCrankPreM (terms : DW) (zero one two : W .u64) :
    SemM (DW × DW × DW × DW × DW × DW) := do
  let z := zD zero
  let at_ ← cellM cAt
  let t1 ← cellM (cT 1)
  let o0 ← cellM (cOld 0)
  let o3 ← cellM (cOld 3)
  let o4 ← cellM (cOld 4)
  let o6 ← cellM (cOld 6)
  let c0 ← cellM (cX 0)
  let c1 ← cellM (cX 1)
  let c2 ← cellM (cX 2)
  let c3 ← cellM (cX 3)
  let arg ← cellM cArg
  amountM at_.b
  let c ← chainM z [c0, c1, c2, c3]
  sameD c o6
  let first ← c0.a +w two
  requireLeW first at_.b
  let last ← c0.a +w t1.d
  requireLeW at_.b last
  let named ← neZeroW arg.d
  requireW named
  let s ← c0.a +w one
  let kb ← constW (BitVec.ofNat 64 rBeacon)
  let _ ← callW kb arg.c arg.d ([zero, s] ++ (z.wires ++ z.wires))
  let draw ← cellM cDraw
  let me ← cellM cMe
  let ts ← tagM 6 o0.d o0.c
  let seed ← chainM z [ts, me, terms, o3, o4, o6, draw]
  let brainDesc ← cellM cBrainDesc
  let bdz ← eqDM brainDesc z
  let bdnz ← ~w bdz
  requireW bdnz
  let tvk ← tagM 2 zero zero
  let mindDg ← chainM z [tvk, brainDesc, z]
  sameD mindDg o3
  let bp ← cellM cBrainPtr
  let preMem0 := bp.b
  let preMem1 := bp.c
  let preMemLen := bp.d
  requireLeW preMemLen two
  let mLen0 ← isZeroW preMemLen
  let mLen1 ← preMemLen === one
  withGuard mLen0 (do requireEqW preMem0 zero; requireEqW preMem1 zero)
  withGuard mLen1 (requireEqW preMem1 zero)
  let mh1 ← hashD z ⟨preMem0, zero, zero, zero⟩
  let mh2 ← hashD mh1 ⟨preMem1, zero, zero, zero⟩
  let mh12 ← muxD mLen1 mh1 mh2
  let mh ← muxD mLen0 z mh12
  sameD mh o4
  let kl ← constW (BitVec.ofNat 64 rLetters)
  let _ ← callW kl arg.a arg.b ([zero, arg.b] ++ z.wires ++ z.wires)
  let obsRoot ← hashD c2 draw
  let obsSender ← cellM cObsSender
  let obsWords ← cellM cObsWords
  requireEqW obsWords.a arg.b
  pure (seed, brainDesc, bp, obsRoot, obsSender, obsWords)

/-- Part 2 of `brainCrankProg`: invoke `TransparentMachine` region `0` on `bp.a`, pin the
returned descriptor digest to `brainDesc`, and verify all 26 input words + 4 `seedD` context words. -/
def brainCrankChildM (zero : W .u64) (seed brainDesc bp obsRoot obsSender obsWords : DW) :
    SemM (W .u64) := do
  let me ← cellM cMe
  let o0 ← cellM (cOld 0)
  let o4 ← cellM (cOld 4)
  let c0 ← cellM (cX 0)
  requireLtW zero bp.a
  let out ← childM bp.a
  sameD brainDesc (← fourM (fun i => wordM out (0 + i)) 0)
  let pw := fun i => wordM out (nameWords + i)
  let pd := fun i => fourM (fun j => wordM out (nameWords + j)) i
  sameD me (← pd 0)
  sameD o4 (← pd 4)
  requireEqW o0.d (← pw 8)
  requireEqW c0.a (← pw 9)
  requireEqW c0.d (← pw 10)
  requireEqW o0.c (← pw 11)
  sameD obsRoot (← pd 12)
  requireEqW obsWords.a (← pw 16)
  sameD obsSender (← pd 17)
  requireEqW obsWords.b (← pw 21)
  requireEqW obsWords.c (← pw 22)
  requireEqW obsWords.d (← pw 23)
  requireEqW bp.b (← pw 24)
  requireEqW bp.c (← pw 25)
  sameD seed (← pd 44)
  pure out

/-- Part 3 of `brainCrankProg`: apply `postMemory`, native `SpendOk` deed gate, `wake`, and `become`. -/
def brainCrankNativeM (out zero one two : W .u64) : SemM Unit := do
  let z := zD zero
  let t0 ← cellM (cT 0)
  let t1 ← cellM (cT 1)
  let t2 ← cellM (cT 2)
  let o0 ← cellM (cOld 0)
  let o1 ← cellM (cOld 1)
  let o2 ← cellM (cOld 2)
  let o7 ← cellM (cOld 7)
  let o8 ← cellM (cOld 8)
  let c0 ← cellM (cX 0)
  let c1 ← cellM (cX 1)
  let pw := fun i => wordM out (nameWords + i)
  let pd := fun i => fourM (fun j => wordM out (nameWords + j)) i
  let postMemLenRaw ← pw 26
  let postM0 ← pw 27
  let postM1 ← pw 28
  let deedKind ← pw 29
  let deedTarget ← pd 30
  let deedAmt ← pw 34
  let cap2 ← muxW (← postMemLenRaw <w two) postMemLenRaw two
  let mLen ← muxW (← cap2 <w t1.c) cap2 t1.c
  let pm1 ← hashD z ⟨postM0, zero, zero, zero⟩
  let pm2 ← hashD pm1 ⟨postM1, zero, zero, zero⟩
  let pm12 ← muxD (← mLen === one) pm1 pm2
  let postMemDg ← muxD (← isZeroW mLen) z pm12
  let n4 ← cellM (cNew 4)
  sameD n4 postMemDg
  let isPay ← deedKind === one
  let isSend ← deedKind === two
  let four ← constW 4#64
  let five ← constW 5#64
  let seven ← constW 7#64
  let isWake ← deedKind === four
  let isBecome ← deedKind === five
  let isAsk ← deedKind === seven
  let isPayOrSend ← isPay ||w isSend
  let isNativeCost ← isPayOrSend ||w isAsk
  let amtPos ← neZeroW deedAmt
  let amtThere ← deedAmt <=w c0.d
  let sumNative ← o0.c +w deedAmt
  let withinCap ← sumNative <=w t0.c
  let remNative ← c0.d -w deedAmt
  let aboveRes ← t0.b <=w remNative
  let hasPlace ← neZeroW c1.a
  let np1 ← isNativeCost &&w amtPos
  let np2 ← amtThere &&w withinCap
  let np3 ← aboveRes &&w hasPlace
  let np12 ← np1 &&w np2
  let nativeOk ← np12 &&w np3
  let three ← constW 3#64
  let wayTag ← muxW isPay zero (← muxW isSend one three)
  let lapses ← c0.a +w t1.d
  let dueMore ← muxD isAsk ⟨o0.d, zero, one, zero⟩ z
  let dueDg ← chainM z [⟨wayTag, deedAmt, lapses, zero⟩, deedTarget, z, dueMore]
  let n7Due ← hashD o7 dueDg
  let n7 ← cellM (cNew 7)
  sameD n7 (← muxD nativeOk n7Due o7)
  let paidNative ← muxW nativeOk deedAmt zero
  let duesInc ← muxW nativeOk one zero
  let leftTreasury ← o0.a -w paidNative
  let spentAfter ← o0.c +w paidNative
  let epAfter ← o0.d +w one
  amountM epAfter
  let n0 ← cellM (cNew 0)
  sameD n0 ⟨leftTreasury, o0.b, spentAfter, epAfter⟩
  let n1 ← cellM (cNew 1)
  sameD n1 ⟨o1.a, o1.b, ← o1.c +w duesInc, o1.d⟩
  let woke ← neZeroW c0.b
  let wBase ← muxD woke z o2
  let far ← constW 0x100000000#64
  let wakeAfter ← muxW (← deedAmt <w far) deedAmt far
  let wNext ← muxD isWake ⟨one, ← c0.a +w wakeAfter, zero, zero⟩ wBase
  let n2 ← cellM (cNew 2)
  sameD n2 wNext
  let xNext ← muxD isBecome (← hashD deedTarget ⟨zero, zero, zero, ← c0.a +w t2.a⟩) o8
  let n8 ← cellM (cNew 8)
  sameD n8 xNext

/-- Part 4 of `brainCrankProg`: enforce transactional multi-asset `PayVec` caps (`trySpendAssetDeltas`),
debit `assetVaults`, and append `AssetDue`s (`assetDuesOf`). -/
def brainCrankPayVecM (out zero one two : W .u64) : SemM Unit := do
  let z := zD zero
  let limW ← constW (BitVec.ofNat 64 lim)
  let t1 ← cellM (cT 1)
  let o9 ← cellM (cOld 9)
  let c0 ← cellM (cX 0)
  let c1 ← cellM (cX 1)
  let c3 ← cellM (cX 3)
  let pw := fun i => wordM out (nameWords + i)
  let pd := fun i => fourM (fun j => wordM out (nameWords + j)) i
  let pvTo ← pd 35
  let pvCount ← pw 39
  let pvA0 ← pw 40
  let pvN0 ← pw 41
  let pvA1 ← pw 42
  let pvN1 ← pw 43
  let oldV ← cellM cOldVaults
  let oldAD ← cellM cOldADues
  sameD (← pairDM zero oldV oldAD) o9
  let cAS ← cellM cCutASpent
  let cAB ← cellM cCutABudgets
  sameD (← pairDM zero cAS cAB) c3
  let aArg ← cellM cAssetArg
  let aArg2 ← cellM cAssetArg2
  let pv1 ← pvCount === one
  let pv2 ← pvCount === two
  let pvAny ← pv1 ||w pv2
  let kCaps ← constW (BitVec.ofNat 64 rCaps)
  let kAmts ← constW (BitVec.ofNat 64 rAmounts)
  let capRes0Ptr ← withGuard pvAny (callW kCaps aArg.a aArg.b ([pvA0, zero, zero, zero] ++ z.wires))
  let (capRes0, res0) ← consReadW capRes0Ptr.toConsPtr
  let sA0 ← withGuard pvAny (callW kAmts aArg.c aArg.d ([pvA0, zero, zero] ++ z.wires ++ cAS.wires))
  let bA0 ← withGuard pvAny (callW kAmts aArg2.a aArg2.b ([pvA0, zero, zero] ++ z.wires ++ cAB.wires))
  let capRes1Ptr ← withGuard pv2 (callW kCaps aArg.a aArg.b ([pvA1, zero, zero, zero] ++ z.wires))
  let (capRes1, res1) ← consReadW capRes1Ptr.toConsPtr
  let sA1 ← withGuard pv2 (callW kAmts aArg.c aArg.d ([pvA1, zero, zero] ++ z.wires ++ cAS.wires))
  let bA1 ← withGuard pv2 (callW kAmts aArg2.a aArg2.b ([pvA1, zero, zero] ++ z.wires ++ cAB.wires))
  let a0Nz ← neZeroW pvA0
  let n0Pos ← neZeroW pvN0
  let n0Lim ← pvN0 <w limW
  let n0LeB ← pvN0 <=w bA0
  let s0Next ← sA0 +w pvN0
  let s0Ok ← s0Next <=w capRes0
  let b0Next ← bA0 -w pvN0
  let r0Ok ← res0 <=w b0Next
  let l0a ← a0Nz &&w n0Pos
  let l0b ← n0Lim &&w n0LeB
  let l0c ← s0Ok &&w r0Ok
  let l0ab ← l0a &&w l0b
  let leg0Ok ← l0ab &&w l0c
  let sameA ← pvA1 === pvA0
  let s1Eff ← muxW sameA s0Next sA1
  let b1Eff ← muxW sameA b0Next bA1
  let a1Nz ← neZeroW pvA1
  let n1Pos ← neZeroW pvN1
  let n1Lim ← pvN1 <w limW
  let n1LeB ← pvN1 <=w b1Eff
  let s1Next ← s1Eff +w pvN1
  let s1Ok ← s1Next <=w capRes1
  let b1Next ← b1Eff -w pvN1
  let r1Ok ← res1 <=w b1Next
  let l1a ← a1Nz &&w n1Pos
  let l1b ← n1Lim &&w n1LeB
  let l1c ← s1Ok &&w r1Ok
  let l1ab ← l1a &&w l1b
  let leg1Ok ← l1ab &&w l1c
  let bothSame ← pv2 &&w sameA
  let sum01 ← pvN0 +w pvN1
  let tot0 ← muxW bothSame sum01 pvN0
  let tot0Ok ← tot0 <w limW
  let notSameA ← ~w sameA
  let distinct2 ← pv2 &&w notSameA
  let needAPlaces ← muxW distinct2 two one
  let aPlacesOk ← needAPlaces <=w c1.b
  let leg1Gate ← pv1 ||w leg1Ok
  let pvo1 ← pvAny &&w leg0Ok
  let pvo2 ← leg1Gate &&w tot0Ok
  let pvo12 ← pvo1 &&w pvo2
  let payVecOk ← pvo12 &&w aPlacesOk
  let kVDeb ← constW (BitVec.ofNat 64 rVaultsDebit)
  let _ ← withGuard payVecOk (callW kVDeb aArg2.c aArg2.d ([pvCount, pvA0, pvN0, pvA1, pvN1, zero, zero] ++ z.wires ++ z.wires))
  let lapses ← c0.a +w t1.d
  let toHi : DW := ⟨zero, zero, zero, lapses⟩
  let amts0 ← hashD z ⟨pvA0, pvN0, zero, zero⟩
  let amts01 ← hashD amts0 ⟨pvA1, pvN1, zero, zero⟩
  let amts1 ← hashD z ⟨pvA1, pvN1, zero, zero⟩
  let dueSingle ← chainM z [pvTo, toHi, amts0]
  let dueMerged ← chainM z [pvTo, toHi, amts01]
  let dueSecond ← chainM z [pvTo, toHi, amts1]
  let ad1 ← hashD oldAD dueSingle
  let adMerged ← hashD oldAD dueMerged
  let adTwo ← hashD ad1 dueSecond
  let adPaid ← muxD pv1 ad1 (← muxD sameA adMerged adTwo)
  let newV ← cellM cNewVaults
  let n9Paid ← pairDM zero newV adPaid
  let n9 ← cellM (cNew 9)
  sameD n9 (← muxD payVecOk n9Paid o9)

/-- `15`: `Move.crank (some shown)` for `Mind.vk (wide brainDesc)` with hiding-slab child proof
verified via `TransparentMachine` (region `0`), native `SpendOk`, and multi-asset `PayVec` caps. -/
def brainCrankProg : SemM (W .u64) := do
  let terms : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z := zD zero
  let (seed, brainDesc, bp, obsRoot, obsSender, obsWords) ← brainCrankPreM terms zero one two
  let out ← brainCrankChildM zero seed brainDesc bp obsRoot obsSender obsWords
  brainCrankNativeM out zero one two
  brainCrankPayVecM out zero one two
  let at_ ← cellM cAt
  let c0 ← cellM (cX 0)
  let n6 ← cellM (cNew 6)
  sameD n6 z
  let gain ← zero -w c0.c
  requireEqW at_.d gain
  keepM [3, 5]
  pure zero

/-- `16`: `Move.pass`. -/
def brainPassProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let t1 ← cellM (cT 1)
  let o0 ← cellM (cOld 0)
  let o2 ← cellM (cOld 2)
  let o6 ← cellM (cOld 6)
  let c0 ← cellM (cX 0)
  let c1 ← cellM (cX 1)
  let c2 ← cellM (cX 2)
  let c3 ← cellM (cX 3)
  amountM at_.b
  requireEqW at_.d zero
  let c ← chainM z [c0, c1, c2, c3]
  sameD c o6
  let last ← c0.a +w t1.d
  requireLtW last at_.b
  let t ← o0.a +w c0.c
  amountM t
  let e ← o0.d +w one
  amountM e
  let n0 ← cellM (cNew 0)
  sameD n0 ⟨t, o0.b, o0.c, e⟩
  let woke ← neZeroW c0.b
  let w ← muxD woke z o2
  let n2 ← cellM (cNew 2)
  sameD n2 w
  let n6 ← cellM (cNew 6)
  sameD n6 z
  keepM [1, 3, 4, 5, 7, 8, 9]
  pure zero

def brainWithoutM (zero one : W .u64) (d : DW) : SemM Unit := do
  let arg ← cellM cArg
  requireLtW arg.c arg.b
  let k ← constW (BitVec.ofNat 64 rWithout)
  let _ ← callW k arg.a arg.b ([arg.c] ++ ((zD zero).wires ++ ((zD zero).wires ++ d.wires)))
  let o1 ← cellM (cOld 1)
  let n1 ← cellM (cNew 1)
  let count ← o1.c -w one
  sameD n1 ⟨o1.a, o1.b, count, o1.d⟩

/-- `17`: `Move.collect`. -/
def brainCollectProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let x0 ← cellM (cX 0)
  let to ← cellM (cX 1)
  let hi ← cellM (cX 2)
  let more ← cellM (cX 3)
  let d ← chainM z [x0, to, hi, more]
  brainWithoutM zero one d
  let gain ← zero -w x0.b
  requireEqW at_.d gain
  sameD hi z
  let two ← constW 2#64
  requireLeW x0.a two
  let above ← x0.a === one
  let letter ← x0.a === two
  let me ← cellM cMe
  let l ← chainM z [me, ⟨zero, zero, zero, x0.b⟩, more]
  let arg ← cellM cArg
  let theirs ← mailSaltM zero arg.d to l
  let any ← cellM cDraw
  let salt ← muxD letter theirs any
  let eight ← constW 8#64
  let e0 ← hashD ⟨eight, x0.b, zero, zero⟩ z
  let e1 ← hashD z e0
  let e2 ← hashD to e1
  let owes ← muxD above e2 z
  let b ← hashD salt owes
  let alone ← chainM z [b, me]
  let both ← hashD alone to
  let t ← muxD above alone both
  let tx ← cellM cTx
  sameD tx t
  keepM [0, 2, 3, 4, 5, 6, 8, 9]
  pure zero

/-- `18`: `Move.lapse`. -/
def brainLapseProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let x0 ← cellM (cX 0)
  let to ← cellM (cX 1)
  let hi ← cellM (cX 2)
  let more ← cellM (cX 3)
  let d ← chainM z [x0, to, hi, more]
  brainWithoutM zero one d
  requireEqW at_.d zero
  requireLtW x0.c at_.b
  let o0 ← cellM (cOld 0)
  let t ← o0.a +w x0.b
  amountM t
  let n0 ← cellM (cNew 0)
  sameD n0 ⟨t, o0.b, o0.c, o0.d⟩
  keepM [2, 3, 4, 5, 6, 8, 9]
  pure zero

/-! ## The book (`0..8` `TransparentMachine` + `9..26` sovereign brain regions) -/

def entrySrc : SemSrc := SemM.regionC rEntry "brain_entry" 1 8 brainEntryProg
def pathSrc : SemSrc := SemM.regionC rPath "brain_path" 1 9 brainPathProg
def beaconSrc : SemSrc := SemM.regionC rBeacon "brain_beacon" 1 10 brainBeaconProg
def mailSrc : SemSrc := SemM.regionC rMail "brain_mail" 1 4 brainMailProg
def fundSrc : SemSrc := SemM.regionC rFund "brain_fund" 1 4 brainFundProg
def cutSrc : SemSrc := SemM.regionC rCut "brain_cut" 1 4 brainCutProg
def crankSrc : SemSrc := SemM.regionC rCrank "brain_crank" 1 4 brainCrankProg
def passSrc : SemSrc := SemM.regionC rPass "brain_pass" 1 4 brainPassProg
def collectSrc : SemSrc := SemM.regionC rCollect "brain_collect" 1 4 brainCollectProg
def lapseSrc : SemSrc := SemM.regionC rLapse "brain_lapse" 1 4 brainLapseProg
def lettersSrc : SemSrc := SemM.regionC rLetters "brain_letters" 1 10 brainLettersProg
def wordsSrc : SemSrc := SemM.regionC rWords "brain_words" 1 10 brainWordsProg
def withoutSrc : SemSrc := SemM.regionC rWithout "brain_without" 1 13 brainWithoutProg
def capsSrc : SemSrc := SemM.regionC rCaps "brain_caps" 1 8 brainCapsProg
def amountsSrc : SemSrc := SemM.regionC rAmounts "brain_amounts" 1 11 brainAmountsProg
def vaultsCutSrc : SemSrc := SemM.regionC rVaultsCut "brain_vaults_cut" 1 17 brainVaultsCutProg
def vaultsDebitSrc : SemSrc := SemM.regionC rVaultsDebit "brain_vaults_debit" 1 15 brainVaultsDebitProg
def aDuesSrc : SemSrc := SemM.regionC rADues "brain_adues" 1 4 brainADuesProg

/-- **The lane-18 `Mind.vk` sovereign agent state book.** -/
def brainBook : SemBook where
  name := "solana_squared_agent_brain"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++ [
    entrySrc, pathSrc, beaconSrc,
    mailSrc, fundSrc, cutSrc, crankSrc, passSrc, collectSrc, lapseSrc,
    lettersSrc, wordsSrc, withoutSrc, capsSrc, amountsSrc, vaultsCutSrc, vaultsDebitSrc, aDuesSrc
  ]

def brainAbi : StateAbi := ⟨4, 17⟩

def emit (dest : String) : IO Unit := do
  unless checkBookCosts brainBook && checkUniqueRegionIds brainBook && (chainedRegions brainBook).isEmpty &&
      brainBook.srcs.any (fun src => src.regionId == rEntry) &&
      brainBook.regions.all (fun r => decide (SemVmLinks.RegionWF brainBook r)) do
    throw (IO.userError "invalid solana_squared_agent_brain state book")
  IO.FS.writeBinFile dest (encodeStateBook brainBook brainAbi)

#assert_std_axioms pairDM brainEntryProg brainCrankProg brainCutProg brainBook

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

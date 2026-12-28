-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook
import PanZk.Zkvm.SolanaSquaredFold

/-!
# The custody span book: a folded or closed span of batches, and the vault's statement of it, in one run

`custodySpanBook fixed` replaces the 33 inline closed-step regions of `custodyBook` with the 9 regions of
`TransparentMachine.machineBook` plus a single entry (`ssq_span_settle` at region `9`) that verifies **one**
transparent child proof (`FoldBook`, `ClosingBook`, or a step-room batch) under the pinned key-registry digest
`fixed`, requires zero remaining claims (`st.claims = 0`), checks the combined inbox records (including native
forced public calls of `kind = 1` with their refund scan) and Keccak-256 exit tree (at most 2,048 exits across
the whole span) against `st.deposits` and `st.exits`, checks committee `Approval` (or force-window
`com = 0 → rot = 0 ∧ nrec < 2^32 ∧ acts = nrec + calls`), and outputs the exact 32-word `SettleStatementV3`
consumed by `SolanaLift.Vault.Clean` (`OP_SETTLE`).
(Note: the `1..=64` batch cap is a property of the fold room, not of `custodySpanBook` itself.)

## Note on bounced / stuck forced calls (`kind = 1`)
`custodySpanBook` requires `st.claims = 0` on its child proof, and no current closing lane discharges
`Claim::Stuck` (`Closing.insideBackend.stuck = fun _ _ _ => false`). Accordingly, while a native `kind = 1`
forced call that runs cleanly or is refunded (`kBack` on the exit tape) can settle under `custodySpanBook`,
a bounced/stuck forced call produces a `stuckOf` claim that cannot currently close `st.claims = 0`. Public
vaults must keep native `kind = 1` closed at `SolanaLift.Vault.Clean.enqueue` until a `Claim::Stuck` closing
lane exists.

## Regions (`0..18`)
* `0..8`: `TransparentMachine.machineBook.srcs` (the universal child verifier)
* `9`: `ssq_span_settle` (entry; carried `pre (4) ++ vault (4)`, `StateAbi ⟨4, 20⟩`)
* `10`: `ssq_fold_chain` (`Fold.chainProg 10`, checks the pinned `keys` list against `fixed`)
* `11`: `ssq_span_record` (`spanRecordProg`, walks combined `InboxRecordV3` prefix; `kind = 1` native calls scan `18`)
* `12`: `ssq_span_out` (`spanOutProg`, walks combined `ExitV3` crossings and SOL total)
* `13`: `ssq_span_node` (`spanNodeProg`, Keccak-256 exit Merkle tree internal nodes)
* `14`: `ssq_span_leaf` (`leafProg`, Keccak-256 exit Merkle tree leaves)
* `15`: `ssq_span_member` (`spanMemberProg`, committee member quorum check, 14 carried words)
* `16`: `ssq_span_climb` (`spanClimbProg`, one-time key Merkle path climb)
* `17`: `ssq_span_sig` (`spanSigProg`, Winternitz one-time signature chains)
* `18`: `ssq_span_returned` (`spanReturnedProg`, scans the exit tape for a `kBack` refund of inbox index `seq`)

## Heap layout
* Cells `0..8`: pre-root ledger header (opened by `openM` for the initial inbox cursor `i0`)
* Cell `9`: `(_, names)`
* `names + 0 .. names + 9`: vault opening (opened by `instM` for `inst`)
* `names + 10`: `(nrec, nexit)`
* `names + 11`: `(ref, rtape)`
* `names + 12`: `(xtape, ctape)`
* `names + 13 .. 14`: `k0` (vault inbox chain before the first record)
* `names + 15 .. 16`: `com` (committee root, or zero for force-window settlement)
* `names + 17 .. 18`: `rot` (next committee or encryption update, zero for none)
* `names + 19`: `(kidBase, kidKey)` (child proof descriptor base and key index)
* `names + 20`: `(keysFirst, keysCount)` (list of registered descriptor digests whose chain must equal `fixed`)
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (keccakW)

set_option autoImplicit false

def rSpanSettle : Nat := 9
def rSpanChain : Nat := 10
def rSpanRecord : Nat := 11
def rSpanOut : Nat := 12
def rSpanNode : Nat := 13
def rSpanLeaf : Nat := 14
def rSpanMember : Nat := 15
def rSpanClimb : Nat := 16
def rSpanSig : Nat := 17
def rSpanReturned : Nat := 18

/-- `18`: search only the exit tape whose digest is checked by `spanOutProg` for a `kBack` refund of inbox index `seq`. -/
def spanReturnedProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let seq ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let back ← constW kBack
  let self ← constW (BitVec.ofNat 64 rSpanReturned)
  let more ← neZeroW n
  let answer ← withGuard more (do
    let q ← addKW p 2#64
    let data ← readPair q
    let t ← addKW p 4#64
    let (_, tag) ← consReadW t.toConsPtr
    let refund ← eqW tag back
    let ours ← eqD data ⟨seq, zero, zero, zero⟩
    let hit ← refund &&w ours
    let skip ← ~w hit
    let next ← addKW p 5#64
    let left ← n -w one
    let rest ← withGuard skip (callNextW self next left [seq])
    muxW hit one rest)
  muxW more answer zero

/-! ## Helper lanes at the span book's region numbers -/

/-- `16`: one lane a level of a Merkle path (`climbProg` calling `rSpanClimb`). -/
def spanClimbProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let v : DW := dwAt 3
  let w : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 rSpanClimb)
  let more ← neZeroW n
  let r ← withGuard more (do
    let s ← readD p
    let odd ← bit0W idx
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    let l' ← muxD odd s w
    let r' ← muxD odd w s
    let w' ← hashD l' r'
    let idx' ← shrW idx 1
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW self p' n' (idx' :: (v'.wires ++ w'.wires)))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW idx zero
    let x ← allocD v
    let y ← allocD w
    consAllocW x.fromHashPtr y.fromHashPtr)
  muxW more r (⟨e.id⟩ : W .u64)

/-- `17`: one lane a byte of a one-time signature (`sigProg` calling `rSpanSig`). -/
def spanSigProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let m : DW := dwAt 2
  let acc : DW := dwAt 6
  let sum ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 rSpanSig)
  let l₀ ← linkM zero m.a 0 p acc sum
  let p₁ ← addKW p 2#64
  let l₁ ← linkM zero m.a 2 p₁ l₀.1 l₀.2
  let p₂ ← addKW p 4#64
  let l₂ ← linkM zero m.a 4 p₂ l₁.1 l₁.2
  let p₃ ← addKW p 6#64
  let l₃ ← linkM zero m.a 6 p₃ l₂.1 l₂.2
  let a₀ ← shrW m.a 8
  let a₃ ← shlW m.b 56
  let ma ← a₀ ||w a₃
  let b₀ ← shrW m.b 8
  let b₃ ← shlW m.c 56
  let mb ← b₀ ||w b₃
  let c₀ ← shrW m.c 8
  let c₃ ← shlW m.d 56
  let mc ← c₀ ||w c₃
  let md ← shrW m.d 8
  let p' ← addKW p 8#64
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (callNextW self p' n' ([ma, mb, mc, md] ++ l₃.1.wires ++ [l₃.2]))
  let last ← ~w more
  let e ← withGuard last (do
    let t ← constW (BitVec.ofNat 64 sigSum)
    requireEqW l₃.2 t
    allocD l₃.1)
  muxW more r (⟨e.id⟩ : W .u64)

/-- Call `spanClimbProg` (`rSpanClimb`) from the siblings at `sib`, returning the two roots. -/
def spanClimbM (sib idx : W .u64) (levels : Word) (v w : DW) : SemM (DW × DW) := do
  let k ← constW (BitVec.ofNat 64 rSpanClimb)
  let n ← constW levels
  let p ← callW k sib n (idx :: (v.wires ++ w.wires))
  let r ← consReadW p.toConsPtr
  let x ← readD r.1
  let y ← readD r.2
  pure (x, y)

/-- One-time signature check via `rSpanSig` and `rSpanClimb` (identical to `signedM`). -/
def spanSignedM (l vk : DW) (nonce salt sig ksib zero : W .u64) (most : Nat) : SemM Unit := do
  let ks ← constW (BitVec.ofNat 64 rSpanSig)
  let lanes ← constW 32#64
  let low ← constW 1023#64
  let place ← nonce &&w low
  let top ← constW (BitVec.ofNat 64 most)
  requireLtW place top
  let gen ← shrW nonce 10
  let start : DW := ⟨zero, gen, zero, zero⟩
  let msg ← hashD l ⟨salt, zero, zero, zero⟩
  let o ← callW ks sig lanes (msg.wires ++ start.wires ++ [zero])
  let key ← readD o
  let x ← spanClimbM ksib place (BitVec.ofNat 64 keyDepth) key key
  sameD x.1 vk

/-- `15`: a committee member lane (lean standalone version of `memberProg`, 14 carried words:
`qacc (4) ++ m (4) ++ vk (4) ++ [idx, need]`). Returns `0` once `need' = 0` and `qacc' = vk`. -/
def spanMemberProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let qacc : DW := dwAt 2
  let m : DW := dwAt 6
  let vk : DW := dwAt 10
  let idx ← carryInW 12
  let need ← carryInW 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let k ← readD p
  let p₁ ← addKW p 2#64
  let (how, salt) ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 3#64
  let (sig, ksib) ← consReadW p₂.toConsPtr
  let qacc' ← hashD qacc k
  let signs ← bit0W how
  let _ ← withGuard signs (do
    let owed ← neZeroW need
    requireW owed
    spanSignedM m k idx salt sig ksib zero changeKeys)
  let less ← need -w one
  let need' ← muxW signs less need
  let p' ← addKW p 4#64
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 rSpanMember)
  let o ← withGuard more
    (callNextW r p' n' (qacc'.wires ++ m.wires ++ vk.wires ++ [idx, need']))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW need' zero
    sameD qacc' vk
    pure zero)
  muxW more o e

/-- Committee quorum check via `rSpanMember` (identical to `membersM`, without claim-chain carry). -/
def spanMembersM (q n t : W .u64) (vk m : DW) (idx : W .u64) (most : Nat) (zero : W .u64) : SemM (W .u64) := do
  let low ← constW 1023#64
  let place ← idx &&w low
  let top ← constW (BitVec.ofNat 64 most)
  requireLtW place top
  let some_ ← neZeroW n
  requireW some_
  let asks ← neZeroW t
  requireW asks
  let tag ← constW 13#64
  let last ← constW 15#64
  let head : DW := ⟨tag, t, zero, zero⟩
  let inner ← readD q
  let key ← chainM inner (List.replicate keyDepth ⟨last, zero, zero, zero⟩)
  sameD key vk
  let r ← constW (BitVec.ofNat 64 rSpanMember)
  let q' ← addKW q 2#64
  callW r q' n (head.wires ++ m.wires ++ inner.wires ++ [idx, t])

/-- `11`: an entry of the vault's inbox (`recordProg` calling `rSpanRecord`). -/
def spanRecordProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let k : DW := dwAt 10
  let seq ← carryInW 12
  let ref ← carryInW 13
  let calls ← carryInW 14
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (sq, posted) ← consReadW p.toConsPtr
  let p₁ ← addKW p 1#64
  let mint ← readPair p₁
  let p₃ ← addKW p 3#64
  let (amount, kd) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 4#64
  let refund ← readPair p₄
  let p₆ ← addKW p 6#64
  let recipient ← readPair p₆
  let p₈ ← addKW p 8#64
  let payload ← readPair p₈
  requireEqW sq seq
  requireLeW posted ref
  -- Token records keep their mint even when the low tag is one.
  let tok ← someD mint
  let dec ← shrW kd 32
  let d8 ← shlW dec 8
  let five ← constW 5#64
  let tk ← d8 ||w five
  let mask ← constW 0xffffffff#64
  let kind ← kd &&w mask
  let publicTx ← eqW kind one
  let native ← ~w tok
  let forced ← native &&w publicTx
  let nativeKind ← muxW forced one zero
  let ckind ← muxW tok tk nativeKind
  let nativeWhat ← muxD forced payload z
  let what ← muxD tok mint nativeWhat
  let extra ← withGuard forced (do
    let h ← constW 9#64
    let (_, names) ← consReadW h.toConsPtr
    let countsAt ← addKW names 10#64
    let (_, exits) ← consReadW countsAt.toConsPtr
    let xt ← addKW names 12#64
    let (tape, _) ← consReadW xt.toConsPtr
    let scan ← constW (BitVec.ofNat 64 rSpanReturned)
    let sentBack ← callW scan tape exits [seq]
    one -w sentBack)
  let increment ← muxW forced extra zero
  let calls' ← calls +w increment
  let data ← hashD refund what
  let acc' ← chainM acc [recipient, data, ⟨one, amount, ckind, zero⟩]
  let tag ← constW tagLink
  let top ← constW padEnd
  let o ← twoBlocksK ([tag] ++ k.wires ++ [sq, posted] ++ mint.wires ++ [amount] ++ refund.wires ++ recipient.wires ++ [kd] ++ payload.wires ++
    [one] ++ List.replicate 7 zero ++ [top]) zero
  let k' := headD o
  let seq' ← seq +w one
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 rSpanRecord)
  let p' ← addKW p 10#64
  let o₁ ← withGuard more (callNextW r p' n' (acc'.wires ++ target.wires ++ k'.wires ++ [seq', ref, calls', zero]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD acc' target
    let s4 ← consAllocW calls' zero
    let s3 ← consAllocW k'.d s4.fromConsPtr
    let s2 ← consAllocW k'.c s3.fromConsPtr
    let s1 ← consAllocW k'.b s2.fromConsPtr
    let s0 ← consAllocW k'.a s1.fromConsPtr
    pure s0.fromConsPtr)
  muxW more o₁ e

/-- `12`: an exit of the span (`outProg` calling `rSpanOut`). -/
def spanOutProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let sum ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let to ← readPair p
  let p₂ ← addKW p 2#64
  let data ← readPair p₂
  let p₄ ← addKW p 4#64
  let (amt, kind) ← consReadW p₄.toConsPtr
  let acc' ← chainM acc [to, data, ⟨two, amt, kind, zero⟩]
  let low ← constW 0xff#64
  let kb ← kind &&w low
  let five ← constW 5#64
  let t ← kb ^w five
  let tok ← isZeroW t
  let minted ← someD data
  let other ← tok &&w minted
  let add ← muxW other zero amt
  amountM add
  let sum' ← sum +w add
  amountM sum'
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 rSpanOut)
  let p' ← addKW p 5#64
  let o₁ ← withGuard more (callNextW r p' n' (acc'.wires ++ target.wires ++ [sum', zero]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD acc' target
    pure sum')
  muxW more o₁ e

/-- `13`: a node of the Keccak-256 exit tree (`nodeProg` calling `rSpanNode` and `rSpanLeaf`). -/
def spanNodeProg : SemM (W .u64) := do
  let i ← arg0W
  let span ← arg1W
  let base ← carryInW 0
  let n ← carryInW 1
  let vault : DW := dwAt 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let half ← shrW span 1
  let h ← half ^w one
  let leaves ← isZeroW h
  let rl ← constW (BitVec.ofNat 64 rSpanLeaf)
  let rn ← constW (BitVec.ofNat 64 rSpanNode)
  let child ← muxW leaves rl rn
  let lp ← callW child i half ([base, n] ++ vault.wires)
  let l ← readD lp
  let j ← i +w half
  let any ← i <w n
  let r₀ ← withGuard any (do
    let rp ← callW child j half ([base, n] ++ vault.wires)
    readD rp)
  let r ← muxD any r₀ l
  let x ← nodeM l r zero one
  let ret ← allocD x
  pure ret.fromHashPtr

/-! ## The entry -/

/-- `9`: verify one child (`FoldBook`, `ClosingBook`, or a step-room batch) under the pinned key-registry
digest `fixed`, require zero remaining claims, walk the combined inbox records and Keccak-256 exit tree,
verify committee approval (or force-window `com = 0`), and return `post` + `Settled.outs`. -/
abbrev spanSettleProgWith (count : EntryCount) (fixed : Dg) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let vault : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let nine ← constW 9#64
  let (_, names) ← consReadW nine.toConsPtr
  let (inst, _) ← instM names vault zero
  let i0 ← openM pre z zero
  -- Metadata cells after the 10-cell vault opening at `names`.
  let h ← addKW names 10#64
  let (nrec, nexit) ← consReadW h.toConsPtr
  let h₁ ← addKW names 11#64
  let (ref, rtape) ← consReadW h₁.toConsPtr
  let h₂ ← addKW names 12#64
  let (xtape, ctape) ← consReadW h₂.toConsPtr
  let h₃ ← addKW names 13#64
  let k0 ← readPair h₃
  let h₅ ← addKW names 15#64
  let com ← readPair h₅
  let h₇ ← addKW names 17#64
  let rot ← readPair h₇
  let h₉ ← addKW names 19#64
  let (kidBase, kidKey) ← consReadW h₉.toConsPtr
  let h₁₀ ← addKW names 20#64
  let (keysFirst, keysCount) ← consReadW h₁₀.toConsPtr
  -- Check the registered key list hashes to `fixed`.
  let fks ← Fold.keysM (some fixed)
  let kch ← constW (BitVec.ofNat 64 rSpanChain)
  let kr0 ← callW kch keysFirst keysCount (z.wires ++ z.wires)
  let ke ← consReadW kr0.toConsPtr
  let kx ← readD ke.1
  sameD kx fks
  -- Verify the one child proof (`FoldBook` / `ClosingBook` / step room) with zero remaining claims.
  let bound ← constW (BitVec.ofNat 64 Fold.actsBound)
  let cp ← Fold.childM kidBase
  let cq ← Fold.keyM cp kidKey keysFirst keysCount fks
  let st ← Fold.statementM cp cq
  sameD st.pre pre
  sameD st.inst inst
  sameD st.claims z
  requireLtW st.acts bound
  let root ← allocD st.post
  let post := st.post
  let acts ← count names nrec rtape zero pre post st.acts
  let took := st.deposits
  let pays := st.exits
  -- The entries.
  let someR ← neZeroW nrec
  let noneR ← ~w someR
  let kr ← constW (BitVec.ofNat 64 rSpanRecord)
  let (kEnd, calls₀) ← withGuard someR (do
    let rr ← callW kr rtape nrec (z.wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
    let (a, t₁) ← consReadW rr.toConsPtr
    let (b, t₂) ← consReadW t₁.toConsPtr
    let (c, t₃) ← consReadW t₂.toConsPtr
    let (d, t₄) ← consReadW t₃.toConsPtr
    let (cl, _) ← consReadW t₄.toConsPtr
    pure ((⟨a, b, c, d⟩ : DW), cl))
  withGuard noneR (sameD took z)
  let inbox ← muxD someR kEnd z
  let calls ← muxW someR calls₀ zero
  let upTo ← i0 +w nrec
  -- The exits.
  let cap ← constW 2048#64
  requireLeW nexit cap
  let someX ← neZeroW nexit
  let noneX ← ~w someX
  let ko ← constW (BitVec.ofNat 64 rSpanOut)
  let kn ← constW (BitVec.ofNat 64 rSpanNode)
  let (total₀, tree₀) ← withGuard someX (do
    let s ← callW ko xtape nexit (z.wires ++ pays.wires ++ [zero, zero])
    let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
    let t ← readD tp
    pure (s, t))
  withGuard noneX (sameD pays z)
  let total ← muxW someX total₀ zero
  let exits ← muxD someX tree₀ z
  -- The committee, or entries alone and no successor.
  let hasC ← someD com
  let noC ← ~w hasC
  withGuard noC (do
    sameD rot z
    let maxRecords ← constW 0x100000000#64
    requireLtW nrec maxRecords
    let owes ← nrec +w calls
    requireEqW acts owes)
  let _ ← withGuard hasC (do
    let (nonce, _) ← consReadW ctape.toConsPtr
    let c₁ ← addKW ctape 1#64
    let (t, m) ← consReadW c₁.toConsPtr
    let c₂ ← addKW ctape 2#64
    let data ← readPair c₂
    let q ← addKW ctape 4#64
    let e ← constW 18#64
    let y ← chainM z [pre, post, rot, exits, ⟨nexit, total, upTo, ref⟩, inbox, data, ⟨e, nonce, zero, zero⟩]
    let msg ← sealM z y inst zero
    spanMembersM q m t com msg nonce changeKeys zero)
  -- The root after and the statement's twenty words.
  let s19 ← consAllocW ref zero
  let s18 ← consAllocW upTo s19.fromConsPtr
  let s17 ← consAllocW inbox.d s18.fromConsPtr
  let s16 ← consAllocW inbox.c s17.fromConsPtr
  let s15 ← consAllocW inbox.b s16.fromConsPtr
  let s14 ← consAllocW inbox.a s15.fromConsPtr
  let s13 ← consAllocW com.d s14.fromConsPtr
  let s12 ← consAllocW com.c s13.fromConsPtr
  let s11 ← consAllocW com.b s12.fromConsPtr
  let s10 ← consAllocW com.a s11.fromConsPtr
  let s9 ← consAllocW total s10.fromConsPtr
  let s8 ← consAllocW nexit s9.fromConsPtr
  let s7 ← consAllocW exits.d s8.fromConsPtr
  let s6 ← consAllocW exits.c s7.fromConsPtr
  let s5 ← consAllocW exits.b s6.fromConsPtr
  let s4 ← consAllocW exits.a s5.fromConsPtr
  let s3 ← consAllocW rot.d s4.fromConsPtr
  let s2 ← consAllocW rot.c s3.fromConsPtr
  let s1 ← consAllocW rot.b s2.fromConsPtr
  let s0 ← consAllocW rot.a s1.fromConsPtr
  let ret ← consAllocW root.fromHashPtr s0.fromConsPtr
  pure ret.fromConsPtr

/-- The registered span uses the original action count. -/
def spanSettleProg (fixed : Dg) : SemM (W .u64) :=
  spanSettleProgWith (fun _ _ _ _ _ _ acts => pure acts) fixed

/-! ## The book and emitter -/

def spanSettleSrc (fixed : Dg) : SemSrc := SemM.regionC rSpanSettle "ssq_span_settle" 1 8 (spanSettleProg fixed)
def spanChainSrc : SemSrc := SemM.regionC rSpanChain "ssq_fold_chain" 1 8 (Fold.chainProg rSpanChain)
def spanRecordSrc : SemSrc := SemM.regionC rSpanRecord "ssq_span_record" 1 16 spanRecordProg
def spanOutSrc : SemSrc := SemM.regionC rSpanOut "ssq_span_out" 1 10 spanOutProg
def spanNodeSrc : SemSrc := SemM.regionC rSpanNode "ssq_span_node" 1 6 spanNodeProg
def spanLeafSrc : SemSrc := SemM.regionC rSpanLeaf "ssq_span_leaf" 1 6 leafProg
def spanMemberSrc : SemSrc := SemM.regionC rSpanMember "ssq_span_member" 1 14 spanMemberProg
def spanClimbSrc : SemSrc := SemM.regionC rSpanClimb "ssq_span_climb" 1 9 spanClimbProg
def spanSigSrc : SemSrc := SemM.regionC rSpanSig "ssq_span_sig" 1 9 spanSigProg
def spanReturnedSrc : SemSrc := SemM.regionC rSpanReturned "ssq_span_returned" 1 1 spanReturnedProg

/-- **The custody span book** for a fixed key-registry digest `fixed`. -/
def custodySpanBook (fixed : Dg) : SemBook where
  name := "solana_squared_custody_span_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [spanSettleSrc fixed, spanChainSrc, spanRecordSrc, spanOutSrc, spanNodeSrc, spanLeafSrc, spanMemberSrc, spanClimbSrc, spanSigSrc, spanReturnedSrc]

/-- Four public argument words (the vault's key); twenty public outputs (`Settled.outs`). -/
def custodySpanAbi : StateAbi := ⟨4, 20⟩

/-- `ssq-custody-span-emit <dir> <four words of the keys' hash>`: write `solana_squared_custody_span.semstate` and `.digest`. -/
def spanEmitMain (args : List String) : IO Unit := do
  let bad {α : Type} : IO α := throw (IO.userError "usage: ssq-custody-span-emit <dir> <four words of the keys' hash>")
  let dir :: words := args | bad
  match words.mapM String.toNat? with
  | some [a, b, c, d] =>
    let fixed : Dg := ⟨BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 c, BitVec.ofNat 64 d⟩
    Fold.writeBook dir "solana_squared_custody_span" (custodySpanBook fixed) custodySpanAbi
  | _ => bad

#assert_std_axioms spanReturnedProg spanClimbProg spanSigProg spanMemberProg spanRecordProg spanOutProg spanNodeProg spanSettleProg custodySpanBook spanEmitMain

end PanZk.Zkvm.SolanaSquared.Book

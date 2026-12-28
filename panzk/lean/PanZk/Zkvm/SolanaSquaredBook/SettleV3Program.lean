-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram
import PanZk.Zkvm.MlDsaBook.Program

/-!
# The custody book: a closed batch, and the vault's statement of it, in one run

The closed step book's regions as they are, its entry at another number, and five regions. Region `0` (`ssq_settle`) is given the root
before and the vault's key. It makes the instance of that key, calls the closed book's entry for a step whose claims are checked, opens
the root before for the ledger's count of entries, and then walks what the step's two digests are of:

* `ssq_record`, a lane an entry of the vault's inbox: its number is the next, it was not posted after the slot the statement names, the
  crossing it enters as goes on the chain that has to end in the step's digest of what it took in, and its 160 bytes go on the vault's
  own chain, by Keccak-256.
* `ssq_out`, a lane an exit: its crossing goes on the chain that has to end in the step's digest of what it pays, and its lamports are
  added up.
* `ssq_node` and `ssq_leaf`: the tree of the exits' leaves, a lane a node, from the same cells.

Where the statement names a committee, the lanes of `ssq_member` check that this key of several says the statement's digest, with the root
of the data that the batch publishes, which is no word of the statement. Where it
names none, the successor is zero and the batch has as many actions as its entries come to.

The run returns the root after and the twenty words of `Settled.outs`.

The cells, all read two words at a time. At `names + 10`, `names` being the second word of cell `9`: `(records, exits)`,
`(slot, records' tape)`, `(exits' tape, committee's tape)`, the inbox's chain before (two cells), the committee (two), the successor (two).
A record is ten cells: `(number, posted)`, the mint, `(amount, kind and decimals)`, who has it back, whom it is for, the payload's hash.
An exit is five: to whom, the data, `(amount, kind)`. The committee's tape, from an even cell: `(number of the one-time keys, _)`, `(how
many sign, how many there are)`, the root of what the batch publishes (two cells), and then what `membersM` reads.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (keccakW)

set_option autoImplicit false

/-- The closed book's entry, here. -/
def rClose3 : Nat := 37
def rRecord : Nat := 38
def rOut : Nat := 39
def rNode : Nat := 40
def rLeaf : Nat := 41

example : rProg + programs.length = rClose3 := by decide

/-- Words of a record's cells, and of an exit's. -/
def recordCells : Nat := 10
def exitCells : Nat := 5

/-! ## Pieces -/

/-- The four words of the cells `p` and `p + 1`. -/
def readPair (p : W .u64) : SemM DW := do
  let (a, b) ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let (c, d) ← consReadW q.toConsPtr
  pure ⟨a, b, c, d⟩

/-- `twoBlocks` of the permutation of 24 rounds. -/
def twoBlocksK (l : List (W .u64)) (zero : W .u64) : SemM (List (W .u64)) := do
  let st ← keccakW (l.take 17 ++ List.replicate 8 zero)
  let x ← xorsW (st.take 17) (l.drop 17)
  keccakW (x ++ st.drop 17)

/-- `kNode`. -/
def nodeM (l r : DW) (zero one : W .u64) : SemM DW := do
  let tag ← constW tagNode
  let top ← constW padEnd
  let o ← keccakW ([tag] ++ l.wires ++ r.wires ++ [one] ++ List.replicate 6 zero ++ [top] ++ List.replicate 8 zero)
  pure (headD o)

/-- Whether a digest is not zero. -/
def someD (x : DW) : SemM (W .mask) := do
  let a ← x.a ||w x.b
  let b ← x.c ||w x.d
  let c ← a ||w b
  neZeroW c

/-- The instance of the vault `vault`, on the advice at `p`: seven words that are the vault's key and three zeros, the configuration's seven,
and the six of the step book's digest. As `hereM`, which compares where this returns. -/
def instM (p : W .u64) (vault : DW) (zero : W .u64) : SemM (DW × (W .u64 × W .u64 × W .u64)) := do
  let l ← cellsM p 10
  let at_ := fun i => l.getD i zero
  requireEqW (at_ 0) vault.a
  requireEqW (at_ 1) vault.b
  requireEqW (at_ 2) vault.c
  requireEqW (at_ 3) vault.d
  requireEqW (at_ 4) zero
  requireEqW (at_ 5) zero
  requireEqW (at_ 6) zero
  let small ← constW 0x10000#64
  requireLtW (at_ 13) small
  let top ← constW 0x8000000000000000#64
  let pad ← constW 0x1f00#64
  let s0 ← constW 0x1d#64
  let l1 ← constW 0x732d616e616c6f73#64
  let l2 ← constW 0x732e646572617571#64
  let s3 ← constW 0x616c6f732d706574#64
  let s4 ← constW 0x00003231762f616e#64
  let a ← spillM 40 24 zero (l.take 7)
  let len ← constW 0x3200000000000000#64
  let a6 ← xorW (a.getD 6 zero) len
  let b ← spillM 56 8 zero ((l.drop 7).take 7)
  let u ← shrW (at_ 13) 8
  let b7 ← xorW u pad
  let d ← twoBlocksM ([s0, l1, l2, s3, s4] ++ a.take 6 ++ [a6] ++ b ++ [b7] ++ List.replicate 13 zero ++ [top]) zero
  let low ← constW 0xffff#64
  let g ← andW (d.getD 6 zero) low
  let i0 ← constW 0x1f#64
  let i3 ← constW 0x74736e692d706574#64
  let i4 ← constW 0x3231762f65636e61#64
  let e ← spillM 56 8 zero (d.take 6 ++ [g])
  let v ← shrW g 8
  let len' ← constW 0x3000#64
  let e7 ← xorW v len'
  let f ← spillM 8 56 zero (l.drop 14)
  let w ← shrW (at_ 19) 56
  let f6 ← xorW w pad
  let o ← twoBlocksM ([i0, l1, l2, i3, i4] ++ e ++ [e7] ++ f ++ [f6] ++ List.replicate 13 zero ++ [top]) zero
  pure (headD o, (at_ 7, at_ 8, at_ 9))

/-- Open `pre` on the header's cells, as the step's entry does, for the number of entries the ledger has taken. -/
def openM (pre z : DW) (zero : W .u64) : SemM (W .u64) := do
  let acc ← readD zero
  let p₁ ← constW 2#64
  let done ← readD p₁
  let p₂ ← constW 4#64
  let reg ← readD p₂
  let p₃ ← constW 6#64
  let (vault, fees) ← consReadW p₃.toConsPtr
  let p₄ ← constW 7#64
  let (inbox, slot) ← consReadW p₄.toConsPtr
  let p₅ ← constW 8#64
  let (bond, _) ← consReadW p₅.toConsPtr
  let a ← chainM z [acc, done, ⟨fees, inbox, zero, zero⟩]
  let r ← chainM z [a, reg, ⟨vault, slot, bond, zero⟩]
  sameD r pre
  pure inbox

/-! ## The lanes -/

/-- `38`: an entry of the vault's inbox, a lane each; `a1` of them are left, which is one or more. Carried: the chain of what the step took
in so far and where it has to end, the vault's chain so far, the number this entry has, the slot, how many calls there were, and a word
that makes sixteen. The last lane returns the vault's chain and the calls. -/
def recordProg : SemM (W .u64) := do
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
  -- Tokens, or lamports: every record is one or the other.
  let tok ← someD mint
  let dec ← shrW kd 32
  let d8 ← shlW dec 8
  let five ← constW 5#64
  let tk ← d8 ||w five
  let ckind ← muxW tok tk zero
  let what ← muxD tok mint z
  let data ← hashD refund what
  let acc' ← chainM acc [recipient, data, ⟨one, amount, ckind, zero⟩]
  -- The vault's chain.
  let tag ← constW tagLink
  let top ← constW padEnd
  let o ← twoBlocksK ([tag] ++ k.wires ++ [sq, posted] ++ mint.wires ++ [amount] ++ refund.wires ++ recipient.wires ++ [kd] ++ payload.wires ++
    [one] ++ List.replicate 7 zero ++ [top]) zero
  let k' := headD o
  let seq' ← seq +w one
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 rRecord)
  let p' ← addKW p 10#64
  let o₁ ← withGuard more (callNextW r p' n' (acc'.wires ++ target.wires ++ k'.wires ++ [seq', ref, calls, zero]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD acc' target
    let s4 ← consAllocW calls zero
    let s3 ← consAllocW k'.d s4.fromConsPtr
    let s2 ← consAllocW k'.c s3.fromConsPtr
    let s1 ← consAllocW k'.b s2.fromConsPtr
    let s0 ← consAllocW k'.a s1.fromConsPtr
    pure s0.fromConsPtr)
  muxW more o₁ e

/-- `39`: an exit, a lane each; `a1` of them are left, which is one or more. Carried: the chain of what the step pays so far and where it has
to end, the lamports so far, and a word that makes ten. The last lane returns the lamports. -/
def outProgAt (rOut : Nat) : SemM (W .u64) := do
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
  -- What the vault pays in lamports: every leaf without a mint (`exitLeaf`, `solTotal`).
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
  let r ← constW (BitVec.ofNat 64 rOut)
  let p' ← addKW p 5#64
  let o₁ ← withGuard more (callNextW r p' n' (acc'.wires ++ target.wires ++ [sum', zero]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD acc' target
    pure sum')
  muxW more o₁ e

def outProg : SemM (W .u64) := outProgAt rOut

/-- `41`: the leaf number `a0` of the exits at the cells from `base` on, of which there are `n`; zero past the last. Carried: `base`, `n`, the
vault's key. Returns where the leaf is. -/
def leafProg : SemM (W .u64) := do
  let i ← arg0W
  let base ← carryInW 0
  let n ← carryInW 1
  let vault : DW := dwAt 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let has ← i <w n
  let i4 ← shlW i 2
  let i5 ← i4 +w i
  let p ← base +w i5
  let (to, data, amt, kind) ← withGuard has (do
    let to ← readPair p
    let p₂ ← addKW p 2#64
    let data ← readPair p₂
    let p₄ ← addKW p 4#64
    let (amt, kind) ← consReadW p₄.toConsPtr
    pure (to, data, amt, kind))
  -- `exitLeaf`.
  let low ← constW 0xff#64
  let kb ← kind &&w low
  let five ← constW 5#64
  let t ← kb ^w five
  let tok ← isZeroW t
  let c ← kind ^w one
  let call ← isZeroW c
  let val ← isZeroW kind
  let s0 ← constW settlerKey.a
  let s1 ← constW settlerKey.b
  let s2 ← constW settlerKey.c
  let s3 ← constW settlerKey.d
  let e0 ← to.a ^w s0
  let e1 ← to.b ^w s1
  let e2 ← to.c ^w s2
  let e3 ← to.d ^w s3
  let e4 ← e0 ||w e1
  let e5 ← e2 ||w e3
  let e6 ← e4 ||w e5
  let named ← isZeroW e6
  let sw ← named &&w val
  let ones ← constW (BitVec.allOnes 64)
  let who ← muxD sw ⟨ones, ones, ones, ones⟩ to
  let tc ← tok ||w call
  let recipient ← muxD tc to who
  let mint ← muxD tok data z
  let d8 ← shrW kind 8
  let dec ← muxW tok d8 zero
  let ch ← muxD call data z
  let tag ← constW tagLeaf
  let top ← constW padEnd
  let o ← twoBlocksK ([tag] ++ vault.wires ++ [i] ++ mint.wires ++ [amt, dec] ++ recipient.wires ++ ch.wires ++ [one] ++ List.replicate 12 zero ++
    [top]) zero
  let leaf ← muxD has (headD o) z
  let r ← allocD leaf
  pure r.fromHashPtr

/-- `40`: the node over the `a1` leaves from number `a0` on, `a1` a power of two that is two or more. Carried as `41`. Its left child always;
its right child where it has a leaf at all, and otherwise the left once more, both being of zeros. Returns where the node is. -/
def nodeProgAt (rNode rLeaf : Nat) : SemM (W .u64) := do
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
  let rl ← constW (BitVec.ofNat 64 rLeaf)
  let rn ← constW (BitVec.ofNat 64 rNode)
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

def nodeProg : SemM (W .u64) := nodeProgAt rNode rLeaf

/-- Given the opened header, its record tape and the authenticated step roots,
return the action count left for the ordinary force-window check. -/
abbrev EntryCount := W .u64 → W .u64 → W .u64 → W .u64 → DW → DW → W .u64 → SemM (W .u64)

/-- `0`: a closed step for the instance of the vault whose key is carried after the root before, and the vault's statement of it. -/
abbrev settleProgWith (count : EntryCount) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let vault : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let nine ← constW 9#64
  let (_, names) ← consReadW nine.toConsPtr
  let (inst, here) ← instM names vault zero
  -- The step, with its claims checked.
  let kc ← constW (BitVec.ofNat 64 rClose3)
  let r ← callW kc zero zero (pre.wires ++ inst.wires)
  let (root, l) ← consReadW r.toConsPtr
  let (acts, l₁) ← consReadW l.toConsPtr
  let (_, l₂) ← consReadW l₁.toConsPtr
  let (_, l₃) ← consReadW l₂.toConsPtr
  let (_, l₄) ← consReadW l₃.toConsPtr
  let (_, l₅) ← consReadW l₄.toConsPtr
  let (d0, l₆) ← consReadW l₅.toConsPtr
  let (d1, l₇) ← consReadW l₆.toConsPtr
  let (d2, l₈) ← consReadW l₇.toConsPtr
  let (d3, l₉) ← consReadW l₈.toConsPtr
  let (x0, m₀) ← consReadW l₉.toConsPtr
  let (x1, m₁) ← consReadW m₀.toConsPtr
  let (x2, m₂) ← consReadW m₁.toConsPtr
  let (x3, _) ← consReadW m₂.toConsPtr
  let took : DW := ⟨d0, d1, d2, d3⟩
  let pays : DW := ⟨x0, x1, x2, x3⟩
  let post ← readD root
  let i0 ← openM pre z zero
  -- What the statement is made of.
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
  let acts ← count names nrec rtape zero pre post acts
  -- The entries.
  let someR ← neZeroW nrec
  let noneR ← ~w someR
  let kr ← constW (BitVec.ofNat 64 rRecord)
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
  let ko ← constW (BitVec.ofNat 64 rOut)
  let kn ← constW (BitVec.ofNat 64 rNode)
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
    membersM q m t com msg nonce changeKeys z z here inst zero)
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
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr

/-- The registered book uses the original action count. -/
def settleProg : SemM (W .u64) := settleProgWith (fun _ _ _ _ _ _ acts => pure acts)

/-! ## The book -/

def settleSrc : SemSrc := SemM.regionC 0 "ssq_settle" 1 8 settleProg
def close3Src : SemSrc := SemM.regionC rClose3 "ssq_close" 1 8 closeProg
def recordSrc : SemSrc := SemM.regionC rRecord "ssq_record" 1 16 recordProg
def outSrc : SemSrc := SemM.regionC rOut "ssq_out" 1 10 outProg
def nodeSrc : SemSrc := SemM.regionC rNode "ssq_node" 1 6 nodeProg
def leafSrc : SemSrc := SemM.regionC rLeaf "ssq_leaf" 1 6 leafProg

/-- The regions of the closed step book but its entry, at their numbers. -/
def closedSrcs : List SemSrc := stepSrcs ++ [openSrc, endSrc, sentSrc, paidSrc, consentSrc, floorSrc, legClaimSrc, agreedSrc, memberSrc] ++ progSrcs

/-- **The custody book.** -/
def custodyBook : SemBook where
  name := "solana_squared_custody_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := settleSrc :: (closedSrcs ++ [close3Src, recordSrc, outSrc, nodeSrc, leafSrc])

/-- Four public argument words, the vault's key; twenty public outputs, `Settled.outs`. -/
def custodyAbi : StateAbi := ⟨4, 20⟩

end PanZk.Zkvm.SolanaSquared.Book

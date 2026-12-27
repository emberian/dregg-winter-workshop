-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignReflex
import PanZk.Zkvm.SamasikaBook.Path
import PanZk.Zkvm.ProofFission.Program

/-!
# The moves of an agent as a program whose proof a batch's proof takes in

One run makes one move of an agent with a reflex (`Sovereign.step`), of lamports alone. The four argument words are the digest of the agent's terms, and the seventeen outputs are those of a program under a
bound key (`SolanaSquared.Closing.Where`): the move's number, the lamports that the account gains, zero, and the transaction, count, slot, account and ledger of the leg.

The run is given the ten blocks of the agent before and after (`Agent.blocks`). Region `0` hashes both, and the terms, and calls the region of the move, which says what the blocks after have to be.

| Region | What it does |
|---|---|
| `0` | opens the terms and the agent, calls one of the regions `2` to `8`, and names the leg |
| `1` | a way up a tree (`Samasika.Book.pathProg`) |
| `2` mail, `3` fund, `4` cut, `5` crank, `6` pass, `7` collect, `8` lapse | the moves |
| `9` | the draw of a slot: a secret under each root that the terms name |
| `10` | the letters of a cut, one a lane |
| `11` | the rules of the mind for one letter or the wakeup, one a lane, with the count of each |
| `12` | what a rule does, one act a lane, under the meter |
| `13` | the words of a letter, and one of them |
| `14` | the payments that wait, without one of them |

**The transaction.** A letter is in the transaction of whoever sent it and of this account, under a salt of the letter's words: so the sender signed for them. A payment is collected in a transaction that
touches this account and the one that is paid, or that has the exit to it and touches this account alone; one that is a letter is in the transaction in which the other agent takes that letter. Every other
move is good in any transaction, and its proof names the one that it is in.

**What is not here**: a brain's thought (`Mind.vk`), `fulfil`, `adopt`, an improvement, and the moves of other assets. An agent whose terms name other assets or keys of promises is cut and cranked by no run.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (mulW)

set_option autoImplicit false

/-! ## The heap's first cells, two a block -/

/-- Block `i` of the terms, and of the agent before and after. -/
def cT (i : Nat) : Nat := 2 * i
def cOld (i : Nat) : Nat := 22 + 2 * i
def cNew (i : Nat) : Nat := 42 + 2 * i
def cTx : Nat := 14
/-- The account's count, the slot, the move's region, the lamports gained. -/
def cAt : Nat := 16
def cMe : Nat := 18
def cInst : Nat := 20
/-- Four words that say where a move's lists are. -/
def cArg : Nat := 62
/-- The four blocks of a letter, a cut or a payment. -/
def cX (i : Nat) : Nat := 64 + 2 * i
/-- The draw, or the salt of a transaction. -/
def cDraw : Nat := 72
def cArg' : Nat := 74

def cellM (i : Nat) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 i)
  readD p

/-- A block at `k` cells after `p`. -/
def atM (p : W .u64) (k : Nat) : SemM DW := do
  let q ← addKW p (BitVec.ofNat 64 k)
  readD q

/-- These blocks of the agent are as they were. -/
def keepM : List Nat → SemM Unit
  | [] => pure ()
  | i :: l => do
    let n ← cellM (cNew i)
    let o ← cellM (cOld i)
    sameD n o
    keepM l

def zD (zero : W .u64) : DW := ⟨zero, zero, zero, zero⟩

/-- `tagD n a b`. -/
def tagM (n : Nat) (a b : W .u64) : SemM DW := do
  let t ← constW 0x2f5447412f515353#64
  let k ← constW (BitVec.ofNat 64 n)
  pure ⟨t, k, a, b⟩

/-! ## The entry -/

def entryProg : SemM (W .u64) := do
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
  let least ← constW 2#64
  let most ← constW 8#64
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

/-! ## The moves -/

/-- `2 ^ d` for `d ≤ 32`, by six conditional shifts over bits 0..5 of `d`. -/
def pow2M (one d : W .u64) : SemM (W .u64) := do
  let m0 ← constW 1#64; let b0 ← d &&w m0; let c0 ← neZeroW b0; let s0 ← shlW one 1; let x0 ← muxW c0 s0 one
  let m1 ← constW 2#64; let b1 ← d &&w m1; let c1 ← neZeroW b1; let s1 ← shlW x0 2; let x1 ← muxW c1 s1 x0
  let m2 ← constW 4#64; let b2 ← d &&w m2; let c2 ← neZeroW b2; let s2 ← shlW x1 4; let x2 ← muxW c2 s2 x1
  let m3 ← constW 8#64; let b3 ← d &&w m3; let c3 ← neZeroW b3; let s3 ← shlW x2 8; let x3 ← muxW c3 s3 x2
  let m4 ← constW 16#64; let b4 ← d &&w m4; let c4 ← neZeroW b4; let s4 ← shlW x3 16; let x4 ← muxW c4 s4 x3
  let m5 ← constW 32#64; let b5 ← d &&w m5; let c5 ← neZeroW b5; let s5 ← shlW x4 32; muxW c5 s5 x4

/-- The salt of the transaction of the letter `l` to the account `to`; `number` tells apart equal ones. -/
def mailSaltM (zero number : W .u64) (to l : DW) : SemM DW := do
  let t ← tagM 8 number zero
  chainM (zD zero) [t, to, l]

/-- `2`: a letter. In the heap, its three blocks; where its words are, how many, and the number of its transaction. -/
def mailProg : SemM (W .u64) := do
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
  let k ← constW 13#64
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

/-- `3`: lamports for the treasury. -/
def fundProg : SemM (W .u64) := do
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

/-- `4`: the letters that wait are cut off, or the wakeup that is due. -/
def cutProg : SemM (W .u64) := do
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
  sameD o9 z
  -- The epoch.
  let x ← mulW n0.b t0.d
  requireEqW x.2 zero
  requireLeW x.1 at_.b
  let r ← at_.b -w x.1
  requireLtW r t0.d
  let same ← n0.b === o0.b
  let used ← muxW same o0.c zero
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
  let woke ← muxW due one zero
  let reward ← muxW has o1.b t1.a
  let c ← chainM z [⟨at_.b, woke, reward, left⟩, ⟨places, t1.b, zero, zero⟩, o5, z]
  let n6 ← cellM (cNew 6)
  sameD n6 c
  sameD n0 ⟨left, n0.b, spent, o0.d⟩
  let n1 ← cellM (cNew 1)
  sameD n1 ⟨zero, zero, o1.c, o1.d⟩
  let n5 ← cellM (cNew 5)
  sameD n5 z
  keepM [2, 3, 4, 7, 8, 9]
  pure zero

/-- `6`: the episode was not made in time. -/
def passProg : SemM (W .u64) := do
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

/-- One payment fewer: the one whose digest is `d`, at the place `arg.c` of the `arg.b` at `arg.a`. -/
def withoutM (zero one : W .u64) (d : DW) : SemM Unit := do
  let arg ← cellM cArg
  requireLtW arg.c arg.b
  let k ← constW 14#64
  let _ ← callW k arg.a arg.b ([arg.c] ++ ((zD zero).wires ++ ((zD zero).wires ++ d.wires)))
  let o1 ← cellM (cOld 1)
  let n1 ← cellM (cNew 1)
  let count ← o1.c -w one
  sameD n1 ⟨o1.a, o1.b, count, o1.d⟩

/-- `7`: a payment leaves. In the heap, its four blocks, and the salt of the transaction. -/
def collectProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let x0 ← cellM (cX 0)
  let to ← cellM (cX 1)
  let hi ← cellM (cX 2)
  let more ← cellM (cX 3)
  let d ← chainM z [x0, to, hi, more]
  withoutM zero one d
  let gain ← zero -w x0.b
  requireEqW at_.d gain
  sameD hi z
  let two ← constW 2#64
  requireLeW x0.a two
  let above ← x0.a === one
  let letter ← x0.a === two
  let me ← cellM cMe
  -- The transaction in which another agent takes the payment as a letter.
  let l ← chainM z [me, ⟨zero, zero, zero, x0.b⟩, more]
  let arg ← cellM cArg
  let theirs ← mailSaltM zero arg.d to l
  let any ← cellM cDraw
  let salt ← muxD letter theirs any
  -- And the exit to an address above.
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

/-- `8`: a payment that nobody collected in time goes back. -/
def lapseProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let at_ ← cellM cAt
  let x0 ← cellM (cX 0)
  let to ← cellM (cX 1)
  let hi ← cellM (cX 2)
  let more ← cellM (cX 3)
  let d ← chainM z [x0, to, hi, more]
  withoutM zero one d
  requireEqW at_.d zero
  requireLtW x0.c at_.b
  let o0 ← cellM (cOld 0)
  let t ← o0.a +w x0.b
  amountM t
  let n0 ← cellM (cNew 0)
  sameD n0 ⟨t, o0.b, o0.c, o0.d⟩
  keepM [2, 3, 4, 5, 6, 8, 9]
  pure zero

/-! ## An episode

What it carries from one act to the next is at ten cells: the counts of the rules; `(spent, budget, places, acts done)`; the payments; the wakeup; and the next mind. There is one such record before each letter
and after the last, and the regions check that each follows from the one before. -/

def stateCells : Nat := 10

/-- `5`: the episode of the cut, whose blocks are in the heap. `arg`: the letters, how many, the beacon's secrets, how many. `arg'`: the first record, and the rules for the wakeup with their number. -/
def crankProg : SemM (W .u64) := do
  let terms : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z := zD zero
  let at_ ← cellM cAt
  let t1 ← cellM (cT 1)
  let t4 ← cellM (cT 4)
  let t5 ← cellM (cT 5)
  let o0 ← cellM (cOld 0)
  let o1 ← cellM (cOld 1)
  let o2 ← cellM (cOld 2)
  let o3 ← cellM (cOld 3)
  let o4 ← cellM (cOld 4)
  let o6 ← cellM (cOld 6)
  let o7 ← cellM (cOld 7)
  let o8 ← cellM (cOld 8)
  let o9 ← cellM (cOld 9)
  let c0 ← cellM (cX 0)
  let c1 ← cellM (cX 1)
  let c2 ← cellM (cX 2)
  let arg ← cellM cArg
  let arg' ← cellM cArg'
  amountM at_.b
  sameD t4 z
  sameD t5 z
  sameD o9 z
  let c ← chainM z [c0, c1, c2, z]
  sameD c o6
  let first ← c0.a +w two
  requireLeW first at_.b
  let last ← c0.a +w t1.d
  requireLeW at_.b last
  -- The draw of the first slot after the cut.
  let named ← neZeroW arg.d
  requireW named
  let s ← c0.a +w one
  let kb ← constW 9#64
  let _ ← callW kb arg.c arg.d ([zero, s] ++ (z.wires ++ z.wires))
  let draw ← cellM cDraw
  let me ← cellM cMe
  let ts ← tagM 6 o0.d o0.c
  let seed ← chainM z [ts, me, terms, o3, o4, o6, draw]
  let tr ← tagM 1 zero zero
  let rt ← hashD z tr
  -- What it begins with.
  let woke ← neZeroW c0.b
  let sp := arg'.a
  let m0 ← readD sp
  sameD m0 o4
  let s0 ← atM sp 2
  sameD s0 ⟨o0.c, c0.d, c1.a, zero⟩
  let d0 ← atM sp 4
  sameD d0 o7
  let w0 ← atM sp 6
  let w ← muxD woke z o2
  sameD w0 w
  let x0 ← atM sp 8
  sameD x0 o8
  -- The letters, and then the wakeup.
  let kl ← constW 10#64
  let sl ← callW kl arg.a arg.b ([sp, zero] ++ (z.wires ++ (seed.wires ++ rt.wires)))
  let sw ← addKW sl 10#64
  let _ ← withGuard woke (do
    let tl ← tagM 7 arg.b zero
    let lk ← hashD seed tl
    let low ← constW 255#64
    let luck ← lk.a &&w low
    let kr ← constW 11#64
    callW kr arg'.b arg'.c ([sl, sw, zero, zero, zero, luck, zero] ++ (rt.wires ++ (z.wires ++ z.wires))))
  -- What it leaves.
  let fin ← muxW woke sw sl
  let fm ← readD fin
  let fs ← atM fin 2
  let fd ← atM fin 4
  let fw ← atM fin 6
  let fx ← atM fin 8
  let paid ← fs.a -w o0.c
  let left ← o0.a -w paid
  let e ← o0.d +w one
  amountM e
  let n0 ← cellM (cNew 0)
  sameD n0 ⟨left, o0.b, fs.a, e⟩
  let new ← c1.a -w fs.c
  let dues ← o1.c +w new
  let n1 ← cellM (cNew 1)
  sameD n1 ⟨o1.a, o1.b, dues, o1.d⟩
  let n2 ← cellM (cNew 2)
  sameD n2 fw
  let n4 ← cellM (cNew 4)
  sameD n4 fm
  let n6 ← cellM (cNew 6)
  sameD n6 z
  let n7 ← cellM (cNew 7)
  sameD n7 fd
  let n8 ← cellM (cNew 8)
  sameD n8 fx
  let gain ← zero -w c0.c
  requireEqW at_.d gain
  keepM [3, 5, 9]
  pure zero

/-- `9`: `arg1` roots are left at `arg0`, each with the secret and where its way up is. Carried: the root's number, the slot, the digests of the roots and of the secrets so far. -/
def beaconProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let j ← carryInW 0
  let s ← carryInW 1
  let roots : DW := dwAt 4
  let draw : DW := dwAt 8
  let zero ← constW 0#64
  let one ← constW 1#64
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
    let _ ← callW one w.a t2.b ([s] ++ (v.wires ++ r.wires))
    let k ← constW 9#64
    let p' ← addKW p 6#64
    let n' ← n -w one
    let j' ← j +w one
    callNextW k p' n' ([j', s] ++ (roots'.wires ++ draw'.wires)))
  let last ← ~w more
  let _ ← withGuard last (do
    let t3 ← cellM (cT 3)
    sameD roots t3
    let d ← cellM cDraw
    sameD draw d)
  pure zero

/-- `10`: `arg1` letters are left at `arg0`: the three blocks of each, and `(its words, how many, the rules for it, how many)`. Carried: the record before the letter, its place, the digest of the letters so
far, the seed, and the digest that a reflex's begins with. It gives the record after the last letter. -/
def lettersProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let sp ← carryInW 0
  let i ← carryInW 1
  let acc : DW := dwAt 4
  let seed : DW := dwAt 8
  let rt : DW := dwAt 12
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let more ← neZeroW n
  let r ← withGuard more (do
    let from_ ← readD p
    let hi ← atM p 2
    let words ← atM p 4
    let w ← atM p 6
    let l ← chainM z [from_, hi, words]
    let acc' ← hashD acc l
    let k ← constW 13#64
    let tag ← callW k w.a w.b ([zero, zero] ++ (z.wires ++ words.wires))
    let tl ← tagM 7 i zero
    let lk ← hashD seed tl
    let low ← constW 255#64
    let luck ← lk.a &&w low
    let gp ← addKW sp 10#64
    let kr ← constW 11#64
    let _ ← callW kr w.c w.d ([sp, gp, p, one, tag, luck, zero] ++ (rt.wires ++ (z.wires ++ z.wires)))
    let self ← constW 10#64
    let p' ← addKW p 8#64
    let n' ← n -w one
    let i' ← i +w one
    callNextW self p' n' ([gp, i'] ++ (acc'.wires ++ (seed.wires ++ rt.wires))))
  let last ← ~w more
  let _ ← withGuard last (do
    let c2 ← cellM (cX 2)
    sameD acc c2)
  muxW more r sp

/-- `11`: `arg1` rules are left at `arg0`: the two blocks of each, and `(how often it fired, where what it does is, how many)`. Carried: the records before and after; the letter, and `1` for one, `0` for the
wakeup; its tag and its luck; whether a rule fired; the digests so far of the rules, of the counts before and of those after. -/
def rulesProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let sp ← carryInW 0
  let gp ← carryInW 1
  let lp ← carryInW 2
  let isL ← carryInW 3
  let tag ← carryInW 4
  let luck ← carryInW 5
  let found ← carryInW 6
  let rules : DW := dwAt 9
  let was : DW := dwAt 13
  let is : DW := dwAt 17
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let more ← neZeroW n
  let not_ ← isZeroW found
  let s ← atM sp 2
  let d ← atM sp 4
  let w ← atM sp 6
  let x ← atM sp 8
  let _ ← withGuard more (do
    let h ← readD p
    let does ← atM p 2
    let q ← atM p 4
    let r ← chainM z [h, does]
    let rules' ← hashD rules r
    let was' ← hashD was ⟨q.a, zero, zero, zero⟩
    let kind ← h.a === isL
    let same ← h.b === tag
    let often ← q.a <w h.d
    let lucky ← luck <w h.c
    let f₁ ← kind &&w same
    let f₂ ← often &&w lucky
    let f₃ ← f₁ &&w f₂
    let fires ← f₃ &&w not_
    let _ ← withGuard fires (do
      let k ← constW 12#64
      callW k q.b q.c ([gp, lp, isL] ++ (s.wires ++ (d.wires ++ (w.wires ++ (x.wires ++ (z.wires ++ does.wires)))))))
    let up ← muxW fires one zero
    let c ← q.a +w up
    let is' ← hashD is ⟨c, zero, zero, zero⟩
    let found' ← muxW fires one found
    let self ← constW 11#64
    let p' ← addKW p 6#64
    let n' ← n -w one
    callNextW self p' n' ([sp, gp, lp, isL, tag, luck, found'] ++ (rules'.wires ++ (was'.wires ++ is'.wires))))
  let last ← ~w more
  let _ ← withGuard last (do
    let o3 ← cellM (cOld 3)
    sameD rules o3
    let m ← readD sp
    sameD was m
    let m' ← readD gp
    sameD is m')
  let idle ← last &&w not_
  let _ ← withGuard idle (do
    let s' ← atM gp 2
    sameD s s'
    let d' ← atM gp 4
    sameD d d'
    let w' ← atM gp 6
    sameD w w'
    let x' ← atM gp 8
    sameD x x')
  pure zero

/-- `12`: `arg1` of what a rule does are left at `arg0`, four blocks each. Carried: the record after; the letter; what is left of the episode's means with the acts done, the payments, the wakeup, the next
mind; the digest so far, and what it has to be. -/
def actsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let gp ← carryInW 0
  let lp ← carryInW 1
  let isL ← carryInW 2
  let s : DW := dwAt 5
  let d : DW := dwAt 9
  let w : DW := dwAt 13
  let x : DW := dwAt 17
  let acc : DW := dwAt 21
  let goal : DW := dwAt 25
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zD zero
  let more ← neZeroW n
  let _ ← withGuard more (do
    let a ← readD p
    let k ← atM p 2
    let h ← atM p 4
    let q ← atM p 6
    let y ← chainM z [a, k, h, q]
    let acc' ← hashD acc y
    let from_ ← readD lp
    let fromHi ← atM lp 2
    let words ← atM lp 4
    let at_ ← atM lp 6
    -- The amount, and whom it is to.
    let isLetter ← neZeroW isL
    let byWord ← neZeroW a.c
    let look ← byWord &&w isLetter
    let kw ← constW 13#64
    let got ← withGuard look (callW kw at_.a at_.b ([a.d, zero] ++ (z.wires ++ words.wires)))
    let v₁ ← muxW look got zero
    let v ← muxW byWord v₁ a.d
    let named ← neZeroW a.b
    let some_ ← named ||w isLetter
    let to ← muxD named k from_
    let toHi ← muxD named ⟨h.a, h.b, h.c, zero⟩ ⟨fromHi.a, fromHi.b, fromHi.c, zero⟩
    -- Whether it is done: a payment as the meter says, a wakeup and another mind always, and nothing else.
    let t0 ← cellM (cT 0)
    let t1 ← cellM (cT 1)
    let t2 ← cellM (cT 2)
    let c0 ← cellM (cX 0)
    let three ← constW 3#64
    let costs ← a.a <=w three
    let any ← neZeroW v
    let there ← v <=w s.b
    let sum ← s.a +w v
    let within ← sum <=w t0.c
    let rest ← s.b -w v
    let above ← t0.b <=w rest
    let room ← neZeroW s.c
    let p₁ ← some_ &&w costs
    let p₂ ← any &&w there
    let p₃ ← within &&w above
    let p₄ ← p₁ &&w p₂
    let p₅ ← p₃ &&w room
    let pays ← p₄ &&w p₅
    let four ← constW 4#64
    let five ← constW 5#64
    let wakes ← a.a === four
    let turns ← a.a === five
    let done₁ ← pays ||w wakes
    let done ← done₁ ||w turns
    -- The payment.
    let two ← constW 2#64
    let isLetter' ← a.a === two
    let isCall ← a.a === three
    let o0 ← cellM (cOld 0)
    let ask ← muxD isCall ⟨o0.d, s.d, one, zero⟩ z
    let rest_ ← muxD isLetter' q ask
    let lapses ← c0.a +w t1.d
    let due ← chainM z [⟨a.a, v, lapses, zero⟩, to, toHi, rest_]
    let d₁ ← hashD d due
    let d' ← muxD pays d₁ d
    -- What is left.
    let less ← s.c -w one
    let sa ← muxW pays sum s.a
    let sb ← muxW pays rest s.b
    let sc ← muxW pays less s.c
    let up ← muxW done one zero
    let sd ← s.d +w up
    -- The wakeup, and the next mind.
    let far ← constW 0x100000000#64
    let near ← a.d <w far
    let after ← muxW near a.d far
    let when_ ← c0.a +w after
    let w' ← muxD wakes ⟨one, when_, zero, zero⟩ w
    let from' ← c0.a +w t2.a
    let x₁ ← hashD k ⟨h.a, h.b, h.c, from'⟩
    let x' ← muxD turns x₁ x
    let self ← constW 12#64
    let p' ← addKW p 8#64
    let n' ← n -w one
    callNextW self p' n' ([gp, lp, isL] ++ (sa :: sb :: sc :: sd :: (d'.wires ++ (w'.wires ++ (x'.wires ++ (acc'.wires ++ goal.wires)))))))
  let last ← ~w more
  let _ ← withGuard last (do
    sameD acc goal
    let s' ← atM gp 2
    sameD s s'
    let d' ← atM gp 4
    sameD d d'
    let w' ← atM gp 6
    sameD w w'
    let x' ← atM gp 8
    sameD x x')
  pure zero

/-- `13`: `arg1` words are left at `arg0`, one a cell. Carried: how many come before the one that is asked for, what it is if there is none, the digest so far, and what it has to be. It gives the word. -/
def wordProg : SemM (W .u64) := do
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
    let self ← constW 13#64
    let p' ← addKW p 1#64
    let n' ← n -w one
    let k' ← k -w one
    callNextW self p' n' ([k', v'] ++ (acc'.wires ++ goal.wires)))
  let last ← ~w more
  let _ ← withGuard last (sameD acc goal)
  muxW more r v

/-- The digests of `arg1` payments are left at `arg0`. Carried: how many come before the one that goes, the digests so far of all and of all but that one, and its own. -/
def withoutProgAt (rid : Nat) : SemM (W .u64) := do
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
    let self ← constW (BitVec.ofNat 64 rid)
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

def withoutProg := withoutProgAt 14

/-! ## The book -/

def entrySrc : SemSrc := SemM.regionC 0 "agent_entry" 1 8 entryProg
def mailSrc : SemSrc := SemM.regionC 2 "agent_mail" 1 4 mailProg
def fundSrc : SemSrc := SemM.regionC 3 "agent_fund" 1 4 fundProg
def cutSrc : SemSrc := SemM.regionC 4 "agent_cut" 1 4 cutProg
def crankSrc : SemSrc := SemM.regionC 5 "agent_crank" 1 4 crankProg
def passSrc : SemSrc := SemM.regionC 6 "agent_pass" 1 4 passProg
def collectSrc : SemSrc := SemM.regionC 7 "agent_collect" 1 4 collectProg
def lapseSrc : SemSrc := SemM.regionC 8 "agent_lapse" 1 4 lapseProg
def beaconSrc : SemSrc := SemM.regionC 9 "agent_beacon" 1 10 beaconProg
def lettersSrc : SemSrc := SemM.regionC 10 "agent_letters" 1 14 lettersProg
def rulesSrc : SemSrc := SemM.regionC 11 "agent_rules" 1 19 rulesProg
def actsSrc : SemSrc := SemM.regionC 12 "agent_acts" 1 27 actsProg
def wordSrc : SemSrc := SemM.regionC 13 "agent_word" 1 10 wordProg
def withoutSrc : SemSrc := SemM.regionC 14 "agent_without" 1 13 withoutProg

/-- **The book of an agent's moves.** -/
def agentBook : SemBook where
  name := "solana_squared_agent"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, Samasika.Book.pathSrc, mailSrc, fundSrc, cutSrc, crankSrc, passSrc, collectSrc, lapseSrc, beaconSrc, lettersSrc, rulesSrc, actsSrc, wordSrc, withoutSrc]

/-- The terms' digest; and the seventeen words of a leg that names its place. -/
def agentAbi : StateAbi := ⟨4, 17⟩

def agentStateBook : ByteArray := encodeStateBook agentBook agentAbi

end PanZk.Zkvm.SolanaSquared.Sovereign.Book

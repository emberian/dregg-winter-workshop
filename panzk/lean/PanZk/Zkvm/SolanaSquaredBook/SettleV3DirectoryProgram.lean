-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program

/-!
# How a settle book asks that the directory answered

The programs of two lanes and of the fragment by which an entry uses them. The region numbers and header offsets are parameters so that the closed and span entries can share this fragment.

* `openedProgAt r c`: opens one account of the ledger's map. Its lemma: `SettleV3AccountLane.opened_region`.
* `answeredProgAt r dir`: folds the inbox's records for one account. Its lemma: `SettleV3AnsweredLane.answered_region`.
* `directoryM`: the comparison. Its lemma: `SettleV3DirectoryAt.directoryM_bwp`.

The lanes carry eight words and six: no region of the closed step book calls with as many, which is how the custody book tells its own calls from that book's (`closedCall`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

def answeredProgAt (r : Nat) (dir : Dg) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let a : DW := dwAt 2
  let one ← constW 1#64
  let zero ← constW 0#64
  let self ← constW (BitVec.ofNat 64 r)
  let more ← neZeroW n
  let o₁ ← withGuard more (do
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
    let d0 ← constW dir.a
    let d1 ← constW dir.b
    let d2 ← constW dir.c
    let d3 ← constW dir.d
    let mine ← eqD recipient ⟨d0, d1, d2, d3⟩
    let t ← chainM a [mint, refund, payload, ⟨sq, posted, amount, kd⟩]
    let a' ← muxD mine t a
    let n' ← n -w one
    let p' ← addKW p 10#64
    callNextW self p' n' (a'.wires ++ [zero, zero]))
  let last ← ~w more
  let e ← withGuard last (allocD a)
  muxW more o₁ (⟨e.id⟩ : W .u64)

/-- At `p`: `(siblings of this digit's levels, how)`, whose lowest bit says that the leaf is of several keys, and then `(what shows the next digit, _)`. Carried: what is left of the place, and
the value. -/
def openedProgAt (r c : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let q ← arg1W
  let at_ : DW := dwAt 2
  let v : DW := dwAt 6
  let (sib, how) ← consReadW p.toConsPtr
  let more ← bit0W how
  let below ← withGuard more (do
    let seven ← constW 7#64
    requireLtW q seven
    let one ← constW 1#64
    let q' ← q +w one
    let p' ← addKW p 1#64
    let (next, _) ← consReadW p'.toConsPtr
    let left ← shiftD at_
    let self ← constW (BitVec.ofNat 64 r)
    let o ← callW self next q' (left.wires ++ v.wires)
    let T ← readD o
    let zero ← constW 0#64
    hashD ⟨zero, zero, zero, zero⟩ T)
  let u ← muxD more below v
  let hi ← shlW at_.a 32
  let idx ← shrW hi 32
  let k ← constW (BitVec.ofNat 64 c)
  let levels ← constW 32#64
  let o ← callW k sib levels (idx :: (u.wires ++ u.wires))
  let (x, _) ← consReadW o.toConsPtr
  pure x

/-- The digests in the pairs of cells from `p` on. -/
def pairsM (p : W .u64) : Nat → SemM (List DW)
  | 0 => pure []
  | n + 1 => do
    let x ← readPair p
    let q ← addKW p 2#64
    let l ← pairsM q n
    pure (x :: l)

/-- Open the account of `dir` under `root`. At `p`: the ledger's header (the accounts, `done`, the registry, the count block, the totals), the account's key, mode, floor and port, the state's
bytes digest, the studio, the doors, the configuration, the eight blocks of metadata, 21 digests; and then where the lane `r` finds the siblings. -/
def directoryAtM (r : Nat) (dir : Dg) (root : DW) (p zero : W .u64) : SemM (List DW) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let l ← pairsM p 21
  let x := fun i => l.getD i z
  let top ← chainM z [x 0, x 1, x 3]
  let whole ← chainM z [top, x 2, x 4]
  sameD whole root
  let m ← chainM z [x 13, x 14, x 15, x 16, x 17, x 18, x 19, x 20]
  let own ← hashD (x 9) m
  let state ← chainM z [own, x 10, x 11, x 12]
  let d0 ← constW dir.a
  let d1 ← constW dir.b
  let d2 ← constW dir.c
  let d3 ← constW dir.d
  let key : DW := ⟨d0, d1, d2, d3⟩
  let record ← chainM z [key, x 5, x 6, x 7, state, x 8]
  let place ← hashD z key
  let q ← addKW p 42#64
  let (sib, _) ← consReadW q.toConsPtr
  let k ← constW (BitVec.ofNat 64 r)
  let o ← callW k sib zero (place.wires ++ record.wires)
  let acc ← readD o
  sameD acc (x 0)
  pure [x 5, x 6, x 7, x 8, x 19, x 18]

/-- The address of the directory's account (`oblivious_naming::ledger::ACCOUNT`), as words. -/
def directoryKey : Dg := ⟨0x41eabb0d9deb314d#64, 0x89441e931615311c#64, 0x20bf6490960b9005#64, 0x2df1f7568d25b81e#64⟩

/-- **The directory answers what a settlement takes in for it**: its account under `post` has the key and the floor that it has under `pre`, and its chain is the one under `pre` with every record
of the settlement that is addressed to it put on, in order. This is asked of every settlement, also of one without such a record: the directory then answered nothing. -/
def directoryM (rOpen rAns : Nat) (cell : Word) (names nrec rtape zero : W .u64) (pre post : DW) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let h ← addKW names cell
  let (before, after) ← consReadW h.toConsPtr
  let a ← directoryAtM rOpen directoryKey pre before zero
  let b ← directoryAtM rOpen directoryKey post after zero
  sameD (b.getD 0 z) (a.getD 0 z)
  sameD (b.getD 2 z) (a.getD 2 z)
  let k ← constW (BitVec.ofNat 64 rAns)
  let o ← callW k rtape nrec ((a.getD 4 z).wires ++ [zero, zero])
  let e ← readD o
  sameD (b.getD 4 z) e

def openedSrcAt (r c : Nat) : SemSrc := SemM.regionC r "ssq_opened" 1 8 (openedProgAt r c)
def answeredSrcAt (r : Nat) (dir : Dg) : SemSrc := SemM.regionC r "ssq_answered" 1 6 (answeredProgAt r dir)

end PanZk.Zkvm.SolanaSquared.Book

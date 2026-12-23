-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Path
import PanZk.Zkvm.SamasikaBook.Clock
import PanZk.Zkvm.SamasikaBook.Threshold

/-!
# The book of one block

One run takes a chain's header root to the root of the header one block later. The run is the block producer's: it reads their VRF
key, their stake and its path from the heap, which a proof of the book does not show, and checks that they won the slot.

**The VRF** is one keyed function, `F_sk(x) = H(sk, x)`, used twice: `vrfPk` is its value at a fixed block, and the output for a slot its
value at a digest of the slot and the epoch's seed. The stake table commits `vrfPk` beside the stake, so there is one output for a
place of the table, a seed and a slot.

**The stake table** is L1's: a tree of `stakeDepth` levels whose leaf is `H vrfPk [stake, 0, 0, 0]`. A header holds
`stakesOf table total`, so the total a stake is measured against is committed with it.

Cells of the heap: the header before (`0`), the key (`22`), stake, total, parts and place (`24`), the table's root (`26`), the ledger's
root after (`28`), the stakes taken at an epoch's first block (`30`), the slot with its epoch and place in it (`32`), the siblings (`34`).

**The boundary records.** A block in a later sub-window than its parent adds the parent's record to the header's chain of them
(`boundaryM`): the parent's root, with the chain's length and slot there. Two hashes on such a block, none on any other.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## What the book is about -/

/-- `"SSQ/VRF/PK"`. -/
def pkTag : Dg := ⟨0x2f4652562f515353#64, 0x4b50#64, 0#64, 0#64⟩
/-- `"SSQ/VRF/EVAL"` and the slot. -/
def evalTag (slot : Word) : Dg := ⟨0x2f4652562f515353#64, 0x4c415645#64, slot, 0#64⟩

/-- Levels of the stake table. -/
def stakeDepth : Nat := 20

section
variable (H : Comp) (Q : Asked)

def vrfPk (sk : Dg) : Dg := H sk pkTag
def vrfOut (sk seed : Dg) (slot : Word) : Dg := H sk (H (evalTag slot) seed)

def stakeLeaf (pk : Dg) (stake : Word) : Dg := H pk ⟨stake, 0#64, 0#64, 0#64⟩
/-- What a header holds of a stake table. -/
def stakesOf (table : Dg) (total : Word) : Dg := H table ⟨total, 0#64, 0#64, 0#64⟩

/-- The key `pk` at place `i` of the table `stakes`, with `stake` of its `total`, has the output `out` at `slot` under `seed`, and wins. -/
structure Draws (seed stakes : Dg) (slot : Word) (out pk : Dg) (i : Nat) (stake total : Word) : Prop where
  key : ∃ sk, Q sk pkTag ∧ vrfPk H sk = pk ∧ Q (evalTag slot) seed ∧ Q sk (H (evalTag slot) seed) ∧ out = vrfOut H sk seed slot
  table : ∃ table, Q pk ⟨stake, 0#64, 0#64, 0#64⟩ ∧ Climb H Q stakeDepth i (stakeLeaf H pk stake) table ∧
    Q table ⟨total, 0#64, 0#64, 0#64⟩ ∧ stakesOf H table total = stakes
  wins : wins out stake.toNat total.toNat = true

/-- Somebody in the table wins with `out`. -/
def Won (seed stakes : Dg) (slot : Word) (out : Dg) : Prop := ∃ pk i stake total, Draws H Q seed stakes slot out pk i stake total

/-- `root` is the root of the header `h`. -/
def Opens (h : Head) (root : Dg) : Prop := ChainIn H Q Dg.zero h.blocks ∧ chain H h.blocks = root

/-- What an epoch's first block takes in: the new epoch and the stakes; zeros for any other block. -/
def takenOf (h h' : Head) (stakes : Dg) : List Word :=
  if h'.clock.c = h.clock.c then [0#64, 0#64, 0#64, 0#64, 0#64] else h'.clock.c :: stakes.words

/-- The two blocks hashed for the boundary record of a block at `slot` on the header `h` under `pre` were asked. -/
def Filed (pre : Dg) (h : Head) (slot : Nat) : Prop :=
  ssqParams.subWindow h.clock.b.toNat < ssqParams.subWindow slot →
    Q pre ⟨h.clock.a, h.clock.b, 0#64, 0#64⟩ ∧ Q h.boundaries (H pre ⟨h.clock.a, h.clock.b, 0#64, 0#64⟩)

/-- **One block**: the header under `pre`, one later under `post`, and the outputs: what the block took in as the stakes of the epoch
after its own, and the ledger's root before and after. -/
def OneBlock (pre post : Dg) (outs : List Word) : Prop :=
  ∃ (h h' : Head) (slot : Word) (stakes : Dg), Opens H Q h pre ∧ Opens H Q h' post ∧ h.clock.b.toNat < slot.toNat ∧
    h'.summary = step ssqParams H h.summary ⟨slot.toNat, h'.vrf, pre, stakes⟩ ∧
    Won H Q h'.seed h'.stakes slot h'.vrf ∧ Filed H Q pre h slot.toNat ∧
    outs = takenOf h h' stakes ++ (h.ledger.words ++ h'.ledger.words)

end

/-! ## The programs -/

structure HW where
  clock : DW
  window : DW
  seed : DW
  nextSeed : DW
  stakes : DW
  nextStakes : DW
  lock : DW
  nextLock : DW
  vrf : DW
  ledger : DW
  boundaries : DW

def HW.blocks (h : HW) : List DW :=
  [h.clock, h.window, h.seed, h.nextSeed, h.stakes, h.nextStakes, h.lock, h.nextLock, h.vrf, h.ledger, h.boundaries]

def HW.v (V : Nat → Word) (h : HW) : Head :=
  ⟨h.clock.v V, h.window.v V, h.seed.v V, h.nextSeed.v V, h.stakes.v V, h.nextStakes.v V, h.lock.v V, h.nextLock.v V, h.vrf.v V, h.ledger.v V,
    h.boundaries.v V⟩

/-- The record at the fixed cell `c`. -/
def cellM (c : Nat) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 c)
  readD p

def headM : SemM HW := do
  let clock ← cellM 0
  let window ← cellM 2
  let seed ← cellM 4
  let nextSeed ← cellM 6
  let stakes ← cellM 8
  let nextStakes ← cellM 10
  let lock ← cellM 12
  let nextLock ← cellM 14
  let vrf ← cellM 16
  let ledger ← cellM 18
  let boundaries ← cellM 20
  pure ⟨clock, window, seed, nextSeed, stakes, nextStakes, lock, nextLock, vrf, ledger, boundaries⟩

/-- The chain of boundary records after a block at `slot`, on the header under `pre` whose clock is `c` and whose chain of records is
`bd`: one record more when the slot is in a later sub-window than the header's own, and the same chain otherwise. -/
def boundaryM (pre c bd : DW) (slot zero : W .u64) : SemM DW := do
  let s₀ ← shrW c.b 14
  let s₁ ← shrW slot 14
  let pass ← s₀ <w s₁
  let next ← withGuard pass (do
    let leaf ← hashD pre ⟨c.a, c.b, zero, zero⟩
    hashD bd leaf)
  muxD pass next bd

/-- The two lock checkpoints after a block of epoch `e` on the header under `pre`, whose clock is `c` (`Samasika.step`). A header before its
epoch's cutoff is that epoch's checkpoint so far, and `pre` names it. `same` says that `e` is the header's own epoch. -/
def locksM (pre c lock nextLock : DW) (e : W .u64) (same : W .mask) (cut one : W .u64) : SemM (DW × DW) := do
  let early ← c.d <w cut
  let inner ← muxD early pre nextLock
  let below ← c.c <w e
  let prev ← e -w one
  let next ← prev === c.c
  let inner₂ ← muxD next inner pre
  let cross ← muxD below inner₂ pre
  let lock' ← muxD same lock cross
  let nextLock' ← muxD same inner pre
  pure (lock', nextLock')

/-- The VRF's output at `slot` under `seed`, for a key of the table `stakes` that wins with it. -/
def drawM (seed stakes : DW) (slot zero one : W .u64) : SemM DW := do
  let sk ← cellM 22
  let a ← cellM 24
  let table ← cellM 26
  let ssq ← constW pkTag.a
  let pkw ← constW pkTag.b
  let ev ← constW (evalTag 0#64).b
  let pk ← hashD sk ⟨ssq, pkw, zero, zero⟩
  let leaf ← hashD pk ⟨a.a, zero, zero, zero⟩
  let sibs ← constW 34#64
  let levels ← constW (BitVec.ofNat 64 stakeDepth)
  let _ ← callW one sibs levels (a.d :: (leaf.wires ++ table.wires))
  let held ← hashD table ⟨a.b, zero, zero, zero⟩
  sameD held stakes
  let x ← hashD ⟨ssq, ev, slot, zero⟩ seed
  let out ← hashD sk x
  winM out.a a.a a.b a.c zero one
  pure out

/-- `0`: one block on the header under the carried root. -/
def blockProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let h ← headM
  let ledger ← cellM 28
  let taken ← cellM 30
  let t ← cellM 32
  let r₀ ← chainM z h.blocks
  sameD r₀ pre
  let (clock, window) ← clockM h.clock h.window t.a t.b t.c zero one
  -- An epoch's first block moves what was gathered for it into place.
  let same ← t.b === h.clock.c
  let seed ← muxD same h.seed h.nextSeed
  let stakes ← muxD same h.stakes h.nextStakes
  let nextStakes ← muxD same h.nextStakes taken
  let cut ← constW 688128#64
  let (lock, nextLock) ← locksM pre h.clock h.lock h.nextLock t.b same cut one
  let vrf ← drawM seed stakes t.a zero one
  -- The next epoch's seed takes this output in only before the cutoff.
  let early ← t.c <w cut
  let mixed ← hashD h.nextSeed vrf
  let nextSeed ← muxD early mixed h.nextSeed
  let boundaries ← boundaryM pre h.clock h.boundaries t.a zero
  let h' : HW := ⟨clock, window, seed, nextSeed, stakes, nextStakes, lock, nextLock, vrf, ledger, boundaries⟩
  let r₁ ← chainM z h'.blocks
  let root ← allocD r₁
  let o₀ ← muxW same zero t.b
  let o ← muxD same z taken
  let c₁₂ ← consAllocW ledger.d zero
  let c₁₁ ← consAllocW ledger.c c₁₂.fromConsPtr
  let c₁₀ ← consAllocW ledger.b c₁₁.fromConsPtr
  let c₉ ← consAllocW ledger.a c₁₀.fromConsPtr
  let c₈ ← consAllocW h.ledger.d c₉.fromConsPtr
  let c₇ ← consAllocW h.ledger.c c₈.fromConsPtr
  let c₆ ← consAllocW h.ledger.b c₇.fromConsPtr
  let c₅ ← consAllocW h.ledger.a c₆.fromConsPtr
  let c₄ ← consAllocW o.d c₅.fromConsPtr
  let c₃ ← consAllocW o.c c₄.fromConsPtr
  let c₂ ← consAllocW o.b c₃.fromConsPtr
  let c₁ ← consAllocW o.a c₂.fromConsPtr
  let c₀ ← consAllocW o₀ c₁.fromConsPtr
  let ret ← consAllocW root.fromHashPtr c₀.fromConsPtr
  pure ret.fromConsPtr

def blockSrc : SemSrc := SemM.regionC 0 "samasika_block" 1 4 blockProg

/-- **The book of one block.** -/
def samasikaBook : SemBook where
  name := "samasika_block_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [blockSrc, pathSrc]

/-- No argument words; thirteen outputs, `OneBlock`'s. -/
def samasikaAbi : StateAbi := ⟨0, 13⟩

def samasikaStateBook : ByteArray := encodeStateBook samasikaBook samasikaAbi

def samasikaContracts (H : Comp) (Q : Asked) : BookContracts samasikaBook
  | 0, mem, _, _, cs, ret => OneBlock H Q (dgAt cs 0) (recAt mem (mem ret).1) ((List.range 13).map (spineWord mem (mem ret).2))
  | 1, _, _, n, cs, _ => Climb H Q n.toNat (cs.getD 0 0#64).toNat (dgAt cs 1) (dgAt cs 5)
  | _, _, _, _, _, _ => True

end PanZk.Zkvm.Samasika.Book

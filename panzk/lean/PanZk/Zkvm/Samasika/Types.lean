-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The consensus state of Ouroboros Samasika

`SamasikaSummary` is what a block carries about its whole chain, in constant size: length, slot, epoch, the two epoch
seeds, the two staking roots, the two lock checkpoints, eleven sub-window counts and the minimum window density.
`step` advances it by one block and `replay` folds `step` over a chain.

* A sub-window is `subWindowSlots` slots. `subWindows` is a shift register: entry 0 counts the blocks of the current
  sub-window, entry `i` those of the `i`-th one before it. A window is ten sub-windows.
* Moving on by `d` sub-windows shifts in `d` zeros. The ten entries behind the current one are then the last window
  completed, and `minWindowDensity` takes the minimum with their sum (`projectedMin`).
* The block of a new epoch moves `nextSeedEta`, `nextStakingRoot` and `nextLock` to `seedEta`, `stakingRoot` and
  `stakingLock`. A slot is won against the seed and the root of the state *after* that move.
* `nextSeedEta` moves only in the first `seedCutoff` slots of an epoch.

An epoch's lock checkpoint is the chain's last block before that epoch's cutoff, as in Ouroboros Samasika (ePrint
2020/352, section 7.7): the next epoch's seed is gathered from exactly the blocks up to it. A block cannot hold its own
hash, so the block after it records it (`nextLock`), and a tip that is itself before the cutoff is its own checkpoint
(`ForkChoice.anchorAt`). Mina's code records the parent of the last block of the seed range instead, and two chains
with that in common can differ in the last block and so in the seed (`ForkChoice.tooth_parent_as_lock`). A chain's
length says nothing about where it left another chain, and equal lock checkpoints do.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- A digest as a number, first word most significant: the order used to break ties. -/
def dgNat (x : Dg) : Nat := ((x.a.toNat * 2 ^ 64 + x.b.toNat) * 2 ^ 64 + x.c.toNat) * 2 ^ 64 + x.d.toNat

theorem dgNat_lt (x : Dg) : dgNat x < 2 ^ 256 := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  unfold dgNat; omega

theorem dgNat_inj {x y : Dg} (h : dgNat x = dgNat y) : x = y := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  have := y.a.isLt; have := y.b.isLt; have := y.c.isLt; have := y.d.isLt
  unfold dgNat at h
  apply Dg.ext <;> apply BitVec.eq_of_toNat_eq <;> omega

structure Params where
  /-- Slots in a sub-window. -/
  subWindowSlots : Nat
  /-- Slots in an epoch. -/
  slotsPerEpoch : Nat
  /-- The first slot of an epoch whose block no longer moves the next epoch's seed. -/
  seedCutoff : Nat
  /-- Windows that start before this sub-window are not measured. -/
  graceSubWindows : Nat
  /-- Sub-windows passed over after the one two chains fork in, before the window they are compared on. -/
  settleSubWindows : Nat
  /-- Sub-windows of the window two chains are compared on after a fork that is shown. -/
  forkSubWindows : Nat
  subWindowSlots_pos : 0 < subWindowSlots := by decide
  slotsPerEpoch_pos : 0 < slotsPerEpoch := by decide
  seedCutoff_le : seedCutoff ≤ slotsPerEpoch := by decide

/-- Sub-windows of `2^14` slots; epochs of 63 of them, with the cutoff at two thirds; no measured window in the first
third of the first epoch, while producers are still joining. `Parameters` says what each number is for. -/
def ssqParams : Params where
  subWindowSlots := 16384
  slotsPerEpoch := 1032192
  seedCutoff := 688128
  graceSubWindows := 21
  settleSubWindows := 5
  forkSubWindows := 15

/-- Sub-windows in a window. -/
abbrev windowLen : Nat := 10
/-- Counts in the register: a window and the current sub-window. -/
abbrev registerLen : Nat := 11

/-- Blocks in a window with a block in every slot. -/
def Params.fullDensity (p : Params) : Nat := windowLen * p.subWindowSlots
def Params.subWindow (p : Params) (slot : Nat) : Nat := slot / p.subWindowSlots
def Params.epochOf (p : Params) (slot : Nat) : Nat := slot / p.slotsPerEpoch
/-- The block of `slot` still moves the next epoch's seed and lock checkpoint. -/
def Params.inSeedRange (p : Params) (slot : Nat) : Bool := decide (slot % p.slotsPerEpoch < p.seedCutoff)

@[ext] structure SamasikaSummary where
  /-- Blocks of the chain, the genesis block included. -/
  chainLength : Nat
  globalSlot : Nat
  epoch : Nat
  slotInEpoch : Nat
  /-- The seed this epoch's slots are drawn with. -/
  seedEta : Dg
  /-- The seed being gathered for the next epoch. -/
  nextSeedEta : Dg
  /-- The stake this epoch's slots are drawn with. -/
  stakingRoot : Dg
  /-- The stake snapshotted at this epoch's first block, drawn with in the next. -/
  nextStakingRoot : Dg
  /-- The previous epoch's lock checkpoint: the chain's last block before that epoch's cutoff. -/
  stakingLock : Dg
  /-- This epoch's lock checkpoint as far as the blocks before this one: the last of them before this epoch's cutoff. -/
  nextLock : Dg
  /-- Eleven counts, the current sub-window first. -/
  subWindows : List Nat
  minWindowDensity : Nat
  lastVrfOut : Dg
  /-- The chain of boundary records: one for every sub-window boundary a later block has passed. -/
  boundaries : Dg
  deriving DecidableEq, Repr

/-- What a block adds to its parent's summary. -/
structure Block where
  slot : Nat
  vrfOut : Dg
  /-- The hash of the parent block. -/
  parentHash : Dg
  /-- The staking root of the ledger the parent block leaves. -/
  parentStakes : Dg
  deriving DecidableEq, Repr

/-- The register after `d` sub-windows without a block, before the new block is counted. -/
def advance (d : Nat) (r : List Nat) : List Nat := (List.replicate (min d registerLen) 0 ++ r).take registerLen

/-- One block more in the current sub-window. -/
def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

/-- The minimum window density with the clock in sub-window `c` and no block since the summary's own. Of the windows
completed on the way, the last holds the fewest blocks, so it is the only one to look at. -/
def projectedMin (p : Params) (s : SamasikaSummary) (c : Nat) : Nat :=
  let d := c - p.subWindow s.globalSlot
  if d = 0 ∨ c < p.graceSubWindows + windowLen then s.minWindowDensity
  else min s.minWindowDensity (advance d s.subWindows).tail.sum

/-- A chain's minimum window density as of slot `now`. -/
def densityAt (p : Params) (s : SamasikaSummary) (now : Nat) : Nat := projectedMin p s (p.subWindow now)

/-- The clock and density half of `step`. -/
def stepDensity (p : Params) (s : SamasikaSummary) (slot : Nat) : SamasikaSummary :=
  { s with
    chainLength := s.chainLength + 1
    globalSlot := slot
    epoch := p.epochOf slot
    slotInEpoch := slot % p.slotsPerEpoch
    subWindows := bump (advance (p.subWindow slot - p.subWindow s.globalSlot) s.subWindows)
    minWindowDensity := densityAt p s slot }

/-- What a chain records of a sub-window boundary: the hash of its last block before it, with its length and slot there. -/
def boundaryLeaf (mix : Dg → Dg → Dg) (hash : Dg) (length slot : Nat) : Dg :=
  mix hash ⟨BitVec.ofNat 64 length, BitVec.ofNat 64 slot, 0#64, 0#64⟩

/-- The block at `slot` is in a later sub-window than the state's own. -/
def Params.passes (p : Params) (s : SamasikaSummary) (slot : Nat) : Bool :=
  decide (p.subWindow s.globalSlot < p.subWindow slot)

/-- The parent of a block at `slot` is before the cutoff of that slot's epoch: it is of an earlier epoch, or of the first
`seedCutoff` slots of this one. -/
def Params.parentEarly (p : Params) (s : SamasikaSummary) (slot : Nat) : Bool :=
  decide (p.epochOf slot ≠ s.epoch) || decide (s.slotInEpoch < p.seedCutoff)

/-- One block. `mix` folds a VRF output into the gathered seed, and a boundary record into the chain of them. -/
def step (p : Params) (mix : Dg → Dg → Dg) (s : SamasikaSummary) (b : Block) : SamasikaSummary :=
  let crossing := p.epochOf b.slot ≠ s.epoch
  { stepDensity p s b.slot with
    seedEta := if crossing then s.nextSeedEta else s.seedEta
    nextSeedEta := if p.inSeedRange b.slot then mix s.nextSeedEta b.vrfOut else s.nextSeedEta
    stakingRoot := if crossing then s.nextStakingRoot else s.stakingRoot
    nextStakingRoot := if crossing then b.parentStakes else s.nextStakingRoot
    stakingLock := if crossing then
        (if p.epochOf b.slot = s.epoch + 1 ∧ ¬ s.slotInEpoch < p.seedCutoff then s.nextLock else b.parentHash)
      else s.stakingLock
    nextLock := if p.parentEarly s b.slot then b.parentHash else s.nextLock
    lastVrfOut := b.vrfOut
    boundaries := if p.passes s b.slot then
        mix s.boundaries (boundaryLeaf mix b.parentHash s.chainLength s.globalSlot)
      else s.boundaries }

/-- The genesis block: slot 0, both epochs on the initial seed and stake, both locks at the genesis hash. -/
def genesis (p : Params) (seed stakes hash : Dg) : SamasikaSummary where
  chainLength := 1
  globalSlot := 0
  epoch := 0
  slotInEpoch := 0
  seedEta := seed
  nextSeedEta := seed
  stakingRoot := stakes
  nextStakingRoot := stakes
  stakingLock := hash
  nextLock := hash
  subWindows := 1 :: List.replicate windowLen 0
  minWindowDensity := p.fullDensity
  lastVrfOut := Dg.zero
  boundaries := Dg.zero

def replay (p : Params) (mix : Dg → Dg → Dg) (s : SamasikaSummary) (bs : List Block) : SamasikaSummary :=
  bs.foldl (step p mix) s

/-- Every block is later than its parent, starting from a parent at `slot`. -/
def Ascending : Nat → List Block → Prop
  | _, [] => True
  | t, b :: bs => t < b.slot ∧ Ascending b.slot bs

#assert_std_axioms dgNat_inj dgNat_lt

end PanZk.Zkvm.Samasika

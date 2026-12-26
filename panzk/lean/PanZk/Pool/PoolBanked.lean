import PanZk.Keccak.BankedForm
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Pool.Pool5PayWordSlabEmit
import PanZk.Pool.Pool5AssociationWprg

/-!
# Banked forms of the Solana pool's flat circuits

The Solana pool registers five verifier keys. The JoinSplit's banked form is authored by hand
(`Pool5JoinSplitAndPoi.pool5JoinSplitBankedStd`). The other four are the banked forms
(`BankedForm.bankedOf`) of their flat circuits:

* `pool5SpendBanked d` of `Pool5Spend.pool5SpendCircuit d`,
* `pool5ConsolidateBanked d` of `Pool5Consolidate.pool5ConsolidateCircuit d`,
* `coReceiptFillBanked d` of `CoReceiptFill.coReceiptFillCircuit d`,
* `pool5PayWordBanked d maxSteps` of `Pool5PayWord.pool5PayWordSettleCircuit d maxSteps`,
* `pool5AssociationBanked d` of `Pool5JoinSplitAndPoi.pool5AssociationProofFlat d`.

Each `*_sat` theorem says a trace satisfying the banked circuit for a statement, renamed by its
layout, satisfies the flat circuit for the same statement. Every soundness theorem of the flat
circuit (`pool5SpendCircuit_sound`, `coReceiptFillCircuit_sound`,
`pool5PayWordSettleCircuit_sound`, `pool5AssociationProofFlat_sound`) is stated for every trace,
so it applies to the renamed one: the banked key accepts exactly the statements the flat key
accepts, with the openings at the renamed words.

`emitPoolBanked` writes each banked circuit as `SLBC` v2 with its bank map (`.bmap`), the file the
Rust prover reads to move its flat trace into the banked one. -/

namespace PanZk.Pool.PoolBanked

open Dsig.Compiler.SlabCircuit
open PanZk.Keccak.BankedForm (bankedOf bankedOf_sat layoutOf bankStride emitBanked)
open PanZk.Pool.Pool5Spend (pool5SpendCircuit)
open PanZk.Pool.Pool5Consolidate (pool5ConsolidateCircuit ConsolidateWidth)
open PanZk.Pool.CoReceiptFill (coReceiptFillCircuit)
open PanZk.Pool.Pool5PayWord (pool5PayWordSettleCircuit)
open PanZk.Pool.Pool5JoinSplitAndPoi (pool5AssociationProofFlat)

set_option autoImplicit false

/-- The banked `2-in / 3-out` spend at depth `d`. -/
def pool5SpendBanked (d : Nat) : SlabCircuit := bankedOf (pool5SpendCircuit d)

/-- The banked `2/4/8-to-1` dust consolidation at depth `d`. -/
def pool5ConsolidateBanked (d : Nat) (width : ConsolidateWidth := .eight) : SlabCircuit :=
  bankedOf (pool5ConsolidateCircuit d width)

/-- The banked Fill / Cancel / Reclaim circuit at depth `d`. -/
def coReceiptFillBanked (d : Nat) : SlabCircuit := bankedOf (coReceiptFillCircuit d)

/-- The banked PayWord settlement at depth `d` with `maxSteps` chain steps. -/
def pool5PayWordBanked (d maxSteps : Nat) : SlabCircuit :=
  bankedOf (pool5PayWordSettleCircuit d maxSteps)

/-- The banked association circuit at depth `d`. -/
def pool5AssociationBanked (d : Nat) : SlabCircuit := bankedOf (pool5AssociationProofFlat d)

/-- A trace satisfying `pool5SpendBanked d` satisfies `pool5SpendCircuit d`, renamed. -/
theorem pool5SpendBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5SpendBanked d).Sat pubIo w) :
    (pool5SpendCircuit d).Sat pubIo (fun i => w ((layoutOf (pool5SpendCircuit d) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5ConsolidateBanked d width` satisfies `pool5ConsolidateCircuit d width`, renamed. -/
theorem pool5ConsolidateBanked_sat (d : Nat) (width : ConsolidateWidth)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5ConsolidateBanked d width).Sat pubIo w) :
    (pool5ConsolidateCircuit d width).Sat pubIo
      (fun i => w ((layoutOf (pool5ConsolidateCircuit d width) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `coReceiptFillBanked d` satisfies `coReceiptFillCircuit d`, renamed. -/
theorem coReceiptFillBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (coReceiptFillBanked d).Sat pubIo w) :
    (coReceiptFillCircuit d).Sat pubIo
      (fun i => w ((layoutOf (coReceiptFillCircuit d) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5PayWordBanked d maxSteps` satisfies
`pool5PayWordSettleCircuit d maxSteps`, renamed. -/
theorem pool5PayWordBanked_sat (d maxSteps : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (pool5PayWordBanked d maxSteps).Sat pubIo w) :
    (pool5PayWordSettleCircuit d maxSteps).Sat pubIo
      (fun i => w ((layoutOf (pool5PayWordSettleCircuit d maxSteps) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5AssociationBanked d` satisfies `pool5AssociationProofFlat d`,
renamed. -/
theorem pool5AssociationBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5AssociationBanked d).Sat pubIo w) :
    (pool5AssociationProofFlat d).Sat pubIo
      (fun i => w ((layoutOf (pool5AssociationProofFlat d) bankStride).pos i)) :=
  bankedOf_sat _ rfl (by
    simp [pool5AssociationProofFlat, PanZk.Pool.Pool5JoinSplitAndPoi.unrollBlocks,
      SlabCircuit.allShoutReads, PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit,
      PanZk.Authmesh.UniformBlindVc.keccakBankBlock, UniformRowBlock.unrollReads,
      Dsig.Compiler.SlabDsl.SlabSt.toCircuit]) pubIo w h

/-- Write the banked circuits the Solana pool registers, and their depth-2 test forms, with their
bank maps: `pool5_spend_banked_d{2,12}`, `pool5_consolidate_banked_d{2,12}`,
`coreceipt_fill_banked_d{2,12}`, `pool5_payword_banked_d{2,12}_s16`,
`pool5_association_banked_d{2,6}` (`.slbc`, `.bmap`). When requested, write the depth-2
consolidation WPRG from the same flat circuit that supplies its eight-input banked key.
The two smaller widths add `pool5_consolidate_{2,4}in_banked_d{2,12}`. -/
def emitPoolBanked (out : String) (includeConsolidateWprg : Bool := false) : IO Unit := do
  for d in [2, 12] do
    emitBanked s!"pool5-spend d={d}" (pool5SpendCircuit d)
      s!"{out}/pool5_spend_banked_d{d}.slbc" s!"{out}/pool5_spend_banked_d{d}.bmap"
    let flat ← if includeConsolidateWprg && d == 2 then
        Pool5Consolidate.emitConsolidateFlat d s!"{out}/pool5_consolidate_d{d}.wprg"
      else pure (pool5ConsolidateCircuit d)
    emitBanked s!"pool5-consolidate d={d}" flat
      s!"{out}/pool5_consolidate_banked_d{d}.slbc" s!"{out}/pool5_consolidate_banked_d{d}.bmap"
    for width in [ConsolidateWidth.two, .four] do
      let stem := s!"{out}/pool5_consolidate_{width.capacity}in_banked_d{d}"
      emitBanked s!"pool5-consolidate {width.capacity}in d={d}" (pool5ConsolidateCircuit d width)
        s!"{stem}.slbc" s!"{stem}.bmap"
    emitBanked s!"coreceipt-fill d={d}" (coReceiptFillCircuit d)
      s!"{out}/coreceipt_fill_banked_d{d}.slbc" s!"{out}/coreceipt_fill_banked_d{d}.bmap"
    emitBanked s!"pool5-payword d={d} s=16" (pool5PayWordSettleCircuit d 16)
      s!"{out}/pool5_payword_banked_d{d}_s16.slbc" s!"{out}/pool5_payword_banked_d{d}_s16.bmap"
  for d in [2, 6] do
    emitBanked s!"pool5-association d={d}" (pool5AssociationProofFlat d)
      s!"{out}/pool5_association_banked_d{d}.slbc" s!"{out}/pool5_association_banked_d{d}.bmap"

end PanZk.Pool.PoolBanked

#assert_std_axioms
  PanZk.Pool.PoolBanked.pool5SpendBanked_sat
  PanZk.Pool.PoolBanked.pool5ConsolidateBanked_sat
  PanZk.Pool.PoolBanked.coReceiptFillBanked_sat
  PanZk.Pool.PoolBanked.pool5PayWordBanked_sat
  PanZk.Pool.PoolBanked.pool5AssociationBanked_sat

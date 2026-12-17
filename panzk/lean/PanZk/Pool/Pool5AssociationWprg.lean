import PanZk.Pool.Pool5JoinSplitAndPoiSlabEmit

/-! # The association circuit in the form the Solana verifier checks

`pool5AssociationProofCircuit d` keeps its `3 + 2 * d` `Keccak-p[1600,12]` permutations in one
`UniformRowBlock` whose instances sit `325` words apart. The Solana verifier's `SLIR` lowering
addresses a block instance only through a stride whose odd part is at most `94`, so it cannot take
that block. `pool5AssociationProofFlat d` is the same circuit with the block's instances unrolled
into flat AND rows: the same words, the same public words, the same constraints, and a `WPRG` v1
encoding (`pool5AssociationProofWprg d`) that the verifier reads like the flat JoinSplit's.

`unrollBlocks_sat_iff` says satisfaction is unchanged by unrolling, for every circuit, statement
and trace, so `pool5AssociationProofFlat_sound` is `pool5AssociationProofCircuit_sound` for the
flat circuit. -/

namespace PanZk.Pool.Pool5JoinSplitAndPoi

open Dsig.Compiler.SlabCircuit
open PanZk.Pool.PoolSpend (Pool encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Pool.Pool5Spend (pool5Root SlotResolved)

/-- `c` with every block instance unrolled into its flat rows, in `allAndRows` and
`allShoutReads` order, and no blocks. -/
def unrollBlocks (c : SlabCircuit) : SlabCircuit :=
  { c with andRows := c.allAndRows, shoutReads := c.allShoutReads, blocks := [] }

/-- Unrolling the blocks of any circuit changes neither which traces satisfy it nor for which
statements. -/
theorem unrollBlocks_sat_iff (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (unrollBlocks c).Sat pubIo w ↔ c.Sat pubIo w := by
  simp [unrollBlocks, SlabCircuit.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]

/-- The association circuit at depth `d` with its Keccak bank unrolled. -/
def pool5AssociationProofFlat (d : Nat) : SlabCircuit :=
  unrollBlocks (pool5AssociationProofCircuit d)

/-- `pool5AssociationProofCircuit_sound` for the unrolled circuit: a trace satisfying it for a
statement naming the roots of two pools opens a valid association proof at the same trace words,
whose deposit is a resolved clean leaf and whose gap is a resolved bad-gap leaf as the mode asks.
The hypotheses are the ones of `pool5AssociationProofCircuit_sound`; the verifier discharges
`hsat` by accepting the proof, and the publisher's trees discharge the leaf-length facts. -/
theorem pool5AssociationProofFlat_sound (d : Nat) (hd : 2 * d < 64)
    (cleanLeaves badGapLeaves : Pool)
    (hclean : ∀ j leaf, cleanLeaves j = some leaf → leaf.length = 4)
    (hgap : ∀ j leaf, badGapLeaves j = some leaf → leaf.length = 4)
    (poolScope poiLinkCommit : List (BitVec 64)) (busSchema modeMask : BitVec 64)
    (hScope : poolScope.length = 4) (hPoi : poiLinkCommit.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5AssociationProofFlat d).Sat
      (mkPoiPubIo poolScope busSchema poiLinkCommit
        (pool5Root d cleanLeaves) (pool5Root d badGapLeaves) modeMask) w) :
    ∃ (v : ValidPool5AssociationProof d poolScope busSchema poiLinkCommit
        (pool5Root d cleanLeaves) (pool5Root d badGapLeaves) modeMask),
      PoiOpeningAt w (18 + 325 * poiKeccakSlotCount d) v ∧
      (v.isDummy = false → (modeMask = 0#64 ∨ modeMask = 2#64) →
        SlotResolved d cleanLeaves (assocCleanLeaf v.depositLeafIdx v.noteCm) v.assocLeafIdx.toNat) ∧
      (v.isDummy = false → (modeMask = 1#64 ∨ modeMask = 2#64) →
        SlotResolved d badGapLeaves (assocGapLeaf v.badGapLo v.badGapHi) v.gapSlotIdx.toNat) :=
  pool5AssociationProofCircuit_sound d hd cleanLeaves badGapLeaves hclean hgap poolScope
    poiLinkCommit busSchema modeMask hScope hPoi w
    ((unrollBlocks_sat_iff _ _ _).1 hsat)

/-- Canonical `WPRG` v1 bytes of `pool5AssociationProofFlat d` (`18` public words at offset `0`). -/
def pool5AssociationProofWprg (d : Nat) : ByteArray :=
  encodeSlabCircuitWprg (pool5AssociationProofFlat d) 18 0 18

/-- Emit `pool5AssociationProofWprg d` to `outPath`. `WPRG` v1 carries AND rows only, so the
emitter refuses a circuit with mul rows, tables or reads. -/
def emitPool5AssociationWprg (d : Nat) (outPath : String) : IO Unit := do
  unless 2 * d < 64 do
    throw (IO.userError s!"association depth {d} exceeds the supported maximum of 31")
  let c := pool5AssociationProofFlat d
  unless c.mulRows.isEmpty && c.shoutTables.isEmpty && c.shoutReads.isEmpty &&
      c.pubIoWords == List.range 18 do
    throw (IO.userError s!"association d={d}: not a WPRG-only circuit with public words 0..17")
  let bytes := pool5AssociationProofWprg d
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-association d={d} wprg: words={c.numWords} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

end PanZk.Pool.Pool5JoinSplitAndPoi

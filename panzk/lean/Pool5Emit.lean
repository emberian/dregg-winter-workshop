import PanZk.Pool.Pool5PayWordSlabEmit
import PanZk.Pool.Pool5JoinSplitEvmSlabEmit
import PanZk.Pool.Pool5AssociationWprg
import PanZk.Pool.PoolBanked

/-! `pool5-emit OUTDIR`: write every Pool5 program that `dreggference-wire` ships
gzip-compressed in `crates/dreggference-wire/artifacts`, each from its Lean circuit:

* `pool5_spend_d{2,12}.wprg` (`Pool5Spend.pool5SpendWprgAt`),
* `coreceipt_fill_d{2,12}.wprg` (`CoReceiptFill.coReceiptFillWprg`),
* `pool5_consolidate_d{2,12}.wprg` (`Pool5Consolidate.pool5ConsolidateWprg`),
* `pool5_payword_d{2,12}_s16.wprg` (`Pool5PayWord.pool5PayWordWprg d 16`),
* `pool5_joinsplit_d{2,12,16}.wprg` and `pool5_joinsplit_banked_d{2,12,16}.slbc`
  (`Pool5JoinSplitAndPoi.pool5JoinSplitWprg`, `pool5JoinSplitBankedSlbc`),
* `pool5_joinsplit_evm_keccak256_d{2,6}.wprg` (`Pool5JoinSplitEvm.pool5JoinSplitEvmWprg`),
* `pool5_association_d{2,6}.wprg` (`Pool5JoinSplitAndPoi.pool5AssociationProofWprg`, the
  association circuit with its Keccak bank unrolled),
* the banked forms the Solana pool registers, `SLBC` v2 with their bank maps
  (`PoolBanked.emitPoolBanked`): `pool5_spend_banked_d{2,12}`, `coreceipt_fill_banked_d{2,12}`,
  `pool5_payword_banked_d{2,12}_s16`, `pool5_association_banked_d{2,6}` (`.slbc`, `.bmap`),

and, uncompressed as `dreggference-wire` ships it, `pool_spend_q10.wprg`
(`PoolSpend.poolSpendWprg`, the depth-10 quaternary pool spend `pool_spend.rs` pins).

The EVM JoinSplit port descriptors `pool5_joinsplit_evm_d16{,_q}.jsp` come from
`pool5-evm-ports-emit`.

A shipped program is current when, from this directory,

    gzip -dc ../../dreggference/crates/dreggference-wire/artifacts/pool5_spend_d12.wprg.gz \
      | cmp - OUTDIR/pool5_spend_d12.wprg

and likewise for every file above. -/

open PanZk.Pool

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  for d in [2, 12] do
    let bytes := Pool5Spend.pool5SpendWprgAt d
    IO.FS.writeBinFile s!"{out}/pool5_spend_d{d}.wprg" bytes
    IO.println s!"pool5-spend d={d} wprg: bytes={bytes.size}"
    CoReceiptFill.emitCoReceiptFillWprg d s!"{out}/coreceipt_fill_d{d}.wprg"
    Pool5Consolidate.emitPool5ConsolidateWprg d s!"{out}/pool5_consolidate_d{d}.wprg"
    Pool5PayWord.emitPool5PayWordWprg d 16 s!"{out}/pool5_payword_d{d}_s16.wprg"
  for d in [2, 12, 16] do
    Pool5JoinSplitAndPoi.emitPool5JoinSplitWprg d s!"{out}/pool5_joinsplit_d{d}.wprg"
    Pool5JoinSplitAndPoi.emitPool5JoinSplitBankedSlbc d s!"{out}/pool5_joinsplit_banked_d{d}.slbc"
  for d in [2, 6] do
    Pool5JoinSplitEvm.emitPool5JoinSplitEvmWprg d
      s!"{out}/pool5_joinsplit_evm_keccak256_d{d}.wprg"
    Pool5JoinSplitAndPoi.emitPool5AssociationWprg d s!"{out}/pool5_association_d{d}.wprg"
  PoolBanked.emitPoolBanked out
  IO.FS.writeBinFile s!"{out}/pool_spend_q10.wprg" PoolSpend.poolSpendWprg
  return 0

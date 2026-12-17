import PanZk.Pool.Pool5PayWordSlabEmit
import PanZk.Pool.Pool5JoinSplitEvmSlabEmit
import PanZk.Pool.Pool5AssociationWprg
import PanZk.Pool.PoolBanked

/-! `pool5-emit OUTDIR`: write every Pool5 program that `dreggference-wire` ships
gzip-compressed in `crates/dreggference-wire/artifacts`, each from its Lean circuit:

* `pool5_consolidate_d{2,12}.wprg` (`Pool5Consolidate.pool5ConsolidateWprg`),
* `pool5_joinsplit_d{2,12,16}.wprg` and `pool5_joinsplit_banked_d{2,12,16}.slbc`
  (`Pool5JoinSplitAndPoi.pool5JoinSplitWprg`, `pool5JoinSplitBankedSlbc`),
* `pool5_joinsplit_evm_keccak256_d{2,6}.wprg` (`Pool5JoinSplitEvm.pool5JoinSplitEvmWprg`),
* the spend, Fill, PayWord and association keys a Solana pool registers, the banked forms of
  their flat circuits, `SLBC` v2 with their bank maps (`PoolBanked.emitPoolBanked`):
  `pool5_spend_banked_d{2,12}`, `coreceipt_fill_banked_d{2,12}`,
  `pool5_payword_banked_d{2,12}_s16`, `pool5_association_banked_d{2,6}` (`.slbc`, `.bmap`),

and, uncompressed as `dreggference-wire` ships it, `pool_spend_q10.wprg`
(`PoolSpend.poolSpendWprg`, the depth-10 quaternary pool spend `pool_spend.rs` pins).

The EVM JoinSplit port descriptors `pool5_joinsplit_evm_d16{,_q}.jsp` come from
`pool5-evm-ports-emit`.

A shipped program is current when, from this directory,

    gzip -dc ../../dreggference/crates/dreggference-wire/artifacts/pool5_spend_banked_d12.slbc.gz \
      | cmp - OUTDIR/pool5_spend_banked_d12.slbc

and likewise for every file above. -/

open PanZk.Pool

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  for d in [2, 12] do
    Pool5Consolidate.emitPool5ConsolidateWprg d s!"{out}/pool5_consolidate_d{d}.wprg"
  for d in [2, 12, 16] do
    Pool5JoinSplitAndPoi.emitPool5JoinSplitWprg d s!"{out}/pool5_joinsplit_d{d}.wprg"
    Pool5JoinSplitAndPoi.emitPool5JoinSplitBankedSlbc d s!"{out}/pool5_joinsplit_banked_d{d}.slbc"
  for d in [2, 6] do
    Pool5JoinSplitEvm.emitPool5JoinSplitEvmWprg d
      s!"{out}/pool5_joinsplit_evm_keccak256_d{d}.wprg"
  PoolBanked.emitPoolBanked out
  IO.FS.writeBinFile s!"{out}/pool_spend_q10.wprg" PoolSpend.poolSpendWprg
  return 0

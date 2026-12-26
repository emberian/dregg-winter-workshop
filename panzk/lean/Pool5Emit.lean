import PanZk.Pool.Pool5PayWordSlabEmit
import PanZk.Pool.Pool5JoinSplitEvmSlabEmit
import PanZk.Pool.Pool5AssociationWprg
import PanZk.Pool.PoolBanked

/-! `pool5-emit OUTDIR`: write the Pool5 programs that `dreggference-wire` includes from
`crates/dreggference-wire/artifacts`, each from its Lean circuit (`scripts/emit-all` runs this
and compresses them):

* `pool5_consolidate_d2.wprg` (`Pool5Consolidate.pool5ConsolidateWprg`),
* `pool5_joinsplit_d{2,12,16}.wprg` and `pool5_joinsplit_banked_d{2,12,16}.slbc`
  (`Pool5JoinSplitAndPoi.pool5JoinSplitWprg`, `pool5JoinSplitBankedSlbc`),
* `pool5_joinsplit_evm_keccak256_d{2,6}.wprg` (`Pool5JoinSplitEvm.pool5JoinSplitEvmWprg`),
* the spend, consolidation, Fill, PayWord and association keys a Solana pool registers, the banked forms of
  their flat circuits, `SLBC` v2 with their bank maps (`PoolBanked.emitPoolBanked`):
  `pool5_spend_banked_d{2,12}`, `pool5_consolidate_banked_d{2,12}`, `coreceipt_fill_banked_d{2,12}`,
  `pool5_payword_banked_d{2,12}_s16`, `pool5_association_banked_d{2,6}` (`.slbc`, `.bmap`),

and, uncompressed as `dreggference-wire` ships it, `pool_spend_q10.wprg`
(`PoolSpend.poolSpendWprg`, the depth-10 quaternary pool spend `pool_spend.rs` pins).

The EVM JoinSplit port descriptors `pool5_joinsplit_evm_d16{,_q}.jsp` come from
`pool5-evm-ports-emit`.

None of them is in Git. `scripts/emit-all --check` reports a file on disk that differs from what
these sources emit. -/

open PanZk.Pool

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  for d in [2, 12, 16] do
    Pool5JoinSplitAndPoi.emitPool5JoinSplitWprg d s!"{out}/pool5_joinsplit_d{d}.wprg"
    Pool5JoinSplitAndPoi.emitPool5JoinSplitBankedSlbc d s!"{out}/pool5_joinsplit_banked_d{d}.slbc"
  for d in [2, 6] do
    Pool5JoinSplitEvm.emitPool5JoinSplitEvmWprg d
      s!"{out}/pool5_joinsplit_evm_keccak256_d{d}.wprg"
  PoolBanked.emitPoolBanked out (includeConsolidateWprg := true)
  IO.FS.writeBinFile s!"{out}/pool_spend_q10.wprg" PoolSpend.poolSpendWprg
  return 0

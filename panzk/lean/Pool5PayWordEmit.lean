import PanZk.Pool.Pool5PayWordSlabEmit

/-! `pool5-payword-emit OUTDIR`: write `pool5_payword_d2_s16.wprg` and
`pool5_payword_d12_s16.wprg`, the two PayWord settlement programs
(`PanZk.Pool.Pool5PayWord.pool5PayWordWprg d 16`) that `dreggference-wire` ships
gzip-compressed in `crates/dreggference-wire/artifacts`. A shipped program is current when

    gzip -dc ../../dreggference/crates/dreggference-wire/artifacts/pool5_payword_d12_s16.wprg.gz \
      | cmp - OUTDIR/pool5_payword_d12_s16.wprg

and likewise for depth 2. -/

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  for d in [2, 12] do
    PanZk.Pool.Pool5PayWord.emitPool5PayWordWprg d 16 s!"{out}/pool5_payword_d{d}_s16.wprg"
  return 0

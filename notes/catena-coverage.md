# Catena corpus coverage of the dsig region lowering

Measured with `cargo run --release -p dsig-catena --example corpus_coverage -- <catena-models>/src/catena`
on catena-models `6ba010a` (89 `.hex` files once `qwen35_tile_cuda.hex` is left out; HIP dialect),
catena-lang `dfad874`, dsig-v2 `bce8ee1`. The run took 63 minutes on a laptop.

Sources:
- 4 files are templates that catena-models fills in before compiling, so metacat cannot read them
  as they are: `flux_transformer_dual`, `flux_transformer_single`, `qwen3_tts`, `qwen3_tts_codec`.
- 5 files are model variants that define the same arrows as an earlier file, and are left out:
  `phonon-9`, `qwen35_register_delta`, `state_init_fused`, `state_init_hybrid`, `state_init_moe`.
- That leaves 80 files and 2517 `program` definitions. 2495 of them were attempted, one batch per
  file.

| outcome | definitions |
|---|---|
| lowered to a region | 30 |
| the pruned program does not compile | 1154 |
| a runtime type outside `u64`/`bool` (floats, bf16, memory capabilities, ...) | 648 |
| upstream codegen does not lower it from an entry point (host/launch wrappers, bf16 readers, ...) | 657 |
| an operation outside the fragment (`u64.checked-mul`, `u64.shr`, `qwen35.pow2`) | 3 |
| bool kernel input (`select-u64`) | 1 |
| definition not compiled (`tile.dot.fold`, `wmma.moe.gate-dot`) | 2 |

"Does not compile" counts the compile of the definition's pruned program in this setup: all 80
files together, with no catena-models `prepare_sources` substitutions. It is not a claim that
catena-models' own build rejects these definitions. Most of them are bf16/GPU kernels that would
also fall in the runtime-type row.

The 30 lowered regions use `Add 13, Sub 3, Mul 7, Div 8, Rem 4, Lower 7, NotLower 6, And 2, Or 1,
Gamma 6` and 31 constants. 15 of them use only operations of the Lean region model
(`Dsig.Compiler.PanCatenaWeld.BOp`). The model has no division, remainder or unsigned `>=`, so the
other 15 have no `URegion` term (see `lean/Dsig/Compiler/CatenaRegions.lean`).

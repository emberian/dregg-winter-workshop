# Vendored catena-models sources

Copied byte for byte from <https://github.com/hellas-ai/catena-models> at revision
`6ba010accb0192aaaf531c146bf6ed8295ee6d9c` (MIT OR Apache-2.0). `tests/provenance.rs` checks
these digests against the files and against `src/sources.rs`.

| file | upstream path | SHA-256 |
|---|---|---|
| `memory.hex` | `src/catena/memory.hex` | `f64d0d4c885ab9257b046ac46f24bbe981bb5f3707ebf830636342f7631aad6c` |
| `numeric.hex` | `src/catena/numeric.hex` | `9358ac72b8753f0215eb05c6a74997106879502a22694744ccf330f4d5919a1c` |
| `qwen35_tile.hex` | `src/catena/qwen35_tile.hex` | `097012b7cec81b2934584ed4ef02360444c23f8c9f1abecd9df254a3e368c005` |
| `qwen35_tile_hip.hex` | `src/catena/qwen35_tile_hip.hex` | `3385c3525c37f7c47901384c525887fb7fea9b0ae308541123cc48bf79670901` |

They are the sources catena-models' `catena::program_sources` adds for the HIP tile (besides the
catena-lang core stdlib, which comes from the pinned `catena-lang` dependency itself). To update,
copy the files from a newer catena-models revision, update the revision and digests here and in
`src/sources.rs`, and rerun the crate's tests.

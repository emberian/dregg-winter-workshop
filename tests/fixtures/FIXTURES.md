# Binary Test Fixtures

The repository keeps minimal deterministic binary fixtures for `PTQ1_0` admissibility and `PTJ1` column-court tests:

| File | Size | Purpose |
|---|---:|---|
| `tests/fixtures/winning_tile_ptq1_r128.bin` | `8,741 B` | Honest admissible `128 x 128` `PTQ1_0` tile (`32 B` Merkle root + `TileDisputeBundle`). Used to verify `ModelAdmissibilityGate` admission and `DISPUTE_WINNING_TILE` false-dispute rejection across all selectors (`0..14`). |
| `tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin` | `3,927 B` | Inadmissible stacked Walsh-Hadamard `H_128` `PTQ1_0` tile (Kronecker unfolding rank `1 < 12`). Used to verify `ModelAdmissibilityGate` rejection and on-chain `DISPUTE_WINNING_TILE` model deactivation (`671,887 CU`). |
| `crates/dreggference-col-dispute/tests/fixtures/bonsai_tiles.bin` | `166,400 B` | 40 authenticated Bonsai-27B `PTQ1_0` column tiles (`40 * 4,160 B`, `K = 5120, N = 128`). Used by `svm_e2e`, `http_channel_e2e`, and `scripts/localnet_validator_smoke.sh`. |

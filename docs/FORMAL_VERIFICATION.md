# Formal Verification (`lean/Dreggference/`)

The `lean/` package formalizes the on-chain economic invariants, vault challenge locks, `DRGCHN01` payment channel state machine, single-PDA `ModelManifest` binding soundness (with explicit constructive collision extractors), and `PTJ1` multi-width fraud-court arithmetic in Lean 4 (`v4.36.0`). Every theorem takes deployed `Everyday80` / `Standard128` profile structs and protocol parameters as explicit arguments and instantiates them against the deployed constants in `crates/dreggference-wire/`.

## Module Inventory

| Module | Rust Counterpart | Key Theorems |
|---|---|---|
| `lean/Dreggference/Tactics.lean` | — | Shared `UInt32` / `UInt64` non-overflow, fixed-width LE byte-codec injectivity, and binary `merkleFold` helpers. |
| `lean/Dreggference/VaultInvariants.lean` | `crates/dreggference-wire/src/protocol.rs`, `crates/dreggference-program/src/processor.rs` | `protocolConfig_encoded_length` (`178 B`), `operatorBond_encoded_length` (`148 B`), `modelRecord_encoded_length` (`136 B`), `channel_split_conserves_total`, `dregg_channel_zero_treasury_and_full_worker`, `slash_split_conserves_bond`, `dispute_lock_blocks_withdrawal`, `active_challenge_preserves_total_at_risk` (multi-step advancing-slot trace), `reputation_weight_monotone_in_bond`, `reputation_weight_monotone_in_epochs`, `reputation_weight_capped_by_sqrt`, `deployed_reputation_capped_4x`. |
| `lean/Dreggference/Channel.lean` | `crates/dreggference-wire/src/channel.rs`, `crates/dreggference-program/src/channel.rs` | `run_sound`, `never_overpays`, `stale_refused`, `close_conserves_deposit`, `deleted_nonce_cannot_reopen`, `claimAll_nodup`, `second_claim_refused`, `deployed_accumulator_never_overflows`, `manifestDepthValid_unique`, `extractNodeCollision_sound`, `manifest_binding_extractor_sound` (constructive `extractManifestCollision` witness extractor), `flat_receipt_binds_matrix_idx` (`extractAuxTagCollision`), `manifest_opening_fits_accumulator`, `everyday80_manifest_sound`, `standard128_manifest_sound` (`401 <= 512`, depth `9`, `288 B`). |
| `lean/Dreggference/ColDispute.lean` | `crates/dreggference-col-dispute/src/lib.rs`, `hfhss_wire::col_dispute` | `ptj1JobBytes_eq`, `ptj1WideJobBytes_eq`, `disputeRecordBytes_eq`, `dotQ5_multiwidth_i64_exact`, `deployed_all_four_widths_fit_i64` (exactness across `K in {5120, 6144, 10240, 17408}` with zero `i64` overflow). |

## Verification Scope & Assumptions

The Lean models verify the arithmetic, conservation, monotonicity, lock, replay-window, layout-size, and constructive Merkle collision-reduction invariants of the state transitions (`0 sorry`, `0 native_decide`). Cryptographic hardness assumptions (Ed25519 unforgeability, SHA-256 / TurboSHAKE256 collision resistance, RLWE/LWE hardness) and Solana runtime account-loader semantics sit outside the Lean kernel model and are exercised by the compiled SBF `litesvm` and live `solana-test-validator` integration suites.

## Building

```bash
cd lean && lake build
```

All exported theorems depend exclusively on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

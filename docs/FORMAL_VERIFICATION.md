# Formal Verification (`lean/Dreggference/`)

The `lean/` package formalizes the on-chain economic invariants, vault challenge locks, `DRGCHN01` payment channel state machine, and `PTJ1` multi-width fraud-court arithmetic in Lean 4. Every theorem takes protocol parameters as explicit arguments and instantiates them against the deployed constants in `crates/dreggference-wire/`.

## Module Inventory

| Module | Rust Counterpart | Key Theorems |
|---|---|---|
| `lean/Dreggference/Tactics.lean` | — | Shared `UInt32` / `UInt64` non-overflow and inequality lemmas. |
| `lean/Dreggference/VaultInvariants.lean` | `crates/dreggference-wire/src/protocol.rs`, `crates/dreggference-program/src/processor.rs` | `channel_split_conserves_total`, `dregg_channel_zero_treasury_and_full_worker`, `slash_split_conserves_bond`, `dispute_lock_blocks_withdrawal`, `active_challenge_preserves_total_at_risk` (multi-step advancing-slot trace), `reputation_weight_monotone_in_bond`, `reputation_weight_monotone_in_epochs`, `reputation_weight_capped_by_sqrt`, `deployed_reputation_capped_4x`. |
| `lean/Dreggference/Channel.lean` | `crates/dreggference-wire/src/channel.rs`, `crates/dreggference-program/src/channel.rs` | `run_sound`, `never_overpays`, `stale_refused`, `close_conserves_deposit`, `deleted_nonce_cannot_reopen`, `claimAll_nodup`, `second_claim_refused`, `deployed_accumulator_never_overflows`. |
| `lean/Dreggference/ColDispute.lean` | `crates/dreggference-col-dispute/src/lib.rs`, `hfhss_wire::col_dispute` | `ptj1JobBytes_eq`, `ptj1WideJobBytes_eq`, `disputeRecordBytes_eq`, `dotQ5_multiwidth_i64_exact`, `deployed_all_four_widths_fit_i64` (exactness across `K in {5120, 6144, 10240, 17408}` with zero `i64` overflow). |

## Verification Scope & Assumptions

The Lean models verify the arithmetic, conservation, monotonicity, lock, replay-window, and layout-size invariants of the state transitions. Cryptographic assumptions (Ed25519 unforgeability, SHA-256 / TurboSHAKE256 collision resistance, RLWE/LWE hardness) and Solana runtime account-loader semantics sit outside the Lean kernel model and are exercised by the compiled SBF `litesvm` and live `solana-test-validator` integration suites.

## Building

```bash
cd lean && lake build
```

All exported theorems depend exclusively on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

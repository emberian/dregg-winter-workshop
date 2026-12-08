# Formal Verification (`lean/Dreggference/`)

The `lean/` package formalizes the on-chain economic invariants, vault challenge locks, the `DRGTAB01` PayWord escrow state machine, single-PDA `ModelManifest` binding soundness (with explicit constructive collision extractors), once-only bond-direct slashing, and multi-width fraud-court arithmetic in Lean 4 (`v4.36.0`, no Mathlib). Theorems take protocol parameters as explicit arguments and are instantiated against the deployed constants in `crates/dreggference-wire/` at the end of each module.

## Module Inventory

| Module | Rust Counterpart | Key Theorems |
|---|---|---|
| `lean/Dreggference/Tactics.lean` | (shared) | `UInt32` / `UInt64` non-overflow, fixed-width LE byte-codec injectivity, and binary `merkleFold` helpers. |
| `lean/Dreggference/VaultInvariants.lean` | `crates/dreggference-wire/src/protocol.rs`, `crates/dreggference-program/src/processor.rs` | Account encoded lengths, `payment_split_conserves_total`, the `$DREGG` zero-treasury split, `slash_split_conserves_bond`, `dispute_lock_blocks_withdrawal`, `active_challenge_preserves_total_at_risk`, reputation weight monotonicity and cap. |
| `lean/Dreggference/TabEscrow.lean` | `crates/dreggference-wire/src/tab_escrow.rs`, `crates/dreggference-sdk/src/pq_tab.rs` (`pq_tab_claim_checkpoints`), `crates/dreggference-program/src/pq_tab.rs` (claim split) | `chain_invariant`, `accepted_preimage_is_genuine`, `stale_refused`, `never_overpays`, `refund_conservation`, `closed_is_final`, `no_refund_before_window`, `claim_ignores_expiry`, `honest_checkpoints_accepted`, `voucher_split_pays_exactly`, `forged_preimage_yields_collision` (with the extractor `extractCollision`), `claim_split_conserves`, `pool_funded_escrow_conserves_denomination`, and the `deployed_*` instantiations (`4096`-step claims, `150`-slot windows). |
| `lean/Dreggference/Manifest.lean` | `crates/dreggference-wire/src/receipt.rs` (model manifests) | `manifestDepthValid_unique`, `extractNodeCollision_sound`, `manifest_binding_extractor_sound`, `manifest_opening_fits_accumulator`, `court_width_accumulator_bound`, `deployed_accumulator_never_overflows`, `everyday80_manifest_sound`, `standard128_manifest_sound`. |
| `lean/Dreggference/BondSlash.lean` | `crates/dreggference-program/src/bond_dispute.rs` (`settle_bond_slash`, the `[opslash, worker, receipt_digest]` marker) | `slashAll_nodup`, `second_slash_refused`, `slashAll_keeps_markers`. |
| `lean/Dreggference/ColDispute.lean` | `crates/dreggference-col-dispute/src/lib.rs`, `hfhss_wire::col_dispute` | Column-court layouts, exact `i64` inner products across the admitted widths, `Dispute58` arithmetic over `Q_STREAM`, `Ed448` equivocation and computational-fault slashing soundness. |
| `lean/Dreggference/EnclaveQuorum.lean` | attested shard quorum | Measurement pinning, failure-domain diversity caps, collusion privacy, Berlekamp-Welch unique decoding. |

## Verification Scope & Assumptions

The escrow model treats the PayWord step as an arbitrary function `H : D -> D`; on chain it is one `sol_keccak256` call over `"DTABPW01" || tab_id || chain_id || x`. The theorems assume nothing about `H`: the forgery statement returns an explicit collision of `H`, so its security content is exactly the collision resistance of that hash. Cryptographic hardness assumptions (Ed25519 / Ed448 unforgeability, SHA-256 / Keccak-256 collision resistance, RLWE/LWE hardness), the byte-level account codecs of the escrow, token-program behaviour, and Solana runtime account-loader semantics sit outside the Lean model.

## Checking

```bash
cd lean && lake build
```

The modules contain no `sorry`, no `native_decide`, and no added axioms.

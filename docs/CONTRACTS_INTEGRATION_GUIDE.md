# Contract integration

Use the Rust SDK for account order, PDA derivation, instruction bytes and native Ed25519 offsets. The payment program uses little-endian integers. A fresh local deployment needs a loader ProgramData account with an upgrade authority and an executable column court. [SDK builders](../crates/dreggference-sdk/src/lib.rs) · [Wire layouts](../crates/dreggference-wire/src/protocol.rs)

## Submit and respond

1. Register the model and bond the operators. Initialize configuration with the upgrade authority and the deployed court address.
2. Submit SOL or SPL escrow. The program freezes the active registry with its weights. Once the first produced slot at or after the two-slot delay is available, call `ix_assign_committee`. The assigned operator keys are in the job account. The user can attach its committed input once.
3. For a masked matrix, the input CID is the SHA-256 row-tree root and the output CID is the SHA-256 cell-tree root. The public worker verifies the registered PTQ1 weight tree. For a diagnostic text job the user submits a DFC2 ciphertext commitment and shares the one-time prompt key through the assigned Noise mesh.
4. The owner signs the HRW worker assignment and retires the private episode. Each custodian verifies the retirement certificate and independently checks the selected worker’s public output before signing the canonical response digest. Send `ix_response_attestation` immediately before `ix_post_response` in one transaction. Pass the three bond accounts in committee order.
5. An optimistic response can settle after its challenge window. Use the token-specific builder for SPL escrow. Eager diagnostics require zero escrow. A verified diagnostic has no payout.

## Refund, erasure and disputes

The user can cancel an unanswered job after 1,500 slots using `ix_cancel_expired_job`. After settlement or refund, `ix_close_job` returns job and escrow-vault rent. SOL returns to the user. For SPL, provide the original mint, its token program, and a recipient token account owned by the user.

The user opens an erasure challenge on the entire assigned committee. Each member can independently submit the transition core, previous heads and its own engine signature using `build_post_liveness`. The third member finalizes the new aggregate root. A relayer can submit the same complete 1,072-byte certificate in one proof buffer. Timeout debits only non-submitting members and makes escrow refundable.

For an attested masked-matrix result, allocate a 198-byte court case and call `ix_open_column_case` during the response window with a 0.01 SOL deposit and the three bond PDAs. The job PDA signs the statement to the court. Import all 40 tiles into a PTC1 column cache, then judge a row and cell opening. `ix_slash_from_col_dispute` consumes a matching fraud verdict, slashes all three signers and returns the deposit. After 1,500 slots `ix_release_column_case` releases an unproven case and compensates the owner for the delay. The case creator can reclaim rent after the job clears the hold. [Court formats](DARKFBA_AND_DISPUTE_CU.md)

The current wire sizes are 198 bytes for configuration, 3,085 for the operator registry, 148 for a bond and 1,741 for an assigned job. An unassigned job also contains the 3,085-byte snapshot. Proof-buffer and verification-state headers are 59 and 86 bytes respectively. These versioned accounts require a fresh deployment or an explicit migration.

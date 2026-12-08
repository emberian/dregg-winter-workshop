# stream_reinspire lane B review notes (read-only)

File drifted by about +21 lines during the review (another agent editing); line numbers below are as read, +-21.

Read in full: colshard.rs (1-788), sketch_io.rs (1-1452), stream_reinspire.rs from the SketchBundle section (~4400) through packed decrypt (~6730).
Skimmed only: tests ~6740-8140 and ~8240-8360; read: 8143-8240, 7948-8140, 8362-8680.
Not read: file tail after ~8680 (outside lane unless it grew), ntt_q_simd.rs beyond dot_q/acc_lazy helpers.

## Findings
1. Sketch retirement is not durable and there is no store: sketch_io.rs has no file I/O at all (no OpenOptions, fsync, rename, mode). PackedSketchRecord has no retired flag (decode hard-codes retired=false, sketch_io.rs:310); encode refuses only a sketch already retired in memory (:233). A copy written before the failure re-arms on decode.
2. No integrity over record body: PackedSketchRecord::decode checks only packed_mask_public_digest (seed, layer, rows, block_cols, w_digest, params, a1, a2). rho, u, c_rows, delta_bits, msg_abs_max, noise_bound, col norms are unprotected. SketchBundle has no digest at all. Bit rot => honest replies rejected => sketch retires, blamed on worker.
3. SketchBundle::decode amplification: rho_live(.., n_cols) per probe, n_cols<=2^24 (check_ranges), tau<=64, file size independent of n_cols.
4. StreamParams.validate()/is_production() do not tie (n,q_bits,z_bits,ell) to profile; dims are pub; fetch gate (sketch_io.rs:932) relies on is_production.
5. PackedDirectStreamSketch::state_bytes omits rho, includes phantom 32 B seed.
6. Secret-derived temporaries not zeroized (a = s*a_tb per tile, phase/a1_hat/a2_hat in decrypt).
7. tau floor absent in PackedSketchRecord::new/decode and build_tau.
8. decrypt_colshard consumes pending on TooFewShards.
9. PIR fetch accepts server-chosen all-zero mask (is_zero only enforced in PackedSketchRecord::new).

## Sound
Ledger logic (keyed layer,packed_rows,block_cols; marks send_rows incl. padding; window check before marking), disjoint slots r*bc..r*bc+rem, noise stream domain separation, verify binds row_offset/send_rows via rho/u/c slices, query_binding in colshard, colshard MDS check, limb recombination, i64 bounds (2^20*127*15 ~ 2e9), dot_q chunking (2048 terms, <2^127), scan_mod_q 29-bit limbs, lazy accumulation 63*Q+Q < 2^64, PIR record Merkle binding, 7-bit pack/unpack canonicality.

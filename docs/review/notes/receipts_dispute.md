# receipts_dispute review (stream_dispute.rs, worker_ed448.rs, receipt_pq.rs)

Read in full: receipt_pq.rs (1-121), stream_dispute.rs (1-5142, tests skimmed after 3975),
worker_ed448.rs (1-1781, tests skimmed). Followed into http_node.rs (charge_tab, TabCharge,
packed handler, dispute58_defense_for_case), wire/receipt.rs, program/bond_dispute.rs admit_receipt,
program/ed448_slash.rs, wire/ed448_slash.rs (verify_comp_fault_witness), colshard.rs, court_watcher.rs.

## F1 HIGH  packed batch receipt is bond-disputable but the worker retains no defense for it
- http_node.rs ~2519-2555: packed Ed448 receipt has m_rows = packed_rows (R), y_root = y_batch_root
  (build_y58_tree over all R*n cells), single-row ksk_root.
- stream_dispute.rs:3139-3147 produce_packed_row_d58_sigs_and_defenses retains ONLY per-row defenses:
  m_rows: 1, y_tree over one row's slice.
- http_node.rs:2002-2013 find_defense_by_y_root requires d.m_rows == case m_rows and d.y_tree.root()==y_root.
  A bond-direct case on the batch receipt has m_rows=R, y_root=batch root -> no match -> Ok(None) ->
  court_watcher.rs:165 "no retained defense" -> worker cannot WORKER_OPEN_Y -> WorkerTimeoutY slash.
- bond_dispute.rs admit_receipt: m_rows 1..=256 accepted, no packed awareness; v2 path needs only the
  client QAUTH sig + accepted ML-DSA job. The client holds all of it (bundle has receipt+pq).
- Result: a client can slash an honest packed worker (finder share goes to tab payer = client).
- Not traced: whether a registered on-chain model for a packed matrix is accepted end to end.

## F2 MEDIUM  commitment slot (channel, seq) omits matrix_idx: colshard limbs vs equivocation guard
- worker_ed448.rs:358-367 commitment(): session_id=channel, round_or_step=seq. Receipt digest (incl.
  matrix_idx, y_root) is only payload_digest. wire equivocation_fraud_digest (ed448_slash.rs:131) keys the
  slot on (kind, epoch, session_id, round, accused).
- colshard.rs:529-560 a shard worker answers every limb with a distinct receipt under ONE auth
  (same channel, same seq, different matrix_idx).
- WorkerEd448Signer.sign_commitment (worker_ed448.rs:1176-1222) keys records on (channel, seq): limb 2 is
  EquivocationRefused. If an operator signs commitments some other way, two honest limb commitments are an
  on-chain equivocation proof (check_equivocation_pair) against an honest worker.

## F3 MEDIUM  Ed448 CorruptStreamColumn commitment has no on-chain computational-fault consumer
- wire/ed448_slash.rs:1165 verify_comp_fault_witness accepts only DROPLET_FREIVALDS, DROPLET_SIGNED_RESPONSE,
  FOUNTAIN_SCRAPE_PARITY; each checks stmt.kind (787, 858, 1033) and none is CorruptStreamColumn.
- stream_dispute.rs:3223 "DRGD58P1" aux blob and StandaloneDispute58Proof (doc: "bond-slashing opening
  proof", 3152) have no consumer: rg DRGD58P1 hits only the producer; dreggference-program has no use of the
  standalone OP_OPEN_DISPUTE verdict (source_record is zero -> only a DRGD58CL tombstone).
- worker_ed448.rs:20-25 and stream_dispute.rs:3244-3247 claim the commitment + column-dispute evidence is what
  slashes ("mirroring on-chain SBPF verification"). On chain the commitment can only serve equivocation.

## F4 MEDIUM  signer journals the commitment before later failures; TabCharge refunds the seq
- http_node.rs:2555 sign_receipt_and_commitment fsyncs (worker_ed448.rs:1219) before cache_defenses (2601,
  can fail on defense journal / byte budget), produce_packed_row_d58... `?`, and the PQ key divergence
  check, all `?` returns. TabCharge::drop (http_node.rs:1283-1296) restores last_seq=prev_seq.
- Client retry of same seq: new issued_slot (checked_receipt_slot) and new roots -> EquivocationRefused
  forever; seq is only usable again after the client skips it.

## F5 LOW-MED  signer eviction is global lowest-seq, not per channel / LRU
- worker_ed448.rs:1108-1125 evict_order BTreeSet<(seq, channel)> pop_first. Once full, a new channel's low
  seq is the first popped: its own just-signed record is evicted at once and retired_through[ch]=seq is set.
  Same-seq retry then returns SlotRetired, not the cached signature. High-seq old entries are never evicted.
  retired_through is never pruned (unbounded map, one frame per channel on every compaction).

## F6 MEDIUM-LOW  challenger driver is not a function of on-chain state (doc says it is)
- stream_dispute.rs:1424-1425 vs 1604-1607: case_kind, picked_chunk, resolved_step_local are locals.
  After a restart, WaitingPickChunk runs pick_bad_chunk_args(Unselected) -> honest_dots None -> unwrap_or(0)
  (1693-1696) picks chunk 0; FinePosted then returns Err (picked_chunk None, 1707) or concedes
  (resolve_bad_step_args None -> claim timeout 1744-1761) -> worker exonerated. state has CASE_KIND and
  PICKED_CHUNK offsets (court_worker_dots reads CASE_KIND at 2079).

## F7 LOW  shared client gate leaves worker/model_id/matrix_idx/m_rows to each caller
- stream_dispute.rs:226-259 and worker_ed448.rs:260-291 check sig, QAUTH, roots, slot, b* only. QAUTH does
  not bind worker/model/matrix/rows. bonsai_engine.rs:2392 and 2680 verify_receipt_pre_decrypt check only
  m_rows. Callers that check all four: stream_failover.rs:1435, colshard.rs:check_receipts,
  dpw_packed_gpu.rs:1850, bonsai_engine.rs:5166, 5945. A wrong model_id/matrix_idx/m_rows makes the receipt
  undisputable on chain (digest uses model.model_id, bond.operator; b* depth from m_rows).
- Evidence-level: PendingDispute58Evidence::verify_admissibility (2368) and drive_dispute58_court (926) never
  compare receipt.m_rows to the challenger (the Ed448 variant does at 1032).

## F8 LOW  vacuous / unbound attribution checks in packed path
- 3701-3709: expected_worker_ed448_pk = Some(evidence.worker_receipt.worker) compares the receipt to itself.
- PendingPackedDispute58Evidence::verify_admissibility (3392) verifies per-row open sigs under
  evidence.worker_ed25519, a field of the evidence; the Ed448 receipt body never binds that key.

## F9 LOW  journal tags are unkeyed BLAKE3 (worker_ed448.rs:571); no monotonic anchor
- Truncating whole records at a frame boundary, or restoring an older snapshot, is accepted silently and
  re-opens (channel, seq) slots: equivocation after rollback.

## F10 LOW  Ed25519 L1 receipts have no equivocation guard
- SignedStreamReceipt::sign_with / produce_signed_stream_receipt sign any receipt; only the Ed448 path has
  the journal. Harmless for bond-direct slashing (each receipt slashable on its own) but receipt_pq.rs:63-68
  "same anti-equivocation discipline" applies to Ed448 only.

## Sound
- QAUTH message/wire, verify_strict on both curves, canonical decode of Ed448 keys.
- Ed448 receipt body/digest and PQ key hash binding (sign_with sets pk before digest; from_bytes checks hash).
- Ed25519 vs Ed448 verify_against_client_auth bind the same QAUTH fields and slot window.
- receipt_pq.rs: deterministic ML-DSA, domain-separated kinds, seed derivation.
- Challenger cell location, Case A/B selection, leaf index order (row*dim_n+col, q_idx=row*steps+s,
  ksk_row_chunks[row][s], h_col_chunks[col][s]) match the apply_* functions exercised by the tests.
- Journal replay, torn tail truncation, flock, compact.tmp promotion (compaction happens before any signing,
  so the promoted image cannot roll back newer signatures).

## Not reached
- dark-pouw leaf encodings (hfhss dispute58 host builders); on-chain packed-model registration;
  DPW GPU path when no qauth is configured (dpw_packed_gpu.rs:1849-1870 accepts with no stream receipt).

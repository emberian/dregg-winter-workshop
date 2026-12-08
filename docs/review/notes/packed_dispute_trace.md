# Packed batch receipt dispute trace (tree at HEAD 527db26b + uncommitted edits; read-only)

VERDICT: NO on the current tree. The earlier finding is stale: HEAD 527db26b ("batch dispute defense") added a batch-level defense.
Residual honest-worker-slash routes exist only under operational/config conditions listed at the bottom.

Paths below are relative to dreggference/crates unless noted (hfhss = hfhss/crates). Line numbers drift; names are authoritative.

## 1. Receipts the packed path signs (CONFIRMED)
- dreggference-node/src/http_node.rs execute_packed_query (~2827). Only signed artifact: Ed448 WorkerStreamReceipt (~2937-2958, signed ~3018-3023 via sign_receipt_and_commitment), m_rows = req.query.packed_rows (R), y_root = build_y58_tree(y_row_major).root() over R*n cells (~2922), b_star_root = resp.dispute58_b_star_root() over R*n cells, query_root = req.query.dispute58_query_root(), ksk_root = ksk_upload_dispute58_root([upload]) (single upload). Returned in PackedEd448ReceiptBundle (binwire.rs ~721).
- No Ed25519 StreamReceipt is signed in the packed path. If ed448_signer is None there is no signed receipt at all (placeholder sha256 "DRGPACK/RCPT/v1", ~2962), so nothing is bond-slashable.
- Per-row Ed25519 statements: produce_packed_row_d58_sigs_and_defenses (stream_dispute.rs ~3116) signs packed_row_open_statement (~3046; DRGD58OP1 body, m_rows hard-coded 1) per row; returned only when court_id != 0 (http_node ~3004-3008). They feed the standalone OP_OPEN_DISPUTE (dreggference-col-dispute/src/lib.rs require_standalone_open_sig ~67-100, opens with source_record=[0;32]). Not connected to bond slashing: settle_bond_slash (program/src/bond_dispute.rs ~685-691) requires the case SOURCE_RECORD == the bond record; a standalone case has zero there -> TileDisputeFailed.

## 2. Batch receipt vs admit_receipt (CONFIRMED by field comparison)
- Worker body: worker_ed448.rs WorkerStreamReceipt::body (~258-274) = 289 B: channel|ed448_pk|model_id|matrix_idx|m_rows|seq|issued_slot|query_root|ksk_root|y_root|b_star_root|fee|mldsa44_pk_hash. Chain: dreggference-wire/src/receipt.rs WorkerStreamReceiptBody::encode (~342-358) is byte-identical layout. digest = sha256(SRCPT/v2 || body); digest_in uses SRCPT/v4 + program_id + genesis.
- Chain rebuild: OpenBondDisputeArgsRef::into_receipt (~931) copies tab, matrix_idx, m_rows, seq, issued_slot, roots, fee; receipt_digest (~948) -> v2 body when worker_binding is Some. `worker` is replaced by bond.operator but the v2 body carries binding.ed448_pk instead, so it does not enter the digest.
- v2 path (bond_dispute.rs admit_receipt ~307-329): identity.verified, operator, ed448_pk, mldsa44_pk_hash checked against OperatorNodeIdentity; client Ed25519 QAUTH checked by precompile over qauth_message(_in) (receipt.rs ~102/123: tab, seq, query_root, ksk_root, min_slot, fee). ML-DSA job over SATTS||digest is consumed in open_bond_dispute -> pq_receipt::consume_accepted (program/src/pq_receipt.rs ~222) requiring state ACCEPTED, owner=challenger, operator, receipt_digest equal. Worker attests with pq_key.attest_in (node/src/receipt_pq.rs ~74) over the same digest. (I did not read attest_kind_in internals.)
- v1 (Ed25519 worker sig) is impossible for a packed receipt: the packed path never produces one.
- Bounds: admit_receipt rejects m_rows==0 or > MAX_STREAM_ROWS (=256; hfhss-wire col_dispute.rs ~552), zero roots, y_root==b_star_root. Packed staging caps packed_rows <= min(256, ring_n) (http_node ~2773). Dims come from the registered ModelRecord / manifest (admit_receipt ~369-428), not from the receipt; court valid_dispute58_dims (col_dispute.rs ~1457) re-checks m<=256, k,n % TILE, caps.

## 3. query_root shape (CONFIRMED)
- stream_reinspire.rs PackedStreamBatchQuery::dispute58_query_root (~4909) = build_q58_tree(&b_packed, packed_rows, k) with leaves hash_q_leaf(t, s, chunk), index t*(k/16)+s. Court Case B (col_dispute.rs apply_resolve_case_b_step ~1988): q_idx = row_t*steps_per_row + s, d_q = tree_depth(m_rows*steps_per_row), leaf hash_q_leaf(row_t, s, chunk). Identical shape with (m_rows, dim_k) = (R, k). So the court can open the batch tree; an honest worker is not convicted by a shape mismatch, and the tree is not unopenable. Per-row trees (m_rows=1) are a different root, used only for row statements.

## 4. Relation (CONFIRMED structurally)
- scan_packed_slice (stream_reinspire.rs ~5937) -> scan_mod_q(b_packed, w, rows) (~3098): exact integer GEMM B(R x k) * W(k x n) mod q, same function family as unpacked. Defense query_b = b_packed (centered), eval_case_b_column_dots (stream_dispute.rs ~503) uses row_t*dim_k offset and the same eval_case_b_sub16 as the court. Not executed by me; existing tests (below) cover equality on small shapes.

## 5. Watcher with no defense (CONFIRMED)
- court_watcher.rs defend_case (~178-199): Err("no retained defense ...") -> CaseJob::run (~402-405) counts defense_errors, retries next scan. Nothing else answers: only CourtWatcher/`defend` (main.rs ~2203, warning at ~2274 if --court-id is missing: "goes unanswered and is slashed as a worker timeout"). apply_claim_timeout (col_dispute.rs ~2098): WaitingWorkerY -> SlashWorker / WorkerTimeoutY; deadline = now + 4,320 (init ~1578, apply_open_b_star ~1621).
- Current batch lookup: http_node.rs dispute58_defense_for_case (~2397) -> find_defense_by_y_root (~2320, cache then journal) -> locate_defense (~1444): bundle = R single-row defenses then the batch defense (m_rows=R); matches d.m_rows==case m_rows && dim_k && dim_n && y_tree.root()==y_root. execute_packed_query pushes packed_batch_defense (stream_dispute.rs ~3086) when packed_rows>1 (~2994) and journals it BEFORE signing (cache_defenses ~2453, called ~3003; signing ~3018). Model: Batch place iterates row slots 0..R of the packed geometry and falls back to the unpacked model (~2411-2448).

## 6. Money (CONFIRMED)
- Slash pays via tab_finder (bond_dispute.rs ~445): body = TabPayerProof -> finder = the tab's PAYER; empty body -> only after payer priority window, finder None, treasury takes everything. Challenger as such gets only its escrowed bond and rent back (settle_bond_slash doc ~654). Split compute_slash_split (wire/protocol.rs ~398): slash_total = bonded*slash_bps (DEFAULT 5000), finder 10% (SLASH_FINDER_BPS), 90% treasury.
- Cost: challenger escrows 0.01 SOL (CHALLENGER_BOND_LAMPORTS 10,000,000), escalating to base*(1+active) from 4 active disputes (protocol.rs ~75; top-up in open_bond_dispute ~607-619); forfeited to the worker on exoneration; plus tx fees, ML-DSA job txs (7 sequential txs per MIN_DISPUTE_WINDOW doc), and the receipt fee already paid. Attack is only profitable if a defense is missing/unanswered; with a retained defense and running watcher the challenger loses the bond.

## 7. Unpacked path (CONFIRMED)
- execute_query (http_node ~2474): m_rows from request, rows <= staged uploads <= layer max_rows (stage_session_ksk ~1796-1809); respond requires upload.len()==rows. Receipt = Ed25519 SignedStreamReceipt (v1) with m_rows = query.rows (stream_dispute.rs ~385); cache_defenses(vec![defense]) with ONE defense m_rows=query.rows (stream_dispute.rs ~395). locate_defense non-batch arm matches. No gap. Case A also reachable (per-row KSK, ksk_root over `rows` rows).

## 8. Tests
- bonsai_engine.rs court_watcher_defends_dispute58_from_restarted_defense_journal (~13042-13313): R=4 packed batch; part "Fable #2" (~13247-13312) opens an OPEN_FROM_PROGRAM case on the batch receipt (m_rows=4, cell (3,13)), asserts batch defense found after worker restart from journal, defend_case -> ExonerateWorker. Limits: uses the in-process Dispute58CourtProcessor, calls execute_open_from_program directly (bypasses admit_receipt/ML-DSA/precompile), the challenger goes silent so Case B coarse/fine/step rounds are NOT exercised on the batch defense.
- stream_dispute.rs packed_multi_row_standalone_dispute58_case_a_case_b_and_honest_exoneration (~4970): R=4 but per-row m_rows=1 standalone statements.
- bonsai_engine.rs ~12607/12792/12853 use server.packed_defenses (per-row evidence).
- dreggference-sdk/tests/svm_e2e.rs: SyntheticDispute58Fixture m_rows=2 (~1546), tests worker_receipt_v2_opens_without_worker_ed25519... (~1736), bond_dispute58_cpi_slash_release_and_honest_worker_isolation (~1867; honest fixture ~2306): real program binaries via LiteSVM, OPEN_BOND_DISPUTE + CPI + Case B on-chain with m_rows=2, but synthetic data, not the HTTP packed path.
- No test composes: HTTP packed batch receipt R>1 -> real OPEN_BOND_DISPUTE (admit_receipt) -> full Case B rounds answered by the watcher. No unit test of locate_defense found.

## Residual conditions where an honest worker could still be timeout-slashed (SUSPECTED unless noted)
1. Worker not running the court watcher (no --court-id): CONFIRMED by main.rs warning.
2. Model registered with h_mat_root == 0 (allowed: processor.rs ~494 couples h root zero with case_a_len 0): dispute58_defense_for_case needs model.h_mat_root()==h_root, never true for zero -> Err on EVERY path (packed and unpacked). Not read: whether deployments ever register that way.
3. Registered h root equal to neither a served packed row-slot root nor the unpacked H' root -> same Err.
4. Restart recovery recomputes PackedModelCommitments (heavy) inside the 4,320-slot window; not measured.
5. R=256: 257 defenses > MAX_DEFENSES_PER_RECORD (defense_journal.rs ~41, encode_record ~508) -> cache_defenses Err before signing: fail-closed refusal of the query (no receipt, no slash), but R=256 packed queries are unservable with a journal.
6. Detection gap, not honest-slash: batch Case A is unreachable for R>1 because ksk_root is a 1-row tree (depth 0) while the court verifies the ksk row path at depth tree_depth(R) (col_dispute.rs ~1697/1759, merkle_verify_with ~1284), so a b*-vs-H'*ksk fraud on a batch receipt cannot be adjudicated on the batch root. The batch defense's ksk_rows: vec![ksk; R] is therefore moot.

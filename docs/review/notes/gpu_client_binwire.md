# Review notes: dpw_packed_gpu.rs, binwire.rs, inference.rs, dsketch.rs, onion_transport.rs, admissibility.rs

All paths under dreggference/crates/dreggference-node/src/.
Read in full: dpw_packed_gpu.rs 1-2800 and the mock worker part of the tests (2797-3090), the remaining test bodies (3090-4230) only skimmed by test name;
binwire.rs, inference.rs, dsketch.rs, onion_transport.rs, admissibility.rs in full.
Note: cli_total.rs was being edited live while I read (line numbers moved; a new "--program-id requires --worker-operator/--mldsa44-pin" check appeared at ~872).

## Findings (ranked)

1. [medium, CONFIRMED] A tab can pay with no disputable receipt. dpw_packed_gpu.rs:1847-1873 requires the ML-DSA stream receipt only `if let (Some(qauth), Some(qa_cfg))`;
   with `cfg.qauth == None` (default, :417) a reply with `has_stream_receipt == NONE` passes and the tick is paid (:1949-1955). Only the 315 B Ed448 WorkerReceipt
   (no client QAUTH, no ML-DSA key) is checked. cli_total.rs:538-550 allows `--tab-session` without `--dispute-keypair`. Fix: make attach_tab_payer fail unless cfg.qauth is Some
   (or require it at CLI), and treat "pay" as requiring a verified WorkerStreamReceipt.

2. [medium, CONFIRMED] WorkerReceipt.y_col_merkle_root and the response y_root / per_row_y_roots are never bound. :1835-1843 checks verify_strict, pubkey, manifest, layer_idx,
   query_sha256, b_star_sha256, seq; `y_col_merkle_root` is never compared to anything. b_star_sha256 hashes resp_bytes[8..len-32] (:1833) so the response's own y_root (last 32 B) and shape are outside it.
   Without qauth nothing authenticates resp.y_root. With qauth only `sr.y_root == resp.y_root` (:1859). per_row_y_roots are only checked non-zero (:1793) and returned unauthenticated
   (never consumed elsewhere in src). Effect: the column-dispute commitment can be junk while the client still pays. Fix: require worker_receipt.y_col_merkle_root to match what the client
   derives/accepts, and bind per_row roots to y_root (or drop them).

3. [medium-low, CONFIRMED] A global manifest pin disables the per-group check instead of adding to it. :1829-1832 `expected_manifest = cfg.expected_manifest_root.unwrap_or(req.expected_group_manifest_root)`.
   With a pin the receipt must carry the pinned root, and the per-group root (which commits gid, layer_id, name, k, n, weight digest, scale mode, computed at :1413) is never compared.
   The sketch still enforces the weights, so this is defence-in-depth loss, not a break. Fix: check both.

4. [low-medium, CONFIRMED] No total deadline on worker reads. :1060-1061 sets a per-syscall 30 s timeout; read_dpw_frame_bounded (:254-285) loops read_exact over up to
   `max_reply` bytes (several MB for n_cols 16384, R=8, 8 queries per barrier). A worker that drips one byte per 29 s stalls the client for ~years while the connection is "alive".
   Same through BlindTunnel. Fix: wall-clock deadline per frame.

5. [low-medium, SUSPECTED] DRGSKT04 "authenticated" is unkeyed BLAKE3 (dsketch.rs:116-118, :248, :292), and validate_packed_record (:461-495) checks only w_digest + derived layer params + non-degenerate;
   it does not recompute probe images or the mask from the weight (stated in its doc, :458-460). The doc of load_dsketch (dpw_packed_gpu.rs:1153-1154) says "Every entry is authenticated and checked against its actual quantized weight".
   Anyone who can write the file (or a worker that can reach it) can install probes it knows with images computed for a different weight, rewrite the index digest, and pass validation. Needs local write
   access, hence SUSPECTED. Fix: HMAC the container under a client-local key, or recompute images for at least a sampled row at load.

6. [low, CONFIRMED] QAUTH seq restarts at 1 on every connection (dpw_packed_gpu.rs:1136, :1686) while `channel` is per-dispute-config and reused. Stream receipts and commitments are keyed (channel, seq)
   (worker_ed448.rs:360-365 `session_id: channel, round_or_step: seq`). A second run on the same channel asks an honest worker for a second, different statement at (channel, seq=1):
   either the worker's anti-equivocation refuses (DoS) or it signs and looks equivocating. I did not read the C++ side. Fix: persist next seq with the channel.

7. [low, CONFIRMED] QAUTH freshness is checked against a constant. cli_total.rs passes `current_slot: d.min_slot` and `max_slot_skew: 64`; the client's `observed_slot` is that same constant
   (dpw_packed_gpu.rs:1863-1865 -> worker_ed448.rs:284-287). A worker without a slot clock sets issued_slot = qauth.min_slot (dark-pouw-worker.cpp:341), so freshness is tautological; a worker with a clock
   issues max(current, min_slot) and a long run is rejected client-side once chain slot > min_slot+64. Fix: feed a real slot into the client.

8. [low, CONFIRMED] Fee binding is only enforced in the CLI. DpwPackedQAuthConfig.fee_per_query and DpwPackedTabPayer.fee_per_query are independent in the library (attach_tab_payer :1248 does not compare);
   cli_total.rs:939-950 checks. A library user can sign receipts for fee A and pay fee B.

9. [low, CONFIRMED] Pay-before-verify is possible only in the claim path: attach_tab_payer :1274-1297 releases a tick (`prepay`) before any answer when the worker sets
   DPW_TAB_REG_FLAG_CLAIM_REQUIRED, and a worker can set it on every reconnect. Bounded to about one unit_price per connection and counted against later fees. Also
   `resynced_ticks += ack.delta_ticks` (:1264, :1291) adds an unvalidated worker u32 (pay_tab_tick only checks highest_tick and delta != 0, :1625); a worker returning delta=u32::MAX twice
   panics debug builds / wraps counters in release. Telemetry only.

10. [low, CONFIRMED] Worker-controlled error text reaches the user verbatim (decode_error_msg :336-339 -> client_err at :1070, :1226, :1443, :1578, :1615, :1934, :2031): up to 64 KiB UTF-8 incl. ANSI escapes. No secrets involved.

11. [low, SUSPECTED] onion_transport.rs:50-66 packed_query_reply_len omits MLDSA44_SIG_LEN (2420 B) although QueryPackedCompactBinResp::encode (binwire.rs:774-791) writes commitment_pq_sig.
    The unit test (:437-456) recomputes the same formula and never calls encode(), so it cannot catch it. The integration test (tests/onion_stream_infer.rs) passes, so cell-rounding slack may cover it. If not, the exit cannot seal the reply
    ("a longer one cannot be sealed", :140-142) and the client sees only "reply stream did not complete".

12. [low, SUSPECTED] onion: request and reply length are visible as tick counts: call_raw provisions reply_ticks from reply_len (a function of rows and n_cols, i.e. the matrix) and sends ticks proportional to the request;
    "constant rate" cover covers timing, not number of ticks per request. I could not read dregg-onion. Also a panic in the exit handler leaves `processing` set (:345, never removed) and window_base never advances,
    so later ticks beyond base+64 are dropped (permanent stall of that bridge). forward_to_worker (:411-430) returns only the last reply frame.

13. [low, CONFIRMED] binwire.rs:136 DrgBinFrame::read_from allocates `vec![0u8; payload_len]` up to 32 MiB from the header before any payload byte arrives (the DPW reader is chunked, :275-283); reserved header bytes 12..16
    are ignored (non-canonical frames accepted). Server-side only (client of DRGBIN is trusted-worker). Fix: chunked read, require reserved == 0.

14. [info, CONFIRMED] admissibility.rs ModelAdmissibilityGate is not called from any non-test code (only inference.rs:302 verify_registered_weights, itself uncalled). Docs claim "BEFORE serving a registered model".
    Also check_with_weights (:148-173) returns Ok for an already audited (model_id, root, k, n) without re-checking the supplied weights against the root, and admit_verified_root (:67) is an unverified insert.

## Off-by-default / optional checks (what each disables)
- cfg.expected_mldsa44_pk_hash = None (dpw_packed_gpu.rs:419, check :1097-1108): HELLO's ML-DSA key is accepted if it hashes to its own announcement; receipts can be unslashable; zero-pin refusal only runs under Some. CLI now (cli_total.rs ~872) refuses a remote worker with --program-id and no pin, but a run without --program-id still has none.
- cfg.qauth = None (:417): no QAUTH, no stream receipt required (a sent one is rejected, :1871), no slot check, no client-signed binding; only the Ed448 WorkerReceipt is checked. CLI allows --tab-session without --dispute-keypair.
- cfg.expected_manifest_root = None (:416) means per-group check; Some replaces it (finding 3). expected_worker_pubkey is mandatory (connect_pinned signature) - good.
- tab_payer = None: queries are served with no payment and no gating (library); attestation = None: Tab registration carries no funding attestation (worker side may require one).
- DirectTcp transport is plain TCP (no confidentiality/auth; end-to-end checks cover integrity); the blind tunnel is opt-in (`--blind-tunnel`).
- dsketch None: sketch built locally from OsEntropy (fine). With a file: unkeyed integrity only (finding 5). Only the ColMaxNorm7 path builds/validates sketches (:1460); other scale modes register but have no client-side sketch, so project_rotated_packed refuses them (:2284).
- QueryPackedCompactBinResp (binwire.rs:750-755): ed448_bundle is Option, per_row_d58_open_sigs are never verified at decode; consumers must check (bonsai_engine.rs:5159 does for the bundle, not read by me).
- SessionBind None = "unbilled session" (binwire.rs:361, :538, :623 "all-zero for an unbilled query").
- compact_receipts = true / barrier_multi = true / prestage_next_session = false are defaults (functional, not security).

## Order of verify / decrypt / pay (client loop) - sound except as noted
verify_packed_reply (:1751-1916): shape -> WorkerReceipt (own query hash, own manifest, own layer, b* hash, seq strictly increasing) -> stream receipt vs the client's own QAUTH
(channel, seq, fee, query_root, ksk_root, model_id, matrix_idx, m_rows, y_root, b*_root, worker key, ML-DSA hash) -> sketch -> decrypt. Payment only after (:1949, :2088-2094; barrier ticks ride with the next barrier).
A rejected barrier releases nothing; duplicate/replayed sub-replies fail query_sha256 (payload includes sid, gid, fresh ciphertext, qauth seq) and seq <= last_receipt_seq.
Allocation from worker data: frame length capped by client-computed max_reply (:1731-1739, :2022-2023), chunked read; response unpack_bits requires exact length before allocating (stream_reinspire.rs:3108); all offsets use checked slices. No unbounded allocation found.

## Read and found sound
- DPW frame reader/writer, HELLO parsing (trailing bytes rejected, Ed448 pin, key hash), REGISTER_PACKED_GROUP (scales hash compared, :1454), STAGE_PACKED_KSK (ksk_root compared, :1590), PAY_TAB_TICK ack checks, multi header echo (:2047), sub-reply framing (:2071-2081).
- binwire.rs decoders: all counts go through take() before any allocation; packed_q_len and rows*ell*ring_n are checked_mul; trailing bytes rejected; SessionBind decode.
- inference.rs: DRGSKT03 legacy loader length checks and signer pinning (check_signer :758-781); mmap size check; tile arithmetic bounded by actual byte lengths. LlamaDarkPouwBridge blocks DPW_* env override.
- dsketch.rs container: footer/index bounds (index_offset + index_len == size - footer), contiguous non-overlapping entries, duplicate-name rejection, max entry 256 MiB, tempfile mode 0600, retire zero-fill + sync.
- No secret/probe material in any log or error string I read (errors carry StreamReject enums, names, counts).

## Not done
- dpw_packed_gpu.rs tests 3090-4230 only skimmed by name; no C++ worker (dark-pouw-worker.cpp) review beyond checked_receipt_slot; dregg-onion internals; bonsai_engine/http_node consumers of binwire types; stream_reinspire::PackedStreamBatchQuery::from_bytes (server-side parse).

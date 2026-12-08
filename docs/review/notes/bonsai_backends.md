# Bonsai projection backends: security-step comparison (read-only review)

Abbreviations (all under .):
- B  = dreggference/crates/dreggference-node/src/bonsai_engine.rs (tests start at B:8653; every constructor call at B:8926+ is a test)
- G  = dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs
- F  = dreggference/crates/dreggference-node/src/stream_failover.rs
- SD = dreggference/crates/dreggference-node/src/stream_dispute.rs
- WE = dreggference/crates/dreggference-node/src/worker_ed448.rs
- Q  = dreggference/crates/dreggference-node/src/gguf_import.rs
- C  = dreggference/crates/dreggference-node/src/cli_total.rs
- SR = hfhss/crates/dark-pouw/src/stream_reinspire.rs
- WIRE = dreggference/crates/dreggference-wire/src/receipt.rs (verify_client_acceptance at :231)

## Facts that hold for every backend (library level, so not repeated per row)

- (secret, layer) reuse is refused by the library: `StreamSession::encrypt` keeps a `used` ledger and returns `SecretReuse` (SR:2895-2910); packed slots have `used_packed` (SR:6488-6496). The ledger entry is inserted BEFORE the ciphertext is built, so a transport failure after encrypt still burns the slot.
- The sketch is checked before any secret read: `verify_and_decrypt` checks shape, mask digest, then `sketch.verify_row` per row, and only then calls `decrypt_verified` (SR:2958-2979); packed twin SR:6657-6710 (decrypt at 6710, `sk_reads` bump at 6723).
- The sketch retires itself on its first failed relation (`retired.store(true)` SR:4417 and SR:6429) and refuses every later check (SR:4394, 6395). Backend code that rebuilds a fresh sketch after failure is REPLACEMENT, not retirement.
- `QuantizedActivations.q_max` comes from `act_bits` (Q:1763), and every limb plan is a function of `(StreamLayerParams, q_max)` only (B:1946, B:2037, B:7594), so limb count is public in every backend that uses a plan.
- `WorkerStreamReceipt::verify_worker_sig` (WE:332) and `SignedStreamReceipt::verify_worker_sig` (SD:213) require BOTH the classical signature and a valid ML-DSA-44 signature (`pq.verify`), under the key embedded in the receipt itself (`self.worker` / `self.receipt.worker`). Neither compares the worker key to a pin or the ML-DSA key hash to an on-chain pin. `WorkerStreamReceipt::from_bytes` only checks that the body's `mldsa44_pk_hash` equals the hash of the attached key (WE:433).
- Fields compared to the client QAUTH by the shared acceptance functions:
  - Ed25519 (SD:226-259): worker sig + ML-DSA, `auth.verify()`, `tab==channel`, `seq`, `fee`, then WIRE:231 (`query_root`, `ksk_root`, y_root/b_star_root non-zero and distinct, `issued_slot >= min_slot`, `observed <= issued+skew`, `issued <= observed+skew`), then `b_star_root` == root recomputed from the response (SD:252).
  - Ed448 (WE:348-379): worker sig + ML-DSA, `auth.verify()`, `(channel, seq, fee, query_root, ksk_root)`, distinct non-zero roots, `b_star_root` == supplied recomputed root, `issued_slot >= min_slot` and skew window.
  - NOT compared by either: worker identity, `model_id`, `matrix_idx`, `m_rows`. Callers must do those (table row 5 lists who does).

## Table (columns = backends, rows = the 13 questions)

Legend: Y = yes, N = no, opt = optional.

### Row 1. Activation quantization, public limb count
- ClearFp32: none, `apply_fp32_rows` (B:1932). n/a.
- InProc unpacked: `quantize_activations_absmax` B:3495 (Q:1746); `choose_balanced_radix_limbs` B:2009 with `public_balanced_radix_plan` B:1946, public-only (B:1943-1945). Wavefront fixes `n_limbs` = max over all layers B:3004-3008.
- InProc packed: B:3246; `public_balanced_radix_plan_i16` B:3247 (B:2037), public-only.
- DisputeBacked: wraps InProc (B:4002), same.
- TCP DPW1: B:5817; `choose_balanced_radix_limbs` B:5836/5843.
- TCP DrgBin: B:5086; i16 plan B:5087.
- Griefless: B:7395; `choose_balanced_radix_limbs` B:7405, wavefront limb count B:7357-7359.
- 3PC executor: NO absmax quantizer; takes `x_q` mod q from bonsai-model (B:7829-7832), own plan `public_mod_q_limb_plan` B:7551/7594 from `(lp, modulus/2)`, public-only. Inline limb split B:7844-7856.
- GPU client: B-equivalent at G:2397; `public_balanced_radix_plan_i16` G:2471; public-only. Rows padded to `RowBucket` G:2372 (also Griefless B:7386); InProc/DPW1/DrgBin send exact rows.

### Row 2. Fresh session per attempt; reuse prevention
- InProc unpacked: wavefront session per step (`StreamSession::new` B:3019) with prestaged masks consumed by `HashMap::remove` (B:3515); otherwise fresh one-shot `StreamSession::new` B:3672. Library ledger SR:2895.
- InProc packed: shared `new_single` session per step B:3160/3208 (one secret serves every layer; per-layer mask removed on use B:3281, first chunk only B:3272-3277); every other chunk gets `new_single` B:3334. Library ledger SR:6488.
- DPW1: wavefront session B:5768 with `used_layers` (B:5826-5828, 5835); one-shot B:5855.
- DrgBin: `new_single` per step B:5021 with `used_layers` (B:5108-5112, 5117); one-shot B:5132 with own `session_id` and `OP_STAGE_PACKED_KSK` (B:5144).
- Griefless/pool: staged per worker with `used_layers` (F:1415, 1559), cold path `stage_fresh` F:1368; each failover attempt = new session (F:1423), seq/QAUTH per attempt (F:1445).
- 3PC: `StreamSession::new` per call B:7858.
- GPU: R-slot `new_single` session reused across decode steps; slice bookkeeping `slice_free/mark_used` (G:895-916, 2528-2534) over the library ledger `used_packed`; further limbs get their own sessions (G:2284-2303); later chunks one-shot (G:2539-2545). All staged sessions dropped on any error (G:2424-2427).
- ClearFp32: n/a.

### Row 3. QAUTH signed and sent
- ClearFp32: n/a. 3PC: N.
- InProc unpacked: opt, only if `self.dispute` is Some (default None B:2811); signed B:3525/3686 via `StreamDisputeRecorder::sign_query_auth` B:2382; "sent" is in-process.
- InProc packed: N, even with dispute enabled (B:3229-3421 never touches `self.dispute`).
- DisputeBacked: Y (always enabled, B:3902-3903) unpacked only.
- DPW1: opt, `worker_auth_recorder` default None (B:4508, 5868); sent as `DPW_MSG_STREAM_QUERY_AUTH` B:5879. Recorder seq starts at 1 per construction (B:2342-2343, 2629) and CLI does not resume it.
- DrgBin: Y always, B:5171, sent inside `QueryPackedCompactBinReq` B:5187. seq persisted via `resume_drgbin_seq` B:4718.
- Griefless: Y always, F:1448 (scheme impls F:155, F:198); sent in `LaneCmd::Query` F:1470. `resume_seq` F:812. CLI without `--dispute-keypair` signs with a throwaway random Ed448 key, channel 0, fee 0 (C:1154-1158).
- GPU: opt, `cfg.qauth` default None (G:428), signed G:1765, inline in the query frame G:1788. seq reserved from the tab session file when attached G:1741-1748.

### Row 4. Receipt signature verified; against which key
- InProc: `SignedStreamReceipt` produced by the client itself with the `worker_sk` it was given (B:2872-2876, 3546-3559) and verified through SD:213 under `receipt.worker`. Self-signed, so tautological: no adversary exists in this path. ML-DSA key derived from the same seed (B:2874).
- InProc packed: no receipt at all.
- DPW1: two receipts. (a) 315 B `WorkerReceipt` Ed448 `verify_strict()` B:5941 (SR:3415, Ed448 only, no PQ), `worker_pubkey == worker_info.worker_pubkey` B:5948, which is the key pinned at connect (B:4564). (b) when recorder on: `WorkerStreamReceipt` B:5993, `signed_stream.worker.0 == worker_info.worker_pubkey` B:6002, then WE:348 via recorder B:2692 (Ed448 + ML-DSA validity).
- DrgBin: `rc.verify_against_client_auth` B:5232 (Ed448 + ML-DSA validity); `worker == expected_worker_ed448` B:5221 (pinned in `connect_drgbin` B:4628); commitment `verify_commitment_pq` + `verify_stream_column_envelope` B:5257-5258; per-row DRGD58OP1 Ed25519 open signatures under the pinned Ed25519 bond key B:5270-5309.
- Griefless: pool `r_worker != key` F:1515, then F:1530 -> F:176 (Ed25519) or F:230 (Ed448). Key = `worker_key()`: pinned Ed448 hello key for `TcpDarkPouwStreamWorker` (B:6389, pinned B:6272), signing key for in-process (B:6687). The TCP worker also checks the 315 B `WorkerReceipt` (B:6537-6555) incl. monotonic seq.
- 3PC, ClearFp32: n/a.
- GPU: 315 B `WorkerReceipt` G:1901-1910 (pinned key G:1902, `manifest_root` G:1903, `query_sha256` G:1905, `b_star_sha256` G:1906, monotonic seq G:1907) plus, when QAUTH is on, `WorkerStreamReceipt` G:1928 with `verify_against_client_auth` G:1938.

### Row 5. Receipt fields compared to the client's own QAUTH / expectations
Shared function covers channel, seq, fee, query_root, ksk_root, y/b roots non-degenerate, b_star_root, min_slot and skew window. Extra caller checks:
- InProc: `m_rows == resp.rows` and shape B:2410-2415. No worker/model/matrix check (the receipt is self-made).
- DPW1 recorder: worker, `model_id == rec.cfg.model_id` (client-configured), `matrix_idx`, `m_rows == sess_rows` B:6002-6005; plus `m_rows` again B:2700. Window against a FIXED `cfg.current_slot` (B:2708); no slot clock, no refresh.
- DrgBin: worker, `model_id == st.model_id`, `matrix_idx`, `m_rows == packed_rows`, `y_root == reply.resp.y_root` B:5221-5226. `st.model_id` is `info.model_id`, taken from the worker's own INFO reply (B:4653), not client-configured. Slot window with probe/refresh B:5229-5250 (clock opt B:4473).
- Griefless: worker==key, `model_id == cfg.model_id`, `matrix_idx == lp.layer`, `m_rows == query.rows` F:1514-1518; slot probe/refresh F:1529-1545.
- GPU: worker, `mldsa44_pk_hash == hello hash`, `model_id` (client cfg), `matrix_idx == plp.base.layer`, `m_rows == send_rows`, `y_root == resp.y_root` G:1928-1934; slot probe/refresh G:1937-1954. Fee: receipt fee is compared to the QAUTH fee (G:1771) but the payer's fee (G:1697) is a separate field; equality is enforced only in the CLI (C:977-982), not in the library (SUSPECTED gap).

### Row 6. ML-DSA attestation required; key compared to an on-chain/configured pin
- Validity of the ML-DSA signature is required wherever WE:332 / SD:213 runs (InProc self-signed, DPW1 recorder, DrgBin, Griefless, GPU). DPW1 `WorkerReceipt` (315 B) has none.
- Key-hash comparison against a pin: ONLY in GPU. HELLO key must hash to the announced hash (G:1107-1110); `expected_mldsa44_pk_hash` (default None G:430) is compared and an all-zero pin refused (G:1111-1121); each receipt's `mldsa44_pk_hash()` must equal the HELLO hash (G:1929). Mandatory for paying: `attach_tab_payer` refuses without QAUTH and pin unless `allow_unbacked_dev_payment` (default false) G:1292-1303; `verify_packed_reply` refuses payment without a stream receipt G:1915.
- bonsai_engine.rs contains no comparison of any ML-DSA key hash to any pin (rg for `mldsa44_pk_hash` in B returns no match).
- CLI computes the pin (C:908-912) and, with `--program-id`, demands it for ANY remote worker (C:902-907), but hands it only to the GPU config (C:1000). The DPW1 and Griefless branches ignore it.

### Row 7. Response roots recomputed / compared
- b_star_root: recomputed from the wire response and compared: InProc (SD:252), DPW1 recorder (B:2704-2708), DrgBin (B:5217 + 5232, plus per-row `dispute58_row_b_star_root` B:5276), Griefless (F:237 / SD:252), GPU (G:1924 + 1938). DPW1 315 B receipt: `b_star_sha256` B:5951.
- y_root: cannot be recomputed by the client. InProc/DPW1 recorder overwrite `resp.y_root` with the receipt's (B:3571, B:6020). DrgBin compares receipt y_root to wire y_root B:5225 and requires per-row y roots non-zero and != b row root B:5282, then checks the Ed25519 open signature over `(w_mat_root, h_mat_root, q_row_root, ksk_root, y_row_root, b_row_root)` B:5285-5309. GPU compares receipt y_root to wire y_root G:1933 and requires 315 B receipt `y_col_merkle_root` non-zero and != `resp.y_root` G:1908-1909; per-row y roots only checked non-zero G:1859 and not otherwise used (SUSPECTED).
- query_root / ksk_root: compared to the client's own QAUTH roots by the shared function (query/ksk roots are those the client signed, computed from what it sent).

### Row 8. Sketch checked before any secret-key read
All backends: Y via the library (SR:2958-2979, SR:6657-6710). Call sites: InProc B:3582/3742/3301/3359; DPW1 B:6036; DrgBin B:5322; Griefless F:1550; 3PC B:7864; GPU G:1961. Receipt acceptance runs before the sketch in every backend that has receipts (so a bad receipt never costs a sketch).

### Row 9. Sketch retired or replaced on failure
- Retired: automatically (library) in every backend.
- Replaced: InProc B:3587-3591, 3744-3748, 3309-3315, 3367-3373; DPW1 B:6058-6064; DrgBin B:5340-5352; GPU G:2435-2441 (and `retire_entry` on the persisted dsketch G:2428-2432); Griefless: `sketches.remove` F:1576 then `ensure_sketch` F:1602/1631 (supply `BonsaiSketchSupply` B:6900, `on_demand: true` B:6990).
- 3PC: the failing call panics (`expect`, B:7866) and the retired sketch stays in `prepared` (SUSPECTED; moot since the process panics).
- A receipt-only rejection (before the sketch) retires nothing and replaces nothing, correctly.

### Row 10. Session on failure
- InProc unpacked wavefront: `active_step = None` B:3568, 3656; one-shot: dropped with the stack frame. Packed: `active_packed_step = None` B:3329 (prestaged), none needed for one-shot.
- DPW1: `active_step = None` on every reject path B:5911-6055; connection `mark_broken` on framing errors B:4972.
- DrgBin: `active_packed_step = None` when wavefront B:5204, 5243, 5337.
- Griefless: `drop_session` and worker quarantine/suspension F:1578-1579, 1608-1609, 1625-1626; failover retries with a fresh session.
- GPU: ALL staged and next sessions dropped, limb sessions cleared G:2424-2427.
- Never reused after failure in any backend. (3PC panics.)

### Row 11. Payment tick only after 4-8 all passed
- ClearFp32, DPW1, Griefless, 3PC: no payment exists.
- InProc unpacked: `TabTickSession::release_verified_tick` (B:2192) runs after sketch+decrypt success B:3624/3781. It is independent of the dispute hook: with a tab and no recorder it pays with no receipt (B:2811-2812 both default None; tab used only in tests).
- InProc packed: pays after sketch B:3393 but with no QAUTH or receipt at all.
- DrgBin: tick sent after receipt + commitment + per-row open sigs + sketch + decrypt B:5389-5410; opt (`tab_payer` None B:4457); no ML-DSA pin, so "recourse" is not guaranteed there.
- GPU: `pay_verified_query` after `verify_packed_reply` G:2033-2040; barrier mode pays the previous barrier's deferred ticks at the start of the next barrier (G:2074-2078) and owes this barrier's fee only if every sub-reply passed (G:2172-2178). Gate: no payment without QAUTH + pin + stream receipt (G:1292-1303, 1915).
- Note on barriers: sub-reply 1 is decrypted (secret read) before sub-reply 2 is checked (G:2167-2169); the whole barrier then errors, nothing is paid, but a secret read already happened.

### Row 12. Slash evidence on verified-receipt-but-failed-sketch
- InProc unpacked: Y, only if dispute hook present; `record_rejected` B:3637-3655 / 3794-3812 (`PendingDispute58Evidence` with `worker_defense: Some`). Evidence is of a self-made receipt.
- InProc packed, 3PC, ClearFp32: N.
- DPW1: Y only if recorder on, `PendingWorkerEd448Evidence`, `worker_defense: None` B:6067-6085.
- DrgBin: Y always, `PendingPackedDispute58Evidence` B:5360-5382 (`per_row_worker_defense: None`).
- Griefless: deferred. Worker suspended, `PendingJudgement` queued F:1591; `judge` recomputes every cell (F:975-985) and only on a located wrong cell pushes `SlashEvidence` to the outbox F:1004-1014; an unlocatable fault is retried (F:1018-1027) and a sketch fault exonerates (F:1028-1036). CLI exports it (C:1195-1202) only if `--dispute-evidence-out` given.
- GPU: N. No evidence type anywhere in G (rg for evidence/slash returns only doc comments); CLI refuses `--dispute-evidence-out` with `--packed-gpu` (C:515-519). A verified-receipt-but-failed-sketch outcome therefore drops the proof on the floor in the one path that pays.

### Row 13. Unique to each / skipped relative to others
- ClearFp32: reference path, no quantization at all.
- InProc: both worker and client in one process; tab and dispute are separately optional; unpacked wavefront shares one session across all layers; test-only fault injection (cfg(test), B:2766+). CLI uses a constant dev worker key 0xD5 (C:1235).
- DisputeBacked: just InProc with the recorder forced on, plus `adjudicate_evidence` (B:3942). Tests only.
- DPW1: only backend with two independent receipts (315 B + 371 B), manifest-root per reply (B:5959-5967), strict monotonic receipt seq (B:5969). Does not pay, does not pin ML-DSA. Near-duplicate of `TcpDarkPouwStreamWorker::query` (B:6452-6577) + pool.
- DrgBin: only backend verifying per-row Ed25519 DRGD58OP1 open sigs against client-computed `(w_mat_root, h_mat_roots)` (B:4874-4884, 5285-5309) and the Ed448 commitment envelope; sessions bound to an escrow with `SessionBind` (B:4253, 5029). `model_id` from worker INFO. Tests only.
- Griefless: only backend with failover, hedging, quarantine, deferred judgement; no packed path; no payment; no ML-DSA pin; no `y_root` check beyond receipt.
- 3PC: panics instead of erroring; no receipt, no QAUTH; sketch reused across tokens (not retired because success keeps it valid).
- GPU: only backend with ML-DSA pin, dsketch cache, escrow-bound payer with recourse gate, barrier multi-query, compact receipts, blind tunnel; lacks evidence capture and per-row open-sig check; QAUTH optional unless paying.

## Security differences (not transport), most serious first

1. Slash evidence is dropped in the only paying path (GPU): no capture on sketch failure (G, C:515-519). DrgBin/InProc/DPW1 capture, GPU does not.
2. The ML-DSA pin exists only in GPU and is optional there unless a payer is attached (G:430, 1298). DPW1, DrgBin, Griefless accept any valid ML-DSA key; the CLI computes the pin and silently ignores it for DPW1 and Griefless (C:908-912 vs C:1000 and C:1088-1212). Receipt may be undisputable (pin mismatch) yet still accepted and, for DrgBin, paid.
3. DrgBin (and InProc) can pay with weaker gates than GPU: no QAUTH+pin+receipt refusal analogous to G:1292-1303/1915. DrgBin always has QAUTH+receipt but no pin; InProc `TabTickSession` pays with no receipt at all (B:3624, 3393). Both are test-only entry points today.
4. Receipt worker identity is the receipt's own embedded key; every pin comparison is hand-written per backend (B:5221, B:6002, F:1515, G:1928). InProc compares nothing because worker==client, so InProc receipts prove nothing about an adversary.
5. `model_id` expected value: DrgBin takes it from the worker's INFO (B:4653 -> 5222) while DPW1/Griefless/GPU use client config (B:6003, F:1517, G:1927). A lying worker chooses its own expected model in DrgBin (SUSPECTED weakness; the on-chain court would still decide).
6. Optional QAUTH in DPW1 and GPU: with no `--dispute-keypair` the answer is accepted and verified_receipts is still incremented (B:6132), but no disputable object exists. Griefless always signs, but with a throwaway key and channel 0 when the CLI has no dispute config (C:1154-1158), which is not disputable either.
7. Slot freshness: DPW1/InProc compare against a fixed `cfg.current_slot` (B:2417, 2708), no live clock, no probe/refresh; DrgBin (clock opt), Griefless (clock via CLI C:1180), GPU (clock C:1006) refresh. Three copies of the probe/refresh logic (B:5232-5250, F:1530-1545, G:1938-1954).
8. QAUTH seq persistence: recorder-based backends restart at seq 1 (B:2342, 2629) and the CLI never resumes (C has no `resume_seq` for DPW1/Griefless); DrgBin, Griefless library, GPU expose resume. Reusing `(channel, seq)` across runs is possible for DPW1/InProc (SUSPECTED consequence: worker-side dedupe or court confusion).
9. Fee consistency: QAUTH fee vs payer fee is checked only in the CLI (C:977-982), not in `DpwPackedGpuClient` (G:1697 vs G:1771). DrgBin uses `packed_cfg.fee_per_query` for both (B:5177) so cannot diverge, but tab unit price is not compared.
10. Barrier mode in GPU decrypts sub-reply i before sub-reply i+1 is checked (G:2167-2169).
11. Row-count leakage: only Griefless and GPU pad rows (B:7386, G:2372); InProc, DPW1, DrgBin send exact rows. Privacy rather than integrity.
12. y_root is accepted from the receipt/worker everywhere (unavoidable); only DrgBin binds it through an Ed25519 open signature over client-trusted `W`/`H'` roots, and only GPU/DrgBin require it differ from `resp.y_root` / `b` roots.

## Checks that are optional by default

| Check | Backend | Control | Default |
|---|---|---|---|
| QAUTH + stream receipt | InProc | `with_dispute_recording` / `enable_dispute_recording` (B:2857-2877), field `dispute` | None (B:2811) |
| QAUTH on packed path | InProc | none, never implemented | off |
| PayWord tick metering | InProc | `tab_session` (B:2812) | None |
| QAUTH + stream receipt | DPW1 | `worker_auth_recorder`, `enable_worker_ed448_receipts` (B:4508, 5481); CLI `--dispute-keypair` | None |
| Honest-evidence retention | InProc, DPW1, DrgBin | `retain_honest_evidence` (B:2300, 2476, 4411); CLI sets false (C:947, 1226) | false |
| Worker tab payer / session bind | DrgBin | `tab_payer` (B:4457), `session_key` (B:4248) | None |
| Live slot clock | DrgBin, Griefless, GPU | `slot_clock` (B:4462, F:796, G:413) | None (fixed slot) |
| Global manifest root pin | DPW1, DrgBin, GPU | `expected_manifest_root` (B:4505, G:393) | None (client-computed per-group root used for DPW1/GPU; DrgBin has only the connect-time INFO compare B:4643) |
| ML-DSA pin | GPU | `expected_mldsa44_pk_hash` (G:403); CLI `--worker-operator`/`--mldsa44-pin` | None; forced Some by `attach_tab_payer` (G:1298) and by CLI when `--tab-session` (C:560) or when `--program-id` + any remote worker (C:902) |
| QAUTH | GPU | `cfg.qauth` (G:395); CLI `--dispute-keypair` | None; forced by `attach_tab_payer` (G:1293) and C:555 |
| Unbacked payment | GPU | `allow_unbacked_dev_payment` (G:416) | false |
| Compact receipts / barriers / prestage-next | GPU | `compact_receipts`, `barrier_multi`, `prestage_next_session` (G:405-408, 399) | true / true / false (CLI sets prestage) |
| Row bucketing | Griefless, GPU | `row_bucket` | `RowBucket::default()` = PowerOfTwo (row_bucket.rs:16) |
| Hedge | Griefless | `FailoverConfig.hedge_after` (F:381) | None in CLI unless `--failover-hedge-ms` |
| On-demand sketch minting | Griefless | `BonsaiSketchSupplyState.on_demand` (B:6894) | true (B:6990) |
| Evidence export | CLI | `--dispute-evidence-out` | off; refused for `--packed-gpu` (C:515) |

## Smallest shared function set for one pipeline (transport as the only varying part)

Existing functions per step, who calls them, who re-implements inline:

1. Quantize + public limb plan.
   - `quantize_activations_absmax` Q:1746: InProc, DPW1, DrgBin, Griefless, GPU call it. 3PC does not.
   - `public_balanced_radix_plan` B:1946 + `choose_balanced_radix_limbs` B:1988: InProc unpacked, DPW1, Griefless. i16 twin `public_balanced_radix_plan_i16` B:2037 + `split_balanced_radix_i16` B:2086: InProc packed, DrgBin, GPU. 3PC re-implements B:7594 and the split inline B:7844-7856.
2. Recombine + dequantize.
   - `recombine_balanced_radix_i128` Q:1845 is shared, but the per-row/per-col scale loop is pasted 7 times (B:3405-3414, 3820-3829, 5457-5465, 6091-6099, 7426-7435, G:2409-2417; ClearFp32 uses its own).
3. Session handling.
   - Ledger is already in the library (SR:2895, 6488). The "wavefront session + used_layers or one-shot" logic is re-implemented in InProc (B:3508-3517), DPW1 (B:5826-5865), DrgBin (B:5108-5160), GPU (G:2495-2545); the pool does it once (F:1414-1443). Candidate: pool's `StagedSession`/`stage_fresh` (F:1368) as the single owner of session state.
4. QAUTH sign.
   - `StreamAuthScheme::sign_query_auth` F:122 (impls F:155, F:198): only the pool uses it. Inline copies: `StreamDisputeRecorder::sign_query_auth` B:2382, `WorkerEd448ReceiptRecorder::sign_query_auth` B:2667, DrgBin B:5171, GPU G:1765.
5. Receipt acceptance.
   - `StreamAuthScheme::verify_receipt_against_auth` F:136 (wraps SD:226 and WE:348): pool only. Recorders' `verify_receipt_pre_decrypt` B:2404/2692 re-wrap with an `m_rows` check. DrgBin B:5221-5250 and GPU G:1928-1954 call WE:348 directly with hand-written header checks and a copy of the probe/refresh logic. DPW1 header checks B:6002-6005.
   - Missing everywhere: one function taking `(expected_worker_key, expected_model_id, expected_matrix_idx, expected_m_rows, expected_mldsa_pk_hash: Option, auth, resp, slot clock)` and returning an unforgeable `VerifiedReceipt`. `WorkerStreamReceipt::mldsa44_pk_hash` (WE:284) and `PqAttestation::pk_hash` (wire pq_receipt.rs:208) already provide the value to compare.
6. Sketch + decrypt.
   - `StreamSession::verify_and_decrypt` SR:2958 / `verify_and_decrypt_packed` SR:6657: used by all. The "replace the retired sketch" snippet is duplicated (B:3309, 3367, 3587, 3744, 5340, 6059, G:2435); `ensure_sketch` F:1631 + `SketchSupply` F:318 (`BonsaiSketchSupply` B:6900) is the centralized form.
7. Payment gate.
   - `TabTickSession::release_verified_tick` B:2192 (InProc), DrgBin inline B:5389, GPU `pay_verified_query` G:1690 / barrier G:2172. A gate should consume the `VerifiedReceipt` plus the decrypt result and refuse without them (GPU's gate at G:1292-1303, 1915 is the model).
8. Evidence capture.
   - Four types: `PendingDispute58Evidence`, `PendingWorkerEd448Evidence` (B:2495), `PendingPackedDispute58Evidence`, `SlashEvidence` (F:456); converters B:7273, 7305. GPU captures none.
9. Transport seam.
   - `StreamWorker<S>` F:291 (`stage`, `query`, `drop_session`, `worker_key`) already is the transport trait. Implemented by `TcpDarkPouwStreamWorker` (B:6388, essentially a copy of the DPW1 backend's `project_rotated`), `InProcessBonsaiStreamWorker` (B:6686), test workers. DPW1 `project_rotated` (B:5805-6135) is a single-worker, no-failover duplicate of pool + `TcpDarkPouwStreamWorker`. DrgBin and GPU need a packed variant of this trait (stage packed KSK, query packed, plus per-row open sigs / compact receipt).

## Entry points

- main.rs only forwards to `cli_total::run` (main.rs:277-279); it constructs no backend.
- ClearFp32Backend: C:1307 (`--verify-fp32`), C:1344 (`bonsai-reference`).
- InProcessStreamReinsPireBackend: C:1233 (`--in-process-dev`). Unpacked unless `run_cfg.packed_batch_rows>1`; dispute recording only with `--dispute-keypair`, dev worker key constant 0xD5 (C:1235); `--drive-dispute-court` (C:783). Tab session never attached in CLI.
- TcpDarkPouwWorkerBackend, DPW1 (`connect_pinned`): C:1088 (single `--worker`, no standbys, no `--packed-gpu`). DrgBin (`connect_drgbin`, B:4598): tests only (B:12516, 12722, 13164); no CLI or other-crate caller found.
- GrieflessBonsaiBackend: C:1172 (`--standby-worker` given). `TcpDarkPouwStreamWorker` C:1122/1133. `InProcessBonsaiStreamWorker`: tests only.
- DpwPackedGpuClient: C:1018-1020 (`--packed-gpu R`), the only path where `--tab-session` payment exists.
- DisputeBackedStreamBackend: tests only (B:9548, 10222-10535).
- Node3pcStreamReinsPireExecutor: tests only in this crate (B:9209, 9403); rg across the whole repo found no other constructor.

## Not read / limits

- Did not read: the DPW worker side (C++ dark-pouw-worker, `http_node.rs` server, `WorkerHttpServer`), `HttpWorkerClient` internals (`query_packed_compact_bin`, `stage_packed_ksk_bin`), `PqTabPayer`/`CheckpointedTabPayer`/`TabTickVerifier` internals, `SessionBind`, `DsketchReader`/`retire_entry`, `PackedDirectStreamSketch::verify_packed_slice` body, `SlotClock`, `verify_commitment_pq`/`verify_stream_column_envelope` bodies, the DRGD58OP1 `packed_row_open_statement`, `InProcessBonsaiStreamWorker::stage` (B:6700-6840) and the `StreamDisputeChallenger` / court driver, the `bonsai_model` 3PC consumer of the executor, `mtp_conveyor.rs`, `generate_greedy`/`run_layer` callers (B:7880-8650), all test bodies (B:8653+), `dreggference-sdk`/program crates.
- Read in full: B:1880-2150, 2150-3430 (types, recorders, InProc prepare/prestage/packed), 3424-3841 (InProc project), 3895-4010, 4195-6140 (TCP backends), 6193-6700 and 6840-7476 (Griefless, TCP stream worker), 7475-7880 (3PC); F:100-440 (traits, schemes), 800-830, 946-1722 (pool prepare/project/run/settle/judge); SD:120-505; WE:230-490; WIRE:231-262; SR:2835-2980, 6575-6730, 4385-4420; G:345-480, 1066-1360, 1660-2650; C:470-605, 770-1320.
- SUSPECTED items (inferred, not run): fee mismatch between payer and QAUTH in the GPU library (item 9), DrgBin `model_id` trust (item 5), seq reuse consequences (item 8), GPU per-row y roots unused (Row 7), 3PC sketch not replaced after panic. No code was executed.

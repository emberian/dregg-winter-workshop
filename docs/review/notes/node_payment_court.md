# node payment / court review (channel.rs, settlement.rs, defense_journal.rs, court_watcher.rs)

Paths relative to dreggference/crates/dreggference-node/src/ (HN = http_node.rs).

## Findings (ranked)

1. HIGH CONFIRMED - defense retention is a count/byte FIFO, not tied to the dispute window.
   HN:86-89 (4096), HN:104 (512 MiB), HN:1328-1357 DefenseCache::insert pops oldest while len>=capacity or bytes>max.
   Lookup HN:1946-1960 reads only the in-RAM cache; the journal is never consulted after startup (defense_journal.rs:203 open is replay-only, capped at 4096/512MiB at :39-40).
   Window needed: DEFAULT_DISPUTE_OPEN_SLOTS 14,400 (protocol.rs:85) + MAX_CASE_SLOTS 13,560 ~ 28k slots (~3 h). 4096 answers fall inside that at >0.4 answers/s, and one 256-row packed answer can evict hundreds of entries by bytes.
   Attack: client buys honest receipt R, sends cheap queries to flush 4096 entries (cost = fees paid to the worker), opens Dispute58 on R. court_watcher.rs:165-171 returns "no retained defense", worker misses 4,320-slot turn, slashed.
   Fix: evict by receipt age (issued_slot + open window + COURT_WINDOW) only, refuse new queries (429) when the retained set would have to drop a live-window entry, and fall back to reading the journal (index key -> offset) in find_defense_by_y_root.

2. HIGH CONFIRMED - worker never gates service on escrow expiry/finalization.
   HN:1829-1880 charge_tab and HN:1232-1255 billable check seq, in_flight, deposit and credit only; no chain_slot vs expiry_slot/last_claim_slot. rg of http_node.rs shows last_claim_slot used only by sweep_due (HN:592) and evict_expired_tabs (HN:1225, only when table is full). channel.rs:869-909 PqTabWorker::from_escrow checks settled_tick<max_ticks but not expiry. OPEN_PQ_TAB only needs expiry_slot > now and claim_grace>=150 (tab_escrow.rs:340-341), so no minimum term.
   Attack: payer opens tab with deposit D and tiny term, stays queried, calls INITIATE (slot>expiry+grace) and FINALIZE (+150) and gets the deposit refunded; keeps querying and revealing (now unclaimable) valid preimages. billable() sees accrued ticks and keeps answering up to D of service for free.
   Fix: in charge_tab (and register_tab_escrow) refuse when chain_slot >= last_claim_slot - margin (use the same margin as the sweeper); require a minimum remaining term at registration like MIN_POOL_TAB_TERM_SLOTS.

3. MEDIUM CONFIRMED (magnitude SUSPECTED) - restart time is O(total journal history), watcher starts after it.
   defense_journal.rs:12-14 "no on-disk compaction"; open loop :249-315 decodes every frame and decode_record :615 rebuilds build_y58_tree (one sha256 leaf per Y cell) BEFORE ReplayCache.insert evicts (:311). Journal grows by the full defense per answer (query_b + ksk + Y at 8 B/value) with no pruning of expired receipts.
   WorkerHttpServer::start (HN:2689) opens the journal before the server and watcher exist (main.rs:2243). A crash with a live case plus a multi-GB journal means replay beyond 4,320 slots (~29 min) = slash by timeout. Disk exhaustion makes append (defense_journal.rs:323) fail and execute_query (HN:2145) return 500 for every query.
   Fix: segment the journal by issued_slot, delete segments older than open window+court window, and skip tree rebuild/decode for records that will be evicted (read key first, keep only the last N bytes' worth, rebuild y_tree lazily).

4. MEDIUM SUSPECTED (reach depends on dims) - poison record bricks startup.
   cache_defenses HN:2071-2080 appends to the journal first, then DefenseCache::insert can Err (HN:1334 bytes > MAX_DEFENSE_BYTES). The in-memory size counts y_tree at 32 B/leaf + inner nodes (~9x the 8 B/cell payload), while the frame bound is on payload (defense_journal.rs:482). The record stays on disk; on restart ReplayCache::insert (defense_journal.rs:88-92) returns Err -> open returns Err (:311-313) -> start fails (HN:2691) until an operator deletes the journal (losing all defenses).
   Fix: validate resident bytes before appending; make replay skip (not fail on) an over-budget record.

5. MEDIUM CONFIRMED - verified PayWord vouchers and the per-tab bill exist only in RAM.
   TabAccount (HN:1191) holds verifier/claimed_tick/answered_fee/last_seq; http_node.rs has no filesystem use at all. Sweeper defers claims below min_claim_payout = 50 signature fees (main.rs:1914, sweep_due HN:600) and runs every 60 s. A crash loses the highest preimage of every deferred tab (preimages are secret, cannot be re-derived); re-registration (HN:1796) restarts at settled_tick with answered_fee=0 and last_seq=0, so the worker re-extends credit and accepts replayed seqs. Only a cooperating payer (PqTabPayer::released_frames_after, channel.rs:765) restores it.
   Fix: append (tab, tick, preimage, answered_fee, last_seq) to a fsynced journal before acking each verified tick; reload at start.

6. LOW-MEDIUM CONFIRMED - court watcher in-flight leak on panic; deadline ordering inverted.
   court_watcher.rs:325-355 CaseJob::run removes the PDA from in_flight only at the end; no guard/catch_unwind, so a panic in the defense code (indexing st[...] in stream_dispute.rs state_u32/court_worker_dots, expects) leaves the case permanently "busy" and never retried -> timeout slash.
   court_watcher.rs:111 sorts by deadline_slot ascending; a challenger-turn case (deadline now+150, nothing for the worker to do) sorts before a worker-turn case (now+4320), and with 32 threads (:38) parked in await_court_round (stream_dispute.rs:2046) the break at :278 starves later cases. Cost to an attacker is high because of the bond escalator (protocol.rs:75), so low.
   Fix: RAII guard that clears in_flight in Drop; sort worker-turn statuses first, and do not occupy a thread to wait for a challenger turn (let the scan re-check).

7. LOW CONFIRMED - tolerate_race treats every Rejected as a lost race (court_watcher.rs:115-120). A real rejection of RELEASE_BOND_DISPUTE/CLOSE_DISPUTE (wrong account, not yet releasable) then marks the case finished (:347) and the bond is not collected until restart. Fix: re-read the case/bond record to decide whether it was actually collected.

8. LOW SUSPECTED - journal open hard-fails on a zeroed/torn length word that is not exactly at EOF.
   defense_journal.rs:263-272: invalid length returns Err unless remaining == declared_frame_len. Each append is three write_all calls then one fsync (:339-344), so after power loss with page-level writeback reordering the first page (length word) of the last big frame can be zero while later pages persisted. Only the final frame can be torn (all earlier ones were fsynced), so an invalid length where no valid frame follows is a torn tail. Also no fsync of the parent directory on journal creation (:214-235). Fix: treat bad length as torn tail iff truncating there leaves a journal whose earlier frames all verified (it always does); fsync the directory.

9. LOW CONFIRMED - replay budget is hardcoded 4096/512 MiB (defense_journal.rs:39-40) while defense_cache_capacity may be configured higher (HN:999, only a floor at HN:2659); a restart silently shrinks retention. DefenseCache replacement path (HN:1337-1341) skips the byte budget.

10. LOW SUSPECTED - SolanaSettlementBackend::submit_instant_slash is not resumable (settlement.rs:417-443). The ML-DSA job PDA is (program, digest, challenger); after any failure past the open (RPC drop, MAX_STEP_ROWS, slash tx failure) a retry by the same key re-runs ix_open_mldsa_receipt_job and fails on the existing account; the job and the staged evidence account (:445-455, fresh Keypair each time) are never closed on those paths, locking rent. A challenger loses finder priority (scan_slash.rs:165). Fix: probe the job PDA first and continue from its state; close on error.

11. LOW CONFIRMED (footguns, payer side)
   - channel.rs:700, 596 deposit = max_ticks * unit_price unchecked; PqTabPayer::new never calls OpenPqTabArgs::validate, so unit_price==0 panics in div_ceil (:709) and a large product wraps in release builds, bypassing the Exhausted check.
   - channel.rs:686-740 prepay records accepted_fee+fee and seq+1 on disk (:713-724) while memory keeps the old values; after a crash between prepay and the answer, resume has the fee already booked, so the retried prepay/pay owes it twice (payer overpays one fee per crash).
   - No exclusive lock on the session file (write_private_atomic channel.rs:181); two processes resuming the same file release from the same position and last writer wins.

## Read and found sound
- defense_journal.rs: frame format, tag over header+len+payload, bounded allocation before payload read (:263), rollback on failed append (:345-356), tail truncation + sync (:189), duplicate-key replay semantics, validate_values/canonical residues. Journal-before-receipt ordering in execute_query (HN:2145 then Ok return) and packed path (HN:2601) is right: a receipt is not returned until the defense is fsynced.
- channel.rs: write_private_atomic (tmp, fsync, rename, dir fsync, 0600); session v2 lease semantics and released_frames_after (a lying worker gains nothing, it still lacks preimages); ceil(owed/unit_price) tick rounding bounds payer overpay to < one unit_price and worker credit check (billable) is consistent with it for varying fees; verify_stream gates every check before any secret/tick; PqTabWorker::from_escrow recomputes chain_id and local/absolute tick renumbering is consistent; claim chunking by MAX_CLAIM_STEP_TICKS; anon-pool precheck/commit/in-flight reservation (guard releases on abort at HN:3964).
- settlement.rs: Solana settle/close/vault paths (local dry-run then send; release restricted to payee), Spined backend; no accounting bug found beyond item 10.
- court_watcher.rs: scan filters (magic + WORKER memcmp, re-filtered client side), tombstone handling, retry-on-error next scan, 10 s poll vs 4,320-slot turn.

## Not reached
- worker_ed448.rs signer journal (sign-before-persist ordering for the Ed448 receipt, HN:2554 happens before cache_defenses can fail and the charge is dropped, letting seq be re-signed).
- stream_dispute.rs produce_* paths and the on-chain program's open-window enforcement (I used protocol.rs constants only).
- AnonPoolLedger persistence: it is purely in-memory (tree, nullifiers, vault liability); nothing in channel.rs rebuilds it from chain; not traced to the HTTP admin path (HN:3069).
- Whether the worker's court transaction executor retries blockhash expiry (chain.rs submit).

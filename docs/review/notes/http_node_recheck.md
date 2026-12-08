# http_node.rs re-check at HEAD d2b45638 (+ uncommitted working-tree edits)

Line numbers are http_node.rs unless named. Working tree is dirty: connections.rs (MAX_PER_PEER 16 -> 4, new test) and http_node.rs (test-module repairs only: `program` -> `program_id`, stray formatting) are uncommitted. At HEAD the test module's `prove_pool_bundle(program, ...)` lines referenced an undefined `program`, so the HEAD test module likely did not compile; every test cited below is only as good as that.

## 1. Forged escrow / squatting: PARTLY-FIXED (core fixed, tests do not cover the wiring)
- Fix: `check_escrow_account` 4315-4337 requires owner == program_id, lamports > 0, `TabEscrow::unpack`, and address == canonical `pq_tab_pda(payer, nonce)` with matching bump. Used by `register_tab_from_chain` 2086-2106 (via new `rpc.get_account_info` returning owner+lamports+data) and `confirm_pool_escrow` 4341-4367. Registration also refuses `status != Open` or `expiry_initiated_slot != 0` and an escrow already inside the serving cutoff (2116-2128).
- Table key is still `escrow.payword_id` (1974, 1985). That is now safe: a program-owned escrow at its canonical PDA has a program-assigned payword_id (own address, or pool-derived), so an attacker cannot make a real escrow whose payword_id is another escrow's id. I looked for a second path: `WorkerHttpServer::register_tab_escrow` (3423) and `register_tab_verifier` (3341) are pub and skip the owner check, but nothing network-facing calls them (only tests/embedders, journal replay of already-checked records). Replay of the tab journal re-registers from stored bytes without a chain read (2031-2032): trusted local file.
- Test: 6761-6788 `forged_escrow_under_foreign_owner_or_address_is_refused_at_registration` exercises `check_escrow_account` directly (would fail if the owner/PDA checks were removed from that function). It would NOT fail if `register_tab_from_chain` stopped calling it (no test drives the RPC path).
- New issue: none seen. Quirk (old): registering a pool-funded escrow by its address after open-tab returns "already registered" 400 because the table key is payword_id, not address (3966, 1979).

## 2. No expiry check at charge time: FIXED
- `serve_window_open(now,last)` = `now + 1500 < last` (4306-4309); `TabAccount::check_serving` 1345-1353 -> 410 Gone; called from `charge_tab` 2207 (covers OP_QUERY_COMPACT and packed) and `admit_session` 1688 (staging). `serve_clock` 1928-1936 fails closed (503) when an RPC is configured but the slot is unavailable; `None` only with no RPC. Registration also refuses escrows inside the cutoff (2124). Cutoff equals sweeper default margin (1500) and sweeper uses `>=`, serve uses `<`: consistent, every served answer is one the sweeper still claims before finalize (150 slots).
- Gaps (low): `verify_tab_tick_wire` is not gated (ticks after expiry are accepted but buy nothing). `last_claim_slot: None` (test-only `register_tab_verifier`) disables the gate. `holds()` early-return in staging (1962-ish / 2783) skips `admit_session`, harmless (idempotent, queries still go through charge_tab).
- Test: 6794-6818 `escrow_past_the_serving_cutoff_or_expiring_is_refused` tests `register_tab_escrow_at` and `check_serving` boundaries (fails if either is removed). It does not call `charge_tab`/`admit_session` with a clock (no RPC in unit server), so deleting the `check_serving` calls at 1688/2207 would not fail any test.
- New issue: register refuses any escrow with < ~1350 slots (~9 min) of life left (cutoff 1500 vs last = expiry+grace+150): short-lived escrows are unusable. Intended trade-off, mention only.

## 3. Unauthenticated queries / QAUTH / seq jump: PARTLY (opt-in, not persisted, no client binds)
- Fix: `MAX_SEQ_ADVANCE = 1<<20` (149) enforced at 2222-2230 (409). New `POST /v1/tab/qauth-key` (4076, handler 3934, `bind_qauth_key` 2058-2083): payer's Ed25519 signature over `qauth_key_bind_message(tab, ed448_pk)` binds one Ed448 query key; final (rebind to another key 409). `charge_tab` 2208-2215 then requires the query's key == bound key (401 otherwise). Unpacked `execute_query` passes `None` (2509), so once bound it is refused (fail closed); packed passes `req.qauth.client_pubkey` (2866).
- Still open:
  (a) Default is unauthenticated: until a payer binds, behaviour is exactly as before (any holder of (tab, session_id) can query; ids are `drgbin-packed-N`). No code outside http_node.rs calls the bind endpoint (rg for qauth-key/bind_qauth/qauth_key_bind_message finds only http_node.rs), so the reference client never binds: in practice nothing is protected.
  (b) The binding is memory-only: `TabRecord` has only Register/Tick/Bill (tab_journal.rs:37-44); `bind_qauth_key` does not journal. After a restart every bound escrow silently reverts to unauthenticated until the payer rebinds. New problem introduced by the fix.
  (c) Ordering: the bound key is compared in `charge_tab` but the Ed448 signature is verified only at 2894-2897, after the charge, geometry build (2877) and prestage wait (2882). The bound public key is public (it is sent with every query), so an attacker sends a QAUTH with that key and a garbage signature: it passes the charge, takes one of 4 in-flight slots and moves `last_seq` (up to +2^20) for the duration, then is refunded. A victim query racing it gets 409/429. Transient, not persistent. Fix: verify the signature against the claimed metadata before `charge_tab`.
  (d) seq bound: a single unbound-escrow query can still advance `last_seq` by 2^20 and consume the payer's prepaid credit; honest clients (dense seq) recover by jumping, so the permanent brick is gone but the credit-burn is not.
- Test: 6824-6858 `seq_jumps_are_bounded_and_a_payer_bound_query_key_is_mandatory` (fails if the seq bound or key check were removed, and checks forged binder 401, swap 409). Does not cover the packed path ordering (c), persistence (b), or the HTTP handler.

## 4. Defense cache flush: PARTLY
- Fix: `find_defense_by_y_root` 2320-2343 searches the cache then `DefenseJournal::find_by_y_root` (defense_journal.rs: `by_y_root` index to the latest frame offset, `read_frame_at` re-verifies length bound, tag, decode, and that the frame holds the root). Packed answers now retain the batch defense too (2994-3003). `needs_defenses` includes any signed ed448 receipt (2973-2975).
- Limits: (i) journal exists only when an ed448 signer is configured (3102-3109); a worker without it still has the 4096-entry FIFO and its unpacked Ed25519-signed receipts are flushable (main.rs only warns). (ii) Retention is not by age: the journal is append-only forever ("deliberately no compaction", defense_journal.rs header) so retention = unbounded disk; the in-memory index `by_y_root` grows ~40 B per defense for the life of the process and is rebuilt over the whole file at open. (iii) Lookups and every query's append share one `Mutex<DefenseJournal>` and the lookup does disk I/O (case-handling can stall appends). (iv) Free/cheap flood now converts into disk fill rather than lost defenses.
- Test: defense_journal.rs `evicted_defense_is_found_on_disk_by_y_root` (fails if find_by_y_root/index removed). No test drives `WorkerState::find_defense_by_y_root` fallback or the flush scenario. Old tests 6630/6642 still only check cache eviction.

## 5. RPC permit starvation of the sweeper: FIXED for claims, OPEN for registration/pool-open
- Fix: claims use their own class `ACTIVE_CLAIM_RPC_CALLS` / `MAX_CLAIM_RPC_CALLS = 2` (3892); register (3967) and pool-open (4376) keep `ACTIVE_CHAIN_RPC_CALLS` (2). Pool-open now releases its permit across ZK verification and reacquires after (4515-4524).
- Remaining: two attacker `register` calls on random ids (each an RPC round trip, up to 60 s timeouts) still starve legitimate registration and pool opens; no negative cache. Claim class (2 slots) is shared with the admin `/v1/tab/claim` (admin-token gated), fine. Pool-open still takes its permit before JSON parse of a body up to 32 MiB.
- Test: none exercises the permit classes. Removing the separate counter would not fail a test.

## 6. Connection starvation: PARTLY (uncommitted)
- Working-tree `MAX_PER_PEER 4` (connections.rs:15) with test `fifth_idle_connection_from_one_subnet_is_refused`; not in HEAD. 64 permits / 4 per group = 16 groups still saturate 16 threads; first-frame deadline still 5 s for the magic then 30 s per frame (3182-3213), deadline still starts at dequeue. A /48 IPv6 holder or botnet still starves; relays (56 slots) unchanged. Test would fail if cap reverted to 16; does not test pool starvation.

## 7. Unauthenticated pool deposit: OPEN
- `handle_pool_deposit` 4132-4200 unchanged; `deposit_leaf` not in the channel.rs diff. No chain confirmation or reconciliation. No test.

## 8. Packed geometry squatting: OPEN
- `get_or_build_packed_server` 2639-2695 / `packed_geometry_allowed` (first-come, max 4, no eviction) unchanged; `prepare_packed_layers` still called only from bonsai_engine tests, not main. Test 5235 asserts only the cap, which is the problem.

## 9. Tick persistence: PARTLY
- Fix: `tab_journal.rs` (Register / Tick / Bill records, fsync per append, compacted on open); ticks journaled before the ack (3073, 1727); bill journaled before the answer leaves (`TabCharge::persist` 1386, called 2538 and 3015); registration journaled with rollback on failure (2153-2166); replay at start 3243-3245 re-verifies ticks.
- Gaps: (a) only when an ed448 signer is configured (journal path derived from it, 3106-3109); otherwise nothing persists. (b) Pool-funded escrows registered in `handle_pool_open_tab` call `register_tab` directly (4599) with no `Register` journal record, so after a restart their registration, verified ticks and bills are lost (Tick/Bill records replay as "not registered"). (c) `qauth_key` not journaled (see 3b). (d) If the tick journal append fails after the in-memory verify, the client gets an error but the tick is already accepted in memory; its retry fails as stale (low). (e) `staged_unpaid` not persisted (restart resets staging credit).
- Test: 6864-6920 `restarted_worker_restores_escrow_bill_from_its_tab_journal` (Register + Bill + refund-supersedes; fails if journaling removed). No test for Tick replay, pool escrows, or without a signer.

## 10. Staging priced in ticks, amplification: OPEN, slightly worse
- `STAGE_CREDIT_SESSIONS = 16`, reset by any verified tick (1714, 3065); `min_unit_price` default in code 0 (3238), CLI default 2. `TAB_CREDIT_QUERIES` is now 1 (was 0): `billable` allows one query of credit (`accrued + credit_queries * fee`), so a fresh escrow with zero ticks passes `admit_session`'s `billable` and can stage 16 sessions on a payer signature alone, plus one free query (any fee <= deposit, since the credit is `1 * fee`). Cost to attacker per escrow is one open tx (5,000 lamports) and locked rent.
- Tick still not bound to the session (binwire SessionProof::Tick). No test.

## 11. Bind replay: OPEN
- `session_bind_message` (binwire.rs:217-226) unchanged (no nonce/slot). Low.

## 12. Unbilled sessions replaceable: OPEN (unchanged, documented)

## 13. Misc
- 13a (pay before verify): CHANGED. `TAB_CREDIT_QUERIES = 1` (136-139): direct escrows get one unpaid query ("verify-before-pay"), pool-funded 0. This reverses the earlier "first tick precedes the first answer" rule for direct escrows; free queries are bounded to one per escrow but by tx fee only (see 10). Doc comment and the README claim are now consistent with the code; the one-query exposure is real.
- 13b sweeper ordering: OPEN (still sequential by id, tab_backlog 2274-2295 unchanged). 13c retries on gone escrows: OPEN. 13d pool register_tab-after-open failure: OPEN (4599-4608).

## Summary of new problems introduced
1. qauth key binding not journaled: reverts on restart (3b).
2. QAUTH signature verified after charge and heavy work; bound key is public, so a forged-signature query holds in-flight slot / bumps seq transiently (3c).
3. Pool-funded escrows not journaled (9b).
4. Defense journal index grows without bound and shares one mutex with the append path (4).
5. `TAB_CREDIT_QUERIES = 1` plus staging admission via `billable` gives a fresh escrow 16 stagings + 1 free query (10).
6. HEAD test module referenced undefined `program` in several `prove_pool_bundle` calls (fixed only in the uncommitted diff): test evidence at HEAD may not compile.

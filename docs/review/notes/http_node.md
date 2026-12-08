# http_node.rs review (dreggference-node worker HTTP/DRGBIN server)

Read in full: lines 1-4614 (all non-test code). Lines 4614-6176 are `mod tests` only (checked by symbol listing; test names skimmed, bodies not read line by line).
Sibling code consulted: binwire.rs (frame/stage/query codecs), connections.rs, channel.rs (PqTabWorker::from_escrow, deposit_leaf, local_tick),
worker_ed448.rs (WorkerQueryAuth), dark-tab TabTickVerifier, wire tab_escrow.rs, chain.rs (get_account_data), main.rs (sweeper loop), defense_journal.rs (append).

## Findings (most serious first)

### 1. HIGH CONFIRMED - register_tab_escrow never checks the escrow account is owned by the program: fake escrow = free inference, and escrow-id squatting
http_node.rs:1775-1820 (`register_tab_from_chain` -> `rpc.get_account_data(&address)` -> `register_tab_escrow`), chain.rs:584-601 (`get_account_data` returns only data bytes, no owner),
channel.rs:869-909 (`PqTabWorker::from_escrow` checks only `TabEscrow::unpack` (len 416 + "DRGTAB01" + status byte <= 1), `escrow.worker == worker`, recomputed chain_id, `settled_tick < max_ticks`).
Contrast with `confirm_pool_escrow` (3794-3808) which does check `get_account_owner == program_id`. The register path does not.
Attack: anyone who can create ANY account with 416 attacker-chosen bytes (an account owned by an attacker program; a few lamports) writes a DRGTAB01 blob naming this worker, this model_id, a pay_root whose preimages the attacker knows, tiny/any unit_price >= floor, huge max_ticks. POST /v1/tab/register (unauthenticated) registers it. The attacker then pays ticks and gets answers; the worker's CLAIM on that account can never succeed. Free inference up to max_ticks, plus the sweeper burns RPC/fees on doomed claims. Also feeds finding 6 (free flood).
Squatting variant: the table key is `verifier.tab_id()` = `escrow.payword_id` (1733, 1744), but the RPC fetch uses the request address. A fake account F with payword_id = E (a real escrow not yet registered) registers under key E with attacker pay_root/allowance/chain. `handle_tab_register(E)` then sees `tab_registered(E)` (3464) and returns the attacker's state; E's genuine ticks fail verification. Targeted DoS of any escrow between its open and its first register.
Also not checked: `status`, `expiry_initiated_slot`, `expiry_slot` vs current slot (see 2).
Fix: in register_tab_from_chain read owner+data in one getAccountInfo and require owner == program_id; require payword_id == address unless pool-funded (and then require the pool nullifier PDA); key the table by account address and keep a payword_id->address map that refuses duplicates.

### 2. HIGH CONFIRMED - worker never checks the escrow is still claimable when serving; free service after expiry/finalize
last_claim_slot is stored (1213-1216, 1757, 1818) but read only by eviction (1223) and the sweeper (594-597, 1917). `charge_tab` (1827-1878), `billable` (1230-1253), `admit_session` (1494-1549), `verify_tab_tick_wire` (2625-2647) never consult the chain slot or `last_claim_slot`.
Attack: open a real escrow with large max_ticks, register it, let it expire (expiry+grace), have anyone INITIATE/FINALIZE (permissionless), take the refund. The in-memory verifier lives on (evicted only when the 4096-entry table is full AND only if idle, 1221-1225). The payer keeps revealing PayWord preimages (free hash steps) and keeps getting answers up to max_ticks worth, none claimable. Even within the window: queries served in the last margin cannot be claimed (finalize needs only 150 slots, tab_escrow.rs:41).
Fix: in charge_tab/admit_session/verify tick, refuse when chain_slot() is None or > last_claim_slot - claim_margin (the sweeper margin), and refuse registration of escrows with expiry_initiated_slot != 0 or inside the margin.

### 3. HIGH CONFIRMED - queries are unauthenticated bearer requests keyed by (tab, session_id); QAUTH authenticates nobody
OP_QUERY_COMPACT -> execute_query (2084-2151): no authentication at all. OP_QUERY_PACKED_COMPACT -> execute_packed_query (2436-2621): `qauth` is `Option` (2498) and, when present, `auth.verify()` (worker_ed448.rs:121) only checks the signature against the key embedded IN the same struct (`client_pubkey`); the worker never compares that key with anything (the escrow carries an Ed25519 payer, not an Ed448 key). Any attacker can self-sign a QAUTH, or omit it.
Session ids are guessable: the reference client uses `format!("drgbin-packed-{sid_num}")` with a counter from 0 (bonsai_engine.rs:4974, 5082); the tab id is public on chain; transport is plaintext TCP/HTTP.
Attack on any payer who has prepaid a tick: send a well-formed packed query (random canonical residues, staged geometry is deducible) for (tab, "drgbin-packed-0") with seq = u64::MAX-1 and fee up to accrued. `charge_tab` (1853) accepts any seq > last_seq, so `last_seq` becomes ~u64::MAX; every legitimate query then fails 409 forever, the payer's prepaid fee is consumed by the attacker's query, and the worker signs a receipt for the victim's escrow at that seq. The escrow is bricked for the worker (deposit stays locked to expiry).
Fix: authenticate every query with the payer's Ed25519 key already pinned at registration (sign tab, session_id, seq, fee, query_root, min_slot) or bind a per-session MAC key in the payer-signed session bind; make it mandatory; bound seq jumps (e.g. seq <= last_seq + MAX_INFLIGHT window).

### 4. MEDIUM-HIGH CONFIRMED - defense cache is a global 4096-entry FIFO flushable by anyone, so honest answers become undefendable inside the dispute window
DefenseCache (1298-1362) evicts oldest globally by count (`entries.len() >= capacity`), no per-escrow quota; find_defense_by_y_root (1946) searches only this cache, not the journal. Dispute window is >= 1,500 slots (protocol.rs:89, default 14,400). A challenger who wants to slash an HONEST worker answers once, then sends 4096 cheap queries (paid, or free via finding 1, or via the unauthenticated path of 3), then opens a case; the worker cannot produce the defense and is slashed for timeout (main.rs warns about exactly this outcome for restarts). Only restarts replay the journal (and then also cap at 4096).
Fix: per-escrow retention quota plus lookup falling back to the journal (index by y_root/(tab,seq) on disk); retention must be keyed to the dispute window in slots, not entry count; refuse new work rather than evict an undisputed-window defense.
Related (SUSPECTED, did not read the whole journal): `DefenseJournal::append` (defense_journal.rs:323) is append-only with a `sync_data` per query on the critical path; I saw no compaction, so a free-query flood fills the disk.

### 5. MEDIUM CONFIRMED - one tiny pool of 2 chain-RPC permits shared by claims, registration and pool-open; attacker can starve the claim sweeper at tab expiry
`ACTIVE_CHAIN_RPC_CALLS` max 2 (106). Taken in `claim_tab_now` (3413), `handle_tab_register` (3465, for any unknown id) and `handle_pool_open_tab` (3830, taken BEFORE the body is parsed and held through ZK verification, even on requests that never use RPC). Registration of arbitrary random ids costs an RPC round trip each (timeouts 15 s connect / 45 s read, chain.rs:252-254). Two concurrent attacker requests keep both permits busy; `claim_tab_now` returns 429 and the sweeper (which tries once per 60 s per escrow, main.rs:2271) records an error and moves on, repeatedly, until the tab passes `last_claim_slot` and the payer can refund the unclaimed ticks.
Fix: dedicated permit class for claims (reserved slot), take the pool-open permit only after cheap validation, negative-cache failed register ids, require the escrow to look valid before RPC.

### 6. MEDIUM CONFIRMED - connection pool starvation: per-peer cap equals thread count, thread pinned for 30 s by a silent connection
connections.rs: MAX_ACTIVE_CONNS 64, MAX_PER_PEER 16, grouped per IPv4 /24 or IPv6 /64. http_node.rs:85 WORKER_POOL_THREADS = 16. Each accepted connection runs `serve_worker_connection` (3175) on a pool thread for its whole life; after 8 magic bytes (5 s deadline) the thread blocks up to FRAME_READ_TIMEOUT (30 s, 3193/3213) per frame/request even if nothing arrives, then the peer reconnects. The deadline clock starts when a thread dequeues the connection (DeadlineReader::new inside the handler), queued connections are never timed. Four /24s (or four IPv6 /64s, which one /48 holder has 65k of) fill all 64 permits and all 16 threads; legitimate clients wait behind them. Trusted relays share a 56-connection pool, so one client behind an onion exit can do it alone.
Fix: do the first-byte/header read on an acceptor with a short (1-2 s) deadline before taking a worker thread, hand only complete requests to the pool, make permits < threads or add per-connection idle deadline < 5 s for the first frame.

### 7. MEDIUM CONFIRMED - unauthenticated pool deposit mutates the worker's ledger with no on-chain confirmation
handle_pool_deposit (3618-3692) -> channel.rs:1321-1394 `deposit_leaf`: only checks `amount == denomination` (and for qsag mode that the payload decodes and names this pool/leaf; nothing verifies it was ever executed). It inserts the leaf into both `state` and `tree`, raises vault liability and deposit count, and returns an ix that the CALLER must submit (in direct mode the ix payer is the worker pubkey, `AnonPoolLedger::new(.., worker_kp.pubkey(), ..)`, http_node.rs:3067-3073). No reconciliation with the chain exists (rg found none). An attacker spamming deposits desynchronises the worker's tree/checkpoint ring from the on-chain pool so honest depositors get roots and proofs the chain rejects, and fills the tree (denial of the pool feature). Feature-scoped (only if `register_anon_pool` is used).
Fix: record a leaf only after reading the on-chain pool account/leaf, or build the ledger solely from chain state.

### 8. MEDIUM CONFIRMED - packed geometry cache is first-come, never evicts, keyed by client-chosen (packed_rows, block_cols)
`get_or_build_packed_server` (2248-2304) with `packed_geometry_allowed` (1046): at most 4 geometries per matrix, built (expensive `PackedStreamServerLayer::setup` + `packed_h_matrix_roots_ntt`) on first use and kept forever. `prepare_packed_layers` is only called from tests (rg: bonsai_engine tests only; main.rs does not). A staging request (which builds inline: trigger_wavefront_packed_prestage with inline_fallback true, 2407-2413) with packed_rows in {1,2,4,8} from any escrow that has prepaid one query fills the cache; afterwards every other client's geometry fails (error stored in the prestage map, query refused). Cost to attacker: one tick. Lasts until restart.
Fix: prebuild the operator-configured geometries at startup and reject others; or LRU with pinned operator set.

### 9. LOW-MEDIUM CONFIRMED - worker state is memory-only: verified ticks and billing are lost on restart
`tab_verifiers` (1392) has no journal (rg for tick persistence: none). The worker claims lazily (min_claim_payout 250k lamports, main.rs:1914; sweep 60 s). A crash/restart discards every unclaimed verified tick; re-registration restarts from the on-chain checkpoint. The payer has the ticks but no obligation to resend, and `answered_fee` is gone too. main.rs prints a warning for the defense journal but nothing for ticks.
Fix: journal the highest verified tick per escrow (fsync) before answering a query it pays for, and replay on start; claim at shutdown.

### 10. LOW-MEDIUM CONFIRMED - staging compute is priced in ticks of unit_price, not in compute; amplification
`admit_session` (1494-1549): each verified tick (any unit_price >= floor, floor default 0 via `min_unit_price` AtomicU64::new(0), 2788; main default is higher) resets `staged_unpaid` to 0 (1534, 2637), allowing STAGE_CREDIT_SESSIONS = 16 more prestages (each prestage = full `H' * vec(ksk)` across all matrices on up to 8 threads, or inline on the pool thread). A Payer-signed bind needs no tick at all, only `billable(fee_per_prompt)` once, and 16 unpaid stagings accrue. One-atom ticks buy 16 heavy prestages. The Tick proof is also not bound to the session (`SessionProof::Tick`, binwire.rs:235), so an on-path observer who sees a tick before it lands can use it to stage their own session under the victim escrow and, via the per-escrow 32 MiB/256-session LRU (1145-1157), evict the victim's staged session (SUSPECTED for the path observer part: needs plaintext transport, which this code uses).
Fix: bind the tick to (session_id, ksk_root) or only sign-bind; charge staging at fee_per_prompt-equivalent.

### 11. LOW CONFIRMED - payer-signed session bind has no freshness
`session_bind_message(tab, session_id, ksk_root)` (binwire.rs:217-226) has no nonce/slot. Anyone who saw the signature can replay it after the session was evicted to re-stage (and re-run prestage, consuming `staged_unpaid` credit) the payer's own material; with predictable ids (finding 3) restaging noise is cheap. Minor on its own.

### 12. LOW CONFIRMED - unbilled workers: staged sessions are replaceable by anyone
Worker with fee_per_prompt == 0 keys sessions as (UNBILLED_TAB, session_id) (1475-1488). Any client staging the same id (the reference client's ids are `drgbin-packed-N`) replaces another client's staged key; the victim's next query is answered against the wrong key. Documented "only a worker charging nothing admits" but ids collide across clients.

### 13. LOW CONFIRMED - docs/accounting nits that matter
- `TAB_CREDIT_QUERIES = 0` and `billable` mean the tick for query n is revealed BEFORE the answer is verified (payment precedes verification). Fine as code, but any doc stating the client verifies before revealing a tick describes the pay-for-previous scheme, which this worker refuses (402 "pay the outstanding answer first", 1243-1249). A false answer costs the payer one tick before slashing.
- `sweep_tab_claims` (1924-1942) is sequential and ordered by escrow id, not by urgency; one slow multi-checkpoint claim (up to hundreds of sequential `send_and_confirm`, 4168) can push a near-expiry escrow past its 1,500-slot margin. SUSPECTED (no timing measured).
- After `now > last_claim_slot` the sweeper keeps retrying a gone escrow every pass (log and RPC noise) because eviction only runs when the table is full.
- `register_tab` after `commit_open_tab` and the on-chain open (4039-4056): a capacity/duplicate failure returns 503 after the client's nullifier is spent and funds are escrowed to a tab the worker will not serve (funds recoverable only at expiry). Narrow race.

## Read and found sound
- HTTP parsing 850-956: header/line/count caps, TE rejected, conflicting Content-Length rejected, body read incrementally (no 32 MiB prealloc), absolute per-request deadline via DeadlineReader (3117-3164).
- DRGBIN frame decode (binwire.rs:108-147): 32 MiB cap; `vec![0; payload_len]` is allocated before the read (calloc, lazy pages; up to 64 x 32 MiB virtual worst case) - low. StageKsk/StagePackedKsk/QueryBin decoders check length before allocating (unpack_bits checks `bytes.len() == ceil(count*bits/8)` before `with_capacity`).
- Poisoned locks are consistently recovered with `unwrap_or_else(into_inner)`; connection handler panics are caught (289). No network-reachable unwrap/expect found in the read paths (expects are on lengths already checked).
- Integer handling: `highest_tick`, deposit math (saturating/checked), `staged_*_bytes` (checked), SessionTable byte accounting (saturating, global/per-tab caps), tests for it.
- TabCharge refund-on-failure and seq rollback logic (1265-1296) is correct for the sequential case; concurrent in-flight bounded to 4 per escrow.
- Admin token compare is on a blake3 digest of a >=32-byte token; claim endpoints refuse without token.
- Receipt slot window (`receipt_slot_at`, 145-154) rejects client future-dating and fails closed when the slot clock is down.
- Pool open: size caps before decode, onchain-confirmed escrow read-back with owner check (3794-3827), nullifier in-flight RAII guard.

## Not reached / not verified
- Test bodies 4700-6176 (not read line by line).
- `PackedStreamBatchQuery::from_bytes`, `KskUpload` shape validation inside `prestage_mask` (a malformed ring_n/ell upload: does it return Err or panic inside the detached prestage thread? A panic there would leave `started` set and waiters sleeping 60 s per query) - SUSPECTED, not checked.
- On-chain claim path owner/state checks in the program (to see what a fake-escrow claim does, finding 1).
- Whole defense_journal.rs (compaction, recovery caps) and AnonPoolLedger beyond deposit_leaf.

Note: a stray placeholder file was created by mistake at docs/review/notes/http_node.md (wrong path, content "placeholder"); safe to delete.

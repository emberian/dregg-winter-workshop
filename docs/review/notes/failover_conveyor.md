# Review: stream_failover.rs, mtp_conveyor.rs, preflight.rs, chain.rs

Paths relative to dreggference/crates/dreggference-node/src/.

## Findings (ranked)

1. HIGH CONFIRMED - chain.rs:584-601 (get_account_data drops the owner) -> http_node.rs:1777-1791
   (register_tab_from_chain, reached from handle_tab_register at http_node.rs:3470 with a
   client-chosen `tab_hex`) -> http_node.rs:1800 register_tab_escrow -> channel.rs:869 PqTabWorker::from_escrow.
   Nothing checks that the account is owned by program_id or is the program PDA. Attacker creates an
   account owned by their own program holding a forged DRGTAB01 blob (worker = victim, own pay_root,
   chain_id recomputed from public inputs, max_ticks large). Worker registers a tick verifier, then
   accepts attacker-minted PayWord ticks against attacker's pay_root and serves for free; the on-chain
   claim fails later. Also each forged tab takes one of MAX_TABS=4096 slots (http_node.rs:97).
   Contrast confirm_pool_escrow (http_node.rs:3806) which does check get_account_owner.
   Fix: fetch via get_account_info and require owner == program_id (and tab == derived PDA where one
   exists) inside fetch_tab and register_tab_from_chain.

2. MEDIUM CONFIRMED - stream_failover.rs:1097,1450,1546-1553 + bonsai_engine.rs:7317 + cli_total.rs:903,1124
   The pool takes a single `slot` per project() call and verifies every receipt against it with
   `max_skew`. GrieflessBonsaiBackend passes self.current_slot, set once at construction from
   `d.min_slot` (cli_total.rs:903/950); `set_current_slot` (bonsai_engine.rs:7144) has no callers anywhere in
   the workspace (rg over *.rs). Workers with an RPC sign issued_slot = chain slot (http_node.rs:1699-1707,
   receipt_slot_at). After >max_skew (64 in CLI) slots every honest receipt fails StaleSlot
   (worker_ed448.rs:284-288) -> QuarantineReason::ReceiptRejected, which is_permanent
   (stream_failover.rs:1546) -> no re-admission. Before that point the worker itself refuses a stale
   min_slot (Suspect, recoverable). Result: a long generation, or any RPC that lags/lies about slot,
   permanently quarantines every honest worker; pool returns NoLiveWorker. Fix: take the slot from the
   chain client per attempt (or per project), and make StaleSlot a Suspect (non-permanent, no evidence)
   reason.

3. MEDIUM CONFIRMED - mtp_conveyor.rs:604 (on_commit begin_step_for_weights(_, k_acc)), :1196-1211
   (batch_t = 1 + proposals.len()), :1204 forward_tokens_speculative(&candidates).
   The number of rows sent to the worker varies per round with (a) accepted draft count k_acc for the
   blk.64 resync and (b) proposals.len() for NGramSuffixDrafter/ClosureDrafter (drafter returns fewer or
   zero proposals when no n-gram match, :851-879). Where the backend does not pad, the worker sees these
   counts: query_packed_slice_inner sends send_rows = active_rows when pad_to_full=false
   (hfhss stream_reinspire.rs:6383; used by dpw_packed_gpu.rs:2432,2438), and the non-packed pool path sizes
   sessions rows*n_limbs and re-stages on a row change (stream_failover.rs:795-807, bonsai_engine.rs:7270-7290).
   Padded path (query_packed_rows, pad_to_full=true, stream_reinspire.rs:6493-6503) hides it for trunk
   queries only. Worker learns draft acceptance each round (text predictability) and, with the n-gram
   drafter, whether the suffix repeats earlier text. Fix: always send a fixed R (pad rows) for trunk and
   MTP-sync queries, or document as leak.

4. MEDIUM CONFIRMED - stream_failover.rs:1565-1591, 1593-1609, 555-558
   `strikes` is incremented (:1603) and never read. recover_suspects re-admits a Suspect after a fixed
   cooldown (30 s in cli_total.rs:1137) and sets state = Live (:1585) which also resets the strike count.
   A worker that times out every query is re-admitted forever; each cycle runs reconnect() (no timeout in
   trait; TCP impl takes the conn mutex, bonsai_engine.rs:6325-6350), a full StreamSession::new keygen,
   and a stage bounded only by `deadline`, all synchronously at the top of project() (:1108) and inside the
   run loop (:1145), and then costs another `deadline` when queried. Doc comment at :45-46 says strikes are
   counted but there is no consumer. Fix: exponential cooldown by strikes, cap, permanent after N; keep
   strikes across re-admission until a verified Served.

5. LOW-MEDIUM SUSPECTED - stream_failover.rs:1366-1378, 1399-1410, 1219-1227
   Every attempt, including timed-out, failed and hedge-lost ones, signs a QAUTH carrying `fee`
   (cfg.fee) with a fresh seq. The failover pool has no payment path at all: no TabTick code between
   bonsai_engine.rs:6860-7420 and none in the failover branch of cli_total.rs:1040-1160 (ticks appear only on
   the packed-gpu/TCP backends). So "ticks only after a verified answer, to the right worker" is not
   exercised by failover; and if a (QAUTH, receipt) pair is billable on the L1 Dispute58 route, a hedge
   bills the loser too. Could not verify the billing rule of the court program.

6. LOW CONFIRMED - stream_failover.rs:1537-1544, 1508, test at :2030-2034
   With a finite SketchStock, one rejected response retires the sketch and the eager ensure_sketch(lp)?
   at settle (:1508) aborts the whole projection with SketchSupply while untried honest standbys remain
   (the test at 2030 pins this). CLI uses on-demand minting (bonsai_engine.rs:6836-6860) so exhaustion
   does not occur there, but each reject costs the client a full DirectStreamSketch::build from the
   weights plus a rows*dim_n public recompute in judge (:903-913) on the token path when no other
   worker is live (:1150). Bounded by the number of listed workers, because a convicted worker is
   permanently quarantined. Fix: retry the sketch lazily at the next launch, not in settle.

7. LOW CONFIRMED - stream_failover.rs:949,955 (judge_slots)
   Verdict handling writes WorkerState::Live / AwaitingJudgement unconditionally. If quarantine_worker
   (public, :775) or another path changed the slot's state between rejection and judgement, an
   exoneration resurrects a permanently quarantined worker. Needs an external caller; low.

8. LOW CONFIRMED - stream_failover.rs:749
   next_seq starts at 1 in every process; workers keep a last_seq per tab (http_node.rs:1850) and
   answer 409 for seq <= last. A restarted client on the same channel is refused until it burns up to
   last_seq attempts. Persist or derive from the chain/tab checkpoint.

9. LOW SUSPECTED - chain.rs:707-762 (send_and_confirm retry)
   After ConfirmTimeout (75 s, :259) the loop rebuilds the tx with a new blockhash and resends. A
   blockhash is valid ~150 slots (~60-75 s), so the first transaction can still land after the wait;
   non-idempotent instructions could execute twice. Could not check each instruction for idempotence.

10. LOW CONFIRMED - chain.rs:246-250, 320-333, 445,704
   The mainnet rail is a substring test on the URL plus a getGenesisHash read from the same RPC, run
   only before writes (reads never call it). Any proxy hostname passes the substring test and a
   lying/proxying RPC can report a devnet genesis. preflight.rs:98 prints the same genesis as
   evidence. Single RPC for slot, bond, account data, all at "confirmed" commitment (:546,554,605).

11. LOW CONFIRMED - preflight.rs:180-216
   Phase 2 accepts an executable account owned by the upgradeable loader without reading the
   ProgramData upgrade authority or whether the programdata is intact; "preflight OK" is compatible
   with a hot-upgradable program. verify_operator_active_bond (sdk preflight.rs:26-46) ignores
   active_disputes/slashed_count (the report prints them but does not fail on them).

## Session / secret discipline (the lane's main question): sound
- Every attempt encrypts under a staged session (launch_next :1336-1366). Served sessions are kept only
  with used_layers; a warm spare is reused only for layers not in used_layers (:1337) and prepare()
  replaces any session with a non-empty used_layers (:983-993). StreamSession::encrypt also enforces
  (row, layer) uniqueness with its ledger (hfhss stream_reinspire.rs:2858-2872), so even a code bug
  returns SecretReuse.
- Every non-Served exit drops the session and calls drop_session: fail() :1530, Direct :1484,
  Malformed :1514, timeout :1240, cleanup_inflight :1117, hedge losers :1220, quarantine :1594.
- A consumed StreamPending is moved into verify_and_decrypt (:1457); no path reuses it.
- Same plaintext to two workers: yes, on failover and hedge, always under different sessions with
  independent secret and noise seed (each worker has its own StagedSession). SketchFault re-asks the same
  worker with a fresh session (test :2059-2060). Colluders see independent ciphertexts, as documented.
  A faulty-first worker choice lets a listed adversary force x to be sent to every worker in turn.
- Packed rows: query_packed_slice_inner marks (layer, packed_rows, block_cols) slot flags before
  encrypting (:6375-6392) and per-slot noise streams; rolled-back speculative rows consumed their slots
  and a new round must use a new session or a fresh slot, never re-encrypt the same slot (SecretReuse).
- Verification before decrypt and before any stat is credited: settle :1429-1458; receipt checked
  before the sketch is read (:1435-1452), so forged receipts do not burn a sketch.
- Quarantine by an attacker: worker-controlled inputs lead to permanent quarantine only for
  ReceiptRejected, Malformed and a located SketchReject; each needs the worker's own signed bad data.
  A lost hedge is marked Timeout only if it truly overran its deadline (:831-849). The only way I found
  to eject honest workers is the client-side slot staleness in finding 2.

## Discovery / assignment (architecture question)
There is none. Worker lists are supplied by hand.
- CLI: `--worker HOST:PORT --worker-pubkey HEX114` plus repeatable `--standby-worker` /
  `--standby-worker-pubkey` pairs (cli_total.rs:46,64-65,369-376,404-410,480-486); connections built at
  cli_total.rs:1078-1101; `--worker-operator` reads the chain only to fetch an ML-DSA pin
  (cli_total.rs:267-275,392), not to enumerate operators.
- Pool: `GrieflessStreamWorkerPool::new(workers: Vec<..>)` "workers[0] is the primary, the rest are
  standbys in order" (stream_failover.rs:719-725). Selection is first Live untried in `order`
  (launch_next :1328); failures demote to the back (:1611). No load balancing: the primary takes all
  traffic until it fails; standbys only get keepalive stages (prepare :968-1093, re-staging a full KSK
  upload per token to every live standby).
- Layer assignment: none. add_layer / add_layer_lazy register a layer on the pool (:757,764), not per
  worker; every worker is assumed to hold every layer (GrieflessBonsaiBackend::prepare_all_parallel
  registers every layer on all workers, bonsai_engine.rs ~6960). A worker that lacks a layer just errors
  (WorkerError -> Suspect, then re-admitted on cooldown, finding 4); quarantine_worker (:775) exists for
  "refuses layer registration at startup".
- Column shards: ColShardPool::new `workers[s]` serves shard s by position (stream_failover/colshard.rs:
  257-268); the same query/session is sent to all n shard workers by design (colshard.rs:326-352).
- On-chain: no registry of endpoints. OperatorNodeIdentity holds keys and the ML-DSA hash only
  (preflight.rs:648-657); get_program_accounts is used only to find disputes by worker
  (court_watcher.rs:104).

## Read and found sound (no finding)
- stream_failover.rs production code, lines 1-1616, in full (auth schemes, supply, lanes, run loop,
  hedge timing, settle, judge, prepare, recover); tests 1617-2208 read, 2209-2419 skimmed by name only.
- mtp_conveyor.rs in full 1-1853. verify_speculative_batch is correct (row j verifies draft j+1, bonus
  from row t-1, point-mass and residual cases). Rejection RNG is SplitMix64 from a config seed (client
  local, no privacy impact).
- preflight.rs in full; chain.rs in full (rpc_call retries are bounded; error mapping fine).
- hfhss session code spot-read: encrypt ledger (2858-2910), verify_and_decrypt (2912-2935), packed slice
  ledger (6375-6392).

## Not reached
- stream_failover.rs 2209-2419 (benchmarks and the hung-stage tests) only skimmed by name.
- bonsai_engine.rs forward_tokens_speculative / begin_step_for_weights internals (whether a step
  re-stages a fresh session each call, and whether TabTick release is strictly after verification) and
  dpw_packed_gpu.rs session sharing (limb_slot/mark_used) were not read; finding 3 and 5 depend on them.
- Court program billing semantics for QAUTH.fee; chain_litesvm.rs.

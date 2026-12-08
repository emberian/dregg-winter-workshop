# Recheck of failover/scheduling review against HEAD d2b45638 (commit 527db26b)

Paths under dreggference/crates/dreggference-node/src/. Working tree has uncommitted edits in
bonsai_engine.rs, dsketch.rs, http_node.rs, worker_ed448.rs; line numbers are from the tree as read.
Note: my first review read the working tree, which already contained some of the preflight/memcmp
changes; chain.rs and preflight.rs are unchanged relative to what I reviewed.

| # | Finding | Status | Current location | Fix right? | Test | New issue |
|---|---|---|---|---|---|---|
| 1 | forged escrow account accepted (no owner/PDA check) | FIXED | http_node.rs:2086-2106 (register_tab_from_chain uses get_account_info + check_escrow_account), 4315-4337 (owner == program_id, lamports != 0, unpack, pq_tab_pda(payer, nonce) == address and bump), also reused at 4354; open/expiring/closed refused 2120; serve-window 2124 | Yes for the RPC path. Try: attacker-owned account (owner mismatch), system account squatting the PDA (owner mismatch), wrong bump, zero lamports, all rejected. PDA can only be created by the program so data is program-written. | http_node.rs:6776-6787 | `pub register_tab_escrow` (http_node.rs:3423) and journal replay (2032) still skip owner/PDA, by design for embedders/local journal. chain.rs `fetch_tab`/`get_account_data` still drop owner (used only by submit_tab_claim, where the chain rejects a bad escrow). |
| 2 | stale slot permanently quarantines honest workers | PARTLY | stream_failover.rs:796 set_slot_clock, 818-826 live_slot, 1052 refresh in prepare, 1530-1545 settle (probe at SLOT_WINDOW_PROBE_SKEW=u64::MAX/4 then c.refresh(), else QuarantineReason::SlotSkew, a Suspect); slot_clock.rs; cli_total.rs:293-298,935,1180 wires a 10 s RPC clock | StaleSlot is no longer permanent (probe isolates window-only failure; SlotSkew is suspect). But not complete: (a) SlotClock floor is monotonic (slot_clock.rs now() takes fetch_max, reanchor keeps floor), so one RPC read that is too high (lying or glitching RPC, or the `start.max(first)` seed in cli_total.rs:297) pushes the client permanently ahead of the chain; every honest receipt then fails the window, refresh cannot lower it, each failure adds a strike, and after MAX_SUSPECT_STRIKES=5 every worker is Flapping (permanent). It also signs min_slot far ahead, which workers refuse (receipt_slot_at). (b) library users who do not call set_slot_clock still get a fixed slot (only suspect, not permanent, now). | stream_failover.rs:2240 (500 slots of progress, with and without clock). No test for an over-high RPC slot. | refresh() is a synchronous RPC (up to 7 retries) inside settle on the token path, triggerable by a worker sending receipts just outside the window. Fix: bound a refresh to a sane advance, or let a lower RPC answer lower the floor; cap RPC-forced strikes. |
| 3 | row counts leak speculative acceptance | PARTLY | row_bucket.rs (Exact / PowerOfTwo default / Fixed(n)); bonsai_engine.rs:7239-7243,7343,7386-7395 (Griefless pads and drops padded outputs); dpw_packed_gpu.rs:2317,2372; cli_total.rs:1005 (packed-gpu: Fixed(mtp_tokens)), :1181 (Griefless CLI: PowerOfTwo) | Not a fixed R on every path. Default and Griefless CLI use PowerOfTwo, so the worker still learns ceil(log2 rows): resync k_acc 1,2,3-4,5-8 are four distinguishable classes, and batch_t likewise. pad_speculative_rows_to_bucket falls back to the exact count when padded > limit (max_session_rows), so the leak returns at the budget boundary. Prompt length and total row count of prefill remain visible within a factor 2. Packed trunk queries via query_packed_rows(_i16) were already padded to packed_rows. mtp_conveyor.rs itself is unchanged and still emits k_acc / 1+proposals. | row_bucket.rs unit test only (mapping). No backend-level test that the wire row count is constant. | Padding repeats the last real row, so padded rows carry duplicate plaintext, each under its own row secret in the non-packed path (fine) but distinguishing nothing extra. The default for plain decode is also PowerOfTwo, so `Exact` is only reachable by explicit config. |
| 4 | strikes never read; flapping worker re-admitted forever | FIXED (with a side effect) | stream_failover.rs:93-104 (MAX_SUSPECT_STRIKES=5, cooldown doubles up to 2^4), 1659-1690 recover_suspects uses per-strike cooldown, 1693-1712 quarantine adds strikes and goes Flapping at 5, 1558 strikes reset on verified answer | Yes for the loop. Re-admission keeps strikes. Reconnect is still synchronous with no timeout (trait default and bonsai_engine.rs:6325 takes the conn mutex), so a stuck lane can still stall recover_suspects, though now at most 5 times per worker. | stream_failover.rs:2299 | Strikes reset only on a verified answer, but a standby is only queried after the primary fails. Every transient event (stage timeout in prepare, a lost hedge that overran its deadline via reap_abandoned, reconnect failure, slot skew) strikes it, so five unrelated blips over a long run permanently quarantine an honest standby that never had a chance to answer. Decay strikes with time or on a successful stage. |
| 5 | failover has no payment path; every attempt signs a QAUTH with fee | OPEN | stream_failover.rs:1445-1456 (seq per attempt, fee cfg.fee); no tick code in GrieflessBonsaiBackend (bonsai_engine.rs ~6950-7470) or the CLI failover branch | Unchanged. Commit message mentions payer-bound QAUTH and recourse for paying ticks, but those are on the packed/TCP path, not the pool. | none | Still unverified whether a (QAUTH, receipt) of a hedge loser is billable on the L1 route. |
| 6 | finite SketchStock: one reject aborts token with standbys left | OPEN | stream_failover.rs:1580-1590 (`self.ensure_sketch(lp)?` inside settle after queuing judgement), 1631-1638 | Unchanged. CLI uses on-demand minting so only embedders with a SketchStock hit it. | test at ~2128 still pins the abort | none new |
| 7 | judge could resurrect a quarantined worker | FIXED | stream_failover.rs:1017-1035 (Unjudged keeps Quarantined; SketchFault sets Live only if state is AwaitingJudgement); quarantine() now never downgrades a Quarantined worker (1693-1712) | Yes. | stream_failover.rs:2338 | none |
| 8 | next_seq restarts at 1 | PARTLY | stream_failover.rs:806-813 (next_seq / resume_seq), bonsai_engine.rs:7230-7236, colshard.rs:296 | API exists and never moves backward, but no production caller persists or restores it (rg: only tests call resume_seq; cli_total does not), so a CLI restart on the same channel still starts at 1. | colshard.rs:756-758 only | none |
| 9 | send_and_confirm re-signs after confirm timeout (double execution risk) | OPEN | chain.rs:707-762 unchanged | n/a | none | |
| 10 | mainnet rail is a URL substring plus RPC-reported genesis; single RPC at "confirmed" | OPEN | chain.rs:246-250, 320-333, 546-606 unchanged | n/a | chain.rs:815 (substring only) | |
| 11 | preflight does not read upgrade authority; ignores active_disputes | OPEN | preflight.rs:180-216, 393 (verify_operator_active_bond, dreggference-sdk preflight.rs:26-46) | n/a | preflight.rs tests unchanged | |

Session/secret discipline re-read: still sound (drop_session on every exit, ledger unchanged);
quarantine() now also refuses to downgrade a permanent state, which closes a race where a lost hedge
timing out could turn Quarantined into Suspect.

## Discovery review (worker_discovery.rs, new in 527db26b)

What it is: a library. Workers serve `GET /v1/worker/advert` (http_node.rs:4052, built at
http_node.rs:1868-1900) as a DRGWADV1 advert signed by Ed448 identity key AND an ML-DSA-44 key over
(magic, payload, both public keys). `WorkerClusterDirectory::verify_advert` (worker_discovery.rs
~365-395) checks both signatures, cluster/program/model/manifest equality, ModelRecord merkle root,
operator == identity.operator == bond.operator, ed448_pk == on-chain identity, ML-DSA key hash ==
pinned non-zero on-chain hash, identity.verified == 1, bond.active and unbonding_amount == 0,
bonded >= min_bond, and announced_slot within [-150, +10] slots of the reader's slot.

Is it used? No. `rg` finds no caller of WorkerClusterDirectory, ingest_*, select_primary or
assemble_col_shard_roster outside the module's own tests (only the server side, http_node.rs, uses
the module). The CLI still takes `--worker/--standby-worker` lists by hand, and ColShardPool::new
still takes a positional Vec. So today the client trusts nothing from discovery because it never
reads it. If it were wired, the client would trust: (1) the endpoint URL list it fetches adverts from
(bootstrap is unspecified), (2) one RPC at `confirmed` for identity/bond/model (fetch_operator_chain_state
uses get_account_data with no owner check, but the PDAs are program-derived so only the program can
populate them), and (3) the slot it passes in.

Authentication and binding: sound. An outsider cannot forge an advert without both the Ed448 and the
ML-DSA secret keys of an operator whose hashes are pinned on-chain; a zero pin is refused. The signed
bytes cover the endpoint, layers, shard, price, load and slot, so none can be altered in transit.

Findings (all in worker_discovery.rs):

D1 MEDIUM CONFIRMED. Directory is keyed by endpoint URL and `ingest_verified` replaces an entry whenever
the new announced_slot is greater (~line 400-407); it never checks that the new advert's operator
equals the old one. Any bonded operator B can advertise A's endpoint URL with a newer slot and evict
A from the directory (the entry now carries B's keys, so connect_pinned to that URL fails). Fix: key by
(operator, endpoint) and reject URL reuse across operators.

D2 MEDIUM CONFIRMED. `assemble_col_shard_roster` (~455-480) returns an error on the first duplicate
shard or repeated operator instead of excluding the offender. One bonded attacker who adds an advert
claiming an already-held shard (or two shards) makes the whole roster fail with
ConflictingShardAssignment / SingleOperatorSybilRoster for as long as that advert stays fresh.
Fix: drop conflicting claimants, or require per-shard evidence.

D3 MEDIUM CONFIRMED. `hosted_layers` and `col_shard_assignment` are self-declared. validate() only
requires a non-empty set that does not overflow; it is never compared with ModelRecord.num_layers,
and `select_primary` ignores hosted_layers altogether (ranking uses only price and load). A worker can
announce Range{0, u16::MAX}; the client has no way to learn the truth except by failing a projection,
which then costs a suspect strike (finding 4). Shard claims are likewise unverified.

D4 MEDIUM CONFIRMED. Selection is not "first in the list takes all traffic" any more: select_primary
draws from a hash of (client_seed, nonce, manifest_root) with weight price_score*load_score
(~418-445). But price and load are self-reported and unauthenticated, so an operator advertising
price 0 and load 0 gets weight ~4.1M against ~0.3M for an honest worker at price 10 / 10% load
(roughly 12x), and each additional bonded Sybil identity multiplies that. Prices >= 4096 all collapse
to price_score 0 (weight floors at 1), so for realistic unit prices load is ignored and selection is
uniform. Nothing checks the advertised price against what the worker later bills.

D5 MEDIUM CONFIRMED. Stale or unbonding operators stay listed. Chain state and advert age are checked
only at ingest. `ranked_workers`, `select_primary` and `assemble_col_shard_roster` take no slot and
never re-verify, and there is no prune or expiry; an operator that begins unbonding, is slashed or
whose advert ages out after ingest remains selectable until the directory is rebuilt.

D6 LOW CONFIRMED. The endpoint is signed but not proven: nothing ties the URL to the signer, so a
bonded operator can advertise any third-party URL (reflection of client traffic). The later
connect_pinned key check would reject it, but only after a connection.

D7 LOW SUSPECTED. `GET /v1/worker/advert` is unauthenticated and signs a fresh Ed448 plus ML-DSA
signature on every request (http_node.rs:4052 -> 1868); I did not check for a rate limit on that
route.

Answer to "is selection still first-in-list": the pool (GrieflessStreamWorkerPool) still uses the
hand-ordered list and first-live-untried (stream_failover.rs launch_next). Weighted selection exists
only in the unused directory.

## Not reached
- Per-route rate limiting in http_node.rs; whether any script or main.rs subcommand fetches adverts
  (rg found none in the Rust sources).
- Backend-level behavior of the padded paths under the uncommitted bonsai_engine.rs / dpw_packed_gpu.rs edits.

# Post-Quantum Threshold Vouchers & 1-Slot Pre-Staged Envelope Tickets — Handoff

## 1. Overview & Files Delivered

Two self-contained modules extend `wallet-authority` without external workspace path dependencies and under `unsafe_code = "forbid"`:

1. **`wallet-authority/src/pq_threshold.rs`** — Post-Quantum `settle::ThresholdScheme` Implementations:
   - **Regime A (`LatticePoolThreshold`):** `O(1)` 9,256-byte 1-post-decision-message Module-LWE threshold signatures over $R_q = \mathbb{Z}_q[X]/(X^{256} + 1)$ ($q = 268{,}369{,}921 = 8190 \cdot 2^{15} + 1$, $k = l = 6$, $k_0 = 4$, $m_r = k_0 + 2l = 16$), exact 128-bit integer cyclotomic-trace challenge spectral cap $D \cdot \|(c c^*)^4\|_2^2 \le \tau_{\mathrm{sq}}^8$ ($\kappa = 32, \tau_{\mathrm{sq}} = 256$, zero floating-point arithmetic), a dealing run by one party that sums the dealers' parts (`deal_lattice_committee`, `deal_lattice_pool`; a dealer, not a ceremony), summed BDLOP per-share verification (`check_share`, `verify_lattice_partial`), standalone attributable blame (`blame_bad_share`, `ShareBlame::verify`), pre-sign `PoolLockCertificate` quorums, and `dregg-belt` `FsBeltWal`-backed pool-spend latching inside `settle::VoucherMember`.
   - **Regime B (`PuncturableWotsQuorum`):** Setup-free durable-puncture WOTS+C ($w \in \{16, 256\}$) quorum signatures under 56-byte per-seat `EpochRoot` commitments (`2,606 B` combined wire signature at $n = 4, \text{need} = 3, w = 256, \text{slots} \in [32, 63]$), `FsBeltWal`-bound AEAD-authenticated GGM tree puncturing before emission (`Rule P`), standalone `DoubleSignEvidence::verify` (rejecting benign duplicate re-gossip while convicting true same-slot distinct-digest equivocation), and `PuncturableWotsSeat::close_epoch` full-epoch GGM frontier erasure.

2. **`wallet-authority/src/prestaged.rs`** — 1-Slot Pre-Staged Encrypted Envelope Ticket State Machine (`Stage 0 -> Stage 3`):
   - **Stage 0 (`stage_envelope_ticket`):** Post-quantum wallet device quorum (`TicketTier::{Hot, Standard, Cold}`) authorizes a `TicketEnvelope` (`tx_env`) binding `k_late` (256-bit AEAD key) and `IntentBounds` (permitted target venues/parties, permitted sell/fee assets, `max_spend_delta`, optional `min_out_floor`, `allow_approvals`, and `expires_slot`). The envelope also holds the public halves of the trader's two one-time late-intent keys (`late_auth_pks`). Publishes `PreStagedTicket { ticket_id, wallet_charter_digest, max_gas, ticket_spending_ots_pk, com_env }`, pre-gossips `c_sidecar = AEAD(k_ticket, tx_env)`, and gives the watcher `WatcherCredentials` `(ticket_spending_ots_sk, k_ticket)`: it reads the envelope, `k_late` included, and holds neither late-intent key.
   - **Stage 1 (`WatcherCredentials::auto_encapsulate_on_arrival`, `PreStagedTicketMachine::admit_stage1_etx`):** Zero-interaction threshold ML-KEM-768 encapsulation (`pqtr_sched::Access::threshold`) of `k_ticket` bound to `(ticket_id, slot(B[n]), blockhash(B[n]), sidecar_digest)` signed under single-use WOTS+C (`SpentTicketEtx`), with `WatcherEquivocationEvidence` voiding the ticket while `B[n+1]` has not committed its inbox, and doing nothing after.
   - **Stage 2 (`PreStagedTicketMachine::on_child_block`, `TraderTicketHandle::encrypt_fresh_intent`, `on_two_batch_recovery`):**
     - **Asymmetric Slot Adjacency:** Enforces `slot(B[n+1]) == slot(B[n]) + 1`; any missed slot (`slot(B[n+1]) > slot(B[n]) + 1`) transitions deterministically to `TicketOutcome::VoidRefunded(VoidReason::MissedAdjacentSlot { .. })`, eliminating delayed-fork Reorg Case 4 frontrunning without EVM/Solana revert gas burn.
     - **Uniform-Indistinguishable 1-Slot Intent Drop (`EncryptedIntentBlob`):** `16 B` blinded SHAKE256 PRF locator `|| ChaCha20Poly1305/Shake256Aead(k_late, LATE_INTENT_DOMAIN || ticket_id || late_signature || encoded_intent)`, the signature by the round's one-time late-intent key posted into `B[n+1]`'s public inbox strictly before `B[n]` slot key shares release (`SlotThresholdMember::release_and_erase_slot`).
     - **`TwoBatchRecovery`:** Supports both `AttestedInboxCarryover` (when `B[n+1]`'s attested beacon header at `s + 1` committed `attested_inbox_root` and its execution payload was rejected) and `DeferredReleaseResubmit` (when `B[n+1]`'s header committed nothing: `B[n+2]` at `s + 2` carries a fresh `recovery_round = 1` inbox under a `RefusalCertificate`, refusals of that very `B[n+1]` by `n - t + f + 1` members; a member that refused releases only for a block built on it).
   - **Stage 3 (`PreStagedTicketMachine::execute_top_of_block`):** Deterministic FO-checked ML-KEM-768 threshold unwrap of `k_ticket` -> AEAD open of `c_sidecar` -> constant-time `com_env` verification -> Stage-0 device quorum verification -> `k_late` blinded-locator scan, AEAD open and late-signature check of `y_blob` (or clean `TicketOutcome::NoOpClean` if none is the trader's) -> `max_gas` ceiling check (EVM RLP gas limit / Solana ComputeBudget CU limit) -> fail-closed `decode_evm` / `decode_solana` semantic decode -> `IntentBounds::check` -> atomic `floor::State` freeze & sliding-window spend/allowance/slippage/drawdown enforcement.

---

## 2. Wire Sizes & Performance Targets

| Object | Wire Size | Notes |
|---|---:|---|
| `LatticeVerifyKey` (`WIRE_LEN`) | `5,416 B` | `O(1)` at any $n \le 2{,}000$ |
| `LatticeShare` (`WIRE_LEN`) | `17,706 B` | `seat (2) + pool (4) + ctr (4) + c_tilde (32) + z_share (5,376) + r_z (12,288)`; `MR = K0 + 2L = 16` |
| `LatticeSignature` (`WIRE_LEN`) | `9,256 B` | `O(1)` (`pool + ctr + c_tilde + 12 * 256 * 3 B`), target `< 0.27 ms` verify |
| `EpochRoot` (`WIRE_LEN`) | `56 B` | `chain_id (8) + epoch (8) + seat (4) + slots_and_w (4) + root (32)` |
| `WotsSignature` (`W256` / `W16`) | `608 B` / `1,184 B` | 192-bit security, fixed digit sum `3,060` / `360` |
| `WotsQuorumSignature` ($n = 4, \text{need} = 3, W256, \text{slots} = 32$) | `2,606 B` | `29 B` header `+ 3 * (4 + 855) B` |

---

## 3. Neon Iteration Loop: Build, Test & Benchmark Commands

Run from the workspace root:

```bash
# 1. Zero-warning all-target check
RUSTFLAGS="-D warnings" cargo check -p wallet-authority --all-targets

# 2. Execute unit + integration tests (pq_threshold, prestaged, decode, e2e_custody)
cargo test -p wallet-authority -- --nocapture

# 3. Measure Regime A verify latency & wire sizes under the production timing profile (debug-assertions off, overflow-checks on)
cargo test --profile measure -p wallet-authority pq_threshold::tests:: -- --nocapture
cargo test --profile measure -p wallet-authority prestaged::tests:: -- --nocapture
```

---

## Fable Elevation & Proof Audit

Gates, on the tree as it stands:

* `RUSTFLAGS="-D warnings" cargo test -p wallet-authority --all-targets`: 27 tests, all pass, no warning
  (7 unit, 4 decode, 12 custody, 4 voucher and ticket).
* `lake build PanZk.Bushel.WalletAuthority`: built, no warning, no `sorry`. The theorems named below depend on
  `propext`, `Classical.choice` and `Quot.sound` and on nothing else.

### The two shortcuts in the Lean file

**A. The fourth part of `prestaged_no_endogenous_option` proved `x = y` from `x = f` and `y = f`.** It is replaced
by three statements that can each fail:

* `committed_inbox_is_final`: from any state a run reaches, once a block has committed an inbox, every block
  built on it in every continuation (any releases, refusals, proposals, slots) runs the ticket at its top with
  that inbox. No block there is void, leaves the ticket out, or runs another inbox.
* `resolveTicket_execSlot`: two slots in neither of which the ticket has expired give the same outcome and the
  same wallet. Leaving slots empty after `B_1` changes nothing short of the expiry.
* `slashWatcher … true s = none`: two statements under the watcher's key do nothing once the inbox is committed.
  This one was a hole in the Rust as well (below).

**B. `forkStep` refused a second block in an occupied slot, so the model had no proposer who signs twice.** The
guard is gone: any block may be proposed on any block at any later slot. Blocks now carry their own status, a
payload may be rejected, and members may refuse.

* `asymmetric_adjacency_kills_case4` asks nothing of the committee or of the proposers. Wherever a ticket ran,
  the block after `B_0` on that fork is in the next slot, and every block between `B_0` and the run is that
  block or the recovery block in the slot after it. A fork with more missed slots never runs the ticket.
* `case3_requires_same_slot_equivocation`: with fewer corrupt members than the threshold, an inbox committed
  with the key already out means two different blocks in slot `b0Slot + 1` or `b0Slot + 2`.
  `post_release_payload_requires_equivocation` is the same for a block's own transactions.
* `refusal_certificate_binds_release`: if `n - t + f + 1` members refused block `x` and the key is out, an honest
  member released for a block built on `x`. This is what a refusal bound to a beacon block buys.
* Runs that exist: `toy_asymmetric_adjacency_witness`, `case4_without_adjacency_tooth` (rule off: a late fork
  runs a post-release inbox and nobody signed twice), `case3_same_slot_equivocation_witness` (rule on: the harm
  is reachable, by two blocks in slot 101), `toy_two_batch_recovery`, `toy_attested_inbox_carryover`.

### What the audit found, and what was done

| Found | Where | Done | Shown by |
|---|---|---|---|
| The watcher can name the trade. `k_ticket` opens the sidecar, the sidecar holds `k_late`, and a blob that opened under `k_late` was an intent. | `prestaged.rs`, Lean `lateOpen` | The envelope commits two one-time keys of the trader; an intent is a blob that opens and is signed by the round's key. Lean: `lateVerify`, `lateIntent`. | unit test "the watcher's theft"; Lean `late_signature_is_what_stops_the_watcher` |
| Watcher equivocation voided a ticket in any state, so the holder of the one-time key could read what the released key opened and withdraw. | `slash_watcher_equivocation` | Only before `B[n+1]` commits its inbox. | unit test; Lean part 6 |
| `DeferredReleaseResubmit` took the caller's word that no key was out, and was accepted when the header had committed an inbox. | `on_two_batch_recovery` | `RefusalCertificate` of the rejected `B[n+1]` checked against a `RefusalRoster`; refused when a root was committed. Members keep a decision per slot: release, or refuse one block and then release only for a block on it. | unit test (too few, of another block, a second by one member, release after refusal); Lean `toy_two_batch_recovery` |
| A bad roster passed once left the ticket marked consumed and unrunnable. | `execute_top_of_block` | The roster is built before the ticket's number is taken. | by reading |
| A seat's public commitment leaked two linear equations on its share, and so on the master key: `MR = 8` unknowns under `K0 + L = 10` equations. That is Module-LWE of rank 4 at `q = 2^28` in place of rank 6. | `pq_threshold.rs` | `MR = K0 + 2L = 16`. A share is 17,706 B; the signature is still 9,256 B. | `a_seat_commitment_gives_no_linear_equation_on_its_share` (fails at `MR = 8`) |
| `share_lattice_decided` gave a share with no certificate. Seats that each trust a word can sign two locks on one pool between them, which gives the key away. | `pq_threshold.rs` | Removed. | |
| Key-recovery and forgery routines were public functions of the crate. | `pq_threshold.rs` | Test-only. | |
| A committee could be made with `need <= f`. | `LatticePoolThreshold::new` | Refused. | |
| A WOTS seat stopped between writing its frontier and the log's record never opened again; a retry after a failed write reused a nonce on other bytes. | `PuncturableWotsSeat` | New frontier beside the old, log record, replace; `open` finishes a replacement. The nonce is a function of the key and the bytes sealed. | `a_wots_seat_survives_a_stop_at_each_point_of_a_puncture` |
| A seat's slot was the turn's absolute number, so a second epoch needed an ever larger tree. | `share_wots` | `first_turn`: slot `turn - first_turn`. | |
| Nothing took a ticket's trade to a chain that checks one signature. | `settle.rs`, both modules | `Checked`: a turn a member has checked, from an envelope (`check`) or a ticket that ran (`check_ticket`); `share_wots_checked`, `lock_lattice_pool_checked`, `share_lattice_checked`, `follow_checked`. | `a_tickets_trade_leaves_under_the_committees_voucher_in_both_schemes` |

Checked and left as it is: the challenge cap (`D * ||(c c*)^4||_2^2 <= TAU_SQ^8` bounds the sum of eighth powers of
`|c(zeta)|^2` by Parseval, so it bounds the largest; the integers stay below `2^39` in `i64` and `2^87` in
`u128`), the packers' canonical forms, the pool lock quorum (`2(n - f) > n + f` always holds for
`f = (n - 1) / 3`), the order of latch and signature in `share_lattice`, and `DoubleSignEvidence`.

### Not done, and what each needs

1. **The lattice key and every pool come from one seed.** `deal_lattice_committee` and `deal_lattice_pool` are a
   dealer. A ceremony needs each dealer's part made apart, a commit-then-open of its `A s_j + e_j` against
   rogue keys, and a proof that the shares it hands out are the shares it committed to. The doc comments now
   say what the functions are.
2. **A ticket runs once only if the caller keeps `consumed_tickets`.** The set is not in `State`, and the Lean
   `resolveTicket` has no such set either. It belongs in the wallet's committed state, sized by the expiries.
3. **Regime A at many dealers.** The Euclidean bound grows with the number of dealers and nears `q` around two
   thousand; the per-coefficient cap is then all that keeps the verification equation from having trivial
   solutions. The security at `q = 2^28` with sums of narrow secrets wants its own accounting.
4. **One-time keys and decisions kept in memory.** The watcher's key, the trader's two keys and a slot member's
   release-or-refuse decision are spent in RAM. `OneTimeSigner` shows the durable form.
5. **The watcher reads the trade one slot early.** It cannot change it. Closing this needs the trader, not the
   watcher, to seal the key of the blob to the slot committee.
6. **The fork model** has a block on a committed inbox only when the key is out, and ticket outcomes on forks are
   not yet tied to `resolveTicket` state by state.

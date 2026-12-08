# Review and fix verification, 2026-12-08

Audience: the coordinator working on this tree. This is a read-only review of `dreggference`, the
confidential-inference constructions in `hfhss`, the on-chain verifier in `dsig-v2`, and the Bonsai
model code, followed by a re-check of the fixes that landed while the review ran.

- Reviewed against commit `d2b45638` (2026-12-08 16:07) plus the uncommitted working tree at that time.
- Nothing was built or run. Every claim comes from reading code. No file outside `docs/review/` and
  `docs/atlas/` was written.
- Per-lane notes with file and line for every claim are in `docs/review/notes/`. A file ending
  `_recheck.md` is the same reviewer re-reading its own findings after the fixes.
- Line numbers drift: several files were being edited during the review. Locate items by name.

Confidence labels used below:

- **[root]**: the root reviewer read the code path itself.
- **[lane]**: one reviewer read every step and marked it confirmed; not re-read by the root.
- **[2 lanes]** / **[3 lanes]**: independently reached by that many reviewers.
- **[suspected]**: plausible from the code read, with a named step not verified.

---

## 0. Do these first

1. **Confirm the test module of `dreggference-node` compiles at HEAD.** One reviewer reports that
   several `prove_pool_bundle(program, …)` calls in the `http_node.rs` test module reference an
   undefined `program` at `d2b45638`, fixed only in the uncommitted diff. [suspected; nobody built it]
   If true, the committed fixes were not tested at the commit that contains them.
2. **Fix the ZkSpineVault before anything funds one** (section 1.1).
3. **Decide the fate of the 2026-12-06 purge** (section 7). It is the owner's decision, not ours.
   Until then, delete no construction for having no callers.

---

## 1. Open problems, most serious first

### 1.1 ZkSpineVault: a fabricated tip can drain the vault [lane; core facts root]

Files: `dreggference-wire/src/spine_vault.rs` (`object_lane_obligation`, `verify_header_fold`,
`SpineVaultRules`), `dreggference-program/src/spine_vault.rs` (`admit_tip`, `claim_outbox`).

- `SpineVaultRules` pins `verifier_program` and `outbox_vk_digest` only. Each lane's `vk_digest` and
  `statements_root` are chosen by whoever asserts the tip.
- Verifying-key registration in `dsig-solana-sbf` is permissionless (`OP_INIT_VK` takes any writer),
  so "a verified proof under the lane's key" is satisfiable for a key the asserter made up.
- The lane statement is not tied to `payout_lamports`, the outbox, the vault or the agent.
  `outbox_root` is not linked to the lane payouts or to the previous outbox. `payouts_total` is
  bounded only by spendable lamports.
- All three fault classes test internal consistency of what the asserter posted. A self-consistent
  fake tip gives an honest challenger nothing to name.

Attack: assert tip `h+1` with the correct `prev_tip_root`, one lane under a self-made key,
`payouts_total` equal to the spendable balance, and an outbox containing a note to yourself. Answer
any challenge, finalize after the window, claim through the pinned outbox circuit.

Related: only one tip can be pending, so an attacker who bundles finalize with the next assert keeps
the honest agent from ever posting; and a fake tip with maximal `payouts_total` and an empty outbox
pins the liability so every honest tip with payouts is refused.

Fix, all four parts:
- pin the allowed lane verifying keys (or a Merkle root of them) in the rules;
- bind each lane statement to its payout amount and outbox leaf;
- make the outbox append-only by a proven statement relating it to the previous outbox;
- require an agent-authenticated commitment on each tip.

Also: the asserter bond floor is 10 lamports and is never compared to `payouts_total`; the challenger
bond can be 1 lamport with up to 127 distinct challenges per tip, each of which the asserter must
answer or be slashed. Scale the asserter bond with value at risk and set a challenger bond at least
the cost of a response.

Sound in the same code: timeouts never overlap; claims name only finalized roots; replay is blocked;
the receipt is bound to verifier, key, vault, recipient, amount and nonce; account validation holds.

### 1.2 Receipts signed near the end of unbonding are unbacked [root]

Files: `dreggference-program/src/processor.rs` (`handle_withdraw_unbond`),
`bond_dispute.rs` (`open_bond_dispute`).

`WITHDRAW_UNBOND` needs only `unbond_ready_slot` to pass and no open disputes. `open_bond_dispute`
extends `unbond_ready_slot` for a receipt issued after the unbond request, but only if the dispute
opens before the withdrawal. A worker with open tabs can request unbond, keep serving, sign false
receipts in the last stretch, and withdraw. The scan-slash and Ed448 paths do not pin the bond at all.

Fix: the client must treat `unbonding_amount > 0` as unbonded for every new query, not only at tab
open (`preflight.rs`). Consider letting a payer exit a tab early when its worker starts unbonding.

### 1.3 The client pipeline exists in seven copies with different checks [lane]

File: `dreggference-node/src/bonsai_engine.rs`, `dpw_packed_gpu.rs`, `stream_failover.rs`.
Full table: `notes/bonsai_backends.md`.

- Only the packed GPU client compares the worker's ML-DSA key to a pin. The plain TCP client and the
  failover pool accept any valid ML-DSA key. `cli_total.rs` computes the pin and requires it for a
  remote worker, then passes it only to the GPU configuration.
- The GPU client is the only backend that pays through a real entry point, and it is the only
  networked one that records no slash evidence when a receipt verifies and the sketch fails. The CLI
  refuses evidence export in that mode.
- The shared acceptance functions (`verify_against_client_auth` in `stream_dispute.rs` and
  `worker_ed448.rs`) compare channel, sequence, fee, both roots and the slot window. They do not
  compare worker, model, matrix index or row count. Each backend adds those by hand; one takes
  `model_id` from the worker's own reply.
- Slot refresh exists in three copies; two backends still check against a fixed slot.
- Library escape hatches remain after the fix: `allow_unbacked_dev_payment` is a public field, and
  `pay_tab_tick` is public and unchecked.

Fix: one pipeline with the transport as the only varying part. The seam already exists as
`StreamWorker` in `stream_failover.rs` (`stage`, `query`, `drop_session`). Add one function that
takes the expected worker key, model, matrix index, rows, ML-DSA pin, the client's authorization and
a slot clock, and returns a `VerifiedReceipt` that cannot be constructed any other way. Make the pay
function take that value plus the decrypt result. Then recourse cannot be skipped by configuration.

### 1.4 The worker can still sign what it cannot later defend, without a journal [2 lanes]

Files: `http_node.rs` (`find_defense_by_y_root`, `locate_defense`, `DefenseCache`),
`defense_journal.rs`.

Lookup now falls back to the journal, which closes the flood-then-dispute attack **only when a
journal is configured** (`--ed448-journal`). Without one, the 4,096-entry in-memory cache is
unchanged and the node only prints a warning. A receipt must stay defensible for about 44,790 slots
(14,400 open window + 30,390 court window at the current constants).

Fix: refuse to sign receipts when no journal is configured, or refuse new work rather than evict a
defense that is still inside its dispute window.

State the invariant and test it: **every receipt the worker signs has a defense the court watcher
can find, for the whole dispute window, across a restart.**

### 1.5 Journals grow without bound and gate startup [2 lanes]

`defense_journal.rs` and the new `tab_journal.rs` never compact. Retention is now permanent, with an
in-memory index of every `Y` root ever journaled. Startup replays the whole defense journal,
rebuilding a Merkle tree per frame, before the HTTP server and the court watcher start. A full disk
fails every append and so every query. One oversized record can still make `open` fail so the node
cannot start (`cache_defenses` appends before the in-memory size check can reject).

Fix: segment by slot, drop segments older than the dispute window, skip decode for records replay
would evict, check resident size before appending.

### 1.6 Query authentication is opt-in and not persisted [lane]

File: `http_node.rs` (`charge_tab`, the `/v1/tab/qauth-key` handler).

A sequence jump is now capped at 2^20, so the sequence cannot be parked near `u64::MAX`. Payer-bound
query keys exist, but nothing outside `http_node.rs` calls the bind endpoint, so the reference client
never binds; the binding is not journaled and reverts on restart; and the signature is verified after
the charge and the heavy work, so a forged query still takes one of four in-flight slots.

Fix: bind at tab registration by default, journal the binding, verify before charging.

### 1.7 Remaining items on the money and slashing paths

| Item | Where | Status |
|---|---|---|
| Packing fraud (Case A) cannot be adjudicated on a batch receipt with more than one row: `ksk_root` is a one-row tree and the court checks a path of depth `tree_depth(m_rows)` | `col_dispute.rs` `apply_select_case`; `http_node.rs` packed path | open [2 lanes] |
| A 256-row packed answer needs 257 defenses against `MAX_DEFENSES_PER_RECORD = 256`; with a journal on, the query returns 500 | `defense_journal.rs:41`, `stream_dispute.rs` `packed_batch_defense` | new bug [3 lanes] |
| Pool-funded escrows are registered with no tab-journal record; their ticks and bills are lost on restart | `http_node.rs` pool open path | new gap [lane] |
| Unauthenticated `POST` pool deposits change the worker's ledger with no chain confirmation | `http_node.rs` `handle_pool_deposit` | open [lane] |
| Packed geometry cache is first-come, four entries, never evicts | `http_node.rs` `get_or_build_packed_server` | open [lane] |
| A fresh escrow gets one unpaid query and can stage 16 sessions on a signature | `http_node.rs` `TAB_CREDIT_QUERIES`, `STAGE_CREDIT_SESSIONS` | slightly worse [lane] |
| `tolerate_race` treats every rejected court transaction as a lost race | `court_watcher.rs` | open [lane] |
| Challenger driver keeps case kind and picked chunk in locals; a restart picks chunk 0 and loses | `stream_dispute.rs` | open [lane] |
| `CorruptStreamColumn` commitment has no on-chain verifier; docs claim a slashing path | `dreggference-wire/src/ed448_slash.rs` `verify_comp_fault_witness`; docs in `worker_ed448.rs`, `stream_dispute.rs` | open [lane] |
| Signer eviction is global lowest-sequence; `retired_through` never pruned and now grows per (channel, matrix) | `worker_ed448.rs` | open [lane] |
| A failed instant slash cannot be retried; job and staging rent stay locked | `settlement.rs` `submit_instant_slash` | open [suspected] |
| Token dust blocks `CLOSE_VAULT` on token vaults | `dreggference-program/src/pay_channel.rs` `owner_exit` | not re-checked [root, original] |
| An uncreditable split recipient (reserved or executable account) may still block SOL settlement | `pay_channel.rs` `settle` | not determined |
| Operator Ed448 and ML-DSA keys cannot rotate | `ed448_slash.rs` `register_node_id` | open [root] |
| A registered weight block with an undecodable scale (`F16Scaled`) makes its column unjudgeable | `col_dispute.rs` `decode_block_scale` | open [root]; add a registration check |

### 1.8 Three-custodian threshold service: availability [lane, not re-checked]

File: `hfhss/crates/dark-pouw/src/threshold_decrypt.rs`, `threshold_service.rs`.

The in-flight marker is written at reservation and removed only on clean finish. Every error path
leaves it, including a transport failure before any key material is used, so anyone who can
interrupt one inter-custodian link for 60 seconds permanently retires the honest custodians' keys.
The hint computation runs after reservation and before the first peer exchange under the same
timeout. [suspected to trip on honest hardware at the largest sizes; not measured] About 32 slow
unauthenticated connections lock the daemon out, because the handshake timeout is per read.

The protocol itself came back sound: no value opened ahead of its MAC check, no PRG or MAC key reuse,
one malicious custodian cannot cause a wrong output.

---

## 2. Fixes verified correct

| Finding | Fix | Confidence | Regression test |
|---|---|---|---|
| ML-DSA job could be stepped by anyone mid-upload | first step out of `WRITING` requires the job owner's signature (`pq_receipt.rs`) | [root] | not checked |
| Forged escrow account accepted at tab registration | `check_escrow_account` requires program owner and the canonical address with bump | [2 lanes] | yes, but see section 3 |
| Expired escrows still served | `check_serving` in `charge_tab` and `admit_session`, 1,500-slot margin, fails closed | [2 lanes] | boundary only, see section 3 |
| `matrix_idx` missing from the equivocation slot | `commitment_slot` per (channel, matrix) | [lane] | yes |
| A failure after signing burned the sequence | all fallible work now precedes the signature | [lane] | none |
| Verified ticks and `last_seq` only in memory | `tab_journal.rs`, bill persisted before the answer | [2 lanes] | yes, direct escrows only |
| Packed batch receipt had no defense (honest worker slashable) | `packed_batch_defense` + `locate_defense`, journaled before signing | [2 lanes] | partial, see section 3 |
| Treasury pool spend runnable without its deposit | `require_matching_pool_deposit` checks the next top-level instruction | [lane; seven break attempts failed] | yes, against the system program only |
| Pre-funded PDA addresses could not be created in the verifier | `CreateAccountAllowPrefund` | [lane] | yes |
| MMR namespaces first-come | pinned key digest in the address seeds, zero pin refused | [lane] | yes |
| Claim sweeper starved of RPC permits | separate permit class for claims | [lane] | none |
| Sketch record bodies had no integrity check | 32-byte digest over the whole body in both formats | [lane] | yes |
| `SketchBundle::decode` allocation amplification | probes stored; exact length required before allocation | [lane] | yes |
| Secret-equivalent buffers not zeroized | `Zeroizing` in packed and unpacked encrypt and decrypt | [lane] | not testable |
| No floor on probe count | `STREAM_MIN_SKETCH_TAU = 2` at build, decode, verify | [lane] | bundle side only; floor is 1 under `cfg(test)` |
| `lp.max_rows` never enforced; `check_ranges` too loose | enforced in `encrypt` and `verify_and_decrypt`; `delta_bits <= 28`; message bounded | [lane] | yes |
| `decrypt_colshard` consumed the pending query on failure | takes a reference | [lane] | yes |
| Strikes never read; quarantine could be overwritten | exponential cooldown, permanent after five; quarantine never downgraded | [lane] | yes |
| Stuck in-flight court case after a panic | guard plus `catch_unwind` | [lane] | see section 3 |
| Onion reply length omitted the ML-DSA signature | formula corrected | [lane] | yes |
| Court gave the challenger 150 slots per turn | both sides 4,320 | [root, via atlas] | not checked |
| Operator could register with a zero ML-DSA pin | registration refuses zero | [lane, via atlas] | not checked |

---

## 3. Fixes whose tests would not fail if the fix were removed

A fix without a regression test is the first thing a later cleanup undoes. Each of these needs a test
that calls the real entry point.

- **Forged escrow.** The test calls `check_escrow_account` directly. It still passes if
  `register_tab_from_chain` stops calling it. The public `register_tab_escrow` and journal replay skip
  the address check.
- **Expired escrows.** The test checks registration and the boundary function. Deleting the
  `check_serving` call in `charge_tab` or `admit_session` fails nothing.
- **Stuck court case.** The test constructs its own guard. Removing the guard or `catch_unwind` from
  `CaseJob::run` fails nothing.
- **Failure after signing.** No test fails a step and retries the same sequence.
- **Defense fallback.** The journal lookup is tested in `defense_journal.rs`. Nothing tests the
  `WorkerState` cache-to-journal fallback or a flood.
- **Packed batch defense.** One test reaches the batch defense after a journal restart, but it
  bypasses `admit_receipt` and the ML-DSA job, and the challenger goes silent, so no bisection round
  runs on a batch defense. No test composes a real packed receipt, a real `OPEN_BOND_DISPUTE`, and the
  watcher answering every Case B round.
- **Pool spend binding.** The test's "next program" is the system program. No test runs the real
  treasury program with the real pool program.
- **Probe floor.** Under `cfg(test)` the floor is 1, so unit tests of the probe-taking builders do
  not exercise the real floor.
- **Client recourse gate.** The refusal in `attach_tab_payer` has CLI tests only; the two tests that
  set `allow_unbacked_dev_payment` bypass it.

---

## 4. Built but not effective

These were written and are not connected to anything. Each is listed as a fix in a commit message.

- **Epoch seed rotation** (`derive_epoch_stream_crs`). The server takes `--cluster-genesis` and
  `--crs-epoch`, both defaulting to zero, which returns the fixed shared seed. The client never
  derives the epoch seed, has no flags for it, and passes `STREAM_CRS` directly; against a worker at a
  non-zero epoch its comparison fails and it refuses to proceed. A cached sketch has no epoch field.
  So the public matrix is exactly as shared as before, and turning rotation on today breaks every
  client and invalidates every cached sketch.
- **Worker discovery** (`worker_discovery.rs`). The advert is well authenticated (dual signature,
  checked against on-chain identity and bond). Nothing calls it: the CLI still takes hand-supplied
  worker lists and the pool still takes the first live worker. If wired in as written, a bonded
  attacker could evict a victim's entry (the directory is keyed by URL), stop shard roster assembly
  by claiming a held shard, claim every layer (self-declared, unchecked), and attract most traffic by
  advertising zero price and load. Bond state is checked at ingest only.
- **Sequence resume in the failover pool** (`resume_seq`). Exists; nothing in production calls it.
- **`SketchBank`** (`dsketch.rs`). Not used by the client. Its retired bitmask is zeroed out of the
  digest it computes, so the retired bits are not covered; and the bit is written after the dispute
  export, so a crash in between re-arms a burned slot.
- **`ModelAdmissibilityGate`** (`admissibility.rs`). No caller outside tests, though its module doc
  says it runs before serving.

---

## 5. New problems introduced by the fixes

- **Slot floor only rises.** One too-high slot from the RPC leaves the client permanently ahead; every
  honest receipt then fails the window, and after five strikes every worker is permanently
  `Flapping`. (`slot_clock.rs`, `stream_failover.rs`)
- **Standbys are ejected by unrelated blips.** Strikes reset only on a verified answer and standbys
  are rarely queried.
- **Sketch format break with no migration.** Record magic was bumped; old files fail to load, and a
  thin client cannot rebuild its own.
- **Sketch retirement has two gaps.** A crash between the in-memory retire and the disk zero-fill
  re-arms the sketch; and a direct reject from `verify_and_decrypt` in `main.rs` does not retire the
  file at all.
- **`CreateAccountAllowPrefund` is feature-gated.** On a cluster where the feature is inactive, key
  upload, proof staging and MMR creation in the verifier all fail. The same applies to
  `dreggference-program` and the court, which already used it. Confirm devnet, localnet and the test
  validator.
- **MMR address changed.** Any MMR created at the old address is abandoned.
- **Row padding is by powers of two.** The worker still learns about the log of the accepted row
  count, and padding falls back to the exact count when it exceeds the session budget.
- **Defense-journal index is unbounded and shares a mutex** with every query's append.

---

## 6. Making a whole token verifiable

Today only the linear projections are checkable (sketch on the client, court on chain). Norms,
activations, softmax and the recurrence run on the client and nobody else can check them. For an
agent that anyone may advance, a second party must reproduce a token bit for bit.

The serving engine (`bonsai_engine.rs`) is already close. Inventory in `notes/bonsai_determinism.md`.

- Almost all of the client path is sequential `f64` with IEEE-exact operations and no fused
  multiply-add or parallel reductions. The DeltaNet recurrence runs on an integer core by default.
  The quantizer and limb split, which produce the committed bytes, are exact.
- Three things break reproducibility:
  1. platform math library calls: `exp` and `ln` (SiLU, sigmoid, softplus, softmax, gates) and
     `powf` / `sin_cos` (RoPE);
  2. the local `f32` LM head, which uses fused multiply-add with runtime CPU detection and parallel
     tiles and is tested only to 1e-4;
  3. argmax tie-breaking: the node prefers the higher index, `bonsai-model` the lower.
- The three-party engine cannot serve as the specification. Its truncation is randomized by fresh
  pair masks each session, it has no cleartext integer twin, it computes a different function (spline
  tables, Newton inverse square root), and its tables are themselves built from platform `exp` and
  `cos` at startup.

Work, in order:

1. Declare the node engine, in ChunkBuf mode with the quantized or streamed LM head, the reference.
2. Replace each transcendental with a fixed definition: a published integer table or polynomial for
   `exp`, sigmoid and `ln`; a published table for the RoPE angles.
3. Exclude the `f32` LM head from any verifiable configuration.
4. Choose one argmax tie rule and apply it in every engine.
5. Add the test: same weights and prompt on two machines or two builds, byte-identical committed
   activations and tokens.
6. Add one cross-engine test with a stated tolerance for the engines that are not the reference.
   None exists today: the node's parity tests compare its own backends to its own clear backend, the
   llama.cpp comparison is ignored by default, and the 3PC binary prints a comparison without
   asserting it.

There are at least six implementations of the forward pass (`model.rs`, `model_full.rs`, `layer.rs`,
the `*_rns.rs` 3PC trunk, the node engine, `bonsai-lora`) plus the C++ fork, and `fast_lm_head.rs`
exists twice. The `ProjectionBackend` trait in `bonsai-model` takes a `Party` and authenticated
shares, so a zero-custodian client cannot implement it and the node defines its own trait and
structs. Splitting that seam so the clear and encrypted clients are first-class is where sections
1.3 and 6 get fixed together.

---

## 7. Constructions are not dead code

Commit `1399fed7` (2026-12-06, "purge dead museum modules") deleted about 45,000 lines from
`hfhss/crates/dark-pouw/src` on the grounds of having no callers, including `single_server_fhe.rs`,
`half_server_fhe.rs`, the `c127_*` family, `partial_uplift.rs`, `zero_custodian_pouw.rs`,
`private_finetune.rs`, `request_ceremony.rs` and `sandwich_pack.rs`. The owner did not want this and
says it has happened before. `hfhss/README.md`, `hfhss/docs/SINGLE_SERVER_FHE.md` and
`hfhss/docs/SECURITY_MODEL.md` still describe the deleted code as present.

- **Do not restore or delete anything here without the owner's instruction.** Everything is
  recoverable from `1399fed7^`.
- A construction with no caller in the serving path is research. "Zero callers" selects for whatever
  the coordinator last wired up: the three-custodian path survived because it has a daemon binary.
- `bonsai-lora` (17,900 lines) has no dependents, binaries or examples. It is protected on the same
  basis. Do not purge it.
- Cleanup lanes may remove duplicate primitives and dead flags. They may not remove a whole
  construction.
- Suggested guard: a manifest listing each construction and its entry module, with a test that fails
  if a listed module is missing.

---

## 8. Design points for the owner, not fixes

- **Two products share one stack.** A private client verifies every answer itself at about 2^-116
  before decrypting or paying, so for it the on-chain slashing machinery adds deterrence, not
  correctness. Third-party verifiability is what needs receipts and slashing, and that case does not
  need confidentiality.
- **The public matrix is shared by every session.** Lattice precomputation against one layer's matrix
  amortizes over everything encrypted to it. Rotation per epoch bounds that; see section 4 for why it
  does not work yet.
- **A thin client's verifier rests on whoever built its sketch file.** Integrity is now checked;
  authenticity is not (the digest is unkeyed).
- **A second settlement design is carried in the tree.** The PoUW bounty pool has no callers; the
  checkpoint verifier is used by `panzk-spined`, with no production miner and no fork choice running.
  On that path the hash mode, primes and dimensions come from the block payload, the ticket does not
  commit to its block's contents, and the future-drift clock is supplied by the block producer. These
  matter only if that path is meant to carry value. Decide, and mark it as research if not.
- **The on-chain ZK verifier** accepts circuits up to 2^13 words, cannot record a rejection, and runs
  at the 80-bit tier. `slbc.rs` and the ring-switch and zero-knowledge padding algebra were not
  reviewed; they are the first things to review before a treasury depends on them.

---

## 9. Documentation that contradicts the code

- Single-server FHE: code deleted, three documents describe it.
- Default security profile: `hfhss/docs/SECURITY_MODEL.md` says Standard128 via `DPW_SECURITY`; the
  code defaults to Everyday80 and no Rust file reads that variable.
- Payment order: `dreggference/docs/SECURITY_MODEL.md` says a tick is revealed only after the check
  passes; `main.rs` prepays ticks before staging the key, and a fresh escrow now gets one unpaid query.
- `Q_STREAM`: `hfhss/README.md` gives a 54-bit value; the code uses the 58-bit prime.
- Court and channel timeouts: `SECURITY_MODEL.md`, `CHANNELS.md` and `DRG_PROTOCOL_INDEX.md` still
  give 150 slots.
- Receipt sizes in comments (296 and 371 bytes) against the constants (4,028 and 4,135).
- `http_node.rs` still says `delta_bits` is in `4..=54`; the cap is 28.
- Threshold service: the security document says Ed25519 where the code uses Ed448 and X448, says the
  final plaintext is MAC-checked before it is opened (it is opened to the custodians, then checked),
  and gives a frame size the code does not use.
- `stream_reinspire.rs` header describes exact arithmetic in the auxiliary field, which is now
  test-only code.
- Browser tier: the shipped page runs the zero-custodian wasm path, not StreamReinsPIRe.

---

## 10. Reviewed and found sound

So that nobody re-audits these from scratch:

- **On-chain ZK verifier** (`dsig-solana-sbf`, `slab.rs`, `pcs.rs`, `wprg.rs`, `transcript.rs`):
  Fiat-Shamir ordering across cranks, sumcheck algebra re-derived by hand, payload and key
  immutability after freeze, cursor state machine, account validation, parameter tables.
- **ML-DSA-44 verifier** (`mldsa44.rs`): checked step by step against FIPS 204, partly from the
  reviewer's memory of the standard.
- **Dispute58 court** (`col_dispute.rs`): each round checks the right boundary; no path convicts a
  worker whose sums are honest. The court and the scan slash decode ternary weights with the same
  formula.
- **Receipt admission** (`admit_receipt`): `matrix_idx` is signed; the Ed25519 precompile check pins
  instruction indices; the worker recomputes the query and key-switch roots it signs.
- **StreamReinsPIRe**: every modular reduction and accumulator bound; per-row secrets with a reuse
  ledger; packed rows on disjoint coefficient ranges; slice binding in packed verification; the order
  of checks before decryption; probe derivation; the failure-probability arithmetic.
- **Column sharding**: MDS check over every minor, parity magnitudes, limb recombination, query
  binding across shards.
- **Tab escrow and anonymous pool**: the payer has no fund-moving instruction before both windows
  pass; the pool claim binds every term; nullifiers are single-use.
- **Three-party core**: opening order, MAC check commitment, Beaver sacrifice, PRG and key
  separation, canonical decoding.
- **Treasury signature coverage** (`qsag-solana-sbf`): recipient, pool, leaf and amount are bound.

---

## 11. Not reviewed

- `slbc.rs`; ring-switch and zero-knowledge padding algebra in the on-chain verifier.
- `dark-nonlin` truncation and spline gates; several `mpc/` modules; about a third of
  `threshold_decrypt.rs`.
- The C++ GPU worker beyond one function.
- `dregg-onion`, `dragons-breath`, `keygate`, `panzk` (zkVM, zkTLS, passkeys, the new PrefixRadixUmem
  and CommonsMind), `share-fountain`, `bonsai-lora` internals, all Lean.
- The Galois packing algebra and noise bounds of StreamReinsPIRe were checked for arithmetic, not
  re-derived.
- The PoUW findings and the threshold-service findings were not re-checked after the fixes.
- Whether commit `d2b45638` moved the program to the deployment-bound fraud-statement verifiers.

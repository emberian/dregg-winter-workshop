# Oblivious Naming, Silent Pre-Onboarding, and Social-Graph-Free Custody

- **Status**: Active Architecture & Early-Prototype Specification (2026-12-26)
- **Primary Crates & Lean Projects**:
  - Lean: `dreggference/lean/Dreggference/ObliviousNaming.lean`, `panzk/lean/PanZk/Zkvm/ObliviousDirectoryAccount.lean`, `panzk/lean/PanZk/Bushel/{Authmesh,WalletAuthority,SilentPreOnboarding,AnonymousGuardianRecovery}.lean`, `dsig-v2/lean/Dsig/Crypto/CuckooModuleBleRbe.lean`
  - Rust: `dreggference/crates/oblivious-naming`, `wallet-authority`, `identity/crates/dregg-authmesh`, `panzk/crates/panzk-zkvm/src/solana_squared`, `panzk/crates/solana-squared-node`
  - Browser / Extension: `dreggference/web/wallet-ext` (isolated Cipherclerk Web Worker), `dreggference/web/src/views/names.tsx`
- **Target Paper**: Zenodo / Hexagon systems & cryptography flagship following `pqtr/papers/STYLE.md` (Dijkstra derivation, Klein 3-part `Formal results` section + QROM status table, Knuth *Intuition before formalism* + single running example, Wirth 1-page scheme definition).

---

## 0. Recorded Design Intent (Verbatim Quotes Paired With Context)

1. **2026-12-13 (`5bb0c6fe#18543`, answering the 4-item Bushel / EpochPIR / Petname proposal)**:
   - *"also private naming and discovery is extremely interesting to me. one of my complaints about the 'minadns' or whatever system that got built during one of the zkignites, was that it was basically just a centralized system that optionally logged a log to chain. in the sense that the offchain rollup coordinator had a LOT of power."*
2. **2026-12-13 (`5bb0c6fe#18557`, answering the 2-step `Commit -> Reveal` DNS sketch)**:
   - *"also why do we even need Reveal in the dns? lol."* (Established 1-step zero-reveal ZK naming where cleartext names never touch the chain or directory leaf.)
3. **2026-12-13 (`5bb0c6fe#18567`, answering 1-step zero-reveal)**:
   - *'also is there something like "the google.com registered by \*salt/owner found in clear in register\*" and "the google.com registered by alice (you gotta know)" or something? just thinking about the, like, pki/identity aspects of it.'* (Established the 4 orthogonal SDSI / PKI modes in one directory: `ScopedPublic`, `ScopedSecret`, `WebAttested`, and `GlobalHandle`.)
4. **2026-12-14 (`5bb0c6fe#20411`, answering capability slot routing)**:
   - *'right, right... that's more like it... would this be able to compose into a "living cap directory tree" with routed, interfaced slots?'*
5. **2026-12-26 (`720cb39d#39–41`, reviewing `solana-squared-node/src/names.rs` + `views/names.tsx` and ratifying the 5-pillar `research.py` + `pqtr` synthesis)**:
   - *"meanwhile i think we're the closest thing we have to a 'protocols' tab. our naming stuff is a shallow pale mockery of the actual oblivious naming protocol that we had previously discussed"*
   - *"lets get a way better versoin redesigned properly, thank you, ~/swarm/research.py for the best possible ideas to intermingle with it, integrate it deeply with our research, note that ~/dev/pqtr had some results that might be interesting for some custody options or other things idk, in its research papers, and also this is definitely worth a new systems paper (at least for our zenodo, if not hexagon) once we get it all tightened up."*
   - *"YES. YES. NOW THAT SOUNDS LIKE FUCKING AMAZING PROTOCOL ENGINEERING, maybe a little 2026 and not 2027, but hey it's still december, what can we do. Lets get our design written down and earlyprototyped by carbon, so that we can send astra and fable after it in lapped waves, etc."*

---

## 1. Defects Eliminated From the Legacy Sidecar & v1 Directory

| Defect | Where It Lived | How This Architecture Eliminates It |
|---|---|---|
| **MinaDNS coordinator god-mode & unproved root** | `solana-squared-node/src/names.rs:5-15, 53-70` (`seed()` public constant signing key; *"no part of the ledger's program"*) | Replaced by a first-class `ObliviousDirectoryAccount` `VkAccount` whose $O(\Delta\text{updates})$ `SortedGap` + `ClockWheel` + `Authmesh` + forced-queue transition is proved inside `BatchZk` (`SolanaLift/LastProof` acts as the universal Key Transparency auditor). |
| **Unhooked forced-inclusion queue (silent permanent censorship)** | `names.rs:38` (`WINDOW = 16`, *"Nothing on this ledger puts one there yet"*) | Wired directly to position-free L1 `ENQUEUE` envelopes + `FOCIL` inclusion lists; omitting any due valid registration (`enqueued_slot + 16 ≤ batch_slot`) refutes `DirectoryBatchStep` in-circuit. |
| **Offline dictionary zone-walking on `@handles`** | `ObliviousNaming.lean:2525` (`globalHandle_dictionary_test`: `hasOfflineEntropy = false`), `views/names.tsx:76` | `GlobalHandle` and `WebAttested` keys derive via a 2-move short-coefficient lattice Threshold VOPRF (`T-LeOPaRd` `ePrint 2026/3292` × Dovetail) metered by `PayWord` / `GGM` tickets, while `ScopedSecret` and `ScopedPublic` remain `0`-committee. |
| **Active-mirror selective-failure PIR oracle & `10×` Merkle row bloat** | `oblivious-naming/src/lib.rs:2782-2820` (`gap_bucket_rows`, `record_row` embedding 32-level `1,600 B` paths + `+1,568 B` global KEM padding) | Cyclotomic ring-linear sumcheck `vPIR` (`ePrint 2026/2804`) verifies the homomorphic matrix-vector response *before* decryption (failure probability independent of queried index!), with compact fixed-width headers (`~340 B`) decoupled from content-addressed capability blobs. |
| **256-letter revocable ring buffer & interactive all-seat `GateSlot`** | `names.rs:146-180` (`KEPT = 256` FIFO + sender clawback), `gate_slot.rs:84-94` (all-$N$-seat send-time signatures) | Deleted in favor of direct irrevocable `DRGPOOL5` stealth notes (`DRGDISC2` + split-key FMD / `ObliviousSync`), `96 B` zero-committee `CuckooModuleBleRbe` (`DRGBLE1`), and zero-DKG silent `pqtr-sched` pre-onboarding with `Mode E` `1.2 KB` `ek_R`-sealed seed release + `pqtlsn` graduation. |
| **Cleartext guardian social graph & unwired `wallet-authority`** | `wallet-authority/src/recovery.rs:94-98` (`Charter.recovery.guardians` in clear), `wallet-authority/README.md:88` (unwired from node) | `wallet-authority` runs as a native `solana_squared` `VkAccount` child of a living `Authmesh` principal, with `Charter.recovery.guardians` replaced by a 50-byte hiding `guardian_policy_root` opened in ZK over `pqtr_sched::Release` seeds + request-scoped nullifiers. |
| **XSS-exposed `localStorage` petnames & main-thread PIR stalls** | `views/names.tsx` (`"solsqrd.names.book.v1"` in `localStorage`, main-thread `names.wasm`) | `PetnameBook` + `EdgeName` cache + `EpochPirClient` run strictly inside the isolated Cipherclerk Web Worker enforcing Zooko priority (`LocalPetname > EdgeName > DirectoryName > Direct`). |

---

## 2. Unified Cryptographic & Protocol Architecture (The Five Pillars)

### 2.1 Pillar I — Self-Auditing `ObliviousDirectoryAccount` (`LastProof` as Universal Key Transparency Auditor)

*Intuition before formalism.* Classical key-transparency directories (CONIKS, WhatsApp AKD, iMessage KT) separate the directory operator from end-user consistency checks, requiring third-party global auditors to detect split-views or unmonitored history rewrites; even `Aegon` (`ePrint 2026/1681`) still emits separate `< 30 KB` auditor proofs, while `PRISM` (`ePrint 2025/2026`) introduces a dedicated KT rollup. On Solana², the ledger *already* proves batch execution to Solana L1 via `LastProof`. Turning the directory into a first-class `VkAccount` whose $O(\Delta\text{updates})$ transition circuit verifies gap non-membership, monotonic sequence numbers, lease eviction, and forced-queue draining makes **L1 settlement itself the universal global auditor** at zero extra trust or auditing infrastructure.

#### State Commitment (`Digest50`, 400 bits)
```text
dirStateCommit = TurboSHAKE256("DRGDIR/STATE/v2"
  || gapRoot              (50 B: SortedGapTree over live 400-bit name_key intervals)
  || recordRoot           (50 B: sparse/indexed tree of SealedDirectoryEntry leaves)
  || leaseWheelCommit     (50 B: 4×64 HierarchicalClockWheel commitment for expiring leases)
  || forcedQueueHead      (50 B: rolling hash chain of pending L1 ENQUEUE / FOCIL registrations)
  || toprfKeyCommit       (50 B: fixed epoch/committee short-coefficient TOPRF public key digest)
  || le8(epoch)
  || le8(batchSeq), 0x1F)[0..50]
```

#### Proof-Checked Transitions (`ObliviousDirectoryStep`)
1. **`Register` (1-step zero-reveal)**:
   - Verifies `obliviousNameCircuit` (canonical syntax `3 ≤ L ≤ 63`, `[a-z0-9-]`, no leading/trailing `'-'`, valid `NameLocator` derivation, unique `fee_nullifier`), splits unique covering `GapLeaf(lo, hi)` with `lo < name_key < hi` in `gapRoot`, inserts `SealedDirectoryEntry { name_key, record_seq = 1, owner_principal_commit, aead_ct, blob_digest, lease_expiry }` into `recordRoot`, and schedules `GlobalHandle` expiry in `leaseWheelCommit`.
2. **`UpdateOrRotate` (`Authmesh` / `wallet-authority` authorized)**:
   - Requires existing leaf at `name_key` with `new_seq = old_seq + 1`, verifies an `Authmesh` authority proof (`PrincipalPin` ML-DSA-44 or `wallet-authority` cold/recovery turn) against `old_entry.owner_principal_commit`, and updates `(owner_principal_commit, aead_ct, blob_digest, lease_expiry)`.
3. **`DrainForced` (Anti-censorship invariant)**:
   - No batch at `batch_slot` is admitted if `forcedQueueHead` has an unpopped head item with `enqueued_slot + forceWindow ≤ batch_slot` (`forceWindow = 16`). Every popped forced item either succeeds (`Register` / `UpdateOrRotate`) or emits a deterministic, circuit-checked refusal receipt (`KeyAlreadyRegistered` / `InvalidProof` / `UnauthorizedSeq`), so an operator can **never** drop or stall a valid registration.
4. **`AdvanceClockWheel`**:
   - Sweeps expired `GlobalHandle` buckets from `leaseWheelCommit`, merging adjacent intervals in `gapRoot` (`ValidGapMerge`) so abandoned pseudonymous handles return cleanly without zone-walking leaks.

---

### 2.2 Pillar II — Four-Mode `NameLocator` Algebra & Short-Coefficient Lattice TOPRF (`T-LeOPaRd` × Dovetail)

*Intuition before formalism.* A deterministic public hash `H(name)` lets an offline attacker test a $10^7$-entry dictionary against the public gap tree in seconds (`globalHandle_dictionary_test`). Conversely, routing *every* lookup through a threshold committee would introduce unnecessary committee liveness dependencies for private peer-to-peer capabilities that already share high-entropy capability roots. Furthermore, naive Shamir-shared LWR threshold OPRFs fail after **one** evaluation because honest shares form a low-noise Shamir codeword decodable by LLL BDD (`pqtr/research/tprf-ibe` §2.1), while clearing arbitrary quorum denominators blows noise up by $\approx 2^{94}$ (§2.2). We therefore split the namespace along its true entropy boundary and use a **modular short-coefficient sharing layer** (`T-LeOPaRd`, `ePrint 2026/3292`) for low-entropy public handles:

| Mode | Locator Syntax | Committee Needed? | `name_key` & `K_enc` Derivation | Offline Dictionary Resistance |
|---|---|---|---|---|
| **1. `ScopedSecret`** | `secret:<salt256>/<path>` | **No (`0` seats)** | `TS256("DRGNAME/SSEC/{KEY,AEAD}/v2" ‖ salt256 ‖ canon(path))` | Information-theoretic (`256`-bit capability salt; `pRHL` zero loss) |
| **2. `ScopedPublic`** | `@<owner_root>/<seg₁>/...` | **No (`0` seats)** | `TS256("DRGNAME/SPUB/{KEY,AEAD}/v2" ‖ owner_root ‖ canon(path))` | SDSI relative namespace; zero global squatting wars |
| **3. `GlobalHandle`** | `@<handle>` | **Yes (`(t, N)` TOPRF)** | `(name_key, K_enc) = TOPRF_K("GLOBAL", canon(handle))` | Computational (`Ring71` / MLWE + Hint-MLWE; metered per query) |
| **4. `WebAttested`** | `web:<origin>/<handle>` (`ember.software`, `github:x`, `bsky:x`) | **Yes (`(t, N)` TOPRF + `pqtlsn`)** | `(name_key, K_enc) = TOPRF_K("WEB" ‖ origin, canon(handle))` + `PqTlsnFact` on register | Computational + `X25519MLKEM768` TLS 1.3 squat-proof origin binding |

#### Short-Coefficient 2-Move Lattice TOPRF (`oblivious_naming::toprf`)
- **Setup (once per epoch, pinned in `toprfKeyCommit`)**: PRF key $k \in \mathcal{R}_q^m$ is shared across the committee via a **short-coefficient linear sharing** (small Vandermonde / replicated binary-or-ternary reconstruction weights $\lambda_{T, i} \in [-B_\lambda, B_\lambda]$ rather than arbitrary $\mathbb{Z}_q$ Lagrange fractions, keeping $\sum_{i \in T} \|\lambda_{T, i}\|_1 \ll q / (4 B_{\text{err}})$).
- **Move 1 (Client Blind)**: Client maps `x = canon(scope, handle)` to full-rank ring element $H_{\mathcal{R}}(x) \in \mathcal{R}_q^\times$, samples short blinding $(r, e_1)$ and commits `req = A r + H_R(x) · 1 + e_1` (or masked 2HashDH ring challenge $B = r \cdot H_{\mathcal{R}}(x) + e_b \bmod q$) alongside a 1-tick `PayWord` / `GGM` rate-limit token and compact short-norm proof.
- **Move 2 (Seat Blind Eval + Dovetail Consistency)**: Seat $i \in T$ returns $y_i = \lambda_{T, i} (B \cdot k_i) + e_{\text{smudge}, i} \bmod q$ (`~512 B`, `< 0.1 ms` server CPU) plus a batchable linear-norm proof against `toprfKeyCommit`.
- **Unblind**: Client computes $Y = \lfloor r^{-1} \sum_{i \in T} y_i \rceil_p$, deriving `name_key = TS256("DRGNAME/TOPRF/KEY/v2" ‖ Y)[0..50]` and `K_enc = TS256("DRGNAME/TOPRF/AEAD/v2" ‖ Y)[0..32]`.

---

### 2.3 Pillar III — Actively Secure 2-Phase Cyclotomic `vPIR` (`ePrint 2026/2804` × `BsgsSubringEngine`)

*Intuition before formalism.* Passive RLWE PIR (`BsgsSubringEngine`) hides which row a client requests from an honest-but-curious mirror, but an *active* mirror can corrupt row $j^*$ of its matrix before computing the homomorphic product $r = M \cdot q$. If the client detects corruption only *after* decrypting $r$ and checking a row Merkle path against `dirStateCommit`, the client aborts/retries iff its query hit $j^*$ — leaking a 1-bit selective-failure oracle. Checking a **ring-linear Freivalds / sumcheck sketch over $\mathcal{R}_q$ *before* decryption** binds $r$ directly to the epoch-authenticated matrix $M$: any deviation $r \neq M \cdot q$ is rejected with probability $\ge 1 - 2^{-128}$ before `session.decrypt` ever runs, independent of the secret index!

1. **Epoch Snapshot & Public Sketch Commitment**:
   - At each directory snapshot, the mirror (or any node) builds the compact Phase-1 gap-bucket matrix $M_{\text{gap}}$ (`8 + 100 = 108 B` per gap item — no `1,600 B` per-item Merkle path!) and Phase-2 compact record matrix $M_{\text{rec}}$ (`1 + SEALED_HEADER_BYTES ≈ 340 B` fixed width — optional `ML-KEM-1024` / capability descriptors live in content-addressed DA fetched by batch/PIR chunk so 1 large record never pads all $N$ rows!).
   - A deterministic verifier challenge vector $\mathbf{w} = \text{XOF}(\text{"DRGVPIR/SKETCH/v2"} \parallel \text{dirStateCommit} \parallel \text{crsSeed}) \in (\mathcal{R}_q)^R$ fixes the authenticated row-combination digest $\mathbf{s} = \mathbf{w}^\top M$ (verified once per epoch against `dirStateCommit` / `TensorZoda` DA).
2. **Pre-Decrypt Active Integrity Verification (`verify_vpir_active_response`)**:
   - Along with the homomorphic PIR response $\mathbf{r} = M \cdot \mathbf{q}$, the server streams a ring-linear IOP / multi-challenge cross-check ($\kappa$ independent $\mathcal{R}_q$ projections $\mathbf{w}_1, \dots, \mathbf{w}_\kappa$ + degree-2 ring sumcheck folding over the BSGS baby/giant decomposition so client verification is $O(\sqrt{C})$ rather than $O(R \cdot C)$).
   - **Zero Selective-Failure Theorem (`vpir_active_mirror_zero_selective_failure`)**: `verify_vpir_active_response(epoch_pin, query_ct, resp)` takes **only public ciphertext inputs** (never `client_sk` or `target_idx`!). If it accepts, $\mathbf{r}$ equals the exact honest homomorphic inner product $M \cdot \mathbf{q}$ (up to Soundness error $\le 2^{-128}$), so post-decrypt decoding never selectively fails on a targeted row.

---

### 2.4 Pillar IV — Escrow-Free Post-Quantum Delivery & Silent `pqtr-sched` Pre-Onboarding Triad

Every payment or capability grant to a name settles into **real `DRGPOOL5` notes or `Authmesh` grants** — zero revocable `Letters` ring buffers:

1. **Regime 1 — Online Registered (`vPIR → DRGDISC2 → DRGPOOL5` + Split-Key Oblivious Detection)**:
   - Sender resolves `@handle` or `@org/pay` via `vPIR`, checks the `PrincipalPin` & monotonic `record_seq` against Cipherclerk's `PetnameBook`, encapsulates a fresh `DRGPOOL5` note opening under `ML-KEM-1024` (`DRGDISC2`), and attaches a split-key FMD / `RoutedNullifiers::ObliviousSync` epoch detection tag (the multi-server syntax of `ePrint 2025/2072`; the ring-LWE construction is this repository's own, `dsig-realcrypto::pq_multikey_fmd`, none of that paper's theorems is about it, and its statements and their hypotheses are in `Dsig.Crypto.PqMultiKeyFmd`) so the recipient's Cipherclerk worker detects incoming payments in `< 5 ms` without $O(N)$ chain trial decryption.
2. **Regime 2 — Air-Gapped Zero-Committee Registered (`DRGBLE1` `96 B` ZK-DA `CuckooModuleBleRbe`)**:
   - When the sender is air-gapped or wants zero PIR/committee interaction, sender encrypts to `(dirStateCommit, name_key)` via 3-choice Cuckoo ternary `Ring71` Module-BLE (`dsig-dark-coord::cuckoo_module_ble`, `CuckooModuleBleRbe.lean`), posts the `~45 KB` ciphertext to `TensorZoda` DA, and puts **`96 B` (`note_cm ‖ da_root`)** + a `ZKU1`/`PikkuFold` decryptability proof on-chain (`da_proof_intermediated_ble_grief_free_sound`: zero grief-locked unclaimable notes!).
3. **Regime 3 — Unregistered Pre-Onboarding (`pqtr-sched` Silent Schedule + `Mode E` Sealed Seed Release + `pqtlsn` Graduation)**:
   - *Replaces deleted `DRGWIBE1` and send-time-interactive `GateSlot::new`!*
   - **Silent Epoch Setup (`56 B` / seat)**: Each committee seat $i \in \{1, \dots, N\}$ independently publishes one `56 B` `pqtr_sched::Commitment` covering its epoch GGM tree of FIPS 203 ML-KEM keys (zero interactive DKG!).
   - **Non-Interactive Send (`64 B` L1 anchor, `0` handle leak)**: Alice wants to send `50 USDC` (or an `Authmesh` `/repo` grant) to `web:bsky.network/bob.bsky.social` or `web:github.com/bob` *before* Bob has a wallet. Alice picks an unused anonymous slot $\tau$, computes `claimPolicyCommit = H50("DRGPONB/POLICY/v2" ‖ origin ‖ handle_hash ‖ sender_salt)`, shares the `DRGPOOL5` claim secret $\kappa$ across $(t, N)$ seats encrypted to their slot-$\tau$ ML-KEM schedule keys (or `pqtr/research/srpw` rank-5 3-ternary sliced wraps: **`2.61–3.54 KB` total ciphertext at $N = 128$**!), and locks `(slot = τ, claimPolicyCommit, ct_da_digest, note_cm)` on-ledger. **Zero committee interaction at send time, and zero cleartext `"bob"` on-chain!**
   - **`Mode E` Private Claim & Atomic Graduation (`1.2 KB` claim)**: When Bob arrives, his Cipherclerk runs a 1-RTT `pqtlsn` `X25519MLKEM768` notarization (`*.bsky.network` `getSession` or `gist.githubusercontent.com`, redacting `Authorization` headers), proves `claimPolicyCommit` opening + `PqTlsnFact` **in ZK**, and attaches **one fresh one-time ML-KEM-768/1024 encapsulation key `ek_R`** (`pqtr/papers/lattice-tibe` `Mode E` + `Rule 1` approve-time incarnation advance).
   - Each seat $i$ verifies the ZK claim proof, **durably punctures leaf $\tau$ in `FsBeltWal` (`Rule P`)**, and seals its `64 B` `pqtr_sched::Release` seed to `ek_R`. Any $t$ seeds open $\kappa$; Bob atomically sweeps the `DRGPOOL5` note **and** registers his permanent self-custodied `WebAttested` principal in `ObliviousDirectoryAccount`! If any seat sealed a bogus seed, publishing the single-use `dk_R` deterministically convicts that seat against its `56 B` `pqtr_sched::Commitment` with zero NIZKs.

---

### 2.5 Pillar V — Living `Authmesh` Capability Directory Tree & Social-Graph-Free `wallet-authority` Custody

#### 1. `LivingPrincipalRecord` (Encrypted Under `K_enc` Inside `ObliviousDirectoryAccount`)
Every directory entry opens (only to holders of `K_enc`) to a versioned capability router:
```rust
pub struct LivingPrincipalRecord {
    pub record_seq: u64,
    /// Post-quantum Authmesh root (`ML-DSA-44` / `wallet-authority` Charter ledger_key).
    pub principal_pin: [u8; 32],
    /// Monotone human-readable self-asserted edge label (Zooko EdgeName, never overrides LocalPetname).
    pub edge_label: Option<String>,
    /// Typed routed capability slots (`5bb0c6fe#20411` "living cap directory tree with routed, interfaced slots").
    pub slots: Vec<RoutedCapSlot>,
}

pub enum RoutedCapSlot {
    /// `/pay`: DRGDISC2 ML-KEM-1024 stealth key + split-key FMD / ObliviousSync tag -> DRGPOOL5 notes.
    ShieldedPay { mlkem1024_ek_digest: [u8; 32], fmd_detect_tag: [u8; 32], pool_home: [u8; 32] },
    /// `/custody`: wallet-authority VkAccount Charter address (hot/std/cold sliding-window drawdown floors).
    WalletAuthority { charter_home: [u8; 32], charter_digest: [u8; 32] },
    /// `/evm` or `/sol`: external-chain threshold voucher endpoint (`LatticePoolThreshold` 9,256 B or `PuncturableWotsQuorum` 2,606 B).
    ExternalChainVoucher { chain_id: u64, scheme_tag: u8, external_addr: [u8; 32], vk_digest: [u8; 32] },
    /// `/agent`: SovereignAgent Soonvar interfaced port + required Authmesh GrantScope / opsMask.
    AgentSoonPort { agent_home: [u8; 32], constraint_book_vk: [u8; 50], ops_mask: u64 },
    /// `/guard`: published schedule for discovery. Anonymous enrollment uses a wallet-specific schedule.
    AnonymousGuardianSchedule { commitment_bytes: [u8; 56] },
    /// `@owner/<segment>` is the record of `child_owner_root` at `child_path`, and a path through here keeps what the mask lets through
    /// (`oblivious_naming::tree`, Lean `PanZk.Zkvm.DirectoryTree`).
    SubDirectoryMount { segment: String, child_owner_root: [u8; 32], child_path: String, attenuated_ops_mask: u64 },
}
```

#### 2. Anonymous guardian recovery in `wallet-authority`

A recovery turn carries the poster seat, the new devices and one PQTR16 proof, and the seat's poster signs it: the request and its opening are one turn. The receiver reads the charter and the seat's next lane from its own state. A poster's request alone is refused, so nothing takes a lane without the guardians' quorum, and an open request is replaced only by another accepted proof. The verification key has exactly 15 public words, in order – the policy root (7), the final charter digest (7) and the claim lane (1). Each 50-byte digest uses six little-endian words and a final zero-extended two-byte word. The seat and the digest of the new devices are also bound in the proof transcript.

**Enrollment.** Start a fresh `Enrollment` for each named wallet. The charter has no public guardians and uses the constant closed formula `Threshold(1, [])`. Posters, delay and the presence of a Solana address are fixed before enrollment. Let `home` be the 50-byte digest of this charter with the anonymous policy absent and any Solana address set to zero. The actual address is assigned from the ledger key and genesis state after enrollment.

The owner privately gives each guardian a schedule invitation. A general-purpose commitment published in `/guard` cannot stand in for a schedule issued for this wallet. The schedule is fixed before the policy root exists, so hashing the final charter digest into its own schedule would require a fixed point. The circuit instead checks both stages of the charter commitment.

Use TurboSHAKE256 with domain byte `0x1f` and 50 output bytes for `H50`. All integers below are little-endian.

```text
inner  = H50("WA/GINNER/v3" || charter_salt32 || u64(gateSpec))
scope  = H50("WA/GSCOPE/v3" || home || inner)
leaf_i = H50("WA/GLEAF/v1" || leaf_salt_i32 || u32(i) || commitment_i56)
node   = H50("WA/GNODE/v1" || left50 || right50)
policy = H50("WA/GPROOT/v2" || charter_salt32 || u64(8) || u64(gateSpec) || tree_root50)
assigned = H50("WA/GADDR/v2" || solana_address_or_zero32 || policy)
charter_digest = H50("WA/GCHART/v2" || home || assigned)
```

A guardian is sent `home` and `inner` (an `Invitation`), compares `home` with the wallet it means to guard, and derives `scope` itself. Its `GuardianBook` commits and releases by `home`, so an event it releases is one of the wallet it was asked about. For `pqtr_sched::Tag::round`, the first three words of `scope` give the chain, epoch and round mask. The round is the mask XOR the claim lane, with outcome zero. `GuardianSchedule::tags` provisions lanes 0 through 15. The sorted Merkle position can differ from the lane. Each guardian returns a 56-byte commitment containing the member (4), chain (8), epoch (8), count (4) and root (32). The prover needs the full private tree, including inactive slots. Keep this material available for recovery. The charter salt and eight leaf salts are independent OS-random draws.

**Opening.** The low gate byte is the minimum number of responding slots. Each nonzero higher byte names a conjunction of required slots. If any are present, at least one must hold. The all-zero gate fails closed. The packer rejects formulas it cannot represent. One private bit per slot selects a response. The circuit checks eight pairwise distinct schedule roots, computes the full three-level policy tree and checks the private gate on that same mask. Each selected seed and key hash must open the committed PQTR leaf through a four-sibling Keccak-256 path. The extra PQTR seed-to-key fraud check runs at the prover.

No per-guardian value is published. Hiding relies on the salted commitments and the zero-knowledge proof. Raw responses must stay private. The response domain identifies the enrollment, while the proof binds the final address and policy too. Never reuse a private enrollment for another account. The fixed schedule has a provisioned lane for each of sixteen accepted openings in a wallet's life. A vetoed request has spent its lane, and the next opening needs releases for the next one.

---

## 3. Lapped Execution Waves (Carbon Scaffold → Astra Scale-Out → Fable Adversarial Critique & Paper)

### Wave 0 — Carbon Architectural Prototypes (Running Now on `gemini-4-carbon-high`, Remote Checks Only)
1. **Carbon Prototyper A (`carbon-naming-vpir-toprf-proto`)**:
   - Authors `panzk/lean/PanZk/Zkvm/ObliviousDirectoryAccount.lean` (first-class `VkAccount` directory step, `LastProof` universal KT auditor theorem, forced-queue `WINDOW = 16` liveness theorem, 4-mode `NameLocator` + `LivingPrincipalRecord` capability routing, and `#tooth` refuters including `tooth_naive_shamir_lwr_oprf_bdd_recovery` and `tooth_passive_pir_selective_failure_leaks_target`).
   - Prototypes `dreggference/crates/oblivious-naming/src/{vpir.rs,toprf.rs,living.rs}`: pre-decrypt cyclotomic ring-linear `vPIR` sumcheck sketch + compact decoupled header rows (`6×` row diet), 2-move short-coefficient lattice TOPRF handle derivation, and `LivingPrincipalRecord` codec, verified via `scripts/check.py` on `dregg-burst-1` / `dregg-burst-2`.
2. **Carbon Prototyper B (`carbon-pqtr-preonboard-custody-proto`)**:
   - Authors `panzk/lean/PanZk/Bushel/{SilentPreOnboarding,AnonymousGuardianRecovery}.lean` (`pqtr-sched` + `Mode E` `ek_R` silent pre-onboarding soundness, `Rule 1` approve-time incarnation & `Rule P` puncture safety, opt-in `dk_R` public blame, and social-graph-free ZK guardian recovery preserving `wallet_vault_safe` / `wallet_vault_live` / bounded `vetoes`).
   - Prototypes `dreggference/crates/oblivious-naming/src/silent_preonboard.rs` + `wallet-authority/src/anonymous_recovery.rs` + the `panzk-zkvm` `WalletAuthority` `Verifier` bridge skeleton, verified remotely via `scripts/check.py`.

### Wave 1 — Lapped `gpt-6.3-astra` (`xhigh`) Full Implementation & Node/Worker Cutover
- **Astra Lane 1A (Node & Ledger Cutover)**: Delete `names.rs::seed()` committee god-mode and the 256-slot `Letters` ring buffer; wire `ObliviousDirectoryAccount` + L1 forced `ENQUEUE` / `FOCIL` registration ingress + `SilentPreOnboarding` (`Mode E` + `pqtlsn` `X25519MLKEM768` graduation for domains, GitHub, and Bluesky PDSs) + `WalletAuthority` legs into `solana-squared-node`.
- **Astra Lane 1B (Isolated Cipherclerk Worker & Tactile UI)**: Evict `PetnameBook` from `window.localStorage` and `names.wasm` from the main thread into `cipherclerk.worker.ts`; enforce `LocalPetname > EdgeName > DirectoryName > Direct` across Cash, Markets, Cross-Chain Invoices (`named_recipient`), and Agents; replace `views/names.tsx` with the 4-mode Living Capability Directory, Pre-Onboarding Claim/Send, and Anonymous Guardian Recovery desk.
- **Astra Lane 1C (SlabCircuit Emission & Mutation Suite)**: Emit the compiled `.slbc` descriptors (`oblivious_dir_step`, `anon_guardian_recovery`, `preonboard_claim`) via `scripts/artifacts.tsv` + `pqtr`-style check-omission mutation tests.

### Wave 2 — Independent Fable / Carbon Cold Security Review & Zenodo / Hexagon Flagship Paper
- Adversarial cold review of all Lean theorems, QROM assumptions, constant-time/side-channel boundaries, and live E2E multi-seat node execution.
- Authoring **`papers/oblivious-naming/`** (*Names Nobody Can List: Proof-Checked Oblivious Directories, Silent Post-Quantum Pre-Onboarding, and Social-Graph-Free Custody*) to `pqtr/papers/STYLE.md` + `DEPOSIT.md` reproducibility archive for Zenodo & Hexagon.

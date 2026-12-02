# `dreggference` Contracts & Off-Chain Integration Guide

This developer guide covers the **three live Solana SBF programs** in `dreggference` and their paired off-chain companions:

1. **`dreggference-program`** (`dreggference_program.so`) — Permissionless confidential AI bulletin board, Token-2022 `$DREGG` custodian bond vaults, `1,072 B` 3-custodian Ed25519-attested `ErasureReceipt` court, `DPWT` inadmissible-block slashing (`~295k CU`), and a stateful post-quantum `Ring71 + OuterLab` verifier primitive (`22` txs, zero BN254, zero trusted setup, `100%` rent reclaimed, verified on `r1` `n0 = 16` in SBF for compact `dsig-v2` PIOP/custody/receipt proofs — full 64-layer 27B transformer folding into `OuterLab` is explicit future work).
2. **`dreggference-darkfba`** (`18 KiB` SBF) — MEV-immune sealed-bid Frequent Batch Auction Farkas optimality settlement verifier (`256` orders in 1 single tx / `31,178 CU`; `24,999 CU` witness-buffered; `2,000` orders staged in `171,993 CU`). Orders stay sealed across 3 `$DREGG`-bonded custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing; at settlement the anonymized `3 B` order tape (zero pubkeys) is published on-chain for 1-tx optimality verification (permanent post-clear hiding of unfilled orders requires wrapping Farkas in a ZK proof).
3. **`dreggference-col-dispute`** (`32 KiB` SBF) — Objective single-column `PTQ1_0` inner-product fraud court (`K = 5120`, `Q5 = 771,400,770,593`, **`133,564–133,567 CU`** per resolved cell on real Bonsai layer 0 `4 × 34,816`).
4. **Off-Chain Companions** — `dreggference-node` (3-custodian daemon, HRW worker defaulting to `--backend llama-dark-pouw`, plus `--backend ptq1-matrix` and gated `--backend mock-echo --allow-mock-echo`), `dsig-dark-coord` (`Ext5` Dark FBA + `Ring71 + OuterLab` prover), `qsag` (companion PQ threshold custody repo), and `keygate` (companion process-isolated credential & Solana signing broker).

> [!IMPORTANT]
> **Localnet & Solana Devnet Only (Research Preview).** Never deploy development keys or preview binaries to Solana Mainnet-Beta. Both `dreggference-node` and `scripts/*.sh` enforce hard mainnet refusal.

---

## 1. Program & Account Reference Map

### 1.1 `dreggference-program` PDAs, Discriminators & Account Sizes

Default `$DREGG` Token-2022 mint: `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump` (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`). Native SOL payment uses sentinel mint `[0u8; 32]`.

| Account Struct | Magic (`[u8; 8]`) | PDA Seeds | Fixed Size (B) | Purpose |
| --- | --- | --- | ---: | --- |
| `ProtocolConfig` | `DRGCONF1` | `["config"]` | `198` | Global splits (`70/15/15`, `50%` slash), windows, caps, rolling `entropy_pool`, `next_job_id` |
| `OperatorRegistry` | `DRGREG01` | `["registry"]` | `2,061` | Up to `MAX_ACTIVE_OPERATORS = 64` active bonded operator pubkeys |
| `ModelRecord` | `DRGMODL1` | `["model", model_id.to_le_bytes()]` | `132` | Registered `ptq1_merkle_root`, `(m, k, n, r)` dims, Private-LoRA `creator_royalty_pubkey` & `royalty_bps <= 2500` |
| `OperatorBond` | `DRGOPBD1` | `["operator", operator_pk]` | `136` | Bonded/unbonding `$DREGG`, `locked_until_slot`, `epochs_clean`, Sybil-capped `reputation_weight`, `auto_compound` |
| *Operator Vault* | Token-2022 ATA | `["operator_vault", operator_pk]` | `165` | Token-2022 `$DREGG` token account owned by `OperatorBond` PDA |
| `PromptJob` | `DRGJOB01` | `["job", job_id.to_le_bytes()]` | `1,605` | Encrypted prompt/response (`<= 600 B` inline or `32 B` CID), assigned 3-custodian committee, `settled_root`, `vfhe_verified`, erasure challenge fields |
| *Job Escrow* | SPL / Token-2022 | `["job_escrow", job_id.to_le_bytes()]` | `165` | Token escrow owned by `PromptJob` PDA (omitted for native SOL jobs, where lamports sit on `PromptJob`) |
| `ProofBuffer` | `DRGPBUF1` | `["proof_buf", job_id.to_le_bytes(), uploader_pk]` | `59 + total_len` | Chunked proof uploader (`<= 960 B`/chunk, `128 KiB` cap, `frozen` flag after step 0) |
| `VerifyState` | `DRGVST01` | `["verify_state", job_id.to_le_bytes(), uploader_pk]` | `86 + state_len` | Stateful `OuterLabVerifyState` checkpoint bound to `buffer_digest` |

### 1.2 `dreggference-program` Instruction Opcodes (`0..=17`)

| Op | Name | Key Accounts (in order) | Payload Summary |
|---:|---|---|---|
| `0` | `INIT_CONFIG` | `authority(s,w)`, `config(w)`, `registry(w)`, `system` | `InitConfigArgs` (`113 B`: mint, treasury, bps, windows, caps, decimals) |
| `1` | `REGISTER_MODEL` | `registrar(s,w)`, `config`, `model(w)`, `system` | `RegisterModelArgs` (`91 B`: `model_id`, `ptq1_merkle_root`, dims, royalty) |
| `2` | `BOND_OPERATOR` | `operator(s,w)`, `config(w)`, `registry(w)`, `bond(w)`, `vault(w)`, `op_ata(w)`, `dregg_mint`, `token_2022`, `system` | `amount: u64 LE \|\| auto_compound: u8` (`9 B`) |
| `3` | `REQUEST_UNBOND` | `operator(s)`, `config(w)`, `registry(w)`, `bond(w)` | `amount: u64 LE` (`8 B`) |
| `4` | `WITHDRAW_UNBOND` | `operator(s)`, `config`, `bond(w)`, `vault(w)`, `op_ata(w)`, `dregg_mint`, `token_2022` | Empty (`0 B`); requires `slot >= max(unbond_ready_slot, locked_until_slot)` |
| `5` | `ADVANCE_OPERATOR_EPOCH` | `authority(s)`, `config`, `bond(w)` | `delta_epochs: u64 LE` (`8 B`) |
| `6` | `SUBMIT_PROMPT` | `user(s,w)`, `config(w)`, `registry`, `model`, `job(w)`, `system` `[+ escrow(w), user_ta(w), mint, token_prog]` | `SubmitPromptArgs` (`model_id`, `mode`, `escrow_amount`, `decimals`, `prompt_is_cid`, `slot_entropy[32]`, `len: u16`, `payload`) |
| `7` | `POST_RESPONSE` | `committee_member(s)`, `config(w)`, `job(w)`, `bond(w)` | `PostResponseArgs` (`job_id`, `gpu_worker[32]`, `settled_root[32]`, `response_is_cid`, `len: u16`, `payload`) |
| `8` | `SETTLE_JOB` | `config`, `model`, `job(w)`, `gpu_dst(w)`, `c0_dst(w)`, `c1_dst(w)`, `c2_dst(w)`, `treasury_dst(w)`, `creator_dst(w)`, `b0(w)`, `b1(w)`, `b2(w)` `[+ escrow(w), mint, token_prog]` | `job_id: u64 LE` (`8 B`); enforces challenge window (`Optimistic`) or `vfhe_verified == 1` (`EagerPqVfhe`) |
| `9` | `INIT_PROOF_BUFFER` | `uploader(s,w)`, `job`, `buf(w)`, `system` | `job_id: u64 \|\| proof_kind: u8 \|\| total_len: u32` (`13 B`; `0=Ring71`, `1=TileDispute`, `2=ErasureReceipt`) |
| `10` | `APPEND_PROOF_CHUNK` | `uploader(s,w)`, `buf(w)`, `system` | `job_id: u64 \|\| offset: u32 \|\| chunk[<=960]` |
| `11` | `VERIFY_RING71_STEP` | `uploader(s,w)`, `job(w)`, `buf(w)`, `verify_state(w)`, `system` | `job_id: u64 \|\| work_budget: u8` (`9 B`); binds `outer_lab_statement_digest == job.settled_root` |
| `12` | `CLOSE_PROOF_BUFFER` | `uploader(s,w)`, `buf(w)`, `verify_state(w)` | `job_id: u64` (`8 B`); atomically closes both PDAs & reclaims 100% rent |
| `13` | `CHALLENGE_ERASURE` | `user(s)`, `config`, `job(w)` | `job_id: u64 \|\| target_op[32] \|\| realm: u64 \|\| target_episode: u64` (`56 B`); user-only inside `challenge_window_slots` |
| `14` | `SUBMIT_ERASURE_RECEIPT` | `submitter(s)`, `job(w)`, `buf` | `job_id: u64` (`8 B`); verifies full `1,072 B` 3-custodian Ed25519-attested `ErasureReceipt` in `buf` |
| `15` | `SLASH_ERASURE_TIMEOUT` | `challenger(s)`, `config(w)`, `registry(w)`, `job(w)`, `bond(w)`, `vault(w)`, `chal_ata(w)`, `treas_ata(w)`, `dregg_mint`, `token_2022` | `job_id: u64` (`8 B`); slashes `50/50` across `bonded + unbonding` after `erasure_window_slots` |
| `16` | `DISPUTE_WINNING_TILE` | `submitter(s)`, `config(w)`, `registry(w)`, `model`, `job(w)`, `buf` `[+ bond(w), vault(w), chal_ata(w), treas_ata(w), dregg_mint, token_2022]` | `job_id: u64 \|\| offender_pk[32]` (`40 B`); slashes responder `50/50` on Merkle-valid inadmissible `PTQ1_0` block (`~295k CU`) |
| `17` | `REFUND_SLASHED_JOB` | `user(s)`, `config`, `job(w)`, `user_dst(w)` `[+ escrow(w), mint, token_prog]` | `job_id: u64` (`8 B`); returns locked job escrow to `job.user` after a proven slash |

### 1.3 `$DREGG` Bond & Economics Mechanics

- **Fee Split (`compute_settlement_split`)**:
  1. Optional Private-LoRA creator royalty: `creator_royalty = total * royalty_bps / 10_000` (`royalty_bps <= 2,500`, i.e., `<= 25%`).
  2. Remaining `net = total - creator_royalty`:
     - **SOL / USDC payment**: `70%` GPU worker / `15%` 3-custodian committee (`[each + rem, each, each]`) / `15%` Builder Treasury.
     - **`$DREGG` (`XkeTX`) payment**: **`0%` Builder Treasury surcharge** -> **`85%` GPU worker / `15%` 3-custodian committee**.
     - **Custodian auto-compound**: If a custodian bonded with `auto_compound = 1` and the job pays in `$DREGG`, their 5% share transfers directly into their locked `operator_vault` PDA and increments `bonded_amount` + `reputation_weight` atomically.
- **Sybil-Capped Reputation Weight**:
  $$\text{reputation\_weight} = \min(\text{bonded\_amount}, \text{max\_bond\_cap}) \times \lfloor \sqrt{\text{epochs\_clean} + 1} \rfloor$$
- **Slashing (`50/50`) & Unbond Lock**:
  - `init_config` requires `unbond_slots >= challenge_window_slots + erasure_window_slots` and `slash_bps > 0`.
  - Every `post_response` advances the responder's `OperatorBond.locked_until_slot` by `challenge_window_slots + erasure_window_slots`.
  - `slash_operator_bond_indexed` computes `slash_total = (bonded_amount + unbonding_amount) * slash_bps / 10_000` (default `50%`), splitting `slash_total / 2` to the challenger's `$DREGG` ATA and `slash_total - challenger_bounty` to the Builder Treasury's `$DREGG` ATA, resetting `epochs_clean = 0`, and ejecting the operator from `OperatorRegistry` if remaining `bonded_amount < min_operator_bond`.

---

## 2. Program Summaries: Dark FBA & Single-Column `PTQ1_0` Dispute

### 2.1 `dreggference-darkfba` (`18 KiB` SBF)
See [docs/DARK_FBA_GUIDE.md](DARK_FBA_GUIDE.md) for the full wire specification.
- **Honest Framing**: Orders stay sealed across 3 `$DREGG`-bonded custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing (eliminating pre-trade front-running and sandwiching). At settlement, the anonymized `3 B` order tape (zero trader pubkeys) is published on-chain so 1 single Solana tx (`~31k CU`) checks Farkas primal-dual optimality across 256 orders (up to 2,000 staged); permanent hiding of unfilled orders after settlement requires wrapping the Farkas check in a ZK proof.
- **Account**: `77 B` `FBA1` batch state account (`magic`, `n`, `book_root`, `settled`, `price`, `dual`, `volume`, `fill_root`).
- **Opcodes**: `0` (Freeze `book_root`), `1` (Witness-buffer settle up to `2,000` orders), `2` (Single-packet reveal + settle up to `256` orders in `1,014 B` signed tx / `31,178 CU`).

### 2.2 `dreggference-col-dispute` (`32 KiB` SBF)
Objective on-chain single-column inner-product court for registered `PTQ1_0` ternary models (`K = 5120`, `Q5 = 771,400,770,593`, `GROUP = 128`, `GROUPS = 40`, `BLOCK = 28` ternary bytes + `1 B` signed `i8` scale):
- **Accounts**:
  - `PTJ1` (`JOB_SIZE = 166 B`): `magic("PTJ1") || model_root[32] || n:u32 || m:u32 || input_root[32] || claimant[32] || output_root[32] || status:u8 || verdict:u8 || t:u32 || j:u32 || claimed:u64 || actual:u64`.
    - `status`: `0` = initialized, `1` = output root posted, `2` = fraud proven/slashed.
    - `verdict`: `0` = pending, `2` = challenged cell matched honestly (job stays challengeable on other `(t, j)`!), `3` = fraud proven (`actual != claimed`).
  - `PTC1` (`CACHE_SIZE = 1,205 B`): `magic("PTC1") || model_root[32] || n:u32 || j:u32 || loaded_groups:u8 || column_data[40 * 29 = 1,160 B]`.
- **Opcodes**:
  - `0` (`InitJob`, `104 B`, `job` signer): freezes `(model_root, n, m, input_root, claimant)`.
  - `1` (`PostOutputRoot`, `32 B`, `claimant` signer): commits `output_root` and sets `status = 1`.
  - `2` (`InitCache`, `40 B`, `cache` signer): freezes `(model_root, n, j)`.
  - `3` (`AuthenticateNextGroup`, `4 B` witness offset, `[cache(w), witness]`): verifies one `3,712 B` `128x128` `PTQ1_0` tile + `TurboSHAKE256` (`0x10`/`0x11`) Merkle path against `model_root`, extracts column `j % 128`'s `29 B` slice into `PTC1`, increments `loaded_groups` (`0 -> 40`). Fails with `Custom(1)` on invalid Merkle proof.
  - `4` (`Resolve`, `8 B`: `offset:u32 || t:u32`, `[job(w), cache, witness]`): authenticates `5 * K = 25,600 B` signed `i40` input row `t` (`SHA256("dreggference/Bc-i40/v1" || t || row)`) against `input_root` (`Custom(2)`), authenticates claimed `u64` output cell `(t, j)` (`SHA256("dreggference/Yq5/v1" || t || j || claimed)`) against `output_root` (`Custom(3)`), computes exact `dot(row, col) mod Q5`, and writes the verdict.
- **Composition Note**: `dreggference-darkfba` and `dreggference-col-dispute` are standalone SBF verifier programs whose finalized on-chain verdicts (`FBA1` `fill_root`, `PTJ1` fraud verdict) await authenticated CPI wiring into SPL escrows and `dreggference-program` `$DREGG` bond slashing (see [docs/SECURITY_MODEL.md](SECURITY_MODEL.md)).

---

## 3. End-to-End Integration Flows (Copy-Paste CLI & Rust SDK)

### Flow A — Submitting an `Optimistic` or `EagerPqVfhe` Confidential AI Prompt

#### CLI (`dreggference-node`)
```bash
# One-command localnet bootstrap (starts validator, deploys program, bonds 3 custodians + 1 worker, runs prompt)
./scripts/devnet-bootstrap.sh --cluster localnet --mode optimistic

# Stateful PQ Ring71 + OuterLab verifier primitive test (r1, n0 = 16, 22 SBF verify steps + rent reclaim)
./scripts/devnet-bootstrap.sh --cluster localnet --mode eager-pq-vfhe

# Against an existing Devnet deployment:
export DREGG_RPC_URL="https://api.devnet.solana.com"
export DREGG_PROGRAM_ID="<DEPLOYED_PROGRAM_ID>"

dreggference-node user submit \
  --keypair ./user.json \
  --model-id 1 \
  --mode optimistic \
  --prompt "Analyze risk posture without exposing inputs." \
  --payment-mint "<DEVNET_TEST_DREGG_MINT>" \
  --amount 1000000 \
  --decimals 6 \
  --wait \
  --settle
```

#### Rust SDK (`dreggference-sdk`)
```rust
use dreggference_sdk::{
    build_proof_upload_ixs, compute_budget_ixs, ix_close_proof_buffer,
    ix_settle_job_token, ix_submit_prompt_token, ix_verify_ring71_step,
};
use dreggference_wire::protocol::{JobMode, ProofKind, SubmitPromptArgs};

// 1. Submit encrypted prompt paying in Token-2022 $DREGG (0% treasury surcharge)
let submit_ix = ix_submit_prompt_token(
    &program_id,
    &user_pk,
    job_id,
    &user_dregg_ata,
    &dregg_mint,
    &dreggference_sdk::token_2022_program_address(),
    &SubmitPromptArgs {
        model_id: 1,
        mode: JobMode::EagerPqVfhe as u8, // or JobMode::Optimistic as u8
        escrow_amount: 1_000_000,         // 1.0 $DREGG (6 decimals)
        payment_decimals: 6,
        prompt_is_cid: 0,                 // 0 = inline <= 600 B, 1 = 32 B CID
        slot_entropy,                     // mixed on-chain with Clock + entropy_pool
        prompt_payload: encrypted_prompt_envelope,
    },
);

// 2. (EagerPqVfhe mode) Stream Ring71 + OuterLab proof chunks (<= 960 B each)
let upload_ixs = build_proof_upload_ixs(
    &program_id,
    &uploader_pk,
    job_id,
    ProofKind::Ring71OuterLab,
    &ring71_bundle_bytes,
);
// Send each upload ix, then step VerifyRing71Step until job.vfhe_verified == 1:
let mut step_ixs = compute_budget_ixs(1_200_000, 262_144).to_vec();
step_ixs.push(ix_verify_ring71_step(&program_id, &uploader_pk, job_id, 2));

// 3. Reclaim 100% of temporary ProofBuffer + VerifyState rent & settle payout:
let close_ix = ix_close_proof_buffer(&program_id, &uploader_pk, job_id, true);
let settle_ix = ix_settle_job_token(
    &program_id, 1, job_id, &gpu_ata, &custodian_atas_or_vaults,
    &treasury_ata, &creator_ata, &committee, &dregg_mint, &token_2022_id,
);
```

---

### Flow B — Running a `$DREGG`-Bonded Custodian or Permissionless GPU Worker

```bash
export DREGG_RPC_URL="https://api.devnet.solana.com"
export DREGG_PROGRAM_ID="<DEPLOYED_PROGRAM_ID>"

# 1. Bond Token-2022 $DREGG (pass --auto-compound to restake custodian fees automatically)
dreggference-node bond \
  --keypair ./custodian-0.json \
  --dregg-mint "<DEVNET_TEST_DREGG_MINT>" \
  --operator-ata "<CUSTODIAN_DREGG_ATA>" \
  --amount 50000000000 \
  --auto-compound

# 2. Launch bonded custodian daemon (watches PromptJobs, signs partial decryption shares, posts response & ErasureReceipts)
dreggference-node custodian \
  --keypair ./custodian-0.json \
  --peer-dir ./peer-bus \
  --poll-ms 300

# 3. Launch a permissionless GPU/CPU worker (HRW-sharded; zero bond required to compute)
# Primary production/preview backend (real llama-dark-pouw GGUF inference):
dreggference-node worker \
  --keypair ./worker.json \
  --peer-dir ./peer-bus \
  --backend llama-dark-pouw \
  --backend-cmd /path/to/llama-completion \
  --model-path /path/to/bonsai-27b-PTQ1_0.gguf

# Real K=5120 PTQ1_0 tiled matmul + PTJ1 witness backend (non-LLM):
dreggference-node worker \
  --keypair ./worker.json \
  --peer-dir ./peer-bus \
  --backend ptq1-matrix

# CI/localnet protocol wiring harness ONLY (explicitly gated, non-LLM):
dreggference-node worker \
  --keypair ./worker.json \
  --peer-dir ./peer-bus \
  --backend mock-echo --allow-mock-echo
```

---

### Flow C — Clearing a 256-Order Dark FBA Batch (`dreggference-darkfba`)

```rust
use dsig_dark_coord::dark_fba::{
    clear_ext5_fba, ingest_sealed_order, setup_ext5_committee, Order,
};
use dsig_field::rng::XofRng;
use solana_instruction::{AccountMeta, Instruction};

// 1. 3 custodians ingest 256 sealed limit orders under 304-bit Ext5 SPDZ MACs
let mut rng = XofRng::from_seed(seed);
let mut custodians = setup_ext5_committee([2026, 1], &mut rng);
for order in sealed_orders {
    ingest_sealed_order(&mut custodians, order, &mut rng)?;
}

// 2. Clear batch off-chain & produce verified Farkas certificate bound to batch_pubkey
let out = clear_ext5_fba(&custodians, batch_pubkey.to_bytes(), batch_salt)?;
assert!(out.cert.verify_farkas_unsat());

// 3. Tx 1: Allocate 77 B batch account owned by darkfba_program_id & freeze book_root (opcode 0)
let init_ix = Instruction {
    program_id: darkfba_program_id,
    accounts: vec![AccountMeta::new(batch_pubkey, true)],
    data: out.cert.encode_init_ix()?.to_vec(),
};

// 4. Tx 2: Reveal + Farkas-verify + settle all 256 orders in ONE 1,014 B tx (opcode 2, 31,178 CU!)
let settle_ix = Instruction {
    program_id: darkfba_program_id,
    accounts: vec![AccountMeta::new(batch_pubkey, false)],
    data: out.cert.encode_settle_ix_single_packet()?,
};
```

---

### Flow D — Opening & Resolving a Single-Column `PTQ1_0` Dispute (`dreggference-col-dispute`)

1. **Freeze Job (`opcode 0`)**: Allocate `166 B` `PTJ1` account owned by `col_dispute_program_id` and send `[0u8] || model_root[32] || n:u32LE || m:u32LE || input_root[32] || claimant[32]` (`job` signer).
2. **Claimant Posts Output Matrix Root (`opcode 1`)**: `claimant` signs `[1u8] || output_root[32]` (`[job(w), claimant(s)]`), locking every `(t, j)` output cell.
3. **Authenticate Column `j` (`opcode 2` + `40x opcode 3`)**:
   - Allocate `1,205 B` `PTC1` cache account and call `[2u8] || model_root[32] || n:u32LE || j:u32LE`.
   - Upload the 40 `PTQ1_0` tile proofs (`3,712 B + 32 * depth` each) to a `BPFLoaderUpgradeab1e` buffer account (`offset = 37 + bl * stride`) and call `[3u8] || offset:u32LE` 40 times (`bl = 0..39`).
4. **Resolve Disputed Coordinate `(t, j)` (`opcode 4`)**:
   - Upload the `25,600 B` `i40` input row `t`, `8 B` claimed `u64`, row Merkle path, and output cell Merkle path to a witness buffer and send `[4u8] || offset:u32LE || t:u32LE` (`[job(w), cache, witness]`, **`133,564 CU`** honest / **`133,567 CU`** forged slash on real Bonsai `4 × 34,816` layer 0; see [docs/DARKFBA_AND_DISPUTE_CU.md](DARKFBA_AND_DISPUTE_CU.md)).
   - If `dot(row, col) mod Q5 != claimed`, `job[140] = 2` and `job[141] = 3` (objective fraud verdict); if equal, `job[141] = 2` while `job[140]` remains `1` so any other coordinate `(t', j')` remains challengeable.

---

## 4. Companion Repositories: `qsag` PQ Custody & `keygate` Isolated Broker

For treasuries, Builder Treasury multisigs, or operators migrating away from bare Ed25519 keys toward post-quantum threshold governance, see the companion [`qsag`](https://github.com/emberian/qsag) repository (`qsag/docs/SOLANA_PQ_CUSTODY.md`):

- **Wallet Migration (`QSHEMOW2` / `QSAGZKH2`)**: The legacy Ed25519 owner proves knowledge of its RFC 8032 seed bound to `(genesis_hash, program_id, vault)` and binds the destination to a Shamir threshold JortsPoseidon2 committee (e.g., 2-of-3 or 3-of-4).
- **Dual Spend Authorization (`5,522 B` staged across 6 packets `<= 1,231 B`)**: Every transfer requires both a **`4,328 B` JortsPoseidon2 threshold signature** from a threshold subset of custodians (with `BeltLatch` + `HemDynamicShamirQuorum` one-use leaf burning) AND a **`1,122 B` Compact1122** one-use signature, staged across five `1,231 B` chunks (`959 B` payload each) and one `999 B` final chunk (`727 B` payload).
- **Honest SBF Heap Boundary**: While packet staging fits cleanly inside Solana's `1,232 B` transaction MTU, Compact1122's prebuilt `U384` verification tables currently exceed Solana SBF's `256 KiB` heap cap; streaming account-backed SBF verification is tracked in `qsag`.

For off-chain process-isolated non-possession Solana signing (closed `DcborTreeAut` action schema, pinned pool allowlists, spending/velocity/drawdown caps, and audit-before-effect), see the companion [`keygate`](https://github.com/emberian/keygate) repository (`keygate-solana-policy` + `keygate-broker::solana_vault`).

---

## 5. Companion Reference Documents

- [docs/DARK_FBA_GUIDE.md](DARK_FBA_GUIDE.md) — Complete `FBA1` Dark FBA protocol, Farkas LP duality, and custodian clearing guide.
- [docs/SECURITY_MODEL.md](SECURITY_MODEL.md) — End-to-end threat model, `IND-CPA^D` / verify-before-decrypt, `1,072 B` `ErasureReceipt`, and `AUDIT-1..6`.
- [docs/CU_BENCHMARKS.md](CU_BENCHMARKS.md) — Measured Solana SBF CU & SOL/USD fee breakdowns for `dreggference-program`.
- [docs/FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md) — Lean 4 (`v4.36.0`) mechanized theorems & cryptanalytic audit findings.
- [docs/DEVNET_PREVIEW.md](DEVNET_PREVIEW.md) & [docs/LOCALNET_E2E.md](LOCALNET_E2E.md) — `dreggference-node` runbook & measured localnet E2E results.
- [docs/VALIDATOR_SMOKE.md](VALIDATOR_SMOKE.md) — 3-program `solana-test-validator` deployment & live RPC smoke verification log.

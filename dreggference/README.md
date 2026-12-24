# dreggference

Dreggference supports encrypted projection queries and independently verified Ternary Bonsai token generation. Nothing here runs publicly: the Devnet and Sepolia demonstrations were [wound down](../docs/notes/sepolia-winddown-2026-12-22.md) on 2026-12-22, and the commands below run on a local validator. The public network is Solana², whose wallet and node have their own [guide](../docs/guide/README.md).

| What you buy | What the worker sees | When payment can move |
| --- | --- | --- |
| [Encrypted matrix query](../docs/notes/inference-protocol-paths.md) | Masked activations and public weights | The direct client checks the signed answer, sketch and decryption. Packed mode may advance credit at connection. |
| [Encrypted 2B continuation on a local auction lease](../docs/notes/compute-log.md) | Public model and encrypted trunk queries. The client keeps the prompt and vocabulary head local. | The private_purchase example releases one cumulative Pool5 tick per 24 checked projections. Test identities and a local ledger. |
| [Verified token](../docs/notes/paid-inference-cli.md) | The prompt and generation history | Lair accepts whole-pass replay before authorizing each cumulative Pool5 tick. The native command currently runs both roles locally. |
| [Local multi-provider exercise](../docs/notes/funded-inference.md) | Authorized prompt and continuation | Separate processes earn ticks on two leases funded by auction change. The ledger and identities are fixtures. |

### Encrypted projection architecture

- **1 edge-sovereign client** runs all $O(d)$ nonlinearities locally in plaintext (`RMSNorm`, causal depthwise `conv1d + SiLU`, reciprocal-free `ChunkBufClear(W=32)` Gated DeltaNet with Decayed Error Feedback, partial NeoX RoPE + GQA KV cache, SwiGLU MLP activations, and optional `blk.64` MTP fusion/drafting) and masks every `PTQ1_0` linear projection under ephemeral 58-bit `StreamReinsPIRe` keys.
- **1 untrusted commodity GPU worker** (plus optional warm standbys under `GrieflessStreamWorkerPool` failover) holds public `PTQ1_0` weights and uses a signing identity. The client retains its decryption keys, KV cache and SSM state. It evaluates the linear projections over masked activations and returns compact `b*`-only responses plus signed receipts.
- **Verification and recourse.** The client verifies the sketch before decrypting a compact response and retires a failed sketch. Signed receipts bind the query and answer commitments. A rejected answer needs independent diagnosis. A bonded Dispute58 case also requires a matching deployment, challenge window, matrix opening and client authorization. The packed evidence export alone does not supply the court's Ed25519 authorization. See the [evidence path](../docs/notes/inference-protocol-paths.md).
- **Post-quantum payment:** the client pays per tick with `108 B` `PayWord` preimages (`DTIK0001`, single-block `Keccak-256`, no per-tick signatures), and the worker settles them on chain against a `DRGTAB01` escrow with no Ed25519 voucher: the program re-walks the hash chain with the native `sol_keccak256` syscall.

## Architecture

| Component | Path | Footprint / Model | Role |
|---|---|---|---|
| `dreggference-program` | `crates/dreggference-program/` | `#![no_std]`, `0 B` heap, Pinocchio `0.12.0` (opcodes `0..=6` and `14..=29`) | Token-2022 `$DREGG` operator bonds, single-PDA `ModelRecord` / `ModelManifest` (`1..=512` matrices) + `DISPUTE_WINNING_TILE` admissibility court, `OPEN_BOND_DISPUTE` / `SETTLE_BOND_SLASH` bond-direct slashing through a CPI into `Dispute58` (`opcodes 14..=16`), `DRGPOOL2` anonymous Merkle pools, on-chain `Ed448` operator identity + computational-fault / equivocation slashing (`opcodes 22..=25`), and `DRGTAB01` post-quantum `Tab` escrows in SOL, Token-2022 `$DREGG`, or SPL, including their anonymous-pool opening (`opcodes 19`, `26..=29`). |
| `dreggference-col-dispute` | `crates/dreggference-col-dispute/` | `#![no_std]`, `0 B` heap, Pinocchio `0.12.0` (SBPFv3) | 58-bit `Dispute58` fraud court for `StreamReinsPIRe-PTQ1` (adjudicating both Case B `Y = B_in * W mod Q_STREAM` up to `K = 17,408..32,640`, `N <= 248,320`, and Case A `b* - Y = <h_{j*}, ksk_b> mod Q_STREAM` in `4–5` legacy txs `<= 1,213 B <= 1,232 B` MTU with `0` staging buffers). |
| `dreggference-wire` | `crates/dreggference-wire/` | `#![no_std]` | Account layouts (`DRGMODL2`, `DRGTAB01`, `DRGPOOL2`, `Ed448Job`), the pure `DRGTAB01` claim / two-phase expiry state machine over the shared `dregg-tab` `PayWord` core (`DTIK0001` / `DVCH0001`, single-block Keccak-256), signed `StreamReceipt` and bond-direct dispute codecs, `ModelManifest` Merkle codecs, payout conservation, and zero-alloc `PTQ1_0` rank checks over `dsig-field` and `hfhss-wire`. |
| `dreggference-sdk` | `crates/dreggference-sdk/` | Rust | PDA derivation, instruction builders (`Dispute58` bond-direct disputes, `DRGTAB01`, `DRGPOOL2`, `Ed448` slashing), and LiteSVM SBF E2E suite (including single-PDA 401-matrix `ModelManifest` disputes and on-chain Ed448 fraud slashing). |
| `dreggference-node` | `crates/dreggference-node/` | Rust CLI | Unified confidential Ternary Bonsai 2.5 GGUF runner (`bonsai-infer`, `bonsai-reference`), streaming `PTQ1_0` GGUF v3 importer (`import-gguf`), persistent `DRGBIN01` + HTTP/1.1 `Keep-Alive` worker/client (`serve`, `query`, `export-sketch`), escrow commands (`register-node-id`, `open-tab`, `claim-tab`, `expire-tab`), `PqTabPayer` / `PqTabWorker` `DRGTAB01` sessions (`channel.rs`), `GrieflessStreamWorkerPool` standby failover (`stream_failover.rs`), `Dispute58` challenger/defense bridge (`stream_dispute.rs`), crash-persistent Ed448 anti-equivocation journal (`worker_ed448.rs`), and `panzk-passkey` delegation (`passkey.rs`). |
| `lean/Dreggference/` | `lean/` | Lean 4 | Kernel-checked proofs of fee/slash conservation, advancing-slot challenge locks, a reputation weight that is capped in the bond and in clean epochs (the program stores it and `status` prints it; nothing decides by it yet), the `DRGTAB01` escrow (chain binding, deposit conservation, claim window, forgery reduction), single-PDA `ModelManifest` binding via constructive collision extractors, `Dispute58` arithmetic soundness, and Ed448 slashing bounds. |

## Ternary Bonsai 2.5 (`2B` & `27B` + `blk.64` MTP) Confidential Inference Protocol

### 1. Streaming GGUF v3 Import & Per-Column `PTQ1_0` Scales (`gguf_import.rs`)

`dreggference-node import-gguf` streams native `PTQ1_0` projection tensors (`26` bytes base-3 packed trits + `f16` group scale per `128`-weight block) directly from a GGUF v3 checkpoint without loading the full model into RAM, parses `prism.hadamard.*` rotation metadata (`v1` `H_1024` on `27B` and `v2` `H_512` on `2B`, both with explicit per-width signs and `inverse_weight_names`; `gdn_v_grouped` on `27B`), and transcodes each matrix into `128 x 128` column-tile `.ptq1` files plus `import.json`.

Real Bonsai `PTQ1_0` projection tensors span up to `8,880x` dynamic range across output columns on `27B`, while group scales inside any single column `j` remain tightly clustered (median `1.12x` ratio). `gguf_import.rs` therefore normalizes every output column independently rather than per tensor:

- **`ColMaxNorm7`** (`i8` `[0..=127]`, `.ptq1` / court-compatible default): `col_scale[j] = s_{max,j} / 127`, `m_{g,j} = round((s_{g,j} / s_{max,j}) * 127)`. Zero groups emit zero trits with `q = 1` so `trit * q == 0` while preserving court admissibility `1 <= q <= 127`.
- **`ColMaxNorm8`** (`u8` `[0..=255]`): `col_scale[j] = s_{max,j} / 255`.
- **`ColSharedExp`** (`M in 11..=14`, lossless `u16`): shared per-column power-of-two exponent; at `M = 14`, every `f16` group scale within 4 octaves (`16x`) of `s_{max,j}` has zero rounding error.

Post-Hadamard activations are quantized via exact per-token symmetric `absmax` (`B_act = 10` or `8`, zero sigma-clamping) and split into constant public balanced-radix `i8` limbs (limb count depends solely on public layer parameters, never on secret activation norms). Passing `--compute-court-roots` also computes the 2-level `Dispute58` `(w_mat_root, h_mat_root)` commitments per matrix.

### 2. Confidential Execution & Standby Failover (`bonsai_engine.rs`, `stream_failover.rs`)

Supported architectures:
- **Ternary-Bonsai-2-2B**: `24` layers (`18 GDN + 6 GQA`), `d = 2048`, `I = 6144`, `H_512` explicit-sign Hadamard, partial NeoX RoPE (`64 @ 1e7`), tied `token_embd.weight` (`248,320` vocab).
- **Ternary-Bonsai-2.5-27B**: `64` layers (`48 GDN + 16 GQA`), `d = 5120`, `I = 17,408`, `H_1024` explicit-sign Hadamard, GDN with `16` key heads and `48` value heads (value heads tiled over key heads; `ssm_out` grouped by key head, `prism.hadamard.gdn_v_grouped`), partial NeoX RoPE (`64 @ 1e7`), untied `output.weight` (`248,320` vocab). The released `Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf` counts its MTP block in `block_count = 65` (`nextn_predict_layers = 1`) and stores `blk.64` and `blk.64.nextn.*` in `Q4_0`; only `PTQ1_0` projections are served, so that head is not loaded and `--mtp` refuses the file. The `blk.64` MTP conveyor is exercised on synthetic `PTQ1_0` heads only.

Both `bonsai-infer` and `serve`/`query` default to **`Everyday80`** (`--security 80`) with **`Standard128`** (`--security 128`) opt-in over the 58-bit Proth prime `Q_STREAM = 288,230,373,735,792,641`:

| Profile | Ring & Noise Parameters | Estimated Core-SVP Security | `KskUpload` / Row (58-bit packed) |
|---|---|---|---|
| **`Everyday80`** (default, `--security 80`) | `n = 2048`, `q_bits = 58`, `z_bits = 8`, `ell = 8`, `CBD(512)` error, `CBD(8)` secret | `96.3`-bit classical / `84.2`-bit quantum (`>= 83` after the ring-isometry hybrid shave) | `116.0 KiB` |
| **`Standard128`** (`--security 128`) | `n = 4096`, `q_bits = 58`, `z_bits = 8`, `ell = 8`, `CBD(256)` error, `CBD(8)` secret | `242.3`-bit classical / `212.7`-bit quantum | `232.0 KiB` |

Over the network, `TcpDarkPouwWorkerBackend` speaks the binary `DPW1` TCP protocol (`MSG_HELLO`, `MSG_REGISTER`, `MSG_SESSION`, `MSG_STREAM_QUERY_AUTH`, `MSG_STREAM_QUERY`, `MSG_OPEN_Y_COL`, `MSG_RECEIPT_INFO`) to an untrusted GPU `dark-pouw-worker`:

- **Mandatory Ed448 identity pinning:** `bonsai-infer` fails closed unless given `--worker HOST:PORT` and a pinned 57-byte Ed448 `--worker-pubkey HEX114` (or `DPW_WORKER_PUBKEY`); local CPU development requires passing `--in-process-dev` explicitly.
- **Pre-decrypt verification (`DirectStreamSketch`):** Every `b*` response is checked against the client's secret `Z_{Q_STREAM}` probes before any secret-key read (`sk_reads == 0` on tamper); a sketch retires immediately on its first failure so a worker never obtains a decryption oracle.
- **Griefless standby failover (`GrieflessBonsaiBackend` / `stream_failover.rs`):** Passing repeatable `--standby-worker HOST:PORT --standby-worker-pubkey HEX114` pairs enables deadline/hedged failover across warm standbys. Every attempt uses an independent ephemeral `StreamSession` (`(s, e)` is never reused across workers). If a worker stalls, rejects, or fails its pre-decrypt check, the next live worker finishes the token while `judge()` localizes any bad column asynchronously and appends `SlashEvidence` to the `PendingSlashOutbox`.

### 3. `Dispute58` Bond Court, Ed448 Slashing, & Post-Quantum `Tab` Payment (`stream_dispute.rs`, `worker_ed448.rs`, `channel.rs`)

- **`Dispute58` (`crates/dreggference-col-dispute/`, `stream_dispute.rs`):** Adjudicates 58-bit `StreamReinsPIRe-PTQ1` projections directly against the operator's `$DREGG` bond via `OPEN_BOND_DISPUTE` -> `Dispute58` CPI -> `SETTLE_BOND_SLASH` (with the default `slash_bps`, half of the bond is slashed: a tenth of that goes to the challenger and nine tenths to the treasury, so that a worker who disputes itself from a second wallet still loses `90%`; the other half of the bond stays with the convicted operator) as well as standalone 1-tx signed `OP_OPEN_DISPUTE` openings (`Ed25519SigVerify` precompile). Supports Case B (`Y = B_in * W mod Q_STREAM`) and Case A (`b* - Y = <h_{j*}, ksk_b> mod Q_STREAM`) via 2-round `(Coarse, Fine)` bisection in `4–5` legacy Solana transactions (`<= 1,213 B <= 1,232 B` MTU, `0` staging buffers).
- **Off-chain Ed448 frames & on-chain Ed448 slashing (`worker_ed448.rs`, `dreggference-program` opcodes `22..=25`):** Clients sign `291 B` Ed448 `DRGCHN/QAUTH/v1` query authorizations (`WorkerQueryAuth`) and workers return `371 B` Ed448 `DRGCHN/SRCPT/v1` receipts (`WorkerStreamReceipt`) paired with `CorruptStreamColumn` `FraudStatement` commitments backed by a crash-persistent `DRGWSG01` anti-equivocation journal (`serve --ed448-key FILE --ed448-journal FILE`). Conflicting receipts for the same `(channel, seq)` yield a self-proving on-chain Ed448 equivocation slash; computational faults verify in chunked `< 1.4M CU/tx` Solana transactions.
- **Post-quantum `Tab` payment (`tab_voucher.rs`, `tab_escrow.rs`, `pq_tab.rs`, `opcodes 26..=29`):** `OPEN_PQ_TAB` funds a `DRGTAB01` escrow PDA `[b"pqtab", payer, nonce]` with `max_ticks * unit_price` lamports and commits `(allowance_id, pay_root, max_ticks, unit_price, expiry_slot, claim_grace_slots, payer_pq_root, worker_ed448_id)`; the worker must hold an active `$DREGG` bond and a proof-of-possession-verified `Ed448` identity whose `operator_id` is `worker_ed448_id`. The escrow address is the `tab_id`, and `chain_id = SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)` keeps one chain from being replayed against another escrow or worker. Tick `k` reveals `H^{max_ticks - k}(pay_seed)` with `H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x)`, byte-identical to `sol_keccak256` (`85 + 52 CU` per step by syscall pricing, so a `4,096`-step checkpoint is about `0.6M CU`; not yet measured in LiteSVM). `CLAIM_PQ_TAB_TICKS` is permissionless and always pays the committed worker: it checks `H^{delta}(preimage) == last_preimage` with `delta <= 4,096`, so each checkpoint hashes only the steps since the previous one. Expiry is two-phase and neutral: `INITIATE_TAB_EXPIRY` only after `expiry_slot + claim_grace_slots`, `FINALIZE_TAB_EXPIRY` only `150` slots after that public initiation, and claims still land while expiring, so a payer cannot reclaim the deposit ahead of a worker holding a valid tick.
- **3-tier thin clients (`serve`, `query`):** `query` runs 58-bit `StreamReinsPIRe` (`b*`-only downlink) over persistent `DRGBIN01` TCP or HTTP/1.1 `Keep-Alive`, across three client tiers:
  - `--client-tier laptop --weights weights.ptq1`: local read-only POSIX `mmap` + local sketch derivation.
  - `--client-tier mobile --dsketch model.dsketch [--spec-batch]`: `0 B` raw trunk weights (indexed `DRGSKT04` direct entry) + optional local `EdgeSovereignHead` & `SpecBatcher`.
  - `--client-tier browser --dsketch model.dsketch`: `0 B` raw weights (`DRGSKT04`) and pre-decrypt verification; a rejected response is slashed through `Dispute58` evidence (`stream_dispute.rs`).
- **Payment & fees:** every query is paid through a `DRGTAB01` `PayWord` escrow: one `108 B` `DTIK0001` tick per unit, no signature per tick, settled by permissionless `CLAIM_PQ_TAB_TICKS` checkpoints of at most `4096` `sol_keccak256` steps. `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) escrows take `0%` protocol fee (`100%` operator payout net of model royalty, optional bond auto-compounding); SOL and other SPL escrows split `85%` worker / `15%` treasury. Unclaimed funds return to the payer by a two-phase expiry. An escrow can also be opened unlinkably from a `DRGPOOL2` pool under `panzk-passkey` `DRGDEL02` proofs (`passkey.rs`).

## Measured vs. Modeled Performance & Scope Limits

To keep claims strictly grounded:

### Measured

- **Bonsai 2 2B parity (`bonsai_engine.rs`):** On real `Ternary-Bonsai-2-2B-PTQ1_0.gguf` (`24` layers, `H_512`) with prompt `"The capital of France is"` (`[760, 6511, 314, 9338, 369]`), both `ClearFp32Backend` and full 24-layer 58-bit `Everyday80` `StreamReinsPIRe` (`ColMaxNorm7`, `absmax B_act = 10`, `ChunkBufClear(W = 32)`) match independent stock `llama.cpp` greedy decoding across 4 steps (`" Paris.\nThe"` = `[11751, 13, 198, 760]`), achieving `>= 9/10` top-10 overlap and `> 0.9999` full-vocab logit cosine vs FP32.
- **LiteSVM SBF `Dispute58` + `Ed448` slashing (`svm_dispute58`, `svm_e2e`):** Compiled SBPFv3 `dreggference_col_dispute.so` executes every `Dispute58` round under `50,000 CU` (well below Solana's `200,000 CU` default) and every transaction `<= 1,213 B <= 1,232 B` legacy MTU; on-chain `Ed448` identity registration and fraud slashing execute within `< 1.4M CU/tx` (`<= 1,121,179 CU/tx` measured in `svm_e2e`).
- **Solana Devnet (earlier deployment, closed):** The finalized Devnet transaction table below records a `ModelManifest` and a 2-tx `$DREGG` `DRGCHN01` channel lifecycle (`28,284` + `42,264 CU`) from a build that still carried the retired 40-bit `PTJ1` court, which this tree no longer contains.

- **Live Vulkan packed GPU run paid from a `DRGTAB01` escrow (`bonsai-infer --packed-gpu 8 --tab-session`):** client and `llama-dark-pouw-worker` on one host over loopback (AMD Ryzen AI 9 HX PRO 370, Radeon 890M, RADV `STRIX1`, Vulkan `1.4.335`), `Everyday80`, `R = 8`, `act_bits = 10`, local `lm_head`, prompt `"The capital of France is"`. Every number below is from that run; none is a projection to other hardware.
  - **2B tokens:** `[11751, 13, 198, 760]`, identical to `bonsai-reference`; `384` packed queries, `384` Ed448 receipts verified, `0` rejected.
  - **2B time:** `404.4 s/token` (decode passes `386.1 / 408.7 / 418.3 s`; the 5-row prompt pass took `333.5 s`). The worker's per-session mask packing is `404.3 s/token` of it and the GPU scan `4.7 s/token`; in a verbose pass the packer ran `2,232` GPU blocks at `143.5 ms` each (`320.4 s` of `358.6 s`). Weight registration took a further `364-374 s` per connection in this run.
  - **Reproducing registration costs today.** The [worker](../dark-pouw/dark-pouw-worker.cpp) now retains packed weights across connections within one model process. `--packed-cache-mb` budgets idle host and device copies (default `4096` MiB). Cache keys include the tensor name, dimensions, scale mode and bit width. Session masks and staged keys stay connection-local. Time registration twice with fresh clients on the same worker, repeat with `--packed-cache-mb 0`, and report registration separately from per-session mask packing. Restarting the worker clears this cache. The historical run above gives no warm reconnect timing.
  - **2B wire:** `96` packed queries per pass, `17.23 MB` up (`17.11 MB` queries + `0.12 MB` key-switch key) and `33.14 MB` down, the same for a 5-row and a 1-row pass.
  - **Plaintext on the same host:** `bonsai-reference` `0.040 s/token` (2B) and `0.391 s/token` (27B) on CPU; `llama.cpp` Vulkan `46.2 tok/s` (2B) and `5.5 tok/s` (27B). The encrypted 2B pass is therefore about `10,100x` slower than the FP32 reference and about `18,700x` slower than `llama.cpp` on the same GPU: on this integrated GPU the protocol is nowhere near a `100x` slowdown.
  - **Payment:** the session file recorded each of the `384` releases before its `DTIK0001` tick was sent; the printed `DVCH0001` voucher passed `TabEscrow::claim` locally. A second run against a restarted worker re-presented the `384` released ticks on attach (`resynced_ticks = 384`) and continued to tick `480`.
  - **Settlement on a local validator (`solana-test-validator`, Agave `4.0.2`, both SBF programs built from this tree):** `register-node-id` `5,228,602 CU` over its transactions, `OPEN_PQ_TAB` (SOL) `30,660 CU`, and `claim-tab --voucher` settled all `384` ticks in one `CLAIM_PQ_TAB_TICKS` checkpoint for `123,616 CU`: `384,000` lamports gross, `326,400` to the worker and `57,600` to the treasury.

### Modeled / Operational Limits

- **Client local nonlinearities (`< 15 ms/tok` target):** Client-side `RMSNorm`, `conv1d + SiLU`, `ChunkBufClear(W = 32)` GDN, RoPE, and SwiGLU scale as $O(d)$ per layer in plaintext and are modeled at `< 15 ms/tok` on laptop/mobile CPUs; actual wall-clock latency depends on device CPU and whether `lm_head` (`248,320` vocab) is run locally or streamed (`--stream-lm-head`).
- **CPU `--in-process-dev` vs. GPU worker:** `--in-process-dev` runs `StreamReinsPIRe` server-side matrix scans and NTT pre-staging on CPU and is intended solely for local development and parity verification, not interactive serving latency. Production confidential throughput requires pointing `bonsai-infer --worker HOST:PORT --worker-pubkey HEX114` at an external GPU `dark-pouw-worker`.
- **Devnet status:** Neither program is on Devnet now. The addresses below were an earlier deployment with the retired `PTJ1` court, and both programs are closed. The current tree has only the 58-bit `Dispute58` court (`K` any multiple of `128` up to `32,640`, on-chain and in `register-model`) and the `DRGTAB01` escrow; neither has been deployed there. `DRGTAB01` compute units are measured on a local validator only (above), not in LiteSVM.
- **Scope boundaries:** Model weights are public to workers and watchers (confidentiality protects user prompts and activations, not proprietary weights); request timing and batch sizes remain visible at the network layer unless fronted by padding or an anonymizing transport; `RpcChainClient` strictly refuses Solana Mainnet-Beta.

## Earlier Solana Devnet Deployment (Closed; It Had the Retired `PTJ1` Court, SBPFv3)

Finalized Devnet transactions (`4.5.0-rc.1`, `cargo-build-sbf --arch v3`) verifying a 2-layer `ModelManifest`, a 2-tx `$DREGG` `DRGCHN01` channel (`0%` treasury cut, `100%` rent refunded), and a live `PTJ1` 1-trit cheat slash (`50/50` `12,500 / 12,500 $DREGG`):

| Component / Finalized Devnet Tx | Address / Signature | Slot | Live CU | Notes |
|---|---|---:|---:|---|
| **`dreggference-program`** | [`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`](https://explorer.solana.com/address/Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En?cluster=devnet) | `528957379` | — | `149,624 B` SBPFv3 · `0 B` heap · `0.3857 SOL` reclaimable rent |
| **`dreggference-col-dispute`** (`PTJ1`) | [`CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`](https://explorer.solana.com/address/CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4?cluster=devnet) | `528953984` | — | `41,824 B` SBPFv3 · `0 B` heap · `0.1081 SOL` reclaimable rent |
| `INIT_CONFIG` (`op 0`) | [`V28ikbsM...47v2MDJLHD`](https://explorer.solana.com/tx/V28ikbsMgR3DXr2UeSq9vqnFB3YEtFukonQHUPYznTbJLU6hF4rmK5uL3uqkvfmdFkv3HB3wpoJgx47v2MDJLHD?cluster=devnet) | `528954967` | `11,069` | Devnet Token-2022 `$DREGG` mint `79fnZC4k...3UQxb2RD` |
| `REGISTER_MODEL` 2-layer Manifest (`op 1`) | [`4ySFtULD...ada3BCUWyU`](https://explorer.solana.com/tx/4ySFtULDSaKW2ZypmjzMzmWoNMUV182QPmir68DvcgRMAcPTgLabB2w4pAGZzen7qxskTXUm5rMBrSada3BCUWyU?cluster=devnet) | `528955044` | `11,083` | `136 B` `DRGMODL2` (`num_layers=2`, `5120x128`) |
| `OPEN_CHANNEL` `$DREGG` (tx #1 of 2) | [`2P2pprxY...hiDZC6GsBy`](https://explorer.solana.com/tx/2P2pprxYRaevsZw9t4WtFVrwobTx1rdsF4QEcjmmMgb3CcTyUAJEk8Pfpkqw6hGEKsqZRGAYnaSocXhiDZC6GsBy?cluster=devnet) | `528955106` | `28,284` | Channel `8CHCyrqC...jeUHp1x` |
| `CHECKPOINT_OR_CLOSE` `$DREGG` (tx #2 of 2) | [`4zvLeyp8...kwGydSfqGwu`](https://explorer.solana.com/tx/4zvLeyp8tBNQCyGfmG9JkHN8m4vs5vzYJUBkqPxtjXwH1uxX6QSerY7E99fWNCBMR2p4pXPaTw1fWkwGydSfqGwu?cluster=devnet) | `528957891` | `42,264` | 3 `DRGBIN01` `b*`-only queries, `0%` cut, `100%` rent refunded |
| `DISPUTE_CHANNEL_PROJECTION` (`op 11`) | [`2bKMsdko...ZN1yT94BV6if`](https://explorer.solana.com/tx/2bKMsdkoeAE4AEEzwcss8ezuCGCpWT7bAYn3ptWvHJPck4JtKLS7LvfsfR2HX1RGmsfTGShDcDDsZN1yT94BV6if?cluster=devnet) | `528958002` | `28,789` | 2-layer `ModelManifest` proof + `WorkerAttest` + `PTJ1` CPI |
| `RESOLVE_CELL` `K=5120` (`PTJ1 op 4`) | [`3q8asgwv...UmfMnWUrcWDH`](https://explorer.solana.com/tx/3q8asgwvxPxsTRLQvbkkJLbBXZX1sdveDnHiMPfFez8A5KCprhzfsqNQTUn5eNMdCFNyzrcRAUJvUmfMnWUrcWDH?cluster=devnet) | `528958579` | **`132,110`** | Convicted 1-trit cheat (`col=17`, `336214635512 != 336214635511`) |
| `SLASH_FROM_CHANNEL_DISPUTE` (`op 12`) | [`5dsMRtDN...vAzwYQUY3u`](https://explorer.solana.com/tx/5dsMRtDNh9C7jvihCdpBY85tr9x9H262iWpqmDYRRgKhWWfYYccct7wqM6as3SZfpoDMmG5YQzJ6YYvAzwYQUY3u?cluster=devnet) | `528958588` | `32,145` | `50/50` slash (`12,500` watcher / `12,500` treasury `$DREGG`) |
| `CLOSE` (`PTC1` + `PTJ1`) & `FORCE_CLOSE` | [`5PRSd7pC...ngqFWXDpWq4`](https://explorer.solana.com/tx/5PRSd7pC29VLECsuhjGPucU7bwJXVzTjY6PaYK2QMz8cLiuF9p9yitNu9QLHdoMU3bUyENXtbG1KkngqFWXDpWq4?cluster=devnet) / [`3dZgLSyV...b4W5B2guf5Y`](https://explorer.solana.com/tx/3dZgLSyVztGHSaGT5LcgELjoWPDXfKGg7ik4Wxs6aag1KCX1ZiHfHwaEa7ek5v5sAfgwvw6rPqLbFb4W5B2guf5Y?cluster=devnet) | `528958614` / `528958652` | `12,882` | `100%` court, buffer, and adversarial channel rent reclaimed |

## Quickstart & CLI Commands

### Build & Test

```bash
# 1. Build both zero-alloc Solana SBF programs and the verifier that they call (SBPFv3 for Devnet 4.5+ / LiteSVM)
(cd ../dsig-v2/crates/dsig-solana-sbf && cargo-build-sbf --arch v3 -- --locked)
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-col-dispute/Cargo.toml --sbf-out-dir target/deploy

# 2. Run wire invariants, Dispute58 & program LiteSVM E2E, and node end-to-end tests
cargo test --release -p dreggference-wire --features std
DREGG_COL_DISPUTE_SO=$PWD/target/deploy/dreggference_col_dispute.so \
  cargo test --release --manifest-path crates/dreggference-col-dispute/Cargo.toml --test svm_dispute58
cargo test --release -p dreggference-sdk --test svm_e2e
cargo test --release -p dreggference-node --test total_system
cargo test --release -p dreggference-node --test http_tab_e2e
```

### Confidential Ternary Bonsai 2.5 Inference (`bonsai-infer` / `bonsai-reference`)

Use the [local funded exercise](../docs/notes/compute-log.md) to run the pinned encrypted continuation with buyer and worker recovery. The commands below use the independent native DPW1 path. Supply your own GGUF, client Ed448 signing key and authenticated worker identities. Verify the model file separately. An Ed448 key and ML-DSA-44 key hash identify the worker, not the GGUF. For a tab, confirm both pins belong to its payee. A direct `--mldsa44-pin` bypasses the on-chain operator lookup.

The paid example requires a funded `open-tab` session and local slot source. The worker may request advance credit at attachment. Later charges accrue per accepted packed query, even when the token fails. Keep vouchers private. See the [native checks](../docs/notes/compute-cli.md).

```bash
# Confidential inference against a pinned remote GPU dark-pouw-worker (with optional warm standby + Dispute58 receipts)
dreggference-node bonsai-infer \
  --gguf Ternary-Bonsai-2.5-27B-PTQ1_0.gguf \
  --worker 127.0.0.1:9100 --worker-pubkey "$WORKER_ED448_HEX114" --mldsa44-pin "$WORKER_MLDSA44_HASH" \
  --standby-worker 127.0.0.1:9101 --standby-worker-pubkey "$STANDBY_ED448_HEX114" \
  --standby-mldsa44-pin "$STANDBY_MLDSA44_HASH" \
  --dispute-keypair client_ed448.key --channel "$CHANNEL_HEX64" --dispute-evidence-out evidence.json \
  --security 80 --chunk-w 32 --act-bits 10 --max-new 16

# One pinned Vulkan / Metal llama-dark-pouw-worker, R = 8 rows per packed query, paid from the DRGTAB01
# escrow. Save the cumulative voucher for claim-tab --voucher.
dreggference-node bonsai-infer \
  --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --worker 127.0.0.1:9100 --worker-pubkey "$WORKER_ED448_HEX114" --mldsa44-pin "$WORKER_MLDSA44_HASH" \
  --dispute-keypair client_ed448.key --packed-gpu 8 --local-cpu-lm-head \
  --security 80 --chunk-w 8 --act-bits 10 --verifiable-token --tokens 760,6511,314,9338,369 \
  --dsketch-cache bonsai2b.dsketch --tab-session tab.session --tab-voucher-out tab.voucher --max-new 2

# Local CPU development & exact FP32 parity check (requires explicit --in-process-dev)
dreggference-node bonsai-infer --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf --in-process-dev --max-new 4 --verify-fp32
dreggference-node bonsai-reference --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf --max-new 4
```

### Streaming GGUF Import, Zero-Weight Sketches, & `DRGBIN01` Worker

```bash
# Transcode PTQ1_0 projections from GGUF v3 into per-column .ptq1 tiles + import.json (+ Dispute58 court roots)
dreggference-node import-gguf --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf --out-dir bonsai2b --layers 0..4 --compute-court-roots
dreggference-node export-sketch --import-dir bonsai2b --model-id 2 --security 80 --out model.dsketch

# Prebuild the separate packed cache for --packed-gpu 8 --local-cpu-lm-head
dreggference-node build-dsketch --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf --security everyday80 --packed-rows 8 --out bonsai2b.dsketch

# Run a bonded worker (DRGBIN01 + HTTP/1.1 Keep-Alive). Its receipts carry the ML-DSA-44 key of the
# Ed448 identity `register-node-id --keypair worker.json` put on chain: a paid worker needs both flags
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> serve \
  --listen 127.0.0.1:8080 --weights weights.ptq1 --keypair worker.json --security 80 \
  --derive-operator-keys --ed448-journal worker_ed448.journal

# Zero-weight Tier M (Mobile) or Tier P (Browser) DRGBIN01 b*-only query
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> query \
  --worker http://127.0.0.1:8080 \
  --tab-session tab.session --keypair user.json \
  --client-tier mobile --spec-batch \
  --dsketch model.dsketch --input activations.i8
```

## Documentation

- [docs/CHANNELS.md](docs/CHANNELS.md) — the `DRGTAB01` `PayWord` escrow: account layout, funding kinds, claim checkpoints and split, two-phase expiry, and the anonymous-pool opening.
- [docs/SECURITY_MODEL.md](docs/SECURITY_MODEL.md) — Post-quantum masking, direct-sketch verify-before-decrypt (`ePrint 2026/3039`), indexed zero-weight `DRGSKT04` caches, and `PTQ1_0` admissibility.
- [docs/CU_BENCHMARKS.md](docs/CU_BENCHMARKS.md) — Measured LiteSVM compute units, those of the closed Devnet build, and wire sizes.
- [docs/VALIDATOR_SMOKE.md](docs/VALIDATOR_SMOKE.md) — Localnet validator deployment and live `DRGBIN01` + `--dsketch` cheat-slashing walkthrough.
- [lean/Dreggference](lean/Dreggference) — the Lean. `scripts/lean_tree_map.sh dreggference/lean/Dreggference` lists its files by the first line of each header.
- [docs/index.html](docs/index.html) — Static browser explorer backed by compiled Rust `hfhss_wire.wasm`.

Licensed under AGPL-3.0-or-later.

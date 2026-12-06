# dreggference

Post-quantum confidential AI inference on Solana with zero trusted setup, zero custodian committees, single-PDA multi-matrix LLM manifests, persistent binary wire framing, and two-transaction payment channels.

A client masks each quantized linear projection (`Z_q` `54`-bit `StreamReinsPIRe-PTQ1` default, or `Z_{Q5}` `TCH1`), streams queries to an untrusted GPU worker over persistent multiplexed binary `DRGBIN01` TCP connections (or HTTP/1.1 `Keep-Alive`), pre-stages session Galois keys (`ksk`) off the critical path, receives compact **`b*`-only** responses (`1,112 B` downlink on `128` cols, `0 B` of `Y_q5`/`Z_wrap` on the happy path), verifies every reply strictly before decrypting or signing payment, and settles thousands of prompts in two Solana transactions. Forged `StreamReinsPIRe` responses are rejected pre-decrypt with `0` secret-key reads, `0` payment signed, and immediate sketch retirement; forged `TCH1` (`Z_{Q5}`) entries trigger `/evidence/row` challenge fallback and resolve on-chain in a single `132k–443k CU` column check (`PTJ1`) across all four Bonsai widths (`K in {5120, 6144, 10240, 17408}`) under **one `ModelRecord` PDA** (`ModelManifest`), slashing the worker's `$DREGG` bond `50/50` between the watcher and protocol treasury without revealing plaintext prompts.

## Architecture

| Component | Path | Footprint | Role |
|---|---|---|---|
| `dreggference-program` | `crates/dreggference-program/` | `149,624 B` (SBPFv3), `0 B` heap | Pinocchio `0.12.0` SBF program (`14` opcodes): `$DREGG` Token-2022 operator bonds, single-PDA `ModelRecord` / `ModelManifest` (`1..=512` matrices, `<= 9`-sibling `288 B` SHA-256 proofs) + admissibility court, and `DRGCHN01` payment channels. |
| `dreggference-col-dispute` | `crates/dreggference-col-dispute/` | `41,824 B` (SBPFv3), `0 B` heap | Multi-width `PTJ1` / `PTC1` single-column fraud court (`K in {5120, 6144, 10240, 17408}`, `N <= 248,320`, `132,110 CU` live on Devnet at `K = 5120`, `443,275 CU` at `K = 17408`). |
| `dreggference-wire` | `crates/dreggference-wire/` | `#![no_std]` | Account layouts (`136 B` `DRGMODL2`), `ModelManifest` Merkle codecs, channel state/MMR/512-layer codecs, payout conservation, and zero-alloc `PTQ1_0` rank checks over `dsig-field` and `hfhss-wire`. |
| `dreggference-sdk` | `crates/dreggference-sdk/` | Rust | PDA derivation, instruction builders, and LiteSVM SBF E2E suite (including single-PDA 401-matrix `ModelManifest` slashing at `K = 5120` & `K = 17408`). |
| `dreggference-node` | `crates/dreggference-node/` | Rust CLI | Persistent `DRGBIN01` + HTTP/1.1 `Keep-Alive` GPU worker (`serve`), `export-sketch` (`DRGSKT02`), 3-tier thin client (`query --client-tier laptop\|mobile\|browser`), zero-leakage bounty watcher (`watcher`), `keygate` Unix-socket signer (`TAG_SIGN_CHANNEL_STATE = 4`), `BatchAttest` sampled audits, and the multi-vendor shard quorum. |
| `lean/Dreggference/` | `lean/` | Lean 4 | Formal proofs of fee/slash conservation, advancing-slot challenge locks, Sybil-capped reputation weight, channel monotonicity, single-PDA `ModelManifest` binding via explicit constructive collision extractors (`Everyday80` & `Standard128`), multi-width `PTJ1` bounds, the post-commit audit incentive theorem, and multi-vendor shard-quorum secrecy. |

## Audit and Shard Quorum

**Post-commit probabilistic audit (`audit.rs`, `BatchAttest`).** On the fast path a worker signs a `BatchAttest` per batch, `DRGCHN/BATTEST/v1 || channel || batch_seq || matrix_idx || cohort_b_root || cohort_y_root` (`125 B` signed, `172 B` on the `DRGBIN01` wire as `OP_BATCH_ATTEST`), instead of the client checking rows synchronously. The roots are the `prompt_root` and `response_root` of the projection later disputed. After `K` batches, an external beacon (a VRF output or a finalized block hash that did not exist at commit time) is hashed with the commitments into a seed, and step `i` is opened iff `H(seed, channel, batch_seq, matrix_idx, i) mod 10000 < audit_rate_bps`. At `100 bps` one step in a hundred is opened. An opened row is checked with the existing `ColumnWatcher::convict`; a mismatch yields the `DISPUTE_CHANNEL_PROJECTION` arguments and the usual `50%` bond slash. `OP_AUDIT_OPEN` carries the sampled row list; openings reuse the `/evidence/row` path. `lean/Dreggference/AuditIncentives.lean` proves the exact sampling rate, a detection probability of at least `audit_rate_bps / 10000` for any `k >= 1` falsified steps, and strict deterrence when `audit_rate_bps * slash > 10000 * step_fee * k`, with `slash` taken from the deployed rule (`slashBps = 5000` of the bond at risk). The model slashes once per statement and requires the condition at the largest batch size, so a worker cannot gain by falsifying many steps in one statement.

**Multi-vendor attested shard quorum (`enclave_quorum.rs`, `tee_quote.rs`).** The `StreamReinsPIRe` secret `s` is Shamir-shared at degree `t` over `N` shards running in `AMD SEV-SNP`, `Intel TDX` and `AWS Nitro` enclaves, shard `i` holding `s(alpha_i)` at `alpha_i = i + 1` over `F_Q` (`Q_STREAM` is prime). A shard holds no model weights; every operation it runs (the encryption mask `a s`, the correction `A1 s + A2 tau_{-1}(s)`, the Freivalds sketch images of Shamir-shared probes) is linear, so the replies form an exact degree-`t` Reed-Solomon codeword. `QuorumConfig { threshold_t, total_n, max_byzantine_e, max_per_vendor, max_per_silicon }` requires `N >= t + 1 + 2e` and `e >= 1`: a round goes to every live shard and returns at the fastest `t + 1 + 2e` Ed25519-signed replies, so `N - (t + 1 + 2e)` dead or hung shards cost nothing; one random `SCRAPE` dual codeword screens every coefficient, and a coefficient that fails is Berlekamp-Welch decoded, correcting up to `e` liars in the same round with no retry. Each liar is dropped and convicted by a `ShardBlameReceipt` a third party can check: its signature (the key is bound into its vendor evidence) over the Merkle root of its reply, `t + 1 + e` agreeing signed witnesses, and the signed dealing check that rules out a dealer framing a shard with a bad share. Every reply is blinded by a degree-`t` sharing of a mask only the client can remove (each dealing carries `64e` pad scalars), so the at most `e` receipts of a session open uniform values, not the user's correction or plaintext. Any `t` shards see nothing of `s`; a failure domain `(vendor, operator)` holds at most `max_per_vendor <= t` shards, and a whole silicon vendor is survivable only when `max_per_silicon <= t`, which with three vendors means `N <= 3t`. The GPU worker holds no key material. The client accepts a shard only if its quote verifies under the pinned vendor root, its measurement is on the governance allowlist and the nonce is the session's, and proceeds only with `t + 1 + 2e` such shards and `min_distinct_vendors` vendors. `EnclaveQuorum.lean` proves the pinning rules and, for an additive split, that one intact share hides the secret; `retarget` is the threshold form of its `reshare`, and the lattice assumption on the GPU worker's view is a stated hypothesis. A shard's quote is its ephemeral key plus the vendor's native evidence, verified in `tee_quote.rs`: an AWS Nitro `COSE_Sign1` (`ES384`) document whose `certificate` chains through `cabundle` to the pinned AWS Nitro root (`PCR0` is the measurement, `user_data` the bound data); an SEV-SNP `ATTESTATION_REPORT` (version 2 to 5, debug guests refused) signed by a `VCEK` that chains `ASK` then `ARK` (RSA-PSS-SHA384 for the AMD roots); or a TDX v4 quote whose P-256 attestation key is certified by a QE report signed by the PCK leaf, chained to the pinned Intel SGX root (`MRTD` is the measurement, debug TDs refused). The evidence's report data must be `nonce || SHA-256(domain || shard key)`, which binds the session nonce and the shard's channel keys to the measured enclave. Shard ring products use a negacyclic NTT directly over `Z_Q` (`ntt_q.rs`; `Q = 1 mod 16384`). Roots are pinned per client as DER certificates (`TrustAnchors`); the embedded production roots are AWS Nitro root G1, the AMD Milan/Genoa/Turin ARKs and the Intel SGX root CA. TCB level and revocation collateral are not evaluated.

**Shard daemons (`quorum_net.rs`, `shard-serve`).** Each shard is a TCP daemon with no weights. The client sends every shard a fresh session nonce and receives vendor-native evidence over `nonce || SHA-256(domain || hash of the three keys)`. Every shard is contacted in parallel and answers with its X25519, ML-KEM-768 and Ed25519 keys. The client verifies all of the evidence through `tee_quote.rs` against its pinned `TrustAnchors`, the measurement allowlist and the vendor floor before it sends anything else to any shard, leaves out shards that are silent or refused, then opens a channel to each remaining shard under the hybrid X25519 + ML-KEM-768 exchange bound to the quoted key hash, sealed with ChaCha20-Poly1305 (`libcrux`). Each shard has a FIFO worker, so a slow shard stays in order without holding up a round. The client deals the shares, runs the signed dealing check, and after the direct check on a `b*` passes, decodes the correction from the fastest signed replies. The client draws `s` itself, since it needs it to encrypt and to build the key-switch upload; no shard holds `s`, the worker sees neither `s` nor any share, and the client runs no secret-key decryption. A shard takes its evidence from an `EvidenceSource`; the one in this crate, `--evidence-pki DIR`, holds a certificate chain (`root.der`, `int.der`, `leaf.der`, `leaf_key.pkcs8`) and the leaf signs the vendor's native structure over the requested report data. That is a software PKI: the client's verifier is the real one, but the daemon has no enclave-side adapter yet (Nitro NSM, `/dev/sev-guest`, `/dev/tdx_guest`), so a `--pin-anchor` that names a `--evidence-pki` root pins software, which is what the tests do.

## Confidential Text Chat (`chat-export`, `chat-serve`, `chat-query`)

The worker holds the `6`-bit quantized projections of `SmolLM2-135M-Instruct` as `120` integer matrices (`QKV`, `O`, `GateUp`, `Down` per layer) under one manifest root. The client directory written by `chat-export` holds the tokenizer, embeddings, norms and a signed `DRGSKI01` sketch bundle (about `19 MB`), and no projection weight. Each matrix query is verified against the client's private probes, then paid with one co-signed `127`-byte `DRGCHN/STATE/v1` voucher, then decrypted, locally or through the shard quorum. The voucher signer is a keypair file or a `keygate` socket; with `--passkey-bundle` the signing key is a `pk_chan` delegated by a `panzk` `DRGDEL01` zero-knowledge passkey proof, and a worker started with `--passkey-commitment` serves only such keys.

```bash
dreggference-node chat-export --model-dir SmolLM2-135M-Instruct --out-dir client --sign-keypair owner.json
dreggference-node --program-id <PROGRAM> chat-serve --listen 127.0.0.1:8090 \
  --model-dir SmolLM2-135M-Instruct --keypair worker.json
dreggference-node shard-serve --listen 127.0.0.1:9001 --vendor snp --evidence-pki snp.pki   # and tdx, nitro
dreggference-node chat-query --worker 127.0.0.1:8090 --client-dir client --pin-signer <OWNER_PK> \
  --channel <CHANNEL_PDA> --keypair user.json --prompt "What is the capital of France?" --max-new 8 \
  --shard snp=127.0.0.1:9001 --shard tdx=127.0.0.1:9002 --shard nitro=127.0.0.1:9003 \
  --pin-anchor snp=snp-root.der --pin-anchor tdx=tdx-root.der --pin-anchor nitro=nitro-root.der \
  --allow-binary <SHA384>
```

`cargo test --release -p dreggference-node --test total_system` runs both paths over real processes on Bonsai tiles and on a two-layer synthetic Llama, the shards presenting SEV-SNP, TDX and Nitro evidence under synthetic PKIs the test pins; with `$DRGNODE_SMOLLM_DIR` and `--ignored` it runs SmolLM2 and requires the generated tokens to equal the in-process clear reference (`chat-reference`). The `quorum_net` unit tests connect to in-process shards and check that evidence from an unpinned root, over a stale nonce or with a wrong measurement is refused before a single byte past `HELLO` reaches any shard, and run `(t = 4, N = 13, e = 3)` over loopback TCP with two hung and three lying shards: exact plaintext, no round waits for a hung shard, and every liar convicted by a receipt that verifies from the vendor roots alone.

Limits:

- It is slow: the worker runs the `StreamReinsPIRe` packing on CPU for every (session, matrix) pair, so a short prompt takes minutes on a 32-core machine, and a short chat moves tens of megabytes each way.
- These are general `int8` matrices, not `PTQ1_0` tiles. A rejected answer is unpaid and the signed receipt commits the worker to `y_root`, but the on-chain `PTJ1` court does not judge them.
- The worker does not read the channel account before it prestages or answers, and prestaging is spent before any payment.
- The tests use a software ES256 authenticator for the passkey proof, a protocol test double for `keygate`, and three shard processes on one host.

## Cryptographic Modes, Wire Protocol & Thin-Client Spectrum

Both modes default to **`Everyday80`** (`--security 80`, `>= 80`-bit post-quantum Core-SVP) with **`Standard128`** opt-in (`--security 128`):

- **Zero-Custodian Hintless (`--mode stream`, default):** `StreamReinsPIRe-PTQ1` (`Everyday80`: `n = 2048`, `q ~ 2^54`, `z = 2^14`, `ell = 4`, `54.0 KiB` 54-bit packed KSK upload; `Standard128`: `n = 4096`, `108.0 KiB` upload).
  - **Persistent `DRGBIN01` Binary Framing (`--transport bin`, default):** Pooled `TCP_NODELAY` connection reused across all 256–401 layer calls of a session (`0` Base64 bloat, bounded worker pool; HTTP/1.1 `Keep-Alive` JSON and `POST /bin` `application/octet-stream` remain supported).
  - **Wavefront `ksk` Pre-Staging & `b*`-Only Happy Path:** Pre-staging `ksk` starts background `H' * vec(ksk)` off the critical path; online queries execute the plain integer GEMM `Y = B_in * W mod q` plus a vector add and return **only `b*` + `y_root` + `WorkerAttest` (`0 B` of `Y`)**, verified pre-decrypt by the one-shot `DirectStreamSketch` (`b* = B_in W + H' ksk_b`, retired on its first failure). The signed receipt commits the worker to `y_root`; flat `PTJ1` (`Y_q5`) queries keep their `/evidence/row` and on-chain slashing path.
- **Reusable Thin-Client Hint (`--mode tch1`):** `TCH1` split-pad masking (`Everyday80`: `D = 1536` for `Q5` / `D = 1216` for `Q4`; `Standard128`: `D = 2560`).

### 3-Tier Thin-Client Spectrum (`--client-tier`)

| Tier | Flag | Client Weight Storage | Capabilities |
|---|---|---|---|
| **Tier L (Laptop)** | `--client-tier laptop --weights weights.ptq1` | Local read-only POSIX `mmap` | Derives verification sketches locally (`0` external bundle required) + local `ColumnWatcher` fallback. |
| **Tier M (Mobile)** | `--client-tier mobile --sketch model.sketch [--spec-batch]` | **`0 B` raw trunk weights** (`DRGSKT02` bundle) | Persistent `DRGBIN01` `b*`-only streaming + optional local `EdgeSovereignHead` & constant-shape `SpecBatcher` (`T = 8`). |
| **Tier P (Browser / Phone)** | `--client-tier browser --sketch model.sketch --watcher <URL>` | **`0 B` raw weights** (`DRGSKT02` bundle) | Direct-sketch pre-decrypt verification; a failed check signs no payment, reads no `sk`, and retires the sketch (the worker-signed `y_root` is the audit commitment). |

Channels settling in `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) charge `0%` protocol fee (`100%` GPU worker payout, auto-compounding into the operator's bond vault when enabled); channels settling in SOL or other SPL tokens split `85%` worker / `15%` treasury.

## Live Solana Devnet Deployment (`BPFLoaderUpgradeab1e`, SBPFv3)

Both zero-alloc programs are deployed live on Solana Devnet (`4.5.0-rc.1`, `cargo-build-sbf --arch v3`) as standard upgradeable programs and verified end-to-end with a 2-layer `ModelManifest` (`num_layers = 2`), a 2-tx `$DREGG` `DRGCHN01` channel (`100%` worker payout / `0%` treasury cut, `100%` channel + escrow rent refunded), and a live `PTJ1` 1-trit cheat slash (`50/50` `12,500 / 12,500 $DREGG`, all temporary buffers/caches/cases/channels closed):

| Component / Finalized Devnet Tx | Address / Signature | Slot | Live CU | Notes |
|---|---|---:|---:|---|
| **`dreggference-program`** | [`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`](https://explorer.solana.com/address/Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En?cluster=devnet) | `528957379` | — | `149,624 B` SBPFv3 · `0 B` heap · `0.3857 SOL` reclaimable rent |
| **`dreggference-col-dispute`** | [`CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`](https://explorer.solana.com/address/CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4?cluster=devnet) | `528953984` | — | `41,824 B` SBPFv3 · `0 B` heap · `0.1081 SOL` reclaimable rent |
| `INIT_CONFIG` (`op 0`) | [`V28ikbsM...47v2MDJLHD`](https://explorer.solana.com/tx/V28ikbsMgR3DXr2UeSq9vqnFB3YEtFukonQHUPYznTbJLU6hF4rmK5uL3uqkvfmdFkv3HB3wpoJgx47v2MDJLHD?cluster=devnet) | `528954967` | `11,069` | Devnet Token-2022 `$DREGG` mint `79fnZC4k...3UQxb2RD` |
| `REGISTER_MODEL` 2-layer Manifest (`op 1`) | [`4ySFtULD...ada3BCUWyU`](https://explorer.solana.com/tx/4ySFtULDSaKW2ZypmjzMzmWoNMUV182QPmir68DvcgRMAcPTgLabB2w4pAGZzen7qxskTXUm5rMBrSada3BCUWyU?cluster=devnet) | `528955044` | `11,083` | `136 B` `DRGMODL2` (`num_layers=2`, `5120x128`) |
| `OPEN_CHANNEL` `$DREGG` (tx #1 of 2) | [`2P2pprxY...hiDZC6GsBy`](https://explorer.solana.com/tx/2P2pprxYRaevsZw9t4WtFVrwobTx1rdsF4QEcjmmMgb3CcTyUAJEk8Pfpkqw6hGEKsqZRGAYnaSocXhiDZC6GsBy?cluster=devnet) | `528955106` | `28,284` | Channel `8CHCyrqC...jeUHp1x` |
| `CHECKPOINT_OR_CLOSE` `$DREGG` (tx #2 of 2) | [`4zvLeyp8...kwGydSfqGwu`](https://explorer.solana.com/tx/4zvLeyp8tBNQCyGfmG9JkHN8m4vs5vzYJUBkqPxtjXwH1uxX6QSerY7E99fWNCBMR2p4pXPaTw1fWkwGydSfqGwu?cluster=devnet) | `528957891` | `42,264` | 3 `DRGBIN01` `b*`-only queries (`14,036 B`), `0%` cut, `100%` rent refunded |
| `DISPUTE_CHANNEL_PROJECTION` (`op 11`) | [`2bKMsdko...ZN1yT94BV6if`](https://explorer.solana.com/tx/2bKMsdkoeAE4AEEzwcss8ezuCGCpWT7bAYn3ptWvHJPck4JtKLS7LvfsfR2HX1RGmsfTGShDcDDsZN1yT94BV6if?cluster=devnet) | `528958002` | `28,789` | 2-layer `ModelManifest` proof + `WorkerAttest` + `PTJ1` CPI |
| `RESOLVE_CELL` `K=5120` (`PTJ1 op 4`) | [`3q8asgwv...UmfMnWUrcWDH`](https://explorer.solana.com/tx/3q8asgwvxPxsTRLQvbkkJLbBXZX1sdveDnHiMPfFez8A5KCprhzfsqNQTUn5eNMdCFNyzrcRAUJvUmfMnWUrcWDH?cluster=devnet) | `528958579` | **`132,110`** | Convicted 1-trit cheat (`col=17`, `336214635512 != 336214635511`) |
| `SLASH_FROM_CHANNEL_DISPUTE` (`op 12`) | [`5dsMRtDN...vAzwYQUY3u`](https://explorer.solana.com/tx/5dsMRtDNh9C7jvihCdpBY85tr9x9H262iWpqmDYRRgKhWWfYYccct7wqM6as3SZfpoDMmG5YQzJ6YYvAzwYQUY3u?cluster=devnet) | `528958588` | `32,145` | `50/50` slash (`12,500` watcher / `12,500` treasury `$DREGG`) |
| `CLOSE` (`PTC1` + `PTJ1`) & `FORCE_CLOSE` | [`5PRSd7pC...ngqFWXDpWq4`](https://explorer.solana.com/tx/5PRSd7pC29VLECsuhjGPucU7bwJXVzTjY6PaYK2QMz8cLiuF9p9yitNu9QLHdoMU3bUyENXtbG1KkngqFWXDpWq4?cluster=devnet) / [`3dZgLSyV...b4W5B2guf5Y`](https://explorer.solana.com/tx/3dZgLSyVztGHSaGT5LcgELjoWPDXfKGg7ik4Wxs6aag1KCX1ZiHfHwaEa7ek5v5sAfgwvw6rPqLbFb4W5B2guf5Y?cluster=devnet) | `528958614` / `528958652` | `12,882` | `100%` court, buffer, and adversarial channel rent reclaimed |

## Quickstart

```bash
# 1. Build both zero-alloc Solana SBF programs (SBPFv3 for Devnet 4.5+ / LiteSVM)
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-col-dispute/Cargo.toml --sbf-out-dir target/deploy

# 2. Run wire invariants, LiteSVM SBF E2E (incl. 401-matrix ModelManifest), and DRGBIN01/3-tier E2E
cargo test --release -p dreggference-wire --features std
cargo test --release -p dreggference-sdk --test svm_e2e
cargo test --release -p dreggference-node --test http_channel_e2e

# 3. Boot a local solana-test-validator, export model.sketch, settle a 2-tx $DREGG channel (Tier M),
#    verify Tier P StreamReinsPIRe cheat rejection (0 sk reads), and slash a live 1-trit cheat 50/50 via PTJ1
./scripts/localnet_validator_smoke.sh

# 4. Run the full live Solana Devnet E2E smoke (against freshly deployed Devnet programs; Mainnet blocked)
DEPLOYER_KEYPAIR=/path/to/devnet-keypair.json \
CORE_PROGRAM_ID=<DEVNET_CORE_ID> COURT_PROGRAM_ID=<DEVNET_COURT_ID> \
./scripts/devnet_smoke.sh
```

## Node CLI Commands

```bash
# Export a signed zero-weight DRGSKT02 verification bundle (single matrix or multi-matrix manifest)
dreggference-node export-sketch --weights weights.ptq1 --dim-k 5120 --dim-n 128 \
  --model-id 1 --security 80 --sign-keypair registrar.json --out model.sketch

# Transcode the PTQ1_0 projections of a GGUF v3 model (any K that is a multiple of 128) into .ptq1 tiles
# plus import.json, then export one sketch over all of them. Layer scales are requantized to 7-bit
# integers with one real step per matrix, recorded in import.json.
dreggference-node import-gguf --gguf Ternary-Bonsai-2-2B-PTQ1_0.gguf --out-dir bonsai2b --layers 0..4
dreggference-node export-sketch --import-dir bonsai2b --model-id 2 --security 80 --out bonsai2b.sketch

Importer limits: the model stores its projections Hadamard-rotated, so a client has to rotate its
activations the same way, and the importer does not do that. The on-chain `PTJ1` court keeps its four
widths (`K in {5120, 6144, 10240, 17408}`), so an imported matrix at any other `K` (Bonsai-2B has
`2048` and `1536`) can be served and verified off chain but not disputed on chain yet. The requantized
scales carry the per-matrix relative error recorded in `import.json`.

# Start a bonded GPU worker (DRGBIN01 + HTTP/1.1 Keep-Alive, wavefront ksk pre-staging)
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> serve \
  --listen 127.0.0.1:8080 --weights weights.ptq1 --keypair worker.json --security 80

# Start a zero-leakage Bounty Watcher
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> watcher \
  --listen 127.0.0.1:8081 --weights weights.ptq1 --keypair watcher.json \
  --col-dispute-program <COURT_PROGRAM>

# Tier M (Mobile) or Tier P (Browser) zero-weight DRGBIN01 b*-only streaming query
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> query \
  --worker http://127.0.0.1:8080 --watcher http://127.0.0.1:8081 \
  --channel <CHANNEL_PDA> --keypair user.json \
  --client-tier mobile --transport bin --spec-batch \
  --sketch model.sketch --input activations.i8
```

## Documentation

- [docs/CHANNELS.md](docs/CHANNELS.md) — `DRGCHN01` state machine, single-PDA `ModelManifest` (`1..=512` matrices), `keygate` `TAG_SIGN_CHANNEL_STATE = 4` wire format, MMR/512-layer disputes, and rent recycling.
- [docs/SECURITY_MODEL.md](docs/SECURITY_MODEL.md) — Post-quantum masking, direct-sketch verify-before-decrypt (`ePrint 2026/3039`), zero-weight `DRGSKT02` bundles, zero-leakage watching, and `PTQ1_0` admissibility.
- [docs/CU_BENCHMARKS.md](docs/CU_BENCHMARKS.md) — Compiled SBF sizes, SHA-256 digests, and measured LiteSVM / localnet compute units (including single-PDA 401-matrix `ModelManifest` disputes at `K = 5120` & `K = 17408`).
- [docs/VALIDATOR_SMOKE.md](docs/VALIDATOR_SMOKE.md) — Localnet validator deployment and live `DRGBIN01` + `--sketch` cheat-slashing walkthrough.
- [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md) — Lean 4 module inventory and verified invariants.
- [docs/index.html](docs/index.html) — Static browser explorer backed by compiled Rust `hfhss_wire.wasm`.

Licensed under Apache-2.0 OR MIT.

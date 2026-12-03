# Security Model

## Post-Quantum Confidentiality (Zero Custodians, Zero Trusted Setup)

All user activations are masked locally over `Z_{Q5}` (`Q5 = 251 * 241 * 239 * 233 * 229 = 771,400,770,593`) before leaving the client. No custodian committee, threshold key ceremony, or pairing trusted setup is required.

| Mode | Default (`Everyday80`, `--security 80`) | Opt-in (`Standard128`, `--security 128`) |
|---|---|---|
| **StreamReinsPIRe-PTQ1** (`--mode stream`, default) | `n = 2048`, `q ~ 2^54`, `z = 2^14`, `ell = 4` (`54.0 KiB` 54-bit packed KSK upload, `85.6`-bit quantum Core-SVP) | `n = 4096`, `q ~ 2^54`, `z = 2^14`, `ell = 4` (`108.0 KiB` 54-bit packed KSK upload, `>= 128`-bit quantum Core-SVP) |
| **Thin-Client Hint `TCH1`** (`--mode tch1`) | `D = 1536` (`Q5`) / `D = 1216` (`Q4`); dimensions `< 1216` rejected unless `--allow-insecure-test-dim` | `D = 2560` (`Q5` / `Q4`) |

Every inference request uses a fresh ephemeral secret `S` / one-time mask pad, so masked wire rows `B` are indistinguishable from uniform under LWE/RLWE assumptions.

## Verify-Before-Decrypt (`ePrint 2026/3039` Immunity) on `b*`-Only Compact Downlink

Selective-failure attacks on RLWE-based private inference exploit clients that decrypt untrusted server outputs before checking algebraic correctness, turning acceptance/rejection into a secret-key oracle.

`dreggference-node` enforces strict **verify-before-decrypt** and **verify-before-sign** even on the **`b*` stream happy path (`0 B` of `Y` on the wire)**:

1. Ahead of layer execution, the client pre-stages its `54.0 KiB` (`Everyday80`) / `108.0 KiB` (`Standard128`) session `ksk` over persistent `DRGBIN01`; the worker runs `prestage_mask` (`H' * vec(ksk)`) off the critical path.
2. On the happy path, the worker scans `Y = B_in * W mod q` and returns only `b*` (54-bit packed), the Merkle `y_root` of `Y`, and `WorkerAttest`; `response_root` of the signed receipt is that `y_root`.
3. Before touching `sk` or signing payment, the client verifies `WorkerAttest`, `prompt_root`, `y_root`, `mask_digest`, and **`DirectStreamSketch::verify_row`**: `tau` secret field probes `rho_t` check `<rho_t, b*> = <u_t, B_in> + <c_t, ksk_b>` over `Z_{Q_STREAM}` (a wrong `b*` passes a probe with probability `1/q`). The sketch retires on its first failure, so a miner gets one blind shot and no oracle. The pending query is move-consumed, so it decrypts at most once.
4. Only after every public check passes does the client read `sk` to recover `X * W` and sign the updated 127-byte `DRGCHN/STATE/v1` acknowledgement (locally or via `keygate`).
5. On any failure, `sk_reads` stays strictly `0`, zero payment is signed, and the sketch retires. The worker-signed receipt commits to `y_root`, so an auditor holding the weights can recompute it (`StreamSession::audit_y_root`). A stream query carries no `Y_q5`, so it produces no on-chain `PTJ1` evidence; flat `PTJ1` queries (`--mode tch1`) keep the `/evidence/row` challenge and Bounty Watcher slashing.

## 3-Tier Thin-Client Trust Model & Signed `DRGSKT02` Sketch Bundles

- **Tier L (`--client-tier laptop`):** Maps `--weights` read-only via POSIX `mmap` (zero heap copy) and derives verification sketches locally.
- **Tier M (`--client-tier mobile`):** Holds `0 B` of raw trunk weights; loads a signed `DRGSKT02` bundle (`export-sketch`, verified against Ed25519 publisher key, `manifest_root`, and `mask_digest`), optionally runs open-weight `EdgeSovereignHead` + constant-shape `SpecBatcher` (`T = 8`) locally.
- **Tier P (`--client-tier browser`):** Holds `0 B` of raw weights (`DRGSKT02` bundle only); runs direct-sketch pre-decrypt verification. A bundle sketch is private to its client and retires on its first failed check.

## Zero-Leakage Slashing & Single-PDA `ModelManifest` Binding via `PTJ1`

An independent watcher (`dreggference-node watcher`) receives only the masked row `B[t]`, masked output `Y[t]`, `WorkerAttest`, and (for multi-matrix LLMs) `ManifestProof` — never `X` or `sk`. Holding the public `PTQ1_0` model weights, the watcher recomputes `B[t] * W mod Q5`, locates the exact forged column `j*`, opens `DISPUTE_CHANNEL_PROJECTION` on Solana against the single `ModelRecord` PDA, streams the `K / 128` column tiles into `PTC1`, resolves cell `(t, j*)` in `dreggference-col-dispute` (`132.1k CU` at `K = 5120`, `443.3k CU` at `K = 17408`), and claims `50%` of the `50%` bond slash (`25%` of the worker's total bonded + unbonding `$DREGG`).

- **Cross-matrix substitution prevention:** For `ModelManifest` PDAs (`num_layers > 1`), `DISPUTE_CHANNEL_PROJECTION` enforces `aux_tag == SHA256("DRGMAN/AUX/v1" || matrix_idx)` on `Flat` receipts and `layer_index == matrix_idx` on `Layered` receipts, preventing challengers from disputing an honest matrix `i` receipt against a different matrix `j != i`.
- **Unbond non-evasion:** Opening a dispute increments `bond.active_challenges` and advances `withdraw_locked_until_slot`. `WITHDRAW_UNBOND` refuses withdrawal while `active_challenges > 0`, and `SLASH_FROM_CHANNEL_DISPUTE` draws from `bonded_amount + unbonding_amount`.
- **Single slash per statement:** `DRGCSL01` PDA `["chslash", channel, statement]` guarantees a worker is slashed at most once per `(channel, target_root, N, M, prompt_root, response_root, target_k)`.

## Model Admissibility (`DISPUTE_WINNING_TILE`)

To prevent malicious model registrars from committing structured low-rank tiles (such as stacked Walsh-Hadamard `H_128`), `dreggference-program` exposes permissionless `DISPUTE_WINNING_TILE` (`op 6`) for both single-matrix models and multi-matrix `ModelManifest` PDAs (`1..=512` matrices). Any caller can stage a `128 x 128` `PTQ1_0` block, its tile Merkle path (plus `<= 9`-sibling manifest path when `num_layers > 1`), and prove either:
- an off-diagonal `32 x 32` minor has rank `< 24` over `GF(p)` (`p in PRIMES18`), or
- the exact `16 x 1024` (or even/odd `16 x 512`) Kronecker unfolding has rank `< 12` over `GF(p)`.

If verified, `model.block_admissible_flag` is set to `0`, blocking all subsequent `OPEN_CHANNEL` instructions on that model or manifest PDA.

## Token-2022 Custody Safety

`INIT_CONFIG` validates the `$DREGG` mint account directly from Token-2022 state:
- rejects `freeze_authority != None`,
- verifies `decimals` matches `InitConfigArgs.dregg_decimals`, and
- rejects Token-2022 mint extensions that could interfere with bond custody (`PermanentDelegate`, `NonTransferable`, `TransferHook`, `DefaultAccountState`, `TransferFeeConfig`, `Pausable`, etc.).

## Scope Boundaries

- **Side-channel / traffic metadata:** Request timing and batch dimensions are visible to network observers unless fronted by padding or an anonymizing transport.
- **Weight secrecy:** Model weights committed under `ptq1_merkle_root` are public to workers and watchers; confidentiality protects user prompts and activations, not hidden weights.
- **Mainnet safety:** `RpcChainClient`, `scripts/localnet_validator_smoke.sh`, and `docs/app.js` refuse Solana Mainnet-Beta URLs and genesis hash `5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.

# Security Model

## Post-Quantum Confidentiality (Zero Custodians, Zero Trusted Setup)

All user activations are masked locally over `Z_{Q5}` (`Q5 = 251 * 241 * 239 * 233 * 229 = 771,400,770,593`) before leaving the client. No custodian committee, threshold key ceremony, or pairing trusted setup is required.

| Mode | Default (`Everyday80`, `--security 80`) | Opt-in (`Standard128`, `--security 128`) |
|---|---|---|
| **StreamReinsPIRe-PTQ1** (`--mode stream`, default) | `n = 2048`, `q ~ 2^54`, `z = 2^14`, `ell = 4` (`54.0 KiB` KSK upload, `20 MB` worker RAM, `85.6`-bit quantum Core-SVP) | `n = 4096`, `q ~ 2^54`, `z = 2^14`, `ell = 4` (`108.0 KiB` KSK upload, `40 MB` worker RAM, `>= 128`-bit quantum Core-SVP) |
| **Thin-Client Hint `TCH1`** (`--mode tch1`) | `D = 1536` (`Q5`) / `D = 1216` (`Q4`); dimensions `< 1216` rejected unless `--allow-insecure-test-dim` | `D = 2560` (`Q5` / `Q4`) |

Every inference request uses a fresh ephemeral secret `S` / one-time mask pad, so masked wire rows `B` are indistinguishable from uniform under LWE/RLWE assumptions.

## Verify-Before-Decrypt (`ePrint 2026/3039` Immunity)

Selective-failure attacks on RLWE-based private inference exploit clients that decrypt untrusted server outputs before checking algebraic correctness, turning acceptance/rejection into a secret-key oracle.

`dreggference-node` enforces strict **verify-before-decrypt** and **verify-before-sign**:

1. The worker returns masked output `Y_q5`, lift wrap quotients `Z_wrap`, and (in `stream` mode) packed RLWE mask `b*`, signed under `WorkerAttest`.
2. `StageSettledVerifier` runs dual `p61 x M61` Freivalds checks on `B * W = Y_q5 + Q5 * Z_wrap` (`< 0.2 ms`) using only public values `(B, Y_q5, Z_wrap)` and precommitted weight sketches.
3. In `stream` mode, `StreamReinsPireClient::verify_and_decrypt_zero_weight` also verifies the public-coin `StreamPackingSketch` (`3 x Z_q` probes) before touching `sk`.
4. Only after every public check passes does the client read `sk` to recover `X * W` and sign the updated 127-byte `DRGCHN/STATE/v1` acknowledgement (locally or via `keygate`).
5. On any failure, `sk_reads` stays `0`, zero payment is signed, and the client forwards public `Evidence` (`WorkerAttest`, `B[t]`, `Y[t]`) to an HTTP Bounty Watcher.

## Zero-Leakage Slashing via `PTJ1`

An independent watcher (`dreggference-node watcher`) receives only the masked row `B[t]`, masked output `Y[t]`, and `WorkerAttest` — never `X` or `sk`. Holding the public `PTQ1_0` model weights, the watcher recomputes `B[t] * W mod Q5`, locates the exact forged column `j*`, opens `DISPUTE_CHANNEL_PROJECTION` on Solana, streams the `K / 128` column tiles into `PTC1`, resolves cell `(t, j*)` in `dreggference-col-dispute` (`132.1k CU`), and claims `50%` of the `50%` bond slash (`25%` of the worker's total bonded + unbonding `$DREGG`).

- **Unbond non-evasion:** Opening a dispute increments `bond.active_challenges` and advances `withdraw_locked_until_slot`. `WITHDRAW_UNBOND` refuses withdrawal while `active_challenges > 0`, and `SLASH_FROM_CHANNEL_DISPUTE` draws from `bonded_amount + unbonding_amount`.
- **Single slash per statement:** `DRGSLSH1` PDA `["slashed", channel, statement]` guarantees a worker is slashed at most once per `(channel, weight_root, N, M, prompt_root, response_root, K)`.

## Model Admissibility (`DISPUTE_WINNING_TILE`)

To prevent malicious model registrars from committing structured low-rank tiles (such as stacked Walsh-Hadamard `H_128`), `dreggference-program` exposes permissionless `DISPUTE_WINNING_TILE` (`op 6`). Any caller can stage a `128 x 128` `PTQ1_0` block and Merkle path against `ModelRecord.ptq1_merkle_root` and prove either:
- an off-diagonal `32 x 32` minor has rank `< 24` over `GF(p)` (`p in PRIMES18`), or
- the exact `16 x 1024` (or even/odd `16 x 512`) Kronecker unfolding has rank `< 12` over `GF(p)`.

If verified, `model.block_admissible_flag` is set to `0`, blocking all subsequent `OPEN_CHANNEL` instructions on that model.

## Token-2022 Custody Safety

`INIT_CONFIG` validates the `$DREGG` mint account directly from Token-2022 state:
- rejects `freeze_authority != None`,
- verifies `decimals` matches `InitConfigArgs.dregg_decimals`, and
- rejects Token-2022 mint extensions that could interfere with bond custody (`PermanentDelegate`, `NonTransferable`, `TransferHook`, `DefaultAccountState`, `TransferFeeConfig`, `Pausable`, etc.).

## Scope Boundaries

- **Side-channel / traffic metadata:** Request timing and batch dimensions are visible to network observers unless fronted by padding or an anonymizing transport.
- **Weight secrecy:** Model weights committed under `ptq1_merkle_root` are public to workers and watchers; confidentiality protects user prompts and activations, not hidden weights.
- **Mainnet safety:** `RpcChainClient`, `scripts/localnet_validator_smoke.sh`, and `docs/app.js` refuse Solana Mainnet-Beta URLs and genesis hash `5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.

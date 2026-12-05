# `DRGCHN01` Inference Channels & Single-PDA `ModelManifest`

`DRGCHN01` moves interactive and batch confidential inference off L1 so a session of `10,000` prompts consumes **2 Solana transactions** (`OPEN_CHANNEL` + `CHECKPOINT_OR_CLOSE_CHANNEL`) and leaves zero permanent PDA rent behind after close.

## Single-PDA `ModelManifest` (`DRGMODL2`, `136 B`)

A full 64-layer 27B–70B LLM comprises `256–401` linear projection matrices across heterogeneous widths (`K in {5120, 6144, 10240, 17408}`). Instead of deploying 401 separate `ModelRecord` PDAs, `DRGMODL2` (`136 B`, PDA `["model", model_id_le]`) commits an entire LLM under **1 PDA** via `num_layers: u32`:

- **`num_layers == 1` (Single-Matrix Model):** `ptq1_merkle_root` is the `PTQ1_0` tile Merkle root of a single `dim_k x dim_n` matrix (`dim_k in COURT_WIDTHS`).
- **`num_layers in 2..=512` (Multi-Matrix `ModelManifest`):** `ptq1_merkle_root` is the binary SHA-256 Merkle root (exact canonical depth `ceil(log2(num_layers)) <= 9`, padded right with `[0u8; 32]`) over `ManifestEntry` leaves:
  - Leaf: `SHA256("DRGMAN/LEAF/v1" || matrix_idx_u32_le || dim_k_u32_le || dim_n_u32_le || matrix_ptq1_root[32])`
  - Node: `SHA256("DRGMAN/NODE/v1" || left[32] || right[32])`
  - `dim_k` and `dim_n` on `ModelRecord` may be `0` for heterogeneous multi-width models; each matrix's exact `(dim_k, dim_n, matrix_ptq1_root)` is proven on dispute in `<= 9` siblings (`<= 288 B`, `< 1,500 CU` of SHA-256).
  - **Cross-matrix substitution prevention:** When `num_layers > 1`, `DISPUTE_CHANNEL_PROJECTION` requires the worker-signed receipt to cryptographically bind `matrix_idx`:
    - `DisputedReceipt::Flat`: `aux_tag == SHA256("DRGMAN/AUX/v1" || matrix_idx_u32_le)`.
    - `DisputedReceipt::Layered` (depth `<= 9`, up to `512` projections per pass): `layer_index == matrix_idx`.
  - **Manifest admissibility deactivation (`DISPUTE_WINNING_TILE`, `op 6`):** Any inadmissible `128 x 128` tile committed in any matrix `matrix_idx` of a multi-matrix `ModelManifest` can be proven via its tile path + `<= 9`-sibling manifest path, setting `model.block_admissible_flag = 0` on the single PDA.

## Channel Account Layout (`216 B`)

Discriminator: `b"DRGCHN01"`. PDA seeds: `["channel", user, worker, nonce]` where `nonce = open_slot_le(8) || SHA256("DRGCHN/OWNER/v1" || owner)[..24]`.

| Field | Bytes | Description |
|---|---:|---|
| `disc` | 8 | `DRGCHN01` |
| `user` | 32 | Off-chain Ed25519 signing key (or `keygate` pubkey) |
| `worker` | 32 | Bonded GPU operator pubkey |
| `model_id` | 8 | Registered `ModelRecord` / `ModelManifest` ID (`block_admissible_flag == 1` at open) |
| `payment_mint` | 32 | `[0; 32]` for native SOL, `cfg.dregg_mint` for `$DREGG`, or SPL/Token-2022 mint |
| `deposit_cap` | 8 | Escrow ceiling (`cum_fee <= deposit_cap`) |
| `settled_seq` | 8 | Highest settled monotonic sequence number |
| `settled_cum_fee` | 8 | Cumulative fee already paid to the worker |
| `settled_mmr_root` | 32 | Latest settled `ReceiptMmr` root |
| `close_deadline_slot` | 8 | Deadline set by `FORCE_CLOSE_INIT` |
| `last_dispute_case` | 32 | Most recently opened `PTJ1` case account |
| `status` | 1 | `0 = Open`, `1 = Closing` |
| `bump`, `payment_decimals`, `escrow_bump`, padding | 7 | PDA bumps, mint decimals, and 4 zero-padded alignment bytes |

## 127-Byte Signed Channel State & `keygate` Wire Compatibility

Every prompt acknowledgement co-signs the canonical 127-byte message:

```text
b"DRGCHN/STATE/v1" (15 B)
  || channel_pda     (32 B)
  || seq             (8 B u64 LE)
  || cum_fee         (8 B u64 LE)
  || settled_mmr_root(32 B)
  || receipt_leaf    (32 B)
```

`dreggference-node query --keygate-sock <PATH>` signs this exact payload via `keygate`'s Unix-socket broker (`{"op":"channel-sign","action":"<base64(dCBOR)>"}`) with action array `[4, channel_id, seq, cum_fee, delta_fee, settled_mmr_root, receipt_leaf, settled_freivalds_ok]` (`TAG_SIGN_CHANNEL_STATE = 4`). The client refuses to call `keygate` unless pre-decrypt verification (`b*`-only Torus Freivalds or `StageSettledVerifier`) has already passed on the worker's response.

On-chain `CHECKPOINT_OR_CLOSE_CHANNEL` (`op 8`) and `FORCE_CLOSE_INIT` (`op 9`) require an immediately preceding `Ed25519SigVerify` precompile instruction covering both `(channel.user, msg)` and `(channel.worker, msg)` with RFC 8032 canonical scalar `s < L` and native `sol_curve_group_op` torsion-free point checks (`0 B` heap).

## Instructions (`op = 7..=13`)

| Op | Instruction | Purpose |
|---:|---|---|
| 7 | `OPEN_CHANNEL` | Escrows SOL or SPL/Token-2022 deposit; requires active operator bond and `model.block_admissible_flag == 1` (`1..=512`-matrix `ModelRecord`). |
| 8 | `CHECKPOINT_OR_CLOSE_CHANNEL` | Verifies 2-of-2 Ed25519 over the 127 B state, pays `delta = cum_fee - settled_cum_fee` (`100/0` in `$DREGG`, `85/15` in SOL/SPL), optionally closes channel + escrow and refunds 100% rent after `OPEN_WINDOW_SLOTS` (`150` slots). |
| 9 | `FORCE_CLOSE_INIT` | Starts unilateral close (`challenge_window_slots`) if either party stops responding. |
| 10 | `FORCE_CLOSE_FINALIZE` | Refunds remaining deposit and 100% rent to `owner` once `close_deadline_slot` and `OPEN_WINDOW_SLOTS` have elapsed. |
| 11 | `DISPUTE_CHANNEL_PROJECTION` | Opens a `PTJ1` case via PDA-signed CPI from either a live `WorkerAttest` or a `ReceiptMmr` inclusion proof (`<= 14` hashes for 10,000 prompts) and flat or up-to-512-layer `layer_root` receipt. When `model.num_layers > 1`, verifies the `<= 9`-sibling `ManifestProof`, binds `matrix_idx`, checks `court_width(dim_k)`, and CPIs into `PTJ1` with `(matrix_ptq1_root, dim_k)`. Locks the worker's bond (`active_challenges += 1`) and escrows `COLUMN_BOND_LAMPORTS` (`0.01 SOL`). |
| 12 | `SLASH_FROM_CHANNEL_DISPUTE` | After `PTJ1` resolves with verdict `3` (fraud), writes a permanent `DRGCSL01` marker (`["chslash", channel, statement]`), slashes `50%` of the worker's `bonded + unbonding` `$DREGG` (`50/50` challenger bounty / treasury), refunds the opener's `0.01 SOL`, and closes `DisputeRecord`. |
| 13 | `RELEASE_CHANNEL_DISPUTE` | Closes an expired (`deadline_slot`) or duplicate (`DRGCSL01` exists) `DisputeRecord`, decrements `active_challenges`, and compensates the worker on unproven timeouts. |

## Replay Prevention & Rent Recycling

- `OPEN_CHANNEL` only accepts a nonce whose embedded `open_slot` satisfies `slot - open_slot <= OPEN_WINDOW_SLOTS` (`150` slots).
- `close_channel` refuses deletion until `slot > open_slot + OPEN_WINDOW_SLOTS`. Once deleted, the same nonce can never be reopened (`deleted_nonce_cannot_reopen` in `lean/Dreggference/Channel.lean`), preventing replay of historical co-signed states while reclaiming 100% of channel and escrow rent.
- `dreggference-col-dispute` (`op 5`) rejects closing a `PTJ1` case while its linked `DisputeRecord` still has non-empty data, ensuring no party can destroy court evidence before slash or timeout release.

# Security Model

## Confidentiality of the Query

A client masks its activations under an ephemeral `StreamReinsPIRe` key over the 58-bit Proth prime `Q_STREAM = 288,230,373,735,792,641` before they leave the device. The worker holds only the public `PTQ1_0` weights and computes on masked rows. No custodian committee, threshold key ceremony, or pairing trusted setup is involved.

| Profile | Parameters (`StreamReinsPireProfile::params`) | Core-SVP estimate (`StreamReinsPireProfile::security`) | Key-switch upload per row |
|---|---|---|---|
| `Everyday80` (`--security 80`, default) | `n = 2048`, `q_bits = 58`, `z_bits = 8`, `ell = 8` | `96.3`-bit classical, `84.2`-bit quantum (`CBD(8)` secret; `>= 83` after the ring-isometry hybrid shave) | `118,784 B` (`116.0 KiB`) |
| `Standard128` (`--security 128`) | `n = 4096`, `q_bits = 58`, `z_bits = 8`, `ell = 8` | `242.3`-bit classical, `212.7`-bit quantum | `237,568 B` (`232.0 KiB`) |

The security figures are Core-SVP estimates computed in `hfhss/crates/dark-pouw/src/stream_reinspire.rs`; they are estimates under the RLWE assumption, not proofs.

## Verify Before Decrypt, Verify Before Pay

A client that decrypts an unverified response and then reacts to the plaintext gives the server a decryption oracle. The stream client checks every response before it reads its secret key and before it reveals a payment tick:

1. The client uploads its session key-switch material and its masked rows `B_in`.
2. The worker scans `Y = B_in * W mod Q_STREAM` and returns the packed `b*` of the live columns, the Merkle root `y_root` of `Y`, and a signed receipt. `Y` itself is not sent.
3. The client checks the mask digest and the relation `b* = B_in W + H' ksk_b` through its private `DirectStreamSketch` (`StreamReinsPireClient::verify_and_decrypt`). The pending query state is consumed by this call, so one query decrypts at most once, and the first failed relation retires the sketch.
4. Only after the check passes does the client read its secret key to recover `X * W`, and only then does it reveal the next `DTIK0001` PayWord tick for the answer.
5. On a failed check the client reads no secret key and reveals no tick. The worker's highest voucher does not advance, so the response earns nothing from the escrow.

## Thin-Client Tiers and `DRGSKT04` Direct Caches

- `--client-tier laptop`: maps `--weights` read-only and derives its verification sketch locally.
- `--client-tier mobile`: holds no trunk weights; loads direct entry `matrix.N` from a `DRGSKT04` file produced by `export-sketch` and may run the local `EdgeSovereignHead` and `SpecBatcher`.
- `--client-tier browser`: holds no weights; loads a direct `DRGSKT04` entry and runs the same pre-decrypt check.

Packed `bonsai-infer --dsketch` / `--dsketch-cache` files are built separately by `build-dsketch`; packed and direct entries have different kinds and are not interchangeable. The direct loader checks exact public-layer equality with the worker. Packed loading additionally checks every record against the GGUF weight digest and packed-layer geometry. Entry digests are local integrity checksums, not authentication; cache files contain private probes and must be protected as client secrets.

A sketch is private to its client and retires on its first failed check. Cache-backed rejection overwrites the entry in place so reload cannot resurrect it.

## Payment (`DRGTAB01`)

Payment is specified in [CHANNELS.md](CHANNELS.md). The security-relevant properties, each enforced in `crates/dreggference-wire/src/tab_escrow.rs` and `crates/dreggference-program/src/pq_tab.rs`:

- **No per-payment signature.** A tick is a `108 B` frame carrying a hash preimage. One PayWord step is one Keccak-256 block (24 rounds, pad `0x01`), the same function as Solana's `sol_keccak256` syscall, so the worker, the C++ GPU worker, and the on-chain program compute identical chains. Forging tick `k + 1` from tick `k` requires inverting that hash.
- **Domain separation.** `chain_id = SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)` is derived on chain. A chain made for one escrow, worker, or payer authority fails verification against any other.
- **The payer cannot overdraw.** The deposit `max_ticks * unit_price` is escrowed at open, and a claim is rejected for any `tick > max_ticks`.
- **The worker cannot be paid twice for a tick.** A claim requires `tick > settled_tick` and pays only `(tick - settled_tick) * unit_price`.
- **A claim always pays the committed parties.** `CLAIM_PQ_TAB_TICKS` needs no signature, and its payee accounts are fixed by the escrow (`worker`), the config (`builder_treasury`), and the model (`creator_royalty_pubkey`). A third party that learns a preimage can only cause the worker to be paid.
- **The payer cannot cut the claim window.** The refund requires `INITIATE_TAB_EXPIRY` strictly after `expiry_slot + claim_grace_slots` and `FINALIZE_TAB_EXPIRY` at least `150` slots after that initiation, with `claim_grace_slots >= 150` enforced at open. Claims land in both states.
- **Bounded on-chain work.** One claim verifies at most `4,096` steps and rejects a larger step before hashing.
- **A worker must be accountable before it can be paid.** `OPEN_PQ_TAB` requires an active `OperatorBond` at or above the slash penalty floor with no unbonding in progress, and a proof-of-possession-verified `OperatorNodeIdentity` whose `operator_id` is the committed `worker_ed448_id`.
- **Pool-funded opens bind their terms.** For `OPEN_ANON_POOL_TAB` the escrow nonce is `SHA256("DRGTAB/POOLNONCE/v1" || terms || refund_owner)`. The attested pool claim names the escrow address, which is a PDA of `(refund_owner, nonce)`, so a relayer cannot change `pay_root`, the worker, or any other term.

What the escrow does not provide: a client that receives a correct answer and then withholds the tick has taken one answer without paying for it. The worker's exposure is bounded by how many answers it serves ahead of the ticks it has verified.

## Slashing a False Answer

Slashing takes the worker's `$DREGG` bond and involves no payment account.

### `Dispute58` bond-direct dispute (opcodes `14..=16`)

Each answer comes with a `StreamReceipt` signed by the worker's `OperatorBond` owner key. It binds `(tab, worker, model_id, matrix_idx, m_rows, seq, issued_slot, query_root, ksk_root, y_root, b_star_root, fee)`. The client's query authorization (`qauth_message`, `135 B`) binds `(tab, seq, query_root, ksk_root, min_slot, fee)` under the client's key before the worker executes.

- `OPEN_BOND_DISPUTE` requires the preceding `Ed25519SigVerify` instruction to cover both the worker's signature over the receipt digest and the client's signature over the query authorization. It rejects a receipt whose `issued_slot` is below the client's `min_slot`, more than `10` slots in the future, or older than `challenge_window_slots`. The challenger may not be the worker, and the client key may not be the worker's key.
- For a model with one matrix the court is given the model's `w_mat_root` and dimensions. For a `ModelManifest` (`2..=512` matrices) the challenger supplies a manifest Merkle path for the receipt's `matrix_idx`, and the program checks it against the model's committed root, so a receipt for one matrix cannot be judged against another.
- The instruction creates a `DRGBDC01` record at `["bondcase", dispute58_pda]`, opens the case in the `dreggference-col-dispute` program by CPI, increments `bond.active_disputes`, and extends `withdraw_locked_until_slot` to the court deadline. `WITHDRAW_UNBOND` is refused while `active_disputes > 0`.
- `OPEN_PQ_TAB` and `OPEN_ANON_POOL_TAB` take the worker's bond writable. They refuse a worker with `unbonding_amount > 0` (`OperatorUnbonding`) and raise `withdraw_locked_until_slot` to `ProtocolConfig::tab_withdraw_lock_slot`: the escrow's last claim slot (`expiry_slot + claim_grace_slots + MIN_CLAIM_GRACE_SLOTS`, the last slot an honest worker serves it), plus the `10`-slot receipt skew, plus `min_required_unbond_slots(challenge_window_slots)`. A receipt served under the escrow therefore stays reachable by `INSTANT_SCAN_COLUMN_SLASH`, `OPEN_ED448_FRAUD_SLASH` and `OPEN_BOND_DISPUTE` (and its court case) for as long as any of them admits it, however late in the escrow the worker requested its unbond. Anyone may open an escrow to any worker, so `OpenPqTabArgs::validate` bounds the last claim slot to `MAX_TAB_HORIZON_SLOTS = 1,512,000` (`~7 d`) after the open; since no escrow opens while an unbond is pending, the longest a stranger can hold requested stake is that horizon plus the dispute span.
- The court adjudicates Case B (`Y = B_in * W mod Q_STREAM`) and Case A (`b* - Y = <h_j, ksk_b> mod Q_STREAM`) by a two-round `(Coarse, Fine)` bisection. Challenger and worker turns both use `4_320` slots (`ROUND_TIMEOUT_SLOTS = WORKER_ROUND_TIMEOUT_SLOTS`), so neither side can win by congesting the other's transactions for a shorter span. Three worker turns and four challenger turns give `MAX_CASE_SLOTS = 30_240`; the settlement cushion makes `COURT_WINDOW_SLOTS = 30_390`, and the protocol floor is `MIN_UNBOND_SLOTS = 50_790`.
- `SETTLE_BOND_SLASH` is accepted only when the court account shows a conviction for this record, worker, and receipt digest. It creates the permanent marker `["opslash", worker, receipt_digest]`, so one receipt is slashed at most once. Its body is a `TabPayerProof`: `PqTab` is `65 B` (`payer || nonce || bump`) and `PayChannel` is `98 B` (`owner || vault_nonce || vault_bump || channel_id || channel_bump`). The program derives the receipt's `tab` PDA from those seeds and pays the `SLASH_FINDER_BPS = 1_000` (`10%`) share only to that payer/owner's `$DREGG` account; the other `90%` goes to the configured builder treasury (`DEFAULT_SLASH_BPS = 5,000`). The challenger receives its `Dispute58` bond and rent back, not the finder share. An empty body pays no finder and sends the whole slash to the treasury: this is the only option for an unbilled `tab == 0` receipt, and a nonzero `tab` accepts it only after the payer-priority window (`record.deadline_slot` for the court path). `INSTANT_SCAN_COLUMN_SLASH` uses the same proof and split, with priority through `finder_priority_end`.
- `RELEASE_BOND_DISPUTE` closes the record and decrements `active_disputes` when the court exonerates the worker, or after the record deadline when the court state does not block release. It is refused while the worker is convicted or while it is the worker's turn in the court, so a worker cannot escape by stalling.

### Single-hop receipts for native-float inference (opcodes `49`, `50`)

An engine that serves `BF16` / `FP8` weights in ordinary floating point does not reproduce any integer reference, and its low bits depend on tile order and hardware. `SINGLE_HOP_COLUMN_SLASH` judges one output of one matrix product on the operand row the operator itself committed (`crates/dreggference-wire/src/hop_slash.rs`).

- An operator that is to be held to this signs a `HopReceipt` with its pinned `ML-DSA-44` key: `(tab, worker, model_id, layer_idx, rows, seq, issued_slot, fee, contract, x_in_root, y_out_root, mldsa44_pk_hash)`, bound to the program and cluster. The signature is proved on chain in a `LayerReceipt` job (`OPEN_MLDSA_LAYER_JOB`, then the shared `WRITE` / `STEP`).
- The challenger stages one operand row, one weight column and one output tile in its own evidence account (`INIT` / `WRITE_SCAN_EVIDENCE`). One transaction then authenticates them, computes the exact sum in integers, and either slashes or fails. No case is opened, `active_disputes` is not raised and no account of the operator is written on a failure, so a wrong challenge costs only its sender.
- The radius comes from the matrix's rounding contract, which is hashed into the matrix root the registry authority registered. A receipt that names another contract is not judged, and `HopReceipt::client_accepts` refuses it before payment. `Dsig.Infer.SingleHop.honest_gemm_not_convicted` proves that no schedule within the contract is convicted, for every order of the additions. That a deployed kernel meets its contract is an assumption about the kernel.
- The split and the once-only marker are those of `INSTANT_SCAN_COLUMN_SLASH`: `10%` to the payer the `TabPayerProof` opens, `90%` to the treasury. The operator's own key can be neither challenger nor finder; an operator that also paid for the answer from a second wallet recovers the tenth and loses the rest.

What it does not cover:

- **No engine of this repository signs such a receipt.** `dreggference-node`'s `receipt_pq::attest_layer_in` signs one and nothing calls it: the serving hook that commits an engine's operand rows and output tiles is not written. So no answer served today can be slashed this way; the instruction is run by its tests (`tests/hop_slash_litesvm.rs`), where honest operators keep their bond and others lose it.
- The check is of the product alone. That the operand row is what the previous block wrote, and the normalizations and activations between products, are not judged on chain. A product fed zeros checks out for every weight column (`tooth_zero_operand_trivialization`), so a sampler must charge a consumer for the block it reads.
- A row holding an infinity or a NaN cannot be judged. Clients should refuse it.
- The opening of the output tile comes from the operator. A client that is refused it has no conviction, only a reason not to pay; the `Dispute58` court, whose first round makes a worker open its cell, judges `StreamReceipt`s and not these.
- A conviction publishes the operand row, the weight column with its scale, and the output tile it opens.

### `Ed448` identity and fraud slashing (opcodes `22..=25`)

`REGISTER_OPERATOR_NODE_ID` creates the worker's `OperatorNodeIdentity` with `verified = 0` and a proof-of-possession job. An `Ed448` verification does not fit in one transaction's compute budget, so it runs as a resumable cursor advanced by permissionless `STEP_ED448_FRAUD_SLASH` transactions; `FINALIZE_ED448_FRAUD_SLASH` sets `verified = 1` for a completed proof of possession.

`OPEN_ED448_FRAUD_SLASH` starts a fraud job against a bonded operator for one of two purposes:

- **Computational fault:** one statement signed by the accused, with a self-verifying fault witness bound to the statement's payload digest.
- **Equivocation:** two statements signed by the accused for the same `(kind, epoch, session_id, round_or_step, accused_operator)` slot with different payload digests.

Both purposes are conjunctive with the operator's post-quantum key. `OPEN_ED448_FRAUD_SLASH` consumes one accepted `ML-DSA-44` job per statement of the proof (`OPEN_MLDSA_FRAUD_STMT_JOB`, opcode `34`, then the shared `WRITE` / `STEP` instructions): the signature is over `"DRGCHN/FSTMT/v1" || SHA-256("dreggference/fraud-stmt/digest/v1" || statement)` with context `dreggference/fraud-stmt`, under the key whose hash the operator pinned at registration. An equivocation needs both statements attested, since otherwise one honestly attested statement and one forged `Ed448` signature would convict. A forged `Ed448` signature alone therefore opens no fraud job, and an operator with no pinned `ML-DSA-44` key cannot be accused on this path; clients should refuse such operators and should not accept a statement that comes without its `ML-DSA-44` attestation.

When every required signature verifies, `FINALIZE` records the `opslash` marker and slashes the bond, `10%` to the finder and `90%` to the treasury (`ED448_FRAUD_FINDER_BPS = 1,000`).

## Model Admissibility (`DISPUTE_WINNING_TILE`, opcode `6`)

A model registrar could commit structured low-rank tiles. Anyone may stage a `128 x 128` `PTQ1_0` block with its tile Merkle path (plus the manifest path for a multi-matrix model) and prove either that an off-diagonal `32 x 32` minor has rank below `24`, or that a Kronecker unfolding (`16 x 1024`, or the even/odd `16 x 512`) has rank below `12`. A successful proof sets `model.block_admissible_flag = 0`. `OPEN_PQ_TAB` and `OPEN_ANON_POOL_TAB` refuse a model whose flag is not `1`.

## Token-2022 Custody

`INIT_CONFIG` reads the `$DREGG` mint account directly. It rejects a mint with a freeze authority, a mint whose decimals differ from `InitConfigArgs.dregg_decimals`, and Token-2022 mint extensions that could interfere with bond custody (the list is in `crates/dreggference-program/src/cpi.rs`).

## Scope Boundaries

- **Traffic metadata.** Request timing and batch dimensions are visible to network observers unless the transport pads or anonymizes them.
- **Weights are public.** Confidentiality covers the client's prompts and activations. The weights committed under the model root are known to every worker and challenger.
- **Classical components.** The PayWord payment path uses only hashes. The receipt and query-authorization signatures checked by `OPEN_BOND_DISPUTE` are Ed25519. `OPEN_ANON_POOL_TAB` is authorized by a hash-based zero-knowledge proof receipt and by no signature.
- **Mainnet.** `RpcChainClient`, `scripts/localnet_validator_smoke.sh`, `scripts/devnet_smoke.sh` and `docs/app.js` refuse Solana Mainnet-Beta URLs and the genesis hash `5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.

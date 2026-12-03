# Inference channels (`DRGCHN01`)

A channel lets one user buy many prompts from one bonded worker with two Solana transactions. Prompts, receipts and payments are exchanged off chain; the chain sees the opening, the settlement, and a dispute only if a projection was false.

## Parties and keys

| Role | Signs | Holds |
| --- | --- | --- |
| owner | `OPEN_CHANNEL`, optionally `FORCE_CLOSE_INIT` | funds; receives every refund |
| user | channel states only | no account; may live in a signer that cannot sign transactions, such as [keygate](https://github.com/emberian/keygate)'s channel signer |
| worker | receipts, states, closing | an active `OperatorBond` |
| watcher | disputes | the model's `PTQ1_0` tiles |

The channel PDA is `["channel", user, worker, nonce]`, where `nonce = open_slot (u64 LE) || SHA-256("DRGCHN/OWNER/v1" || owner)[..24]`. The nonce slot must be at most 150 slots old at opening, and the account cannot be deleted until 150 slots after it, so a deleted channel's address cannot be opened again.

## Messages

```text
state    "DRGCHN/STATE/v1" || channel || seq u64 || cum_fee u64 || mmr_root[32] || receipt_leaf[32]   (127 B, signed by user and worker)
attest   "DRGCHN/WATT/v1"  || channel || seq u64 || receipt_leaf[32]                                  (signed by worker)
leaf     SHA-256("DRGCHN/LEAF/v1" || model_id || M || N || prompt_root || response_root || fee || aux_tag)
layered  SHA-256("DRGCHN/LAYERED/v1" || model_id || fee || aux_tag || layer_root)                     (up to 64 layers)
```

`channel` is the channel account address. Receipts accumulate in a Merkle mountain range whose root each state carries.

## Per prompt, off chain

1. The worker returns `Y`, the wrap witness and `attest`.
2. The user checks the signature and both roots, runs the zero-weight `Settled` check, and only then signs the next state. Unmask after this.
3. The worker countersigns and serves nothing further until paid.

Either side can lose at most one prompt.

## Instructions

| op | Name | Effect |
| ---: | --- | --- |
| 31 | `OPEN_CHANNEL` | escrow SOL or SPL; requires an active bond and a model the court can judge |
| 32 | `CHECKPOINT_OR_CLOSE_CHANNEL` | any state signed by both with a higher `seq` pays the increase (`85/15` SOL and SPL, `100/0` `$DREGG`, auto-compounding); closing also needs the worker's transaction signature |
| 33 | `FORCE_CLOSE_INIT` | owner, user or worker starts the challenge window, optionally with a state; higher states still settle through op 32 |
| 34 | `FORCE_CLOSE_FINALIZE` | after the window, refund the owner and delete |
| 35 | `DISPUTE_CHANNEL_PROJECTION` | open a `PTJ1` case from an attested receipt or an MMR proof against the checkpointed root; locks the bond |
| 36 | `SLASH_FROM_CHANNEL_DISPUTE` | claim a proven case: 50/50 slash, once per channel and statement |
| 37 | `RELEASE_CHANNEL_DISPUTE` | release an expired unproven case (its bond goes to the worker), or one whose statement another case already slashed |

Only the worker can close immediately because an older co-signed state is still validly signed: anyone else could close on it and strand newer payments.

Each dispute is its own account (`["chcase", case]`) and signs its own court case, so cases neither block each other nor the channel. A channel may be closed while a case is open. The account's `last_dispute_case` field records the most recent one.

The court judges input widths `K` in {5120, 6144, 10240, 17408}. `K = 5120` cases are 198 bytes; others are 202 bytes with `K` as a `u32` at offset 198. A column cache of one width cannot resolve a case of another.

## Measured (LiteSVM, compiled SBF)

Ranges are over runs; PDA bump search accounts for the spread.

| Step | CU |
| --- | ---: |
| `OPEN_CHANNEL` | 19,263–29,763 |
| Checkpoint (SOL) | 18,211–27,211 |
| Settle 10,000 prompts and close (SOL) | 23,146–35,146 |
| `FORCE_CLOSE_INIT` without a state / with a `$DREGG` state | 4,117–13,117 / 37,734–40,734 |
| `FORCE_CLOSE_FINALIZE` | 2,392–11,392 |
| Dispute, attested receipt (`K = 5120`; 64-layer receipt at `K = 6144`) | 23,063–32,063 |
| Dispute, 14-hash MMR proof | 18,622–26,122 |
| `PTJ1` resolve, `K = 5120` / `6144` | 131,709 / 157,541 |
| Slash | 33,708–36,708 |

10,000 prompts settled with one `OPEN_CHANNEL` and one closing transaction cost 20,000 lamports in base fees (one signature, then one signature plus two precompile verifications). `K = 10240` and `17408` resolve costs have not been measured.

A dispute is more than its own instructions. The court first needs the 40 column tiles (48 at `K = 6144`) authenticated into a cache, one transaction each, and the witnesses staged in accounts; the channel tests install those witness accounts directly. [Court benchmarks](DARKFBA_AND_DISPUTE_CU.md) give the staged cost. A 64-layer receipt with an MMR proof does not fit a legacy transaction: use the worker's attestation for it, or an address lookup table.

## Assumptions and scope

- `Settled` is the user's check. The chain enforces signatures, ordering and the deposit; it does not re-run `Settled` on paid states.
- The watcher convicts a false `Y mod Q5`. A response with correct `Y` and a wrong wrap witness goes unpaid but is not slashable.
- The watcher receives one row of `B` and of `Y`, and a dispute publishes the row of `B`. With `ThinClientHint` rows (`d = 2560`) that row is an LWE ciphertext under a key only the user holds. `ZeroCustodianRlweClient` does not provide this today (see [Security model](SECURITY_MODEL.md)).
- The lower-dimension `Everyday80` profile is not wired into this repository's thin client.
- A signer such as keygate bounds what an automated user can pay (sequence, per-prompt, velocity and deposit caps). It cannot check that a response was correct.

## Run

```sh
for c in dreggference-program dreggference-col-dispute dreggference-batch-sumcheck dreggference-darkfba; do
  cargo-build-sbf --manifest-path crates/$c/Cargo.toml --sbf-out-dir target/deploy
done
cargo test --release -p dreggference-sdk --test svm_e2e channel_cases -- --nocapture
(cd lean && lake build Dreggference.Channel)
```

`lean/Dreggference/Channel.lean` models settlement (never more than the deposit, sequence never goes back), refund conservation, the reopening window, once-per-statement slashing and the court accumulator bound at each width.

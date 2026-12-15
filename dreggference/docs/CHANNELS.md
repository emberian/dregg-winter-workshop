# Payment: the `DRGTAB01` PayWord Escrow

The payment channel of `dreggference` is the `DRGTAB01` PayWord escrow. A payer locks a deposit for one bonded worker and one registered model, pays each answered query by revealing hash-chain preimages off chain, and the worker lands its highest preimage on chain. No party signs a per-query payment message.

Sources: `crates/dreggference-wire/src/{tab_escrow.rs,pay_channel.rs,anon_pool.rs}` (layouts and pure state machines), `crates/dreggference-program/src/{pq_tab.rs,pay_channel.rs}` (on-chain handlers), `crates/dreggference-sdk/src/{pq_tab.rs,pool_tab.rs}` (instruction builders), and `identity/crates/dregg-tab/src/{lib.rs,vault.rs}` (hash chains, tick frames, dynamic vaults and channels).

## Account Layout (`416 B`)

PDA seeds: `["pqtab", payer, nonce]`. The PayWord `tab_id` is the escrow's `payword_id` field: the account address, except for an escrow funded from an anonymous pool. Offsets are those written by `TabEscrow::pack`.

| Offset | Bytes | Field | Meaning |
|---:|---:|---|---|
| 0 | 8 | discriminator | `DRGTAB01` |
| 8 | 32 | `payer` | Receives the refund at expiry |
| 40 | 32 | `nonce` | PDA seed chosen by the payer, or the term commitment of a pool-funded escrow |
| 72 | 32 | `worker` | `OperatorBond` owner; every claim pays this party |
| 104 | 32 | `worker_ed448_id` | `OperatorNodeIdentity::operator_id` of the worker |
| 136 | 32 | `payer_pq_root` | Payer authority root, bound into `chain_id` |
| 168 | 32 | `allowance_id` | Allowance identifier carried in every tick frame |
| 200 | 32 | `chain_id` | PayWord domain derived at open |
| 232 | 32 | `pay_root` | `H^max_ticks(seed)` |
| 264 | 32 | `last_preimage` | Preimage at `settled_tick` (`pay_root` while `settled_tick == 0`) |
| 296 | 4 | `settled_tick` | Highest tick claimed on chain (`u32` LE) |
| 300 | 4 | `max_ticks` | Chain length (`u32` LE, `1..=1,048,576`) |
| 304 | 8 | `unit_price` | Atomic units of `payment_mint` per tick (`u64` LE) |
| 312 | 8 | `expiry_slot` | Last slot of the paid session |
| 320 | 8 | `claim_grace_slots` | Worker claim window after `expiry_slot` (`>= 150`) |
| 328 | 8 | `expiry_initiated_slot` | Slot of `INITIATE_TAB_EXPIRY` (`0` while open) |
| 336 | 32 | `payment_mint` | All-zero for SOL lamports, otherwise the SPL / Token-2022 mint |
| 368 | 8 | `model_id` | Registered model the escrow pays for |
| 376 | 1 | `status` | `0 = Open`, `1 = Expiring` |
| 377 | 1 | `bump` | PDA bump of the escrow |
| 378 | 1 | `payment_decimals` | Decimals of the payment mint (`9` for SOL) |
| 379 | 1 | `vault_bump` | Bump of the token vault (`0` for a SOL escrow) |
| 380 | 4 | padding | Zero |
| 384 | 32 | `payword_id` | The `tab_id` of every PayWord hash and tick frame of this escrow: its own address, or `SHA256("DRGTAB/POOLID/v1" \|\| pool_id \|\| nullifier)` for a pool-funded escrow |

## Funding Kinds

The deposit is always `max_ticks * unit_price` atomic units of `payment_mint`.

| Kind | Where the deposit sits | Treasury fee on each claim |
|---|---|---|
| SOL | Lamports held by the escrow account itself | `treasury_bps` of the net payout (`DEFAULT_TREASURY_BPS = 1,500`) |
| Token-2022 `$DREGG` (`payment_mint == config.dregg_mint`) | Token vault `["pqtab_vault", tab]`, owned by the escrow PDA | `0` |
| Any other SPL / Token-2022 mint | Token vault `["pqtab_vault", tab]`, owned by the escrow PDA | `treasury_bps` of the net payout |

Each instruction has a SOL account list and a longer token account list; the program tells them apart by the account count and rejects a list that does not match the escrow's `payment_mint`.

## Instructions

| Op | Instruction | Signer | Body |
|---:|---|---|---|
| 26 | `OPEN_PQ_TAB` | payer | `OpenPqTabArgs` (`197 B`) |
| 27 | `CLAIM_PQ_TAB_TICKS` | none required | `ClaimPqTabArgs` (`36 B`): `tick_le4 \|\| preimage` |
| 28 | `INITIATE_TAB_EXPIRY` | none required | empty |
| 29 | `FINALIZE_TAB_EXPIRY` | none required | empty |
| 19 | `OPEN_ANON_POOL_TAB` | fee payer (the writer of the proof stage) | `PoolOpenClaim (201 B) \|\| PoolTabTerms (92 B) \|\| refund_owner (32 B)` (`325 B`) |

### `OPEN_PQ_TAB`

Accounts (SOL, 7): `payer (signer, writable)`, `tab (writable)`, `config`, `model`, `worker_bond`, `worker_node_id`, `system_program`. A token escrow appends 4: `mint`, `payer_token (writable)`, `vault (writable)`, `token_program`.

`OpenPqTabArgs` is `nonce (32) || allowance_id (32) || pay_root (32) || max_ticks (u32) || unit_price (u64) || expiry_slot (u64) || claim_grace_slots (u64) || payer_pq_root (32) || worker_ed448_id (32) || model_id (u64) || payment_decimals (u8)`.

The program rejects the open unless all of these hold:

- `allowance_id`, `pay_root`, `payer_pq_root` and `worker_ed448_id` are non-zero, `1 <= max_ticks <= 1,048,576`, `unit_price > 0`, `claim_grace_slots >= 150`, `expiry_slot` is in the future, and neither the deposit nor `expiry_slot + claim_grace_slots + 150` overflows `u64`.
- A SOL escrow declares `payment_decimals == 9`.
- `worker_node_id` is a proof-of-possession-verified `OperatorNodeIdentity` whose `operator_id` equals `worker_ed448_id`, and its operator holds an active `OperatorBond` of at least the slash penalty floor with no unbonding in progress.
- `model` is the `ModelRecord` of `model_id`, is admissible (`block_admissible_flag == 1`), and has a width the `Dispute58` court can judge.
- The payer is not the worker.

The program then creates the escrow PDA, moves the deposit in (a system transfer for SOL; for a token escrow it creates the vault as a token account owned by the escrow PDA and runs `TransferChecked` from `payer_token`), derives `chain_id`, and stores the account with `settled_tick = 0` and `last_preimage = pay_root`.

### `CLAIM_PQ_TAB_TICKS`

Accounts (SOL, 6): `tab (writable)`, `config`, `model`, `worker (writable)`, `treasury (writable)`, `royalty (writable)`. For a token escrow (10) the three payees are token accounts and the list continues with `worker_bond (writable)`, `vault (writable)`, `mint`, `token_program`.

Anyone may submit a claim. The payees are not chosen by the caller: the worker payee must be the escrow's `worker` (or a token account it owns), the treasury payee must be `config.builder_treasury` (or its token account), and the royalty payee must be the model's `creator_royalty_pubkey` (or its token account). A payee whose share is zero is not checked.

### `INITIATE_TAB_EXPIRY`

Accounts (1): `tab (writable)`. Accepted only when the escrow is `Open` and `slot > expiry_slot + claim_grace_slots`. It sets `status = Expiring` and records the current slot in `expiry_initiated_slot`.

### `FINALIZE_TAB_EXPIRY`

Accounts (SOL, 2): `tab (writable)`, `payer (writable)`. A token escrow appends 4: `vault (writable)`, `mint`, `payer_token (writable)`, `token_program`.

Accepted only when the escrow is `Expiring` and `slot >= expiry_initiated_slot + 150`. `payer` must be the escrow's committed payer. A SOL escrow is closed into the payer, which returns the unclaimed deposit and the rent. A token escrow sends the vault's whole balance to `payer_token` (a token account of `payment_mint` owned by the payer), closes the vault into the payer, and then closes the escrow into the payer.

## The PayWord Chain

One step of the chain is one Keccak-256 block (`Keccak-f[1600]`, 24 rounds, rate 136, pad `0x01 .. 0x80`), the function Solana exposes as `sol_keccak256`:

```text
H(x)     = Keccak256("DTABPW01" || tab_id || chain_id || x)      104 B, one block
pay_root = H^max_ticks(seed)
tick_k   = H^(max_ticks - k)(seed)                               1 <= k <= max_ticks
chain_id = SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)
```

`chain_id` is derived on chain at open from the escrow's `payword_id` (its address, unless pool-funded) and the committed parties, so a chain generated for one escrow, worker, or payer authority does not verify against another. `pay_root` is not an input of `chain_id` because the payer computes `pay_root` from `chain_id`: the payer derives the escrow address from `(payer, nonce)`, computes `chain_id` (`pq_tab_chain_id` in the SDK), walks the chain from its secret seed, and only then sends `OPEN_PQ_TAB`. The payment mint is not an input either; the escrow address already separates escrows.

A payment is a `108 B` tick frame, with no signature:

```text
"DTIK0001" || tab_id (32) || allowance_id (32) || tick (u32 LE) || preimage (32)
```

The worker holds a `TabTickVerifier` pinned to `(tab_id, allowance_id, chain_id, pay_root, max_ticks, unit_price)`. For a frame with tick `k` above its highest verified tick `h`, it checks `H^(k - h)(preimage)` against the preimage it holds for `h`, and refuses a frame whose step `k - h` exceeds its step cap before hashing anything. The amount owed to the worker is `highest_tick * unit_price`. The worker's settlement claim is its highest `(tick, preimage)` pair (`TabTickVoucher`, wire magic `DVCH0001`).

Known answers for `tab_id = 32 x 0x11`, `chain_id = 32 x 0x22`, `x = 32 x 0x33`:

```text
H^1(x) = f1fa36341892a076343dc72bc718bfc0ff295439be1ae69ae1e6a7d98fbd7c15
H^2(x) = 829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d
H^3(x) = b8a3c53a127a0aaa0a6cceeac4797ee09cb84ebea29c242a2cbab7b365fb5230
```

## What a tick authorizes

A payer releases a cumulative entitlement. A worker with the latest frame
can prove the difference from the settled checkpoint. One frame may cover
many queries, and a prepaid query may need no new frame. This distinction
matters for both throughput and incentives.

| Event | What the receiver learns | What still needs checking |
| --- | --- | --- |
| Verified frame | A preimage for an absolute tick on the agreed chain | Escrow funding, remaining claim interval and settlement |
| Signed inference receipt | The worker committed to a particular answer | Computation, delivery and the user's ability to decrypt |
| Successful local check | The client accepted the requested computation | Whether the client transmitted the tick and the worker collected it |
| Successful claim | The escrow paid the incremental amount | Any separate claim for harm |

[The packed client](../crates/dreggference-node/src/dpw_packed_gpu.rs) may
prepay a tick to claim a connection. It verifies each packed answer and
defers the previous barrier's payment to the next request. A barrier may
contain eight queries. The number of ticks at risk depends on the fee,
unit price, previous rounding and outstanding credit. A local tick
simulation alone establishes neither network delivery nor collection.

Worker sessions resume the shared `TabTickVerifier` at the settled tick.
`PqTabWorker::verifier()` now exposes the original root, absolute
`highest_tick()` and original `max_ticks()`. Use `base_tick()` to recover
the starting checkpoint. `accrued_payout()` counts only the increment.
The former Rust helpers `local_tick` and `absolute_voucher` are removed.
Both HTTP payment paths use the same journal and reset staged work only
after verification. The wire format stays the same.

### Rolling release budget

For a paid packed run, add `--tab-window 8 1000` to allow eight new ticks
in each rolling second. The optional policy is local to the payer process.
It leaves the escrow, total allowance and worker wire unchanged. Reapply
it on each run. A resumed payer counts earlier releases and the outstanding
crash lease as recent, capped at the window size. This can delay the next
new tick by one interval.

[The payer](../crates/dreggference-node/src/channel.rs) charges only an
increase in the absolute tick. Replaying a frame or accepting work already
covered by a prepayment consumes zero additional ticks. Each increase
replenishes after its own interval. A full 64-entry queue combines the
newest events at the later time, which can delay a refill. The blocking
GPU client checks admission before sending work, settles pending payments
before a wait and refuses a barrier too large for an entire window. Budget
for the largest barrier and allow for worker timeouts and escrow expiry.
This bounds issuance on one configured payer. Multiple independent tabs,
a copied seed or another client require a shared allocation authority.

### The last exchange

The [Lean game](../lean/Dreggference/AvailabilityAndIcGames.lean) assumes
positive margins, a finite stream, no discounting and unilateral stopping.
On the final stripe a prepaid relay can save its forwarding cost by stopping.
A payer charged after delivery can save the price. For strict cooperation
in this model the respective *enforceable* loss must exceed that saving.
Equality permits indifference. A tick carries no proof of delivery, and
the model does not assume that a timeout identifies a guilty party.

Keep the following questions separate when extending the protocol.

1. Which outcomes can the recipient check before release? Prefer local checks.
2. Which failures have publicly attributable evidence? Verify a complete
   signed contradiction directly when feasible. Use a staged computation
   when a verifier needs several transactions. Reserve interactive
   adjudication for missing evidence that another party must supply.
3. Who absorbs the final unpaid or prepaid unit when evidence is unavailable?
   Bound this exposure explicitly. A slash of an operator bond does not
   restore the user's principal automatically.
4. Which allocations are consumable and which replenish? A delegated
   session still needs aggregate sibling limits, cancellation, and a policy
   for returning unused reservations when a downstream call times out.

## Claim Checkpoints and the 4096-Step Cap

`CLAIM_PQ_TAB_TICKS` with `(tick, preimage)` requires `settled_tick < tick <= max_ticks` and `delta = tick - settled_tick <= 4,096` (`MAX_CLAIM_STEP_TICKS`), rejecting a larger step before any hashing. It then checks `H^delta(preimage) == last_preimage`, sets `settled_tick = tick` and `last_preimage = preimage`, and pays `delta * unit_price`.

Each claim therefore hashes only the steps since the previous claim and never re-walks the chain from `pay_root`. One step is one `sol_keccak256` syscall, priced at `85 + 52 = 137 CU`, so a full `4,096`-step checkpoint is about `0.6M CU` of hashing (`dregg-tab` crate documentation; derived from syscall pricing, not a measured transaction).

A worker whose highest tick is more than `4,096` past `settled_tick` lands it as several ascending checkpoints. It needs to keep only its highest preimage: hashing that preimage forward yields the preimage of every earlier tick. `pq_tab_claim_checkpoints` in the SDK computes the list.

## Claim Split

Every claim's payout `delta * unit_price` is divided by `compute_payment_split`:

```text
creator_royalty = payout * model.royalty_bps / 10,000
net             = payout - creator_royalty
treasury_payout = 0                                  if payment_mint == config.dregg_mint
                = net * config.treasury_bps / 10,000 otherwise
worker_payout   = net - treasury_payout
```

The three parts sum to the payout exactly. Token payouts are `TransferChecked` transfers out of the vault signed by the escrow PDA. When the escrow pays `$DREGG` and the worker's `OperatorBond` has auto-compounding enabled, is active, and is not unbonding, the worker's share goes into its bond vault and raises `bonded_amount` and its reputation weight; the worker payee account must then be that bond vault.

## Two-Phase Expiry

The refund path has two permissionless steps separated by a public delay:

1. `INITIATE_TAB_EXPIRY` is accepted only once `slot > expiry_slot + claim_grace_slots`.
2. `FINALIZE_TAB_EXPIRY` is accepted only once `slot >= expiry_initiated_slot + 150` (`MIN_CLAIM_GRACE_SLOTS`).

Claims are accepted in both the `Open` and the `Expiring` state, up to the moment the escrow is finalized. No instruction moves the deposit to the payer before both conditions hold, and neither condition can be met early: the first depends only on terms fixed at open (with `claim_grace_slots >= 150` enforced), and the second on a slot the program itself recorded. A worker holding a valid tick therefore has at least `claim_grace_slots + 150` slots after `expiry_slot` in which a claim lands, whatever the payer does. The initiation is an on-chain state change, so a worker watching the escrow sees it at least `150` slots before the refund is possible.

`FINALIZE_TAB_EXPIRY` refunds `(max_ticks - settled_tick) * unit_price` plus the rent, and only to the committed payer.

## Opening From an Anonymous Pool

`OPEN_ANON_POOL_TAB` (opcode `19`) funds a SOL escrow from a `DRGPOOL2` anonymous pool vault with exactly the pool denomination. Accounts (12): `fee_payer (signer, writable)`, `zk_stage (writable)`, `anon_pool`, `pool_vault (writable)`, `pool_nullifier (writable)`, `tab (writable)`, `config`, `model`, `worker_bond`, `worker_node_id`, `zk_verifier_program`, `system_program`.

The body carries the `201 B` `PoolOpenClaim`, the `92 B` `PoolTabTerms` (`pay_root`, `payer_pq_root`, `max_ticks`, `expiry_slot`, `claim_grace_slots`, `model_id`), and a `refund_owner`. The remaining terms are implied: the deposit is the claim's `amount`, so `unit_price = amount / max_ticks` and `max_ticks` must divide `amount`; `allowance_id` is the claim's spend `nullifier` (the `chan_nym` cannot serve, because it is derived from the escrow address, which commits to the allowance); `worker_ed448_id` is read from the supplied `OperatorNodeIdentity`; `payment_decimals` is `9`.

Nobody signs for the payer in this instruction. The transaction is sent by a relayer (`fee_payer`), and no key vouches for the open. The pool vault pins one verifier program and the digest of one spend verifying key at `INIT_ANON_POOL`. The open invokes that program's finalize on `zk_stage`, a proof stage `fee_payer` wrote and cranked to verified, which closes the stage back to `fee_payer` and returns an `80 B` `PQVERF02` receipt; the open requires that receipt to name the pinned key and the statement of this claim: `pool_root`, `nullifier`, and `keccak256("DRGPOOL2/ZK_SPEND/v1" || program_id || claim)`. The claim names only an escrow address (`PoolOpenClaim.channel_pda`). What authorizes the terms is the escrow `nonce`:

```text
nonce = SHA256("DRGTAB/POOLNONCE/v1" || OpenPqTabArgs[32..197] || refund_owner)
```

`OpenPqTabArgs[32..197]` is every term after the nonce field: `allowance_id`, `pay_root`, `max_ticks`, `unit_price`, `expiry_slot`, `claim_grace_slots`, `payer_pq_root`, `worker_ed448_id`, `model_id`, `payment_decimals`. The program expands the terms, recomputes this nonce, and requires the account at `claim.channel_pda` to be the PDA `["pqtab", refund_owner, nonce]`. The proven claim fixes the address, the address fixes the nonce, and the nonce fixes every term and the refund recipient. A relayer that substitutes its own `pay_root`, or supplies another worker's identity account (which changes `worker_ed448_id`), produces a different nonce and a different PDA, and the open fails. The escrow's committed payer is `refund_owner`, which may not be zero, the worker, or the pool's `qsag` vault. The open also creates the single-use `["poolnull", pool_id, nullifier]` record, so one pool note funds one escrow.

Because that address commits to `pay_root`, the PayWord chain of a pool-funded escrow cannot be bound to the address (the root would have to be known before the address it determines). Its `payword_id` is `SHA256("DRGTAB/POOLID/v1" || pool_id || nullifier)` (`pool_payword_id`), which the payer knows before the escrow exists; `chain_id` is derived from that id, and every tick frame, query and receipt of the escrow carries it as `tab_id`. A nullifier is spent once per pool, so no two escrows share a `payword_id`.

## Dynamic `UserVault` and `PayChannel` (opcodes `64..=71`)

The reusable vault rail complements `DRGTAB01`: one owner funds `vault = PDA ["uvault", owner, nonce]`, then opens payee-specific `channel = PDA ["pchan", vault, channel_id]` accounts. SOL sits above rent in the vault; SPL and Token-2022 assets sit in `["uvault_tok", vault]`. `OPEN_VAULT`, `TOP_UP_VAULT`, `WITHDRAW_VAULT_FREE`, `CLOSE_VAULT`, `OPEN_PAY_CHANNEL`, `SETTLE_PAY_CHANNEL`, `REQUEST_CHANNEL_CLOSE`, and `CLOSE_PAY_CHANNEL` are opcodes `64..=71`; settlement is permissionless but pays only the recorded payee and committed split recipients.

`UserVault::LEN = 192 B`: `DRGUVLT1`(8), five 32-byte fields (`owner`, `nonce`, `asset`, `settle_dom`, `last_channel_id`), `free_balance`(8), `reserved_balance`(8), `open_channels`(4), `asset_decimals`(1), `layer`(2), and zero padding(1). `next_channel_id` increments the leading big-endian `u64` of `last_channel_id` and fills the remaining 24 bytes with caller entropy; `open_channel` also requires the whole 32-byte id to be strictly above the last. A closed channel id and its PayWord segment therefore never become live again.

`PayChannel::LEN = 200 B` and commits `(channel_id, payee, seg_root, release_commit, split_recipient, unit_price, close_requested_at, cap_ticks, settled_tick, split_bps, log2_len, log2_chains, close_requested, layer)`. A Merkle PayWord settlement may include a release preimage or reach its cap to close the channel; otherwise the owner can request close and the payee has `CHANNEL_CLOSE_GRACE_SLOTS = 4,320` to settle. Channel rent returns to the owner, and a vault closes only with no open channels or reserved balance.

## Disputes Are Independent of the Escrow

The escrow has no dispute state and no instruction that reverses a claim. A worker that answers falsely is slashed from its `$DREGG` operator bond:

- `OPEN_BOND_DISPUTE` (opcode `14`) takes the worker-signed `StreamReceipt` and the client-signed query authorization, pins the disputed matrix through the model's manifest, and opens a case in the `Dispute58` column court. `SETTLE_BOND_SLASH` (`15`) slashes the bond once the court convicts; `RELEASE_BOND_DISPUTE` (`16`) frees it when the court exonerates or the case is abandoned. None of the three reads or writes an escrow account.
- `Ed448` fraud slashing (opcodes `23..=25`) convicts a worker from its own `Ed448`-signed statements.

`StreamReceipt.tab` holds the address of the `DRGTAB01` escrow or `PayChannel` a query was billed to (all-zero for an unbilled query). It is part of the signed receipt digest, and the receipt is slashable whether or not that account still exists. `SETTLE_BOND_SLASH` and `INSTANT_SCAN_COLUMN_SLASH` carry a `TabPayerProof` to lock the `10%` finder share (`SLASH_FINDER_BPS = 1_000`) to the owner of that PDA: the `PqTab` proof is `65 B` (`payer || nonce || bump`), and the `PayChannel` proof is `98 B` (`owner || vault_nonce || vault_bump || channel_id || channel_bump`). The program derives both PDAs and pays only the proved payer/owner. An empty body gives no finder share and sends the whole slash to the treasury; it is mandatory for `tab == 0`, while a billed receipt accepts it only after its payer-priority window. The remaining `90%` of a finder-paid slash goes to the configured builder treasury. The [operator slash handler](../crates/dreggference-program/src/processor.rs) transfers that amount to a token account. It does not burn the tokens.

A client that rejects a response before decrypting reveals no further tick for it, so the worker's highest voucher does not advance for a response the client refused.

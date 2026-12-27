# wallet-authority

Custody of assets on Solana and EVM chains by a person's own post-quantum devices. Each device has its own key.
A Std128Jorts device may itself be a quorum.

A wallet is a `Charter`, fixed when it is made, and a `State`, which changes by `Turn`s. A turn is signed by the
devices its tier asks for. What it does is read from the bytes that the target chain is given.

## Who can do what

| Turn | Signed by | Bound |
|---|---|---|
| Spend, hot | the hot gate | a cap per transaction and per window; pinned parties only |
| Spend, standard | the standard gate | the window's cap; a drawdown floor under the highest quoted value |
| Cold: execute, set limits, unfreeze, exit | the cold gate and the witnesses | none |
| Rotate the devices | the cold gate and the witnesses | one a key epoch |
| Queue an exit to the haven | the cold gate alone | runs after the timelock |
| Freeze | any one device | ends after `freeze_for`; cannot be prolonged while it lasts |
| Veto a recovery or a queued exit | any one device | `vetoes` a device in each key epoch |
| Post a recovery | a named poster | its own seat |
| Open it | the guardians' releases | starts the timelock |
| Finish it | the witnesses | after the timelock |

A gate is a monotone formula over up to 16 signers (`quorum::Gate`), its nodes shared where that helps. Each signer is
an ML-DSA-65 key, a tree of one-time WOTS+C leaves or a Std128Jorts key. Whoever opens a gate opens those of the tiers below it.

* **ML-DSA-65** approvals carry the signature, or only its 48-byte challenge hash. One `mldsa65_dovetail` aggregate
  then proves all the stripped signatures of a batch. `Admission::settle` gives the new state only for claims that are
  proved.
* **One-time leaves** are bound to their message in a `dregg-belt` log, synced, before the signature exists. A
  device that crashes signs the same message again or takes the next leaf. Keep `OneTimeSigner::checkpoint` off the
  log's disk: a restored older log is refused by it.

## What a transaction does

`Payload::decode` turns the exact bytes into `SemanticEffect`s, or refuses all of it.

* **Solana** (legacy, v0 and v1 messages, through `parse_solana_message`): system transfers; SPL Token and
  Token-2022 `Transfer`, `Approve`, their checked forms, `Revoke` and `SetAuthority`; compute budget; and swaps whose
  every account and data byte the limits describe. `Assign` and `Allocate` are refused at every tier, `SetAuthority`
  below the cold one. Lookup tables are refused.
* **EVM** (EIP-2930 and EIP-1559, in the one canonical encoding): transfers of the chain's coin, ERC-20 `transfer`
  and `approve`, Permit2 `approve`, EIP-2612 and Permit2 permits with a bounded life, and calls listed by chain,
  contract and selector with a meaning for each word.
* The most the wallet can pay in fees is an effect and counts like any other.

An SPL instruction names accounts and not what they hold. The limits, which only a cold turn sets, list the wallet's
token accounts with their mints. If the signers of a spend said it, one stolen device could pass a dear token off as a
cheap one.

## A quorum as one device

Use `belt::log` once per holder and custodian, with a distinct file, MAC key
and external `Keeper` slot for each. The keeper has to survive a rollback of
the signer disk and atomically compare and replace the previous checkpoint.
A copied file on that disk cannot serve as the keeper. Use genesis only for
a new key. Reopen a provisioned log after any checkpoint failure.

`belt::deal` distributes a Std128Jorts tree. Give each participant just its
own material and erase the dealer secret. The crate provides the in-memory
deal and the durable release log. A deployment must separately arrange
confidential provisioning and storage of the individual shares. Do not
keep a backup of the common seed or all shares on the holder.

1. Register `belt::authority(&holder.key().public)` at one device position.
2. Use `State::signing_digest` on the approved turn and `belt::request` at the holder.
3. Each participating custodian runs `belt::open` with its own approved digest.
4. Pass the distinct openings to `belt::finish`. Its result is one device
   approval, verified by the same wallet admission path as other devices.

The MAC test for masked openings runs before release. This does not force
an unavailable custodian to participate or guarantee that a quorum forms.

## The floor

For each asset, what left in the last `window` seconds and every allowance still live are together within the cap.

* An allowance counts in full from when it is given, for as long as it lives. A swap through it adds nothing.
* `uint256::MAX`, `u64::MAX` and any amount past 128 bits are refused.
* A live allowance is not replaced, since a spender could take both amounts.
* A revoked one counts as gone for one window, because the spender can still pull until the revocation lands.
* A signed permit cannot be revoked before its deadline.

## Losing devices

Guardians and clock authorities each publish one schedule: a 56-byte `pqtr_sched::Commitment`. There is no joint key
generation, and none of them signs for the wallet. A guardian answers by releasing the seed of the request's lane. A
clock authority releases each tick's seed as it passes, for every wallet at once.

**The veto is bounded, and that is a choice.** One surviving owner's device and one stolen device look the same. If any
device could veto without end, a thief with one would block recovery for ever. So a device has `vetoes` of them in a key
epoch, and a request costs one only after guardians opened it. The price is that an owner left with one device can hold
off hostile guardians only that many times. Devices that open the cold gate can always rotate, which renews the
vetoes. A charter chooses the number.

## Settlement

* **A ledger that checks turns** (`settle::AuthorityBackend`): the wallet is a SolanaSquared account whose key is its
  charter's digest without the Solana address (`Charter::ledger_key`), since the ledger derives the address from the key
  and the first state; `settle::on_ledger` makes the charter with it. A turn is a `Leg`, signed or stripped. The receiver
  runs the turn, floor included. The backend wraps the ledger's own. No node runs it: `solana_squared::evidence::Verifier`,
  which nodes check legs with, does not include it.
* **A chain that checks one signature** (`settle::VoucherMember`, `Combiner`): each committee member checks the turn on
  its own copy of the wallet, binds the turn's number to its lock on disk, and then gives a share. The combiner can
  withhold a voucher and cannot make one. `ThresholdScheme` is where a threshold signature goes. The one implemented
  here, `MlDsaCommittee`, is a list of ML-DSA-65 signatures; a scheme for Ed25519 or ECDSA chains is not here.

## Three-device native payment port

This is a development account for proof tests. **Do not put funds at risk.**
The frozen-vault receiver expects a book key and a different exit statement.
It cannot yet release an account under a closing `boundKey`.

`port::Native` combines the device-side Charter check with a narrower Step
account program. Use a new Step tree and checkpoint log per device and
instance. Verify the descriptor, terms, enrolled keys and payee on every
device before opening. There is no automatic rotation of these Step trees.

* `Native::genesis` derives the address from the descriptor of
  `wallet_authority_port`, the policy and the initial commitment. Use
  `Policy::key(descriptor).bound_vk()` in Step registration and creation.
* `Native::check_after` checks private clock and recovery updates, then
  the authorized envelope. It settles any stripped signatures against the
  verified aggregate. Each approving device uses `Checked::sign` separately.
* `Turn::transaction` pays the pinned L1 address. Supply the device
  signatures to `Turn::prove` and pass `Discharge::shown` to the closing
  book. Its 17 outputs include the debit, transaction, nonce, slot, account
  and ledger instance. The fee is the difference between debit and exit.

The child checks one, two or three distinct Step approvals for hot,
standard and cold execution. One device may freeze once until the freeze
expires. Three may thaw early. Hot and standard share four payment records,
a sliding slot window and a lifetime lamport budget. A fifth payment waits
for a record to expire. Cold can pay the pinned recipient past every cap.

The child authenticates a digest of the private wallet state. Honest
devices must still run the payload decoder, quote-based drawdown check,
witness and PQTR16 checks. A guardian turn does not replace the port's
Step keys. The general Charter and the native port have separate clocks.

## The Lean specification

`panzk/lean/PanZk/Bushel/WalletAuthority.lean`, on the signatures, formulas and lanes of `PqSmartWallet`.

| Theorem | Says |
|---|---|
| `wallet_vault_safe` | Over every run: each window's outflow is within the largest cap ever set, outflow and live allowances are within the present one, the books balance, undecoded effects are never admitted |
| `past_the_floor` | What pays past the cap, exits or sets limits is a cold turn with its witnesses, or a queued exit whose time came |
| `capped_without_cold` | With no cold turn, the first cap bounds every window |
| `wallet_vault_live` | From every reachable state, frozen or not, with `n - t` witnesses and clock authorities silent or corrupt: the cold gate exits or rotates at once, and with every device lost the guardians install new ones within the timelock |
| `queued_exit` | The cold gate exits after the timelock with no witness at all |
| `open_claim_matures` | Nothing but a veto of it, another post at its seat, or new devices stops an open recovery |
| `vetoes_bounded` | Vetoes of a key epoch are at most `vetoes` a device |
| `cold_approval_survives` | Freezes, spends, posts and vetoes leave a signed cold approval valid |
| `recovery_veto_and_uniqueness` | A veto ends an open recovery, and a later one waits the whole timelock again; two rotations of one key epoch bring the same devices, or an honest witness's signature was forged, or two keysets collide |
| `clock_honest`, `spend_never_replayed`, `frozen_facts` | The clock needs an honest authority's release; an approval is used once; a freeze is bounded |

`toy_live` shows the assumptions of `wallet_vault_live` hold of a concrete wallet.

The Lean machine is a model of this crate and is not extracted from it; no theorem is about the Rust. The crate differs
in these ways:

* It refuses more: the cap per transaction, the drawdown floor, slippage, permits, and the
  refusal to replace a live allowance are not modelled.
* It charges a revoked allowance for a window, where the model drops it.
* `Turn::Pulled` needs the standard gate; in the model a pull is the spender's own step.
* The decoders are tested and not verified.

## Limits

* **Liveness needs people.** At most `n - need_witnesses` witnesses and `n - need_clocks` clock authorities may fail, and
  enough guardians must answer. Without a clock nothing matures. `cold` turns still work.
* **Prices are the signers' word.** At the hot tier one device states them, so slippage there is bounded by the hot cap
  alone.
* **An exit moves what the limits list.** Tokens nobody listed need a cold `SetLimits` first.
* **The state runs ahead of the chain.** A turn counts when it is admitted. A transaction that never lands stays counted
  until its window ends.
* **A schedule is finite.** Guardians must commit enough lanes for the posts, and clock authorities enough ticks.
* **One charter, one account.** Turns are signed for the charter; give each ledger its own `name`.

## Measured

Apple M2 Max, `cargo test -p wallet-authority -- --nocapture` (test profile, on a busy machine, one run):

| | |
|---|---|
| ML-DSA-65 signature / stripped | 3,309 B / 48 B |
| Aggregate of 4 | 157,697 B, proved in 0.48 s, verified in 27 ms |
| One-time leaf signature, tree of 4 | 676 B |
| Guardian's commitment / release (8 lanes) | 56 B / 242 B |
| Clock release (240 ticks) | 402 B |
| Check of a signed two-device swap | 0.8 ms |

Four signatures are 13,236 B, so an aggregate of four is twelve times larger than what it replaces. It hardly grows with
the batch: `pq_wallet` reports 183,780 B for 32, still more than 32 signatures, and 1,652 B a signature at 128. Strip
large batches and sign small ones.

## Tests

    cargo test -p wallet-authority

`tests/decode.rs` has the decoders, with USDC's and Permit2's domain separators as deployed on Ethereum.
`tests/e2e_custody.rs` runs the wallet: swaps on two chains under one aggregate, what the lower tiers are refused, caps
over sliding windows, replay, a freeze and a hostile recovery, the loss of every device, an exit without witnesses, legs
on the ledger's kernel, and vouchers.
`tests/e2e_pq_threshold_and_prestaged.rs` has the committee's two post-quantum voucher schemes (`pq_threshold`), tickets
staged ahead of their block (`prestaged`), and a ticket's trade leaving under a voucher of each scheme.

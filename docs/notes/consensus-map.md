# Consensus integration map

15 December 2026. Source inventory, following [the bank run](frozen-bank.md)
and [snapshot and read work](consensus-next.md). Paths refer to this
workshop except for the explicitly named sibling checkouts. This survey
did not run the sibling validators or establish equivalence.

## Start at the participant

[One turn](../manual/one-turn.md) asks whether the recipient can recover
and spend after the sender goes offline. [The interchain chapter](../manual/ch10-interchain-ptlcs.typ)
adds the competing refund and independent clocks. A client has to recover
the original funded request, authenticate the remote event, select the
accepted history, and drive the pending call through destination settlement.
A verified read can be repeated. Paying the request consumes a right.

[The SDK coordinator](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs)
already distinguishes simulated, on-chain and notarized venues.
`ConfirmedOnChain` carries two digests. The production-mode check at the
venue return rejects simulation. That check does not itself verify the
referenced chain evidence. Trace the producer and require the funded
request to match a checked result at admission. Preserve separate
authorization for [which suspended call can resume](powercall-evidence.md).

## Three ordering sources

| Domain | Reusable code | Remaining obligation |
|---|---|---|
| Native Dregg | [LayerlessSpineHost](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs), [ForkTracker](../../panzk/crates/panzk-zkvm/src/spine_forks.rs), [Spined](../../panzk/crates/panzk-zkvm/src/spined.rs), [node backend](../../dreggference/crates/dreggference-node/src/settlement.rs) | The daemon applies checkpoints to a linear host. I found no Rust caller installing ForkTracker in the daemon. Define which effects stay pending across branch switches, what survives a restart, and the policy for irreversible consumption. The tracker's depth cut is a local policy. |
| Solana | [Votor](votor-finality.md), [rank schedule](../../consensus/research/epoch/README.md), [bank and marker replay](frozen-bank.md) | Authenticate the snapshot that sets future voting power and use the epoch of the certificate target. Cover skipped slots, slow finality, deployment history and recovery. |
| Ethereum | [Two-period replay](ethereum-finality.md), [historical queries](history-queries.md), [wire evidence](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs) | Make the verified execution block the only source of a production query tip. The captured mainnet receipt and Anvil workshop fill belong to different chains. Domains 8453 and 4663 are derived from a final state of Ethereum's by [RollupL2Bridge](../../dreggference/lean/Dreggference/Finality/RollupL2Bridge.lean) ([what it leaves open](fill-finality.md)). |

The [native cursor proof](../../panzk/crates/panzk-zkvm/src/spine_sheetpan.rs)
checks nullifier freshness and accounting for the named fee. It leaves
turn validity and the actual charged fee to the full host. Spined exports
a last-step proof that must be resupplied after restart. Its [registered
transition stream](../../panzk/crates/panzk-zkvm/src/spined/transition.rs)
already checks local succession and saves a cumulative receipt across
restart. The stream has no checkpoint or vault authority. Reuse the
persistence pattern without silently promoting the stream.

## Two existing destination contracts

* [Solana instruction 91](../../dreggference/crates/dreggference-program/src/spine_vault.rs)
  accepts direct validity or a paired accumulator and whole-tip stage.
  It also enforces the domain cap. The SDK already builds both variants.
* [The Lean EVM bridge](../../dreggference/lean/Dreggference/Evm/DreggFiSpineBridge.lean)
  derives the statement for `settleSpineTipVerified` and calls the proof
  verifier. ReverseOrigin
  currently authorizes its bank root through a signer. Trace how the
  authenticated target outcome enters that exact statement and discharges
  the [interchain model's VerifyRel](../../dreggference/lean/Dreggference/InterchainConservation.lean).

[Fill finality](fill-finality.md) records the different statement encodings.
An accumulator, a native cursor or a proof for another tip cannot stand
in for the remote event. The [cross-anchor bridge](../../panzk/crates/panzk-zkvm/src/layerless_bridge.rs)
already constructs native turns and Solana outbox witnesses.

## Sibling code worth integrating

* `~/dev/lean-Solana-client` at `bd073d9` has snapshot decoding, epoch
  stake accounting, Alpenglow ranking, fast and slow BLS checks, block
  replay and a voter. Start with `client/RunReplay.lean` (signersFor,
  epoch processing and finalProven callers), `lib/Solana/Alpenglow.lean`,
  `lib/Solana/Epoch.lean`, `tests/bls.lean` and `tests/block.lean`.
  Compare it to Agave on the same inputs. Check invalid key filtering
  before duplicate removal, activation, rewards and the exact epoch
  schedule. The mainnet block and stake file under tests/blocks are
  separate fixtures. Their filenames alone do not establish a join.
* `~/dev/breadstuffs/eth-lightclient/src/store.rs` uses a
  WeakSubjectivityStore to issue TrustedCommittee values. Reuse its
  separation of pinned bootstrap, advancement and execution verification.
  Check fork coverage and imported types before reuse. The older Solana
  Tower model does not describe the captured Votor banks.
* [QSAG](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/docs/QUORUM_AND_CONSENSUS_SCALING.md) has
  committee aggregation, custody and handoff machinery. Its mock
  Alpenglow traffic is a different signature system. Existing foreign
  chain certificates must still verify under the native rules.

The common interface belongs at the [requested judgment](judgment-plans.md),
with domain-specific evidence and explicit time, premises and disclosure.
A usable integration must restart independently, preserve pending rights
through a competing history and deliver the exact funded outcome once.

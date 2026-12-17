# Ethereum finality for SOL → ETH

16 December 2026 · [native offline replay](../../consensus/src/bin/eth-replay.rs) · [verifier](../../consensus/src/bin/eth_replay/mod.rs) · [mainnet fixture](../../consensus/research/eth/mainnet.json) · [historical queries](../../consensus/src/query.rs) · [relay](consensus.md)

**Result.** One pinned mainnet beacon header authenticates two successive
sync committees, a finalized execution block and a transaction with a successful
receipt in its parent. The transaction is an unrelated public example. The
workshop vault evidence still comes from Anvil. There is no live bridge,
checkpoint program update, proof circuit or transfer in this experiment.

## Replay the captured payment

From a private workshop checkout on hbox run

```sh
CARGO_BUILD_JOBS=2 SWARM_MEM_MAX=4G swarm-build cargo run --offline \
  --manifest-path consensus/Cargo.toml --bin eth-replay -- --controls
CARGO_BUILD_JOBS=2 SWARM_MEM_MAX=4G swarm-build cargo test --offline \
  --manifest-path consensus/Cargo.toml --bin eth-replay
```

The Rust binary embeds the captured fixture and uses local evidence only.
The offline commands require cached Cargo dependencies. SSZ reconstruction
and signing-domain checks feed subgroup-validated `blst` verification;
canonical RLP and Patricia lookup adapt the existing wire verifier. The
`blst` dependency uses `no-threads`. The earlier Python replay supplied the
historical baseline; no Python process or proof result authorizes this run.
The trust input is the finalized beacon
**block root** at slot 15867904,
`0x173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44`.
[Lodestar](https://lodestar-mainnet.chainsafe.io/eth/v1/beacon/headers/15867904)
and [PublicNode](https://ethereum-beacon-api.publicnode.com/eth/v1/beacon/headers/15867904)
both reported this root as canonical, finalized and execution-valid at
capture. This is an explicit historical trust assumption. Agreement between
public APIs cannot establish a trusted checkpoint for deployment.

| Period | Signature slot | Signed slot | Finalized slot | Participation | Action |
|---|---:|---:|---:|---:|---|
| 1937 | 15870424 | 15870423 | 15870336 | 512/512 | Authenticate the period 1938 committee |
| 1938 | 15876206 | 15876205 | 15876128 | 511/512 | Verify with the newly authenticated keys |

The second finalized header commits to execution block 26635692,
`0x86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3`.
Hashing both Osaka headers and checking the parent link authenticates 26635691.
At RLP index 2, separate transaction and receipt trie proofs recover
[the pinned type-2 transaction](https://etherscan.io/tx/0xb9464fb6d3fdd4539d7fae7f3d854cf94eda093b65b06079b5eb289a4db0b143)
with [value](https://eips.ethereum.org/EIPS/eip-1559) 180971000000000000 wei
and [status](https://eips.ethereum.org/EIPS/eip-658) 1. The receipt alone
doesn't carry that value. Neither opening proves a Dregg reservation or a
recipient's net balance change.

The offline run passed 12 rejection controls covering a changed anchor,
each committee branch, truncated finality branch, wrong period, future slot,
341 participants, changed payload block hash, retired keys, reversed ancestry
and either missing trie leaf. The replay fixes a historical cutoff at slot
15879380 and accepts only two strictly advancing Fulu updates with all three
slots in the expected period. These constraints are sufficient for this
capture. They sacrifice liveness near boundaries. Native tests also reject
an altered signed proposer index, a malformed signature, surplus proof nodes,
an unknown fork and committee fields in the finality-only projection. Five
tests passed on hbox in 0.73 seconds using the exact native source in an
isolated minimal crate; this was not a whole-workspace check.

The binary has no durable store, live clock or rebootstrap procedure. Its
only input is the embedded fixture and `--controls`; it is not an arbitrary
untrusted-JSON service. RLP lengths and schema arities are bounded, but a
future external-input interface also needs envelope and allocation bounds.

### Fixture provenance

* PublicNode supplied the [bootstrap](https://ethereum-beacon-api.publicnode.com/eth/v1/beacon/light_client/bootstrap/0x173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44)
  and [two updates](https://ethereum-beacon-api.publicnode.com/eth/v1/beacon/light_client/updates?start_period=1937&count=2).
  The second was projected to a finality update by omitting both fields for
  period 1939. Servers can replace their preferred updates or prune records.
* `eth_getBlockByNumber` on [PublicNode execution RPC](https://ethereum-rpc.publicnode.com)
  supplied the two blocks, encoded with the workshop's
  [21-field encoder](../../dreggference/scripts/solana_fill_evidence.py).
  For the parent, raw transactions came from [beacon slot 15876127](https://ethereum-beacon-api.publicnode.com/eth/v2/beacon/blocks/15876127)
  and receipts from `eth_getBlockReceipts("0x1966dab")`. Rebuilding both
  hexary tries with RLP-encoded transaction indices reproduced the execution
  header roots. The fixture retains only the RLP nodes opening index 2.

## Minimal production transition

For an already trusted finalized header covering the publication, its
execution opening and ancestry suffice. Otherwise bootstrap once and request
an ordinary finality update in the same period. Crossing a period requires
authenticating the next committee first. The relevant specifications are
[initialization](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/altair/light-client/light-client.md)
and the [sync protocol](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/altair/light-client/sync-protocol.md).

1. Pin network, genesis time and validators root, preset, fork schedule and
   a recent finalized checkpoint independently. Enforce a local
   [weak subjectivity policy](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/phase0/weak-subjectivity.md)
   including recovery after an extended outage. Bind chain ID, scope,
   vault, code hash and expected order separately. Verify the bootstrap
   beacon header's SSZ root against the checkpoint, validate its execution
   opening, then prove the **current** ordered committee under its state root.
2. Keep the finalized header, current committee and optional next committee
   in rollback-protected storage. A mainnet period spans 8192 slots. Check
   `local_slot >= signature_slot > attested_slot >= finalized_slot` and
   relevance. Select the committee by **signature** period, permitting only
   the stored finalized period or its immediate successor if already known.
   Compute the signing domain from the fork at `signature_slot - 1`, genesis
   validators root and domain type `0x07000000`. Verify the BLS aggregate
   over the attested beacon signing root with at least 342 of 512 positions.
   [Repeated public keys are legal](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/altair/beacon-chain.md#get_next_sync_committee).
   Preserve bit order and multiplicity.
3. Validate both headers including their execution openings. Require a
   real finality branch from the finalized beacon root to the attested
   state. Prove any offered next committee under that same state, checking
   equality if already known for its period. Use normal update eligibility.
   Learning a missing next committee with finalized and attested slots in
   the same period can be useful even without a newer finalized slot.
   Promote next to current **only when finality crosses the period**.
   Never roll back the finalized slot. Publish each accepted state atomically.
4. Only the normally finalized execution hash authorizes an execution
   query. Optimistic updates track a head. Timeout-based force updates can
   promote an attested header without a finality proof. Keep such paths out
   of the settlement store, including its committee history. Missing
   evidence, low participation and nonfinality mean wait or recover.

This inherits Ethereum light-client assumptions about sampled committees,
honest validation of signed states, validator key registration, BLS and
hash binding. It verifies a commitment to the chain's finalized checkpoint.
It does not replay Casper votes, validator transitions or EVM execution.

### Select paths by fork

The [mainnet config at ca97b3d0](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/configs/mainnet.yaml)
sets Fulu to epoch 411392, version `0x06000000`, and leaves Gloas at the
disabled epoch. State paths use the slot of the state being opened.
Execution paths use each header's own slot. Normalize upgraded branches
only with the prescribed zero padding. Reject unknown schedules.

| Format | Current / next committee | Finalized root | Execution commitment under body |
|---|---:|---:|---|
| Deneb | 54 / 55 | 105 | 17-field payload header at 25 |
| Electra and Fulu | 86 / 87 | 169 | Same payload header at 25 |
| Gloas draft | 2945 / 2946 | 735 | Bid's **parent** execution hash at 2856 |

These are generalized indices from [Deneb](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/deneb/light-client/sync-protocol.md),
[Electra](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/electra/light-client/sync-protocol.md)
and [Gloas](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/gloas/light-client/sync-protocol.md).
The draft [header construction](https://github.com/ethereum/consensus-specs/blob/ca97b3d0a31d40af10f3ea8278f596d368e294df/specs/gloas/light-client/full-node.md)
commits to the execution parent selected by that beacon block. Wait until
that authenticated execution chain covers the target. A bid for the current
payload is insufficient. An upgraded Deneb-through-Fulu header instead opens
the payload block hash directly at 812. Recheck both consensus and execution
fork rules before adding support beyond this capture.

## Connection to the workshop

Use the finalized execution hash as the interface. Verify the raw header by
Keccak, recover its height and time, and combine these with local policy for
`query::TrustedTip`. Never equate the payload's SSZ transaction or withdrawal
roots with the execution header's trie roots. Walk parent hashes down to the
**publication** height with `Plan::verify`. The [wire verifier](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
checks the exact reservation, vault account and scope, receipt paths and
frontier. It permits same-block publication or a fill in the direct parent.
A later finalized tip cannot relax that ordering rule. A negative requires a
post-expiry storage gap. Keep payment consumption and replay protection
separate. This native example ends before the workshop adapter: it prints
the authenticated historical result but does not construct a `TrustedTip`,
accept workshop settlement evidence or change the consumer's trusted store.

### Breadstuffs findings at 93f2893d8

These are historical source findings, not an audit of every later revision.
The native replay uses the BLS aggregate pattern inspected there and adapts
the workshop wire parser; it does not link the Breadstuffs light client or
its Lean-backed decision layer.

* Reusable components include `eth-lightclient/src/ssz.rs`, beacon and committee hashing,
  `compute_domain`, `compute_signing_root`, `sync_projection` with its
  `blst` checks, the Deneb payload hash in `execution.rs` and the branch
  reconstruction helpers. Enforce input bounds, sizes and fork-specific
  depths at decode. The old high-level decisions depend on a Lean archive.
* Replace the store logic. `bootstrap_committee` proves **next** from a
  pinned state, `advance` increments the period per call, and its update
  lacks signature slot and attested execution opening. The caller supplies
  a fork version. These choices cannot implement the transition above.
* In `metatheory/Dregg2/Bridge`, `LightClientEth.eth_no_forgery` and
  `LightClientEthGate.ethVerifyDecision_refines` concern the supplied
  committee, domain and true cryptographic projections. Rotation binding
  uses an opaque committee root and equal-depth branches. Neither theorem
  authenticates the initial committee or derives a sequence of legal periods.
* I separately replayed the July `tests/fixtures/e2e_mainnet.rs` data with
  Python SSZ and BLS, assuming its period 1799 attested state root. Its
  next-committee branch, 397/512 aggregate over slot 14751307, finality at
  14751232 and execution branch for 25514839 checked. That fixture omits
  authentication of the earlier attested state. The December capture above
  exercises that missing handoff from an externally chosen beacon root.

# Cold succession into the fill adapter

15 December 2026 · [relay](../../consensus/src/lib.rs) · [process](../../consensus/src/main.rs) · [controls](../../consensus/tests/relay.rs) · [bridge gaps](solana/BACKLOG.md)

**Result.** A private four-key relay can replace the locally chosen target
block hash for one more update. The client trusts a predecessor, its relay
keys, policy and local clock. It still depends on the relay for execution
validity and finality. There is no Ethereum or Solana consensus proof here.

The [historical query frontend](history-queries.md) starts at an accepted
execution tip. The [Ethereum replay](ethereum-finality.md) and
[Solana certificate replay](votor-finality.md) check separate archived
chain data. The [bank binding experiment](solana-bank-binding.md) separates
the real footer from a modeled account transition.
[Native costs and circuit estimates](finality-cost.md) distinguish
what can be reused between updates from what still has to be proved.

## Executable record

On hbox in a private checkout of workshop 1998a414 plus this crate, run

```sh
cd consensus
export CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=8G
swarm-build cargo nextest run --offline --locked -j2 --success-output immediate
swarm-build cargo clippy --offline --locked --all-targets -- -D warnings
```

Four tests passed and Clippy passed. Native strict Ed25519, SHA-256 and
Keccak-256. No PanZK security profile or proof generation in this run.

* Anvil DRGFEV04 contains the block 9 fill and block 10 publication.
  The height 8 test anchor uses a transcribed parent hash and modeled
  timestamp, network and keys. The SDK export supplies the independent
  596-byte reservation. The original pin supplies static vault policy.
  A new process reads stored 9, verifies 10 with a disjoint rotated set,
  then [wire](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
  checks account, code, scope, parent, both receipt paths and frontier.
  Result at 10 was index 5, count 6, amount 100. The target v4 pin is
  used only for output comparison. These are replay controls from one
  capture, with no independent observation of Anvil finality.
* A second history uses empty.bin and its own modeled parent at 3.
  At 4 the same order has a storage gap at 1797339502. A corrupted
  path fails. This distinct history says nothing about absence at 10.
* Exact 4/6 fails, 5/6 passes. Changed network, policy, predecessor,
  header, next weight, duplicate key, invalid member, repeated signature,
  retired keys, stale/future clock, wrong order and replay as a new step
  fail. Competing rotations for one block verify separately. The second
  loses across restart. A distinct fork with two 5/6 certificates yields
  the two double-signing keys of combined weight 4/6.

## Contract and limits

Seed one operator-controlled directory with one decimal height filename
containing the independently held Borsh State. Run the binary as

```text
checkpoint-relay DIR PRIOR_HEIGHT NOW MAX_AGE HEADER CERT step
checkpoint-relay DIR PRIOR_HEIGHT NOW MAX_AGE HEADER CERT fill|empty ORDER EVIDENCE
```

NOW and MAX_AGE are local policy in seconds. HEADER is raw 21-field
Osaka RLP. Check parent, exact next height and increasing timestamp
within the local window. Only these header fields are interpreted for
succession. Hash all bytes. State (364 B) carries network, Spine scope,
chain ID, vault, code hash, height, time, block hash, prior state ID and
four ordered (key, weight) pairs. Certificate (416 B) supplies the next
table and four old-key signature slots. Zero signature means absent.
See State::id and statement for domain strings. Every signature covers
both IDs. The prior denominator is fixed, positive and summed in u128.
Rotation takes effect on the next vote. No self-enrollment by a new set.

Two strict supermajorities of one set intersect in more than one third
by weight. Safety requires less than one third faulty weight at every
handoff, honest validation of the entire proposal including membership,
durable one-vote discipline per predecessor, uncompromised old keys
through the trust window and binding hashes. Disjoint committees inherit
safety only via that signed handoff. An old supermajority can rewrite an
isolated client's suffix. State::equivocation needs both certificates.
It cannot discover a hidden fork or adjudicate it.

A complete synced file is linked without replacement at the next height
before success. Exact historical retries recheck and return the same
decision. This is an append-only history, with no latest-head assertion
or payment replay protection. Protect that directory from rollback,
deletion and other writers. Independent directories can disagree. A crash
can leave a temporary file. Progress needs responsive signing weight
above two thirds, delivery before expiry and retained headers, certificates,
receipts, storage paths and frontier. No availability guarantee follows
from signing. Missing evidence or timeout cannot authorize a refund.

After local acceptance, fill/empty print the [adapter](../../dreggference/crates/dreggference-fill-adapter/src/lib.rs)
account data as hex. DRGXCP01 || scope32 || block32 || chain8 BE ||
vault20 || code32. The adapter still needs a read-only account owned by
its checkpoint program. No account write, deployment or transfer here.
The [reverse path](../../dreggference/scripts/reverse_origin.py) instead
hashes selected 197-byte records with program, genesis, PDA and outcome.
A local publisher authorizes the tree via publish(bytes32). Its outcome
time and EVM clock do not authenticate a slot, bank, account completeness
or ancestry. A native solution needs a finalized bank plus a verified link
from that bank to these exact account bytes.

## What earlier work supplies

Source inventory at MiniDregg 3cfc12070 and Breadstuffs 93f2893d8.
These are readings of the sources, without rerunning those projects.

| Source | Established relation and remaining input |
|---|---|
| Mini Selvage/LightClient, Sound, FS, Grinding, Knowledge | Ordered seams and aligned folded claims. Phantom example defeats deterministic one-shot inference. Random schedule soundness, FS transcript derivation, grinding budget and committed-word extraction have distinct hypotheses. None defines a chain's vote predicate. |
| Mini Kernel/ReplicatedSettlementFinality | Intersecting quorums with compatible durable prefixes across epochs, recovery from the finalized log. Progress separately assumes online quorum, delivery and responses. |
| Mini Kernel/AuthenticatedSettlementFinality | Authority root, live versioned keys, epochs, slot and candidate bound to votes. Safety conditional on signature origin, no forgery and issuance discipline. Our static-key slots lack that credential and revocation layer. |
| Breadstuffs circuit/tests/eth_lightclient_proves.rs | Checks committee count 342 through 512 and branch shape. BLS_OK, FIN_OK and EXEC_OK are supplied verdicts. |
| LightClientEth and EthGate | Aggregate over attested header, finalized beacon branch into attested state, execution branch into finalized body under abstract crypto. Committee rotation separately needs the next-committee branch against an authenticated state root. Gate projection alone cannot establish those inputs. |
| circuit/tests/solana_lightclient_proves.rs and LightClientSolana | AIR folds stake rows into root and denominator. Compare to independent anchor. Rooted numerator and ED_OK, ROOTED_OK, AUTH_OK remain inputs. Lean requires distinct authorized rooted stake strictly above two thirds under its crypto leaf. |
| LightClientMpt and MptGate | Account and storage paths relative to a trusted state root, token and slot under hash assumptions. A finalized execution header must supply the root. |
| LightClientTendermint, Gate and Skip | Adjacent validator commitment, signatures, voting power and time. Skipping also needs overlap against the trusted set. |
| LightClientMina and MinaGate, LightClientMidnight | Anchor and segment with proof-verification leaf, or weighted authority signatures with round and era. Abstract leaves and decision projections require concrete authentication. |

## Proof-carrying step

[EndpointCall](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs) expects
pre_root and settled_root = program hash(before || after). State::endpoints
exports both SHA-256 state IDs as four LE u64 words each. The receiver
must recompute before from its own stored state and after from the supplied
successor. Pin the verifier program, entry, arguments, success and fuel.
Require that its witness opens both IDs and proves the complete transition
including signature checks, membership, weights, header linkage and rotation.
Keep the independent clock check local. A hash-only endpoint program or
a proof of tally arithmetic cannot replace advance. No such guest is wired yet.

Once checked, publish one successor and derive adapter bytes from that
same opened state. Keep the existing order and evidence checks. To remove
relay trust, replace the vote relation with native finality, authorized
period changes and a binding from finalized execution payload to the
exact execution block hash. Require ancestry coverage of the target
block when finality skips it. Proving the relay alone retains its trust model.

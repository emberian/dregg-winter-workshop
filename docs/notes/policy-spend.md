# How much does a SemVM policy add to a private spend?

Keep the ordinary spend on the fixed Quarter circuit. For a policy lock,
**one prover with both witnesses** can in principle put both computations
in one masked table. The present fill policy pushes the opening up one
size. The useful comparison is about **38 kB extra** for that policy in
one proof versus **97 kB extra** as a separate compact proof. The
two-proof test below ties a public fill amount to a recipient's invoice.
The joint estimate excludes new constraints for a private policy lock.

## Check what the recipient actually receives

```sh
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example policy_spend --features policy-spend
```

The [funded example](../../panzk/crates/panzk-zkvm/examples/policy_spend.rs)
builds a local depth-16 tree with two test deposits, 70 and 50. It proves a
[Quarter spend](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
paying 100 to the recipient, 19 change and 1 fee. No public withdrawal
occurs. A recipient with the expected asset, owner root and salt checks
the standard note commitment in output zero against their invoice. The
verifier compares its full 128-bit amount to the widened 16-bit fill.

The pinned book, proved under `SemHidingPolicy::Compact`, must return success on the expected facts
and window. The verifier recomputes the supported and possible masks,
requires fill authorization and checks the bus result. This experiment
uses the bus salt position for a **public context**, the domain-separated
hash of the vault spend digest. This binds the policy result to all
public spend fields. It provides no extra secrecy for the bus payload.

All four competing spends must verify separately against the same root.
Only the first can satisfy both checks with the original policy proof.

| Candidate | Invoice matches | Bus matches |
| --- | --- | --- |
| Expected payment | Yes | Yes |
| Pay 99 and return 20 change | No | No |
| Redirect 100 to the payer | No | No |
| Replace only the memo hash | Yes | No |

The invoice check is essential. Anyone with the supplied public facts
can generate another policy proof for another digest. This is a recipient
acceptance test for ordinary notes. It neither imposes a policy on their
owner nor authenticates those facts. A live vault must check accepted
roots and nullifier freshness and settle only once. No chain state changes
in this test.

## Reproduce the capacity test

```sh
DSIG_THREADS=2 DSIG_SLAB_TRACE=1 cargo run --profile test -p panzk-zkvm --example policy_spend
```

The [example](../../panzk/crates/panzk-zkvm/examples/policy_spend.rs)
executes the pinned fill book, proves and verifies it with `SemHidingPolicy::Compact` and
reuses its actual tiled segments with the
[Quarter layout](../../dreggference/scripts/note_frontier.py).
The slab trace supplies the seven standalone coprocessor slot counts.
The example tests placement and estimates wire size for the union.
It does not generate a joint proof.

| Standard128, reduced fibers | Live words | Coprocessor slots | Batch slots | Aligned bank words | Expected opening B | Estimated proof B |
|---|---:|---:|---:|---:|---:|---:|
| Quarter | 6,176 | 538 | 40 | 2,944 | 72,188 | 93,860 |
| Fill alone | 1,244 | 627 | 40 | 3,392 | 72,188 | 97,268 |
| Union at 21 bits | 7,420 | 1,165 | 42 | 6,080 | 85,374 | 132,126 |

At 20 bits even the live words plus the unrounded joint mask bank
need 7,420 + 5 × 1,205 = 13,445 words against 9,216 usable. At 21
bits, 48 × (512 − 64) = 21,504 words are usable. The
[allocator](../../dsig-v2/crates/dsig-slab/src/layout.rs) actually places
the pieces and the bank within the index limit. Both schedules use log
inverse rate 9, folds [6], 18 grinding bits and 58 draws. The encoded
domain doubles. Merged paths vary with the transcript. Expected bytes
use the PCS estimator with five words recovered per distinct leaf.

The union carries forward both standalone prefixes (21,672 and 25,080 B)
and the standalone mask counts. Savings of 59,002 B relative to separate
proofs come from replacing two openings with one larger opening. Recompute
shapes on the combined layout, especially wiring and link rounds, then
charge binding constraints, framing, public data and settlement. The
[whole-view hiding obligation](veil-hiding.md) remains for the new batch.

## Which code should meet?

1. Keep membership, ownership, scope, absolute-position nullifiers,
   common asset, bounded conservation, outputs, fee and exit in the
   [fixed relation](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs).
   Ordinary real inputs require zero tags today. A new version must
   authenticate the policy lock from each typed input and require the
   designated book and successful branch. An ordinary proof must never
   unlock it. Avoid a VM trace on ordinary transfers.
2. Lift [Relation::plan](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
   and [SemVmProgram::prove_zk_with_shape](../../panzk/crates/panzk-zkvm/src/sem_vm.rs)
   into preparation and replay phases. Allocate the segments together
   before deriving pointers and wiring. Remap segment IDs, including the
   fixed permutation host. Constrain equality of the actual spend fields
   and policy operands through shared wiring. Bind the version, artifact
   and book digests, schedule, spend statement, VM statement and expected
   state transition before sampling challenges.
3. Call [commit_uniform_with_params](../../dsig-v2/crates/dsig-slab/src/zk.rs)
   once on all data and ordered mask shapes. Run the spend rows, wiring,
   permutations and VM coprocessors through the same `run_hidden` sequence
   and batch once. Mirror this in the verifier with locally pinned shapes
   and `finish_uniform_encoded`. Check a mismatched debit, replaced
   recipient, wrong book, stale state and omitted policy all fail before
   atomically consuming nullifiers and updating outputs and policy state.

The [fill fixture](../../panzk/crates/panzk-zkvm/src/defeasible_intent.rs)
has public packed arguments. Its 16-bit fill field would reveal an amount
and cannot represent a general 128-bit EVM note amount.
It does not authenticate price, time or credentials. For private amounts
move the operand to private wires, use full width or prove a range, and
authenticate the facts and any prior state independently. Sharing a
commitment alone proves no equality between unrelated cells.

For **independent provers**, require both proofs against the same scoped,
freshly salted effect commitment, with each relation checking its opening.
Include the lock, order, applicable amounts and asset, recipients, fee,
expiry, state and replay context. Agree on which witness fields the parties
can share. If neither can learn the other's opening, a separate protocol
for linking private values is needed. A receipt verifier cannot merge two
already sampled transcripts into one masked opening. The existing
[cell port](../../panzk/crates/panzk-zkvm/src/pool5_cell_port.rs) checks
raw note witnesses at its host boundary and uses a different note format.

On December 15 the funded run produced a 94,040-byte Quarter payment
and a 97,784-byte policy proof, 191,824 bytes together. Underpayment,
recipient substitution and a changed memo all failed the composed check.
This verifies the invoice locally. The policy amount is public. A host
still has to consume the transfer and install its effects.

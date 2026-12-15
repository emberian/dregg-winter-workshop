# Reusing checked zkLean parents

The receiver of a zkLean proof can retain **96 bytes of digest data per
export** and drop the parent's certificate before checking another link.
This costs one 48-byte proposition commitment and one 48-byte goal hash,
plus map overhead and the verification context. Sharing a premise across
two proofs does not divide its validity between the two consumers.

This is the disjoint theorem route for [R041-2](market-log-dec15.md).
The [resource DAG](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) now
accepts only SemVM transition certificates. CapTP and the resource
accountant consume that type. A proposition's four hash words have no
interpretation as an epoch, a balance, a state tag or a history. Paying
for a theorem still needs a separate policy, funding and one-use check.

## Receiver API

Create a [TheoremDag](../../panzk/crates/panzk-zkvm/src/dag_pcd/theorems.rs)
from the receiver's chosen environment and profile. Submit the exact
goals derived from its own declarations in any topological order.

```rust
let mut dag = TheoremDag::hiding(trusted_env, BinZkProfile::Everyday80);
dag.verify(&p, &hypothesis)?;
dag.verify(&p_implies_q, &implication)?;
drop((hypothesis, implication));
dag.verify(&q, &terminal)?;
dag.verify(&q, &exportable)?;
```

The verifier checks the zkLean domain, ordinary theorem entry, expected
goal, environment and proposition schema. Every import must match a
previously checked export. The book binds the ordered ports and the
exported goal. A terminal needs no export. A derived node may have
imports followed by exports usable by later proofs. Repeated export
commitments are refused. A failed check publishes nothing and leaves
the accepted node count unchanged.

Use `TheoremDag::with_budget` for a bounded DAG with the node profile
selected by `DagPcdSecurityBudget`. Each accepted proof costs one node.
An extra reference to a previously admitted export costs none. This
count measures the accepted proof graph, excluding refused attempts.
The existing [three-certificate linker](../../panzk/crates/panzk-zkvm/src/zolean.rs)
uses the same checker internally. It also supports the caller's explicit
transparent target. That API pins the final goal and checks each closed
parent against its required import slot, so callers need no separately
specified intermediate proposition.

## One run on the Lean export corpus

The [test](../../panzk/crates/panzk-zkvm/src/zolean_export.rs) builds
the 262-entry trusted prefix ending before `ZoleanCorpus.lemma1`.
Neither lemma is admitted in the prefix. Independent producers prove
`ChainP` and `ChainP → ChainQ` in 395 and 512 facts. Both downstream
certificates conclude `ChainQ` under the same two imports. One terminates,
and the other publishes a fresh reusable export. The receiver drops
the decoded parents and both wire buffers before checking either child.

| Profile | Shared parents B | Terminal B | Exportable B | Full three-proof check | Both children after parent admission |
|---|---:|---:|---:|---:|---:|
| Everyday80 | 1,164,304 | 348,624 | 348,848 | 52 ms | 22 ms |
| Standard128 | 1,391,840 | 407,936 | 405,280 | 53 ms | 23 ms |

The complete certificate lengths vary with random coins. These are
single local measurements from a scoped rustc harness with warm PanZK
dependencies. The timings exclude decoding, environment setup and
proving. The last column excludes the initial two parent admissions.
The Standard128 run exercises a 126-bit target and four accepted nodes
and refuses a fifth proof. Controls cover missing parents, changing the
environment or goal, using a resource schema, duplicate exports and
swapping two known imports on the same proof.

```sh
DSIG_THREADS=2 "$TEST_BINARY" --exact \
  zolean_export::tests::zolean_export_incremental_multi_lemma_zk_linking_without_reproving_lemma1 \
  --test-threads=1 --nocapture
```

Use the zkVM library test executable. Checked state is local to this
receiver. A new receiver must verify dependencies or rely on an
independently justified checkpoint. There is no recursive compression
here. The construction still relies on the trusted environment, zkLean
book semantics, proof soundness and binding of the requested statement
and salted ports. Reusing identical public commitments reveals common
dependencies. Joint hiding of linked transcripts remains open.

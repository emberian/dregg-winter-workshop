# What can a Dreggnet validator forget at an epoch boundary?

**Batch conservation within a block first.** A validator that checked the
previous state can consume a shared opening immediately. A peer starting
from genesis needs evidence of the transitions that produced that state.
Keep an epoch as an accounting window over consecutive blocks. Preserve the
protocol's actual era changes, including fees and expiry, inside the window.

## One useful control

[Spined's settlement RPC test](../../panzk/crates/panzk-zkvm/src/spined.rs#L3109-L3374)
uses Uniform Standard128. It accepts a single Bushel co-receipt, refuses
replay and a changed fee, accepts a four-party batch, then applies a block
with one conservation claim, two nullifiers and two new commitments. Reopen
checks the state view, MMR peaks and spent set. **The five Bushel log entries
precede the block.** Its application leaves the log head unchanged. A history
over just the block's turn list would miss those earlier RPC mutations.
Either include such mutations in the authenticated ordering or explicitly
exclude those services from the history claim.

The [block-only regression](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs#L5249)
starts two hosts from the same Spined genesis. One processes the single
receipt and the four-party ring through the direct Bushel methods. Both
apply the same content-bound block. The test requires identical checkpoint
results, spine state and Sheetpan cursors, then checks all ten input
commitments against the two Bushel spent sets. Only the host missing the
earlier operations accepts the single receipt again. This models a peer
given an incomplete history. The normal journal replay test above includes
the two operations. Run `standard128_checkpoint_omits_prior_bushel_receipts`
with `--nocapture` for the three encoded request sizes before TCP framing.

The [three-turn test](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs#L5172-L5244)
checks order, omission, unauthorized mint and unchanged state on failure.
Its [fixture](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs#L4348)
uses Everyday80. Use its negative cases with the RPC profile. The existing
batch builder takes every member's private legs, so measure independently
produced proofs separately. A payer who goes offline after sending a proof
has made no commitment to answer a later opening challenge.

## Where evidence can shrink

| Mechanism | Work shared | Work still required |
| --- | --- | --- |
| [Batched checkpoint](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs#L3143-L3225) | One slab opening for ordered compatible claims | Check each envelope, authority where applicable, era fee, conservation statement, ephemeral links, eternal and mortal spends, commitment updates and DPWT content against local chain state and validator time. |
| [Recursive claim folder](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs#L866-L939) | Fold deferred public evaluations by matrix ID and decide the roots against public oracles | The builder runs child verification on the host and passes an empty sumcheck list to the circuit. Bind the ordered expected child digests independently and account for every remaining child check. This API consumes SemVM BinPCS children, so applying it to spine slab proofs requires a new connection. |
| [DAG frontier](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs#L2318-L2426) | Check each distinct included ancestor once at a reconvergence | The linked verifier requires earlier indices for every import and checks every supplied node. A warm cache needs a separate check against previously accepted exports under the same domain, policy and environment. Pin the requested tip and allowed sources externally. |
| [Sheetpan cursor](../../panzk/crates/panzk-zkvm/src/spine_sheetpan.rs#L231-L271) | Group up to 64 eternal insertions per proof and accumulate declared fees | Pin the prior cursor and authenticate the state view. Verify the actual charged fee and its originating turns separately. A block without insertions carries its fee forward. |

The [Standard128 diamond](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs#L2834-L2915)
makes the distinction concrete. The builder [checks parents in Rust](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs#L2146-L2179).
Checking the tip alone verifies its local relation over committed inputs.
Full closure checks four certificates and four edges. With both branches
already authenticated, the marginal work would be one certificate and two
edge lookups. The fixture's merge yields 150 + 175 + 25 = 350, counting
genesis twice. Unique deltas total 250. A shared ancestor can be checked once
while its value is still counted twice. Keep a canonical spend order and
reject conflicting uses across branches.

For comparison keep Uniform Standard128 on every hiding proof. Separately
report the [whole-cone budget](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs#L92-L157).
Under its union bound, 2²⁰ terms at 128 bits give only a 108-bit bound.
The zero-loss policy selects Qrom148 for that cone. Count cumulative
dependencies across epochs unless a separately authenticated checkpoint
actually resets the assumption.

## Price a restart and a new peer separately

The following byte counts come from the codecs, before outer transport.
They exclude proof payloads where indicated.

* [Batched RPC request](../../panzk/crates/panzk-zkvm/src/spined.rs#L2432-L2448)
  costs 10 B plus serialized block and shared proof. The opcode, flag and
  two length fields stay on the wire.
* A [state view](../../panzk/crates/panzk-zkvm/src/spined.rs#L716-L751)
  costs 356 B. A [tip with checkpoint](../../panzk/crates/panzk-zkvm/src/spined.rs#L1539-L1561)
  costs 243 B plus 4 B and the serialized proof per Sheetpan block.
  That includes two 82 B cursors, a 50 B tip, a presence byte, a length
  and the 24 B checkpoint header. For 0, 1, 64 and 65 eternal insertions
  the proof counts are 0, 1, 1 and 2. Count separately per spine block.
  The daemon checks the latest step at Qrom128. A valid step from a
  peer-selected predecessor gives no independent history anchor.
* [Local recovery](../../panzk/crates/panzk-zkvm/src/spined.rs#L1684-L1724)
  scans the journal, including 54 B framing per tagged record. The
  [snapshot test](../../panzk/crates/panzk-zkvm/src/spined.rs#L3054-L3106)
  expects 1, 0 and 3 re-executed mutations with a lagging, current and
  corrupted snapshot. Zero re-execution still reads the journal.

**Experiment.** Extend the RPC fixture to two consecutive blocks, then
windows of 1, 64 and 65 blocks. Increase tree capacity before scaling.
Compare separate proofs with shared openings at fixed effects. Record client
and prover CPU, peak memory, bytes sent by each party, validator time to
durable acknowledgement, journal and snapshot sizes, and time to the next
accepted spend. For a warm validator measure incremental work. Restart one
node from its snapshot and give a new node just pinned genesis and the
journal. Compare both with a separately priced trusted-checkpoint case
that also supplies authenticated state data and the tail. Record all state
downloads and keep the producers offline.

Require identical balances, spent sets, MMR peaks, era state, Bushel log
and chain work. Try a stale predecessor, omitted receipt, duplicate spend
across the cut and a withheld state chunk. A node missing data must report
that it cannot continue. Claim a cold-sync saving only when the new peer
can verify the declared history and process the next spend under the same
trust assumptions.

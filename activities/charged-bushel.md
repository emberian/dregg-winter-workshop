# A fixed charge for a model receipt after owner departure

The owner approves a particular action while the result is still
unknown. The owner selects a checker to decide whether one encrypted
projection was fulfilled. A separate holder can present both approvals
after a restart. The holder needs neither signing key.

## Decision

[AuthorizedCharge.lean](../panzk/lean/PanZk/Bushel/AuthorizedCharge.lean)
specializes [pricedResume](../panzk/lean/PanZk/Bushel/ResultCharge.lean)
to an exact debit chosen in advance. It requires approval of the same
form, captured grant, checker and membrane statement. The checker
endorses that mandate together with the parked evidence. Lean proves
the acceptance equivalence, fixes the resulting cell and debit, checks
the cumulative cap, refuses a later charge when a sibling has used the
remaining headroom, and rules out a second charge from the consumed
hole even after arbitrary sibling transitions and new suspensions.
All seven theorems passed the standard axiom check.

The model takes signature verification, statement commitment, an
ordered nonforking store and the tool verifier as host obligations.
It describes the write on the captured boundary and takes the current
spend as input. Rebasing a disjoint write onto a newer live heap and
authenticating a checkpoint remain host obligations.

## Native operation

1. Suspend an ordinary Bushel `ModelReceipt` form with a membrane and
   capability bounds. The form's tool-call identifier commits to the
   buyer's canonical request digest and pre-dispatch checker parameters.
   The owner tags the host-bound [model charge message](../panzk/crates/panzk-zkvm/src/bushel_host/agent/charge.rs)
   for one membrane statement, including its public inputs and outputs.
2. The designated checker runs [conditional_replay](../dreggference/crates/dreggference-node/examples/conditional_replay.rs)
   on the recorded R1 request and reply. The checker supplies the
   original receipt observation time. The owner's approval cannot depend
   on that future observation. The checker matches the returned request
   and receipt digests, parks the evidence, and tags the host-bound
   completion message. Bushel independently checks the pinned model
   receipt and worker ML-DSA-44 signature. The checker remains trusted
   for arithmetic replay, choice of verifier and observation time.
3. A fresh host restores the parked checkpoint and calls
   `resume_charged_model`. The [ordinary resume path](../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs)
   rechecks the membrane proof, capability identity, expiry, live
   cumulative spend and writable cell. This entry cannot transfer a
   capability. It consumes one pending hole, advances the agent's meter
   and emits the corresponding negative asset delta.

The amount represents a fixed Bushel charge for this one result. It
does not follow from the native query's zero fee. Verifying one answer
cannot earn a 24-projection voucher. Neither an external transfer nor
the absent buyer's decryption follows from the meter change.

The test replays captured traffic. The approving process receives the
request records and checker parameters without the future observation
time, and exits before the checker receives the answer. It does not
establish that the original remote worker waited for this approval.

Independent reviews prompted two checks. The formal transition now
records consumption in the resumed set, and the experiment considers
two parked calls competing for one live meter. The clearing circuit
computes price times quantity. The owner signs the full statement,
including both inputs and the resulting debit. Equality of unit price
and debit is specific to the single unit used here.

## Measured result

16 December 2026 on private persvati, Lean 4.37.0-rc2 and Rust 1.99.1.
The three fresh processes took **2.33 s** including native replay, with
845,724 KiB peak RSS. The sizes below cover the Bushel checkpoint alone.
Proofs, approval tags, trusted pins and captured traffic are separate.

| Checkpoint | Bytes | Cumulative spend |
| --- | ---: | ---: |
| Both forms suspended, owner exited | 150,546 | 0 |
| Checker verified projection 24 and parked both signed replies | 158,622 | 0 |
| Holder committed projection 24 while preserving sibling 23 | 80,193 | 2 |

The final process used no signing keys. It checked the output written
to the result cell and one negative two-unit asset delta. The three-unit
alternative for the same form cleared the underlying membrane and grant
and had a genuine checker endorsement. It failed without owner approval.
Changing the checker or its tag, dropping the grant and advancing the
era past form expiry all failed with unchanged checkpoints. Another
restart refused a second exercise and rejected the earlier image under
the new pin.

For the sibling case, the owner authorized a separate three-unit
receipt-only observation for projection 23. The valid signature for
that reply did not satisfy the query for 24. With a shared grant of
four units, exercising either first prevented the other from spending
after restart. These are alternate histories from one fixture, not
two charges on the same ordered host.

## Reproduce

Use the [private R1 capture](../docs/notes/conditional-projection.md) for projection
24, including the distinct signed projection 23, and the pinned 2B
GGUF. Keep the captured traffic private. The [test](../dreggference/crates/dreggference-node/tests/conditional_charge.rs)
uses ML-DSA-44 public keys, the Everyday80 Uniform proof profile,
the Lean-emitted clearing membrane for one unit, a fixed local era,
a fixture class floor, and separate trusted storage for the public
keys and current checkpoint digest. Its process boundaries do not
simulate power loss or collective fork choice.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 RUST_MIN_STACK=33554432
export DWW_R1_CAPTURE="$HOME/mdpool/dww-activities/buyer/conditional24"
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
swarm-build taskset -c 4,5 cargo build --locked -j2 -p dreggference-node --example conditional_replay
export DWW_R1_VERIFIER="${CARGO_TARGET_DIR:-target}/debug/examples/conditional_replay"
swarm-build taskset -c 4,5 cargo test --profile dev --locked -j2 -p dreggference-node \
  --test conditional_charge -- --ignored --exact charged_r1 --nocapture
```

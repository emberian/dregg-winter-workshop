# Native-field batch arithmetic relation

`dreggference/scripts/p3_batch_algebra.py` exports and evaluates the existing
ordinary-wiring arithmetic DAG as a fixed GF(2^192) relation. It uses precisely
the upstream `p3_fold.mul` basis; multiplication is not expanded to 36,864
Boolean products. The shared topology has 92 inputs, 2,409 multiplication gates,
2,858 XOR gates and 5,359 nodes. Its canonical encoding hashes to
`66b080375cd37fc748ef00798040db5224567ca94e727c1745ef24f5b34847d9`.

Each child supplies its own 46 transcript field elements and 352 statement
bytes. The 44 extra circuit inputs are public-word projections under the first
six gate coordinates, computed from those actual bytes. They are not arbitrary
witness inputs. Zero and one are pinned too. The verifier checks every fixed
operand reference and every gate, then checks caller-pinned output values.
Changing a witness gate or expected output is rejected by the command's controls.
The input payload format matches `p3_native_ordinary.payload` exactly.

This executable is a relation checker and witness generator for one component,
not a succinct proof or a complete child verifier. In particular no payment is
authorized by it. Real folded transfer and withdraw payloads from `/tmp/dww-direct-v2/export5`
and `export8` passed witness verification; changing the final trace node was
rejected for each of the four payloads. Payload challenges were replayed by
`p3_native_hiding.data` against `Plan().encode()` and the program binding.

## Completion required

The ordinary constant and weight are only part of `p3_native_wire.evaluate`.
The regular Keccak wiring and hiding contribution must join these outputs.
Outer sumcheck recurrences, equality products, the outer terminal equation,
PCS tensor contraction, both WHIR folding rounds, all queried row evaluations,
final polynomial evaluation and sumchecks must all enter a single fixed
relation. Folded-ring advice must be constrained against independently derived
values rather than accepted as witness assertions. The native child verifier
currently provides an oracle for these requirements, not their circuit.

A gate sumcheck over witness multiplication residuals alone is insufficient:
it also needs binding to a committed wire vector and authenticated fixed wiring.
A LogUp argument must bind gate operand indices and values to that same vector,
with multiplicities fixed by this topology, and constrain its denominator
inverses. Challenges must follow commitments, with child identities included in
the batch transcript. A shared topology does not imply shared child challenges.
The public input vector must agree with the chain-verified packet/challenge
vector; allowing a prover to choose this vector proves no packet relation.

The immediate executable alternative is complete native child verification for
correctness and performance, plus this small static DAG for arithmetic layout
experiments. Neither establishes a 2–3M gas trustless batch until the entire
relation, commitment protocol and onchain verifier are integrated.

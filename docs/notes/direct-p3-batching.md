# Batching compatible payment statements

The [funded joint wiring experiment](p3-joint.md) now settles eight or sixteen independent browser payments and withdrawals on local Osaka. It shares the two wiring calculations. Each payment still supplies its own full proof.

The current all-Lean verifier accepts one direct browser payment. The best
recorded transfer costs 11,676,872 gas at rate 8. This note specifies a
candidate batch boundary. The complete public-packet compressor remains open. The partial sharing experiment above has measured amortized receipts.

## Preserve each user's right to settle

An independent packet contains the complete child proof, public payment
statement and authenticated delivery commitment. A relay can collect packets
without seeing payment witnesses. A new transparent outer proof would verify
each child against a fixed verification key, and bind the ordered public
statements to an effects root. Neither the child key nor its security profile
is a prover-selected unchecked value.

After certificate acceptance, anyone may apply an individual authorized row
with its inclusion path. Its application checks the ordinary vault scope,
historical input root, exact nullifiers, commitments, amount, destination and
memo. Authorization binds the certificate domain, chain, vault, batch ID,
row index, statement and delivery commitment. Consumed indices and nullifiers
prevent replay. A stale independent row can be skipped without invalidating
others. An atomic trade is one indivisible group containing both statements.
A group may fail without applying either side.

The certificate supplies no reservation of a nullifier. Direct settlement
remains available while aggregation is pending and after publication. A direct
spend makes the corresponding batch row stale. A relay cannot block a user by
claiming their packet or by disappearing before applying it. No deadline,
majority vote or absence of objections makes an invalid proof acceptable.

Cryptographic independence does not guarantee transaction inclusion. Users
still need an available proof, data, transaction fee payer and a scheduler
that includes their transaction. The solo fallback currently costs around
11.7M gas per spend. A guaranteed cheap solo exit does not follow from a cheap
batch.

## What has to become cheaper

Putting eight existing proofs in one transaction still pays for eight full
verifications. Shared cold calls and one root publication save small amounts.
Their independent transcript challenges do not coincide. Averaging claims
before binding the individual traces would change the soundness problem.

The proposed compressor proves the child verifier as a computation. The outer
witness consists of public child proof packets. The verifier's fixed program,
wiring and constants can be reused across children. Dynamic transcript hashes,
commitment roots, sibling paths, public statements and arithmetic values must
remain bound for every child. A random batch fold must follow commitments to
the full ordered batch. Its error probability must include the batch size.
Identical field representation avoids characteristic conversion, but supplies
neither an outer proof nor a cheap outer circuit by itself.

The first experiment should implement the complete public verification trace
for two real browser packets, then four and eight. The outer statement must
bind the exact child decisions and vault statements. Measure witness size,
prover memory and time, complete opening bytes, complete Osaka gas, data
publication and application costs. A cheaper opening subcheck alone is not
the batch milestone.

A separate route proves several payments directly in one joint circuit. It
can reuse structure more aggressively, but a conventional single prover then
holds every private witness. That changes custody. Distributed proving could
address custody with new availability and abort obligations. Public-packet
compression is the preferred first experiment.

## Budget, not a forecast

Let C be the total certificate verification gas, E the total gas for applying
all rows and making their required data available, and n the batch size.
Amortized settlement is (C + E) / n. Setup is charged separately. An exit that
later needs another proof has its own bill.

The following uses an illustrative E/n of 200,000 gas, not a measured
batch application. It shows how expensive the complete outer verifier could
be while meeting the target.

| Payments | Maximum C for 2M per payment | Maximum C for 3M per payment |
|---:|---:|---:|
| 4 | 7.2M | 11.2M |
| 8 | 14.4M | 22.4M |
| 16 | 28.8M | 44.8M |

For a certificate to fit one Osaka transaction it must independently satisfy
the 16,777,216-gas transaction cap, its calldata floor and the network's
transaction-size constraints. Effects can be consumed in separate calls.
A hypothetical 15M certificate plus 0.2M per payment totals 2.075M per payment
at n=8 and 1.1375M at n=16. These numbers define a feasible engineering target.
They are not estimates of our unbuilt outer proof.

Capacity providers can quote aggregation and execution fees, but fees cannot
supply proof validity or guaranteed inclusion. They should be payable only
for explicitly authorized work, with bound destinations and amounts. The
fallback is a cryptographic settlement right independent of the service.

## Semantic compatibility

The common object is an application statement with explicitly defined scope
and authority. Different proof encodings and verifiers can establish that
same statement. Chain-specific finality and reserve rules remain part of the
adapter. In particular, identical nullifier bytes on two independent chains
do not create a shared global spent set. Cross-chain escrow or a single
authoritative spend domain must prevent double claims.

This batch design preserves public commitments and nullifiers and leaves
the existing direct exit available. It does not hide the entire pool behind
a new operator-controlled checkpoint. Permanent recovery data and recipient
access must be demonstrated through the complete path, including newcomer
recovery after the original sender and relay have disappeared.

The first [measured boundary experiment](p3-batch-boundary.md) rules out
the simple public-hash plus GF192-fingerprint route for this target.
A complete native verifier of public packets is now available to drive
the full-compression experiment. The wiring certificate covers only part of the verifier.

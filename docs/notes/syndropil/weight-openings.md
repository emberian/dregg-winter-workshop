# A reusable private weight evaluation

A provider can answer repeated public multilinear queries on one hidden matrix without disclosing even the evaluation. The [executable](../../../scripts/epoch27/weight_opening.py) checks this endpoint with Ristretto255. The most useful savings came from synchronizing the **input coordinate** of otherwise separate matrix checks. That lets one proof authenticate many freshly committed scalars. The hidden calculation that consumes those scalars remains to be built.

## Where one scalar comes from

For each matrix W with output rows and input columns, fix the 64 input vectors xₜ and claimed pre-rounding outputs dₜ in a hiding, binding trace. Bind the authenticated release, graph, integer encoding, padding, initial state, ordered request and decisions, final state and decoding rule before challenges. The fast worker must retain those wires or be able to reproduce and open them. Rounding remainders alone do not determine them. Both workers here can see the model and trace. The proof gives no protection from their operators and provides no client input confidentiality.

With q fresh, X = Σ qᵗ xₜ and D = Σ qᵗ dₜ, draw an output point with multilinear basis L. Check

    LᵀD = Σⱼ (LᵀW)ⱼ Xⱼ.

A quadratic sumcheck over the padded input index ends with (LᵀWR)·(XᵀR), where R is the multilinear basis of its terminal point. The [time transform](../trajectory-frequency.md) alone leaves a vector. Getting one scalar requires that extra reduction and authentication of D, X and W. Hide the sumcheck messages and both factors. Otherwise they can leak even if the last proof hides W. For a fixed nonzero field defect on a matrix with m outputs and n inputs, the time and output test has numerator degree at most 63 + ⌈log₂ m⌉. The sumcheck adds at most 2⌈log₂ n⌉ to the union-bound numerator over independent uniform field coordinates. Binding, integer lifts, other constraints and the hash transform are separate. Here n counts the full padded input domain, including any additional padding for batching. Choose one false matrix before the draws to bound joint acceptance. Sharing points gives no independent amplification across matrices.

The decision, cache and transition proofs must connect all those wires to the same history. Even exact pre-rounding products alone imply neither a rounded winner nor a sampling law. See the [head boundaries](../band-head.md) and [continuation example](../trajectory.md).

## The endpoint that runs

Following [Hyrax §6.1](https://cs.nyu.edu/~mwalfish/papers/hyrax-oakland18.pdf), work in the Ristretto scalar field of order P. Enroll independently blinded rows Cᵢ = V(Wᵢ,βᵢ), where V(v,b) = Σ vⱼGⱼ + bH. Use another generator U for S(y,g) = yU + gH. Pin generators with no known discrete-log relations, row order and sizes. Enrollment must authenticate the original bounded integer weights and their preparation, including scales. The script trusts its own synthetic enrollment.

1. The verifier derives C = Σ Lᵢ Cᵢ. The prover knows v = LᵀW and β = Lᵀβ_rows. Send E = S(v·R,γ) with fresh uniform γ. Keep (v·R,γ) private for the consumer.
2. Send A = V(u,a), B = S(u·R,b) using a fresh uniform vector and two independent blinds. Derive c from the release, request transcript, queries and E,A,B.
3. Respond z = u + cv, s = a + cβ, t = b + cγ. Check V(z,s) = A + cC and S(z·R,t) = B + cE.

This is a three-move interactive check, or one message with the script's hash challenge. Two accepting responses at distinct c for identical first messages extract the folded vector and both blinds by subtraction and division. A different extracted vector from the enrolled fold gives a generator relation. A consumer must likewise prove knowledge of a consistent opening of **the same E**. Existence of some opening is vacuous for Pedersen commitments. This argument assumes access to the enrolled opening for comparison. It leaves concrete Fiat–Shamir extraction and composition open.

### What repeats safely

There is a direct distribution argument for the isolated endpoint. Hold the public rows and history fixed. For any fixed challenge rule on the public first messages, every accepting transcript has probability P⁻⁽ⁿ⁺³⁾ under **any** consistent enrolled opening. E fixes a unique γ given the true scalar, then z,s,t fix unique u,a,b by subtraction. The verification equations guarantee these coins yield A,B. Here n counts the transmitted vector coordinates. The converse follows by completeness. Each public row itself is uniform from its independent blind. Conditioning on the prior transcript repeats the argument for adaptively selected queries, including identical points. This assumes uniform fresh coins, honest proving and no auxiliary observations. The script also constructs an efficient honest-verifier simulator by sampling E,z,s,t and solving for A,B at a supplied c. The counting argument does not supply an efficient simulator against arbitrary verifiers.

As a finite check, the executable fixes a row commitment in an additive group of order five. Each of its 25 two-scalar openings yielded the same 3,125 transcripts, each exactly once, with c a nonlinear function of the three announcements. This checks the counting argument only. Binding is deliberately absent at this size.

Reusing u on the same query at two challenges exposes v. Reusing γ lets differences of E cancel its mask. Publishing the scalar at Boolean points simply reads the table. Previous proofs, restarts and failed requests must never cause mask reuse. The proof of the surrounding inference, public answers themselves, aborts, timing, and a malicious sender's choice of randomness are outside this argument.

## Batch before paying for 256 proofs

Zero-pad each input axis to 32,768 using the same generator prefix. Run all matrix sumchecks in lockstep, fixing **every** round message before its shared challenge. This gives one R. The left vectors may differ. Bind all Eₖ and the earlier transcript before drawing independent αₖ. Use the same endpoint proof with

    C = Σₖ αₖ Σᵢ Lₖᵢ Cₖᵢ,    E = Σₖ αₖ Eₖ,    v = Σₖ αₖ Lₖᵀ Wₖ.

For fixed scalar discrepancies in the consumer's binding openings, a nonzero vector survives this extra mix with probability 1/P. The test changes two committed scalars by +1 and −1. An all-ones mix accepts their sum. A fresh mix rejects. Different right points would invalidate the factorization. A sequential graph that learns an earlier point before fixing later messages needs a different reduction.

The [256 recorded shapes](../trajectory-precision.csv) have 24,326,963,200 integer entries. The following counts include the fresh Eₖ, exclude the registration, challenges derived from context, sumchecks, trace and consumer proofs, and assume 32 bytes per scalar or point. Direct counts omit implicit zero tails. The logarithmic column uses the paper's 4 + 2⌈log₂ n⌉ dot-proof elements and is a design estimate.

| Schedule | Direct bytes | Hyrax logarithmic estimate |
|---|---:|---:|
| Independent endpoints | 69,246,976 | 262,144 |
| Shared right point | 565,376 | 9,280 |

The verifier still reads 3,899,392 row points (124,780,544 B) and combines them. Registration costs a full set of row commitments. The provider keeps the weights and another 124,780,544 B of row blinds if explicit. A parallel interactive schedule would add 15 input rounds, then a mixing challenge after the endpoints and the dot-proof challenge. With Fiat–Shamir these become local transcript dependencies. One dense post-challenge pass computes all vₖ for the sumchecks. Retaining their 2,162,688 live scalars costs 69,206,016 B and avoids rereading W after α. The final aggregate needs 17,408 live scalars (557,056 B), plus masks and workspace. Without retention or equivalent regeneration, charge another dense pass. Neither schedule prices the whole trace. No 27B proof size or latency follows.

Run `python3 -B scripts/epoch27/weight_opening.py` with libsodium. One M2 Max run on Python 3.15.2 registered a 16 × 32 synthetic matrix in 26.08 ms. Across nine trials after one warmup, median times were 0.051 ms clear evaluation, 2.16 ms proving and 2.95 ms verifying. Each proof took 1,184 bytes with 512 bytes of registered rows. Ten openings and interactive simulations passed, including a repeated point and subsequent history-dependent points. Changed context, weights, E, scalar encoding, left query and row order failed. The separate two-matrix batch used 4 × 8 matrices. Only the dimensions above came from the real trace.

## How to connect the consumer

* The [public Catgrad proof](../../../scripts/epoch27/catgrad_cut.py) hashes plaintext weights and sends clear evaluations. The [UMEM handoff](../cutclaim.md) reconstructs a private snapshot and opens a joint cut once. Neither implements this endpoint.
* [Slab hidden arithmetic](../../../dsig-v2/crates/dsig-slab/src/hidden.rs) operates over GF(2³²⁰). Its [BitZ interface](../../../dsig-v2/crates/dsig-slab/src/ext5.rs) takes an explicit Ext5 evaluation over a different characteristic. Neither accepts a secret scalar modulo P. Casting residues cannot preserve the sumcheck. The [salted port](../../../dsig-v2/crates/dsig-slab/src/blinded_port.rs) binds shared words if both legs actually constrain its hash.
* [KZG §3.3](https://cacr.uwaterloo.ca/techreports/2010/cacr2010-10.pdf#page=7) hides the committed polynomial, but its ordinary Pedersen evaluation tuple reveals both evaluations. A fresh scalar commitment beside that tuple does not undo disclosure. It also needs a multilinear reduction. [Artemis §4 and Appendix D](https://arxiv.org/pdf/2409.12055) gives an alternative masked consistency check with a homomorphic commitment over the proof field. Its simulation depends on honest challenges and a hiding property for the commitment together with its opening. It does not license an arbitrary field change or static mask reuse.

I would first keep the entire hidden matrix check in P and cross to Slab only at bounded integer wires. For a single small output, prove S(d,γ) and a salted port hash of canonical signed d in the same prime-field relation, then enforce that hash on the Slab rounding input. Alternatively implement the two fixed-base scalar multiplications and point comparison inside Slab. Price both against a single hidden circuit computing the dot directly. Test a valid prime proof paired with a valid rounding proof for d+1, a noncanonical lift d+P, and replay across requests. Reject all three before scaling. A full layer needs a batched link for the entire activation boundary. Carrying one evaluation across does not discharge that obligation.

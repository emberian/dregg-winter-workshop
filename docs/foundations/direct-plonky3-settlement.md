# One payment, one Plonky3 proof

*Design for direct settlement in DreggOS · 15 December 2026*

**Implementation update.** The [single-proof browser path](../notes/direct-p3-payment.md) now settles on local Osaka. A fresh transfer took 14.31M gas with the lighter browser configuration or 12.98M with higher redundancy. Both independent withdrawals succeeded in one transaction. The implementation uses a direct Boolean constraint system with one Plonky3 bit opening. The privacy and composition work below is still essential. Only synthetic test wallets should use this route.

Alice has two private notes worth 100 each. Bob sends her an invoice for 150. Alice approves a fee of 5. Her browser produces one proof of a payment to Bob, 45 in change and 5 to the relayer. She sends a public packet and shuts her laptop.

The relayer posts the packet to Ethereum. The vault checks the proof, consumes two nullifiers and appends three commitments. Bob opens his wallet on a different device days later. He finds his note, reconstructs its membership path, and withdraws the 150 to an address he chooses. He can pay for that transaction himself or hire a different relayer. Nobody has to locate Alice, recover a prover process, or persuade an operator to advance a clock.

**That is the acceptance test.** Each spend has a single direct Plonky3 proof. The browser proves the payment rules themselves. There is no JSP2 proof anywhere in this path, including inside the witness. Ethereum accepts no intermediate arithmetic certificate as a substitute for the payment. The first milestone is 20 million gas per complete solo spend on unmodified Osaka. The stretch goal is **8 million gas**.

## The pieces a user can replace

```text
                   Bob's invoice
                         │
                         ▼
 Alice's Lair  ──►  wallet custody  ──►  direct Plonky3 prover
 policy and keys      in browser            in browser
                                                   │
                         public packet only        │
                         ┌─────────────────────────┘
                         ▼
                  any submitter  ──►  vault.spendPrivate
                                           │
                         fixed verifier ◄──┤
                         one decision   ──►│
                                           ▼
                           nullifiers, leaves, payout
                                           │
                            permissionless publication
                                           ▼
                     Bob's wallet + retained invoice
                                           │
                                fresh withdrawal proof
                                           ▼
                                    same vault
```

The Lair owns spending policy. It chooses the intended pool, approved program, recipient, acceptable fee and disclosure. A Powercall can request a quote, public tree data, delivery or submission. The Lair checks that the response still belongs to its request and that the grant is still live. The consuming Anchorcall authorizes a specific effect. The default path never sends private note openings, credentials or a private execution trace to a proving service.

A relayer can choose when to post a packet. It cannot redirect the payment or enlarge its fee. Anyone with the packet can pay for submission. A fee note already addressed to one relayer stays addressed to it when somebody else pays gas. Funding replacement work needs an explicit arrangement. A fixed-term quote needs an expiry enforced in the public effect if expiry is meant to survive proof release.

Local cancellation prevents further wallet action. A valid bearer packet already in someone else's hands remains usable until an on-chain condition prevents it. The UI must distinguish those cases.

## The statement the vault understands

Keep the existing [note and statement semantics](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs). The public input consists of eleven canonical 32-byte words.

| Input | What it binds |
|---|---|
| Pool scope | Chain, vault and pool. The vault supplies the authoritative scope. |
| Input root | The tree snapshot used by both private paths. |
| Two nullifiers | The exact spend identifiers the vault must consume. |
| Three output commitments | Recipient, change and fee slots, in order. |
| Public asset, amount and recipient | A public withdrawal when requested. A private transfer has zero public outflow and omits the asset from its public fields. |
| Memo hash | The agreed memo or delivery commitment. Its bytes are part of the authorization. |

The vault derives its spend digest from these values in the [existing typed encoding](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L196-L215). The proof binds the same bytes, the direct program identity, the profile and the proof domain before drawing challenges. The verifier rejects noncanonical address and amount padding. The caller cannot substitute another program or weaker profile by changing a packet header.

The private witness consists of the two note openings, their ownership credentials and guardian policy roots, the absolute indices and authentication paths, output openings, private asset and fresh prover randomness. An input may be a constrained zero-value dummy. Every real input must establish ownership and membership at its exact index. Moving the same note to a different index changes its nullifier. The circuit must also check the output encodings and the applicable note-type restrictions.

The arithmetic obligation is equality of bounded integers with checked carries.

```text
input₀ + input₁  =  recipient note + change note + fee note + public withdrawal
```

A field equality alone would permit wraparound. The relation proves the 128-bit ranges, carries, common asset, owner and nullifier derivations, membership, canonical dummy handling and every output commitment. The live contract separately checks that the root is known, that the two nullifiers are nonzero, different and unused, and that sufficient liability exists for a public withdrawal. This division allows Bob to prove against a known historical root while the vault rejects a competing spend that landed first.

## What Lean generates

I would keep one typed description of the payment relation and generate four things from it.

1. **The browser witness builder** computes each value once and records where later constraints read it. The existing credential-filling and note-building routines are reusable independently of the old proof generator.
2. **The Plonky3 constraint system** specifies the allowed operations, fixed schedule, public ports, all copy relations and the hiding protocol. Every disabled position has a defined meaning. A prover cannot choose which rows count.
3. **The public evaluator** computes the verifier's questions about that exact program. It uses a formula for regular rotations, shifts, consecutive ranges and broadcasts. Irregular reads need an authenticated lookup or an explicit proof of their routing.
4. **The EVM verifier** is emitted from EvmDsl with fixed program and profile constants. Its entry point takes the expected spend digest and one proof. It may call several immutable arithmetic and hashing modules inside the transaction. Those modules share the same authenticated bytes and challenges. None of them has independent vault authority.

A change to a constraint, wire order, hash convention, padding rule, active row count or challenge schedule changes the registered program identity. The wallet checks this identity before proving. Compiler refinement to Jaune, agreement of the generated code with the arithmetic, soundness of the payment relation and privacy of the proof are four separate obligations. Success at one does not discharge the others.

## What the proof has to do

My first choice is a binary-field proof using the Plonky3 arithmetic and commitment work already measured. Keep Keccak for Ethereum commitments and transcript hashing. Preserve the current six short private derivations wherever old notes must continue to work. The EVM and Solana byte-string hash interfaces cannot directly evaluate a private intermediate Keccak round. The circuit supplies those relations.

The earlier [direct layout experiment](../notes/p3-direct-payment.md) fits this computation in the following proposed trace.

| Region | Rows | Work |
|---|---:|---|
| Note commitments | 250 | Five notes with two full permutations each |
| Private membership | 800 | Two sixteen-level quaternary paths |
| Private derivations | 78 | Six twelve-round permutations |
| Word products | 661 | One 64-bit AND triple per active row |
| Other witness words | 35 | Includes the 44 public words and the constrained zero |
| **Used** | **1,824** | **2,048 available at this shape** |

The deployed local test uses the [newer Boolean layout](../notes/direct-p3-payment.md). The proposed dense AIR layout in the table passes host tests only. It still needs 252,544 affine bit equalities and 18,432 schedule bits enforced by the proof. The remaining 224 rows have no established masking capacity. A smaller trace with an expensive wiring check can cost more to verify than a larger, regular one.

### The factoring I would build around

View the trace as a table indexed by computation step, lane and bit. Ask one random question about all the nonlinear constraints, then combine the claims about their inputs. Pull that question back through the fixed linear wiring. Reduce the resulting claims to a small set of readings of the same committed trace. Bind all claims before drawing a batching challenge.

The important test is whether the verifier can compute the weights of those readings without enumerating the circuit. For example, a rotation of a lane adds one fixed offset modulo 64 to a six-bit position. A 16-level path is largely the same relation repeated at consecutive levels, with a special first level. A copied sponge capacity consists of exactly eight lanes. We want the verifier to calculate those patterns from their parameters, even when the private values differ at every invocation.

The hard case is a private choice. The selected Merkle child must be one of four actual child digests, its selector must agree with the private absolute index, and every unselected child still participates in hashing the node. Describing the address layout cheaply never justifies accepting the prover's choice without those checks.

The [Keccak terminal experiment](../notes/p3-verifier-cost.md) reduced one calculation from 3,250 field values to 156 in an arithmetic model. The [joint wiring experiment](../notes/p3-wiring.md) included 16,963 linear equations in an existing thirteen-round sumcheck. They suggest that we can afford to ask more questions before opening the trace. Neither experiment supplies a complete direct payment proof.

### The privacy requirement changes the choice of backend

Plonky3 is a toolkit. A transparent argument uses public parameters with no secret setup ceremony. Transparency alone places no limit on the witness information revealed in a proof.

The measured [binary WHIR commitment](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/preset.rs) authenticates packed words and uses Keccak-256 and 192-bit binary challenges. It was safe to experiment with public verifier products because those values were reproducible from public packets. A direct wallet witness contains secrets. Exposing samples, endpoint evaluations or unmasked sums can disclose information even when every Merkle hash is secure.

Before this design can carry private value, the hiding argument must cover **the joint distribution** of the commitments, every sumcheck message, the wiring projections, all queried rows and the closing polynomial, including retries. Fresh wallet randomness is required per proof. An interrupted wallet may resubmit the same completed packet. It must not reuse a partially exposed mask with a new challenge sequence.

There is a concrete engineering fork here. The [binary reference ZK system](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/zk/mod.rs) restricts which constraints it supports and sends polynomial-size blends. The [hiding FRI implementation](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/fri/src/hiding_pcs.rs) offers a different route over two-adic fields. Neither is a plug-in privacy switch for the tested binary WHIR payment layout. If hiding forces a different trace or field, reprice the entire verifier. Do not silently drop hiding to preserve a gas number.

Security profiles need the same discipline. The current WHIR controls use a [Johnson-bound decoding profile](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/profile.rs#L82-L97). Their 104-bit parameter does not certify the [workshop's Everyday80 or Standard128 targets](../../dsig-v2/crates/dsig-binfield/src/accounting.rs). Account for the complete Fiat–Shamir transcript, hash and query budgets, decoding error and all extra reductions. Keep Everyday80 as the intended demo profile and retain an explicitly stronger control. Do not label either complete until its budget closes.

## What the user gets when something goes wrong

| Event | Required outcome |
|---|---|
| Relayer vanishes | A different sender can submit the same packet. No operator state is needed. |
| Someone copies the transaction | It has the same recipients and effects. Only one spend succeeds. The losing submitter may still pay gas. |
| A conflicting spend wins | The complete losing call reverts. No partial output, fee or withdrawal survives. |
| Recipient was offline | The original invoice, recoverable wallet credentials and available public commitment history suffice to locate the output and build a path. |
| Output root not yet published | Anyone can publish the available leaves. No sequencer deadline or private state witness is required. |
| Proof or program is wrong | The verifier rejects it. An unrecognized profile, missing check or unavailable module cannot authorize a debit. |
| A batch service stops | The same payment relation and nullifier set support an independent solo proof and exit. |

An interactive invoice lets Bob retain the amount, salt and expected note terms before Alice pays. Unsolicited payments need a separate encrypted delivery design. A memo digest proves commitment to bytes, not availability or successful decryption. Long-term reconciliation also needs access to sufficient public history or a durable wallet snapshot. State these dependencies in the recovery contract.

A shielded transfer still exposes timing, nullifiers, output commitments, the submitting account and any public withdrawal. Commercial privacy also depends on network observation, envelope delivery, RPC queries and the way fees are quoted.

## How other workloads fit

PanZK and payments can share the field kernel, transcript engine, Merkle verifier, proof codec and compiler. They have different statements. A theorem consumer pins its program, premises, public conclusion and allowed effects. A payment consumer pins its vault context and spend. Neither can supply the other's authorization.

A private trade can require two independently authorized legs bound to the same quote and expiry. Both live nullifier sets must succeed atomically. A batched service can share work across payments, but the user should still have a unilateral route. For cross-chain use, both hosts need matching note semantics, proof identifiers and full-width destination binding. Proving that an EVM payment is valid does not establish that a particular chain finalized it. The origin needs independently authenticated destination evidence.

## What actually gets faster?

There are three different clocks. Measure the time from approval to a proof ready in the browser, the cost of executing that proof on Ethereum, and the time until Bob can reconstruct a path and spend. A better result on one clock does not imply a better result on the others.

On the same 7,636-product input, increasing the redundancy of the encoded data by eight reduced the verifier's sampling work. The cost moved to the prover.

| Direct word opening of public products only | Log inverse rate 5 | Log inverse rate 8 |
|---|---:|---:|
| Sampled rows | 96 | 66 |
| EVM calldata | 63,532 B | 52,556 B |
| EVM gas, matched implementation | 6,223,537 | 4,876,989 |
| Native helper elapsed, median | 130 ms | 980 ms |
| Native helper peak resident memory, median | 102 MiB | 717 MiB |

Three fresh helper processes per profile used the same input, the same binary and one worker thread. Each run committed the table, proved, verified and exercised the changed-claim controls. Serialized proofs matched the earlier capture for each profile. Timings are coarse measurements on a shared machine. These are native helper numbers for a public table. There is no phone or direct wallet benchmark here.

I would stop spending time on the hybrid as a way to make payments faster. It kept the old proof and spent an additional 6.57M gas, about 11.1%, to prove one calculation separately. The direct design can win by eliminating the entire old proof and its on-chain replay. It can lose by replacing that work with large public wiring checks, hiding overhead or an encoding that the browser cannot afford.

Measure the **combined** cost of the public wiring evaluator, masked opening and on-chain state transition. Keep improvements between 8M and 20M in contention. The deciding test is the two-wallet journey with the old proof code removed. Require a fresh sender, cold receiver, realistic device memory and no dependence on a batch. Measure a batch separately.

## The budget and the finish line

| Measured today on local Osaka | Gas | Authority |
|---|---:|---|
| Lean-emitted product check and direct word WHIR | 4,876,989 | Multiplication on one committed table |
| Same product question through the folded bit opening | 7,299,321 | Arithmetic on the committed bits |
| Earlier complete wallet verifier with public reductions | 58,962,985 | Funded private transfer |
| Hybrid with a required Plonky3 residual | 65,528,618 | Funded private transfer |
| Direct Plonky3 payment, lighter wallet | 14,311,894 | Funded test transfer with experimental masking |
| Direct Plonky3 payment, higher redundancy | 12,984,841 | Funded test transfer with experimental masking |

These measurements are [different statements](../notes/p3-settlement.md). Neither small proof includes the private payment rules. A direct design must replace the trace, so there is no reason to assume the small opening stays the same size. At the 8M target the word experiment would leave about 3.12M gas for everything else. The folded bit experiment would leave about 701k. Both are pressures on the design, not forecasts. The 5M and 2M stretch goals require their own complete receipts.

I would call this finished only when all of the following hold.

1. Build the wallet with the old proof generator unavailable and deploy a vault with only the direct verification key. The browser proves from the note witness. The relayer receives public data only.
2. Accept a new, previously unseen payment and withdrawal on unmodified Osaka. Repeat with a different payer, a token, change, a dummy input and a stale root. Test both profiles. Report full gas, bytes, peak transaction, setup, proving time and browser memory.
3. Show that locally valid but unrelated traces fail. Recompute a short hash on the wrong secret, break the second absorb, exchange two wire sources, alter an index, overflow a balance, change a recipient, replay a payment and substitute an approval for a different program. A corrupted proof-byte test alone is insufficient.
4. Demonstrate the complete hiding and soundness budget for each enabled profile. Publish which obligations are established in Lean, checked by differential tests, or still assumptions.
5. Destroy Alice's browser context and the original relay. Bob recovers and exits using only his retained data, public history and a new counterparty for gas if needed.

The crucial demonstration is **deletion**. Remove the previous proof system, the operator and the sender from the withdrawal path. If Bob still gets paid and unrelated computations cannot authorize the payment, the system has the shape we want.

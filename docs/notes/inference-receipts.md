# Inference receipts and Sekisho

`dreggference/crates/dreggference-qwen-verify` checks that Qwen3.5-0.8B, all 24 layers in the integer
arithmetic of its policy, emits a given token after sixteen given tokens. `claim` turns that into an
ERC-8551 claim about a withdrawal queued in the gate of `Dreggference.Evm.Erc8551ActionGate`. This
note says what that establishes, what it costs, and how it compares with Sekisho
(`Lucid-Computing/sekisho` at `b071078`), which screens withdrawals with Llama 4 Maverick under
FlashProve and settles through SP1 and Groth16.

## What a claim covers

| Field | Computed by the verifier from |
|---|---|
| `modelCommitment` | the weight, checkpoint and tokenizer roots, the overflow bounds, the protocol label and the lookup tables |
| `inputCommitment` | the gate's snapshot: recipient, amount, free balance, whether the recipient is new |
| `outputCommitment` | the ruling's byte, from the proved token |
| `policyCommitment` | the tables, both opening schedules, the round count, the decoding rule, the request layout and the ruling map |
| `context` | chain, gate and action id |

The model does not read `context`, and rule 4 of the ERC says a field the proof does not cover is not
proven. The receipt covers it through its online tree nonce, which precedes every challenge and enters
every leaf of the online commitment: the nonce must be the hash of the claim's fixed fields and a salt
from the evidence. No byte of the receipt format or transcript changed for this.

## Two things the port found

* The verifier built its tables with the platform's `exp`, `ln`, `sqrt` and `cos`. The port computes
  them in 62-bit integers; a test compares every entry with the old definitions, and all agree. The
  tables' digest is in the policy.
* The published soundness theorem was evaluated at 336 online claims; the protocol makes 411. The
  bounds are the same to a thousandth of a bit. `DsigReal.Qwen24lLedger` states them at 411, and the
  verifier now refuses any other dimensions.

## Against Sekisho

The two systems prove different amounts of work, and the first rows matter most.

| | Sekisho | this crate |
|---|---|---|
| Model | Llama 4 Maverick, 400B parameters, 4-bit | Qwen3.5-0.8B, integer model |
| Window | 1,024 tokens | 16 tokens |
| Proved output | one token | one token |
| Proof of the inference | 18.76 MB | 2.49 MB |
| Its verification, one thread | 21 s, 3.53 GB (FlashProve); 12.1 s with default threads on an M3 Max (Sekisho) | 0.11 s, 24 MiB (AMD Genoa) |
| Its stated security | targets 128 bits, hash-based | 128.8 bits quantum, 199.0 classical, hash-based (`ledger`) |
| Proving one request | 58 s on one H100 (FlashProve report) | 32 to 35 s on an i9-12900 at a load of 25, 11.4 GiB (zkml-research `dee47eec`, 2026-12-28); the prover before it, 212 s on an M2 Max |
| What the chain checks | SP1 v6.1 Groth16 over BN254, 356 bytes | nothing yet, see below |
| Assumptions beyond the inner proof | SP1 soundness, a Groth16 ceremony, BN254 (not post-quantum) | none |
| Time added before settlement | 60 to 87 min on the prover network, 108.6 PROVE per claim | none |
| Settlement measured on a chain | 311,721 and 748,509 gas, Sepolia, 2026-12-09 | none |
| Verification in a browser | not offered | 0.20 s in Chromium on an M2 Max, 15 MiB, one thread |

FlashProve's inner proof is hash-based, like ours; what is classical in Sekisho is the wrap. Its prover
also does far more work per second: 400B parameters over 1,024 tokens in 58 s, against 0.8B over 16
tokens in minutes. Our receipt is smaller and faster to check mostly because it says less.

What the comparison does show is why Sekisho needs the wrap and a light client here does not. At
21 s and 3.5 GB, a FlashProve proof has to be checked by a machine someone trusts or inside a zkVM. A
receipt that checks in a tenth of a second and 24 MiB can be checked by the wallet, the watcher or
the operator that acts on it.

## A window through routed experts

`dreggference/crates/dreggference-moe-verify` makes receipts for networks of routed mixture-of-experts blocks with packed
`MXFP4` weights. The verifier runs the network with the prover's own code: routes, normalization, SiLU, gates and residuals are
recomputed, in integers with every rounding fixed, and the receipt supplies the matrix products. Those are proved by
`dsig-projection`, the protocol `bonsai-model` uses for its ternary weights. Lean: `Dreggference.Moe`.

* **Experts.** Only those some request was routed to are read, by the prover and by an auditor who holds the weights.
* **A window.** `K` requests cost one pass over each matrix they use. A verifier without the weights checks one opening of each
  group of matrices. The check of a whole window at one point is wrong with probability at most `n / |E|`, `n` the logarithm of the
  claimed table's size and `|E|` above `2^304` (`Window.window_bound`), however many of its requests are false.
* **What a receipt means.** The outputs are the network's over the committed weights, or one of the products is false
  (`Receipt.accepted`).
* **On SolanaSquared.** The gate of `qwen_gate` takes either model. `Move::Settle` names the withdrawals of a window and carries
  one receipt for them; they are settled in order, all or none (`InferenceGateVault.Moves`).

What it does not do:

* The blocks have no attention. A request is one vector, or a token of one sequence in a network with memory (below). No published
  model is proved.
* The activations are in the receipt. They are most of it, and they make it unfit for private weights: spanning rows of activations
  determine the weights, block scales included (`PublicRows.rows_determine_weights`), whatever else the proof hides. The leak of
  ePrint 2026/3228 is of scales published for a private model. It does not touch Maverick, whose weights are public. The
  requantization under hidden scales is `Dsig.Infer.SingleHop.hiddenScale_requant_sound`, for a proof whose activations are committed.
* The screen's network is written by hand, and running it costs less than checking its receipt. It exercises the gate.

### A recurrent memory

A block can have the memory of a gated delta net (`memory`): each head keeps a matrix `S`, and a token makes it
`S := alpha S + k (beta (v - alpha S^T k))^T` and reads `S^T q`. The queries, keys, values and gates are one product and the way back is
another, both proved like the rest. The verifier runs the recurrence itself, so it adds nothing to a receipt. No cell of `S` is rounded:
what is kept is `S` times a gain that grows as the memory decays (`Memory.lifted_state`).

A proof can check the reads without `S`: for a random `v` it is enough to follow `S v`, one number a key, and all the reads of a sequence
are checked at the one `v` (`Memory.reads_bound`). No state is opened. It is for proofs whose activations are committed. A receipt with
its activations in the clear would have to carry the reads, four vectors a token and head, and at usual widths they cost more to send
than the recurrence costs to run. One token of one head, one core of an M2 Max under load:

| Width | Run the recurrence | Check claimed reads | Claimed values |
|---|---|---|---|
| 64 | 6.8 us | 6.0 us | 256 |
| 128 | 26 us | 11 us | 512 |
| 256 | 104 us | 22 us | 1024 |

### Private weights

`private` proves a verdict and nothing about the weights. The network is a circuit (`Dreggference.Moe.Private`): the public words are a
salted Keccak-256 commitment to the weights, the input and the verdict, and the weights, their block scales, the router's logits, the expert
that was taken and the activations are witness of a hiding proof. `circuit_sound`: a trace that satisfies it opens the commitment, and the
verdict is that of the weights in the opening. `same_weights`: two verdicts that differ on one input under one commitment show a Keccak
collision. So a gate can pin a model without having it, and the operator cannot change it between two withdrawals.

Hiding only the claims would not do this. A one-time pad on a product hides it perfectly, and the verifier can then no longer run the
network, whose routes and activations it computes from the products. What it would need to go on is what determines the weights.

It is a smaller network than the receipts': features that are set or not, one expert for a request, one hidden layer `max(0, x)`. An
expert's weight costs about two and a half rows. Every weight of every expert is hashed for each verdict, which is most of the circuit.

`emit-moe-private 4 32 32` writes the circuit for four experts of 1,056 weights: 15,049 rows, 11,250 of them Keccak. At the hiding prover's
`Standard128`, on an M2 Max at a load above 80:

| Threads | Prove | Verify | Evidence |
|---|---|---|---|
| 1 | 407 ms | 26 ms | 179 kB |
| 8 | 289 ms | 18 ms | 175 kB |

### One block at Maverick's shape

5120 wide, experts 8192 wide, one of 128 experts and the shared one for each request, generated weights and a two-output head
(`examples/maverick.rs`). Products only; the network's other steps are recomputed.

An auditor with the weights, one Zen 5 core pinned at 4 GHz. The release's tree over all 16.2 billion weights took 11 s on that core.

| Requests | Experts used | Weights read | Prove | Verify | Proof | Activations | Peak memory, both |
|---|---|---|---|---|---|---|---|
| 1 | 1 | 252M | 296 ms | 433 ms | 20,170 B | 211,090 B | 152 MiB |
| 4 | 4 | 630M | 733 ms | 1,065 ms | 43,162 B | 850,042 B | 348 MiB |
| 16 | 14 | 1,888M | 2,194 ms | 3,188 ms | 119,652 B | 3,405,571 B | 1,003 MiB |

A verifier with a root and no weights, all requests at one expert. Eight threads of a workstation at a load of 35 to 40 on 24, so the
times are upper estimates; the commitments are made once.

| Expert width | Requests | Commit | Prove | Verify | Proof | Peak memory |
|---|---|---|---|---|---|---|
| 8192 | 1 | 81 s | 252 s | 58 ms | 1,492,622 B | 21,208 MiB |
| 2048 | 1 | 15 s | 46.8 s | 46 ms | 1,166,080 B | 5,361 MiB |
| 2048 | 4 | | 47.7 s | 44 ms | 1,162,538 B | 5,361 MiB |
| 2048 | 16 | | 45.0 s | 83 ms | 1,170,508 B | 5,386 MiB |

The opening does not grow with the window: sixteen requests cost a sixteenth each. The activations do, 211 kB a request for one block
of the full shape. For 1,024 tokens through 48 of them that would be 10 GB, so a whole model needs its activations committed and its
elementwise steps proved, as the 24-layer receipt does.

### FlashProve does these too

A token of Maverick goes through one of 128 experts and the shared one in each routed layer, 17 of 400 billion weights. FlashProve's
prover pays for the experts that ran, hides which they were, and opens the weights once for a batch of up to 64 requests (its
technical report, sections 5 and 6): 24 requests of 1,024 tokens in 223 s on one H100, 9.3 s a request, against 58 s for one alone. It
proves the whole model with its attention, keeps weights and activations hidden, and its verifier checks 18.78 MB. Routing, windows and
4-bit weights are therefore no advantage over it. What is left is what the first table shows: the wrap.

## On a chain

No public chain checks a receipt directly.

* Ethereum: 2.49 MB of call data is about 99.6M gas at the EIP-7623 floor, six times the
  16,777,216 limit of a transaction, before any verification.
* Solana: one verification is 1.22 billion x86 instructions, and a transaction has 1.4 million
  compute units. The verifier also needs 24 MiB of memory.

Lower code rates do not close the gap. With the receipt's own soundness formulas, the fewest queries
that keep the 265-bit floor, and a byte count that matches the real receipt within 2% per part:

| Opening schedule | Prover's codewords | Receipt |
|---|---|---|
| today: weights at rate 1/4, online at 1/8 | 1x | 2.49 MB |
| same first rates, later rounds at 1/128 to 1/4096 | 1x | 2.39 MB |
| weights 1/8, online 1/16 | 2x | 2.04 MB |
| weights 1/16, online 1/64 | 4x and 8x | 1.78 MB |

These are computed, not proved. Batching the thirteen lookup trees under shared challenges, and the 64
blinded sumchecks, would remove most of another 580 kB (423 kB and 156 kB today). Both together stay
near 1.2 MB.

So settlement needs one recursive step: a proof that this verifier accepts. Its size as a circuit is
462,909 products in the degree-10 extension, 1,246,992 base-by-extension products and about 63,000
Keccak permutations, counted on a real receipt. Under the ERC such a step is a
`WrappedValidityProof`, as Sekisho's is; the difference would be that it adds no curve and no
ceremony.

## On SolanaSquared

A SolanaSquared ledger does take a receipt directly. An account under the key `VkDesc::QwenGate`
(`panzk_zkvm::solana_squared::qwen_gate`, Lean `PanZk.Zkvm.InferenceGateVault`) holds many withdrawals. In a ledger
of the step book, a settlement is a leg that the batch's proof leaves as a claim, and the receipt is what
discharges it. The receiver of the batch therefore checks one proof of the book and each receipt, which
is about a tenth of a second a receipt. No curve and no ceremony are involved: the owner, the council and
the operator sign with ML-DSA-65.

* **What a receipt is bound to.** `claim::Withdrawal` takes 32-byte words, so the context names the ledger
  by its vault's or parent account's address, the gate by its own, and the recipient in full. An EVM address
  is padded, which gives the commitments it always had. Amounts are in units of which a coin has 10^18.
* **Whom it pays.** The leg opens the transaction's digest: these exits, this gate, and no other account.
* **A posted verdict** settles after its window. The amounts of all verdicts in their window stay within the
  bond, counted at the audit rate. A receipt that says otherwise takes the bond, and the withdrawal cannot be
  settled by a receipt until it has.
* **Without a verdict** a withdrawal goes to review at its deadline and is paid after it. The council can
  cancel until then.

The L1 program takes no batch that leaves claims, so such a batch settles where a receiver runs this
verifier: in a parent instance, or with a committee. Settlement on L1 needs the recursive step above.

## What the screen is worth

The policy can make four requests, and the integer model flags one of them: a payment of at least a
tenth of the free balance to a new recipient. That is a table a contract could hold. The demonstration
is that a committed model gave this answer to the gate's own question about this action, and that the
evidence fits no other action. A detector needs a window longer than sixteen tokens. The integer
model also differs from the float reference: on several prompts of this form the two answer
differently, so a policy has to be chosen on the integer model.

The table is the rounding's and not the model's. Without the integer model's roundings the same weights answer `" fraud"` to
three of the four requests, among them a small payment to a recipient paid before, which the request itself gives as an
example of safe. The integer model's answers for the two new recipients rest on margins of 0.12 and 0.13 of a logit.

How far it differs was measured on 2026-12-28. In sixteen tokens there was no decision to prove: in fourteen forms of a
question about a one-line letter the winning token was mostly " a", " great" or a line break. For longer windows, percent
right on 300 balanced items of two public sets, each within five or six points at 95%:

| Set, window | Unrounded | Integer model | Repaired | Repaired, a scale per weight row |
|---|---|---|---|---|
| Review sentences (Pang and Lee), 64 | 80 | 33 | 78 | 81 |
| Review sentences, 128 | 86 | 50 | 73 | 78 |
| SMS Spam Collection, 128 | 75 | 52 | 60 | 63 |

* On the review sentences at 64 tokens, one group rounded and the rest exact: weights alone leave 64 (77 at 1/1024, 83 at
  1/2048), values between the layers alone 35.
* Of the values, one step does it. `Y_WY`, what a gated-delta layer reads from its memory, has a median size of five or six
  units in layer 0, and is rounded to units before `RMSNorm` scales it up. That rounding alone leaves 26. Any other stage of
  the memory, or any other group of values, leaves 74 to 83.
* "Repaired" divides the readout by 128 where the integer model divides by 1,024, and adds 64 where that norm adds 1. The
  weights stay as they are. The readout stays under 19,000 and its range check is 30,000. With only the divisor changed no
  item got an answer.
* The repair is not in the prover or the verifier. It would be a new policy, and its soundness ledger has not been looked at.

These figures are from a port of the witness generator's forward pass to floating-point arithmetic on whole numbers. In
64-bit it equals the prover at five layers of a 16-token run and in the answers' logits at 64 tokens. The runs used 32-bit,
which is within 1/256 of a logit and gave the prover's winner on all 32 prompts compared. With no rounding it equals the
published model to 0.005.

The integer model at 64 and 128 tokens was a forward pass of the prover's witness generator with a larger window.
The proof, its verifier and its soundness ledger are for sixteen. From the table shapes, the online witness is 4.2
times as large at 64 tokens and 9.1 times at 128; the opening of the weights stays as it is.

## Agent turns

`vagent` verifies `VAGENT01` bundles: the redaction of a committed text, the absence of secrets in it,
its parse under the LL(1) JSON grammar, and one gated-DeltaNet layer out of 24. A bundle from a live
turn is 5,839,895 bytes in its public form and checks in 264 ms on four threads. A wrong layer is
audited with probability 1/18 per attempt, and attempts are free, so a bundle is not evidence that the
model wrote the text, and `claim` gives it no assurance class.

## Reproducing

    cargo test -p dreggference-qwen-verify --lib
    cargo test -p dreggference-qwen-verify --features parallel --test receipt
    cargo run --release -p dreggference-qwen-verify --example screen -- sizes <receipt>

Verification times and instruction counts are from shared machines (AMD Genoa and Zen 5) on
2026-12-22.

# Where do the bytes go?

A design map for the December 14 workshop. Each experiment below changes a
different part of the service. The [atlas](../map/MAP.md) follows how a
local proof becomes an authorized state transition. [Chapter 13](../manual/ch13-verifiable-inference-and-zoda.typ)
explains verification of inference. The question here is how much evidence
has to cross each boundary.

## What is fixed before the challenge?

| Object fixed | What can be shared | What still has to be established |
| --- | --- | --- |
| Model, profile, public seed and layer | [Encoded public maps](stream-code.md) | The registered linear map implements the named weights and packing procedure. |
| Ordered encrypted requests and answers | One projected key-switch check across rows and layers, below | Authorization of the inputs, opening the projections against the roots and recovering the answer. |
| Source data and a complete set of recovery replies | [One interpolated evaluation](tensor-openings.md) | Correctness of the specific replies supplied. Partial withholding remains possible. |
| Tables committed and sampled together | [One authentication path](../../dreggference/evm/README.md#sharing-a-path-across-four-tables) | They must be fixed before the same challenge. A newly derived oracle cannot share an earlier root. |
| Same public linear map or a low-dimensional family | [Recover lattice cross terms from the commitments](lattice-cross-terms.md) | The decoder still hands the ordinary proof to the verifier. Count fresh commitments and statement data. |
| A memory window | [Virtual snapshots](tensor-openings.md#3-make-time-a-coordinate-of-memory) | Valid writes, hiding and all boundaries independently consumed by other parties. |
| A funded root and its occupancy | [Compact note locks and hidden block selection](shielded-computation.md) | Same nullifier over every spending route, atomic successor insertion and an exit under churn. |

## Two separate choices for a stranger's payment

One decision concerns **when the recipient can rely on the money**. A
second concerns **what authorizes that payment**. A user can want an
independently provable result and still wait for a checkpoint. A client
can also choose to send an ordinary payment that settles immediately.

| Authorization | Immediate Ethereum validity | Local acceptance, checkpoint later |
| --- | --- | --- |
| Client releases a payment or tick | Verify the spend or funded channel close at the point of collection. The client can still withhold a tick. | Verify the funded reservation and latest cumulative claim locally. Retain the evidence needed for collection if the client disappears. |
| Proof of a delivered correct result | Verify the bound computation, delivery condition and spend together. The worker should be able to submit alone. | Make the reservation non-revocable through the collection window. Preserve the worker's proof and recovery data until the checkpoint or unilateral exit. |

The [two-service calculation](../../dreggference/evm/COMPARISON.md)
prices the payment side. Immediate JSPQ would send 94,404 B for a
3,771,660 gas floor. A hypothetical 4,648 B signed order alone costs
206,920 gas at the all-nonzero floor. Each note still needs a unique
order key and authorization of the full order, neither checked by today's
circuit. Posting the same proof for availability with that order costs
3,935,580 gas at minimum. For an eight-order checkpoint targeting one
million gas per payment and off-chain proof delivery, 6,344,640 gas
remains for all checkpoint calls **before** order execution. These are
budgets. Neither proposal has a complete verifier and exit path here.

A decisive test for local acceptance is two hops followed by an exit
with both senders and the operator offline. Measure the data retained,
the amount of history revealed and the worst-case cost to exit. For the
[paid inference test](paid-resumption.md), cancel one of two sibling jobs,
restart and deliver a late answer. Only the live form may resume. Never
reissue an already released cumulative tick on restart. A local scheduler's
replenishing time budget and an escrow's finite balance have different
lifetimes.

## One real encrypted projection

For a single authorized StreamReinsPIRe row and layer, define B to be the
encrypted input, K the uploaded key-switch material, W the public matrix,
H the public packing map and b the returned ciphertext. Arithmetic is
exact modulo 288230373735792641.

    b = B W + H K

[The Rust example](../../hfhss/crates/dark-pouw/examples/encrypted_projection_settlement.rs)
uses a deterministic 128 × 16 ternary layer with the Standard128 ring
profile. It reconstructs H K from public data, checks every ciphertext
coordinate, checks the scan root, checks a projected equation, and
separately exercises the client's private pre-decryption check and compares
the plaintext. These are small synthetic weights. The example assumes
that the query is the authorized input. A full token includes client
operations and other layers.

[The EVM probe](../../dreggference/evm/test/InferenceProbe.sol) takes W,
the **already computed** H K, B and b. Encoding W in two bits per trit
costs 512 B. The other three arrays take 128 + 1,024 + 128 B. Using
three 84-bit lanes per word lets the verifier check all sixteen outputs
at the [calldata floor](https://eips.ethereum.org/EIPS/eip-7623).

| One fixture on Osaka Anvil | Data | Gas | What was checked |
| --- | ---: | ---: | --- |
| Packed call | 1,792 B | 91,420 receipt | All 16 results given a pinned matrix, mask and query |
| Deployment for that specific pin | — | 282,787 receipt | Constructor registration |
| Deployment and one call | — | 374,207 | Excludes establishing trust in the pin |
| Context, input, K and response | 238,700 B | 9,540,230 floor | Transport only, including 237,568 B for K |
| Vectors for one expanded projected dot product | 526,592 B | 20,534,120 floor | Transport only, over the [transaction gas cap](https://eips.ethereum.org/EIPS/eip-7825) |

On one run, computing the public key-switch correction took 927 ms.
Checking the already prepared correction against all outputs and the
scan root took 23.9 µs. Independently computing the public adjoint cost
989 ms. The projected check becomes useful if its expensive part can be
cached, shared or proved. Moving computation off chain still leaves
someone paying that cost.

The pin is per instance. A caller who chooses their own mask could justify
any response. A production design needs a certified mask bound to the job
or a proof of its derivation. The probe pays nobody and establishes neither
availability nor the model identity. A 2B-shaped 2,048 × 6,144 layer would
need 3,145,728 B for two-bit weights alone. Put reusable work in model
registration and bind the per-session work separately.

```sh
cargo run --locked --offline --profile test -j2 -p dark-pouw --example encrypted_projection_settlement -- /tmp/stream-public --batch
python3 dreggference/scripts/inference_budget.py --warm /tmp/stream-public-warm.bin
```

## Rotate the key-switch calculation

A distinct row i has a fresh Kᵢ, shared across distinct layers j. A fixed
layer map Hⱼ applies to every row of that batch. Freeze the ordered requests
and responses. Draw independent row coefficients aᵢ and independent output
probes ρⱼ with the right width for each layer. Sum the four equations for
two rows and two layers, or extend to a rectangle of jobs.

    Σᵢⱼ aᵢ ⟨ρⱼ, bᵢⱼ − Bᵢⱼ Wⱼ⟩ = ⟨Σᵢ aᵢ Kᵢ, Σⱼ Hⱼᵀρⱼ⟩

The example checks a 2 × 2 rectangle with 479,488 B of contexts and
ciphertexts. The final dot product takes 32,768 products instead of four
times that. Computing and authenticating both sums is extra. A missing
cell must have a defined masking rule or be handled outside that rectangle.
Never reuse a row secret for a second query to the same layer.

[StreamBatch.lean](../../hfhss/lean/Hfhss/StreamBatch.lean) covers the
layer contraction for one row, including the counterexample where identical
probes allow opposite errors to cancel. For fixed nonzero error across a
rectangle, a row projection can kill a nonzero error column with probability
at most 1/q. Conditioned on some remaining error, a fresh output probe
misses with probability at most 1/q. This interactive bound is per trial.
The Rust example exercises one trial. A public proof needs its own
transcript analysis and parameter selection. Preserve the private
verify-before-decrypt gate even if public settlement happens later.

**Next experiment.** Compare [the proposed sumcheck](stream-code.md)
against the cost of certifying H once per layer and opening a batched K
table. The round messages could be 696 B. Require an end-to-end comparison
including the three terminal openings, linking to the exact receipt roots,
and the aggregate calldata cost for the model epoch and each session.

## Results worth keeping when choosing a direction

* [The 22 kB exercise](recursive-proof-budget.md) explains Mina's algebraic
  commitment, the 93,656 B Quarter breakdown and why a better proximity
  bound primarily helps grinding. A free PCS still leaves 21,672 B.
* [EVM costs](../../dreggference/evm/README.md#packing-verifier-arithmetic-into-256-bit-words)
  separate the generated verifier change from compatible probes and
  alternative hashes. A cheaper hash saves execution until calldata binds.
* [SemVM measurements](../../panzk/docs/WORKLOADS.md) price two payments,
  a capability update and small ML operations. The operating system needs
  a root and an authorized effect. A VM proof alone is insufficient.
  [Artifact drift](../../panzk/docs/DRIFT_LEDGER.md) still matters.
* [Shielded computation](shielded-computation.md) distinguishes a tick the
  client chooses to release from a completion proof the worker can use
  independently. The latter requires an explicit delivery rule.

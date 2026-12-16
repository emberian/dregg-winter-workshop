# What would a stranger learn from a Bonsai 27B proof?

**A worker can help prove generation without learning the prompt.** Let it do a public multiplication by the transposed model after the buyer commits to a private execution trace. Let the buyer prove the transitions and one randomized equation on that same trace. The resulting statement concerns the model's output. Attributing service to a particular worker needs a separate link to the encrypted job.

This is a proposed reduction for the [nine-position 27B experiment](epoch27.md). No whole-token zero-knowledge proof or proof timing is claimed.

## Three different checks

1. **Worker to buyer.** [The worker](../../scripts/epoch27/epoch.rs) sees a public matrix, key-dependent masks and ciphertexts. [The buyer](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_client.rs) checks each reply with a private sketch before decrypting. A third party cannot verify a prior decision merely by seeing an acceptance bit. Revealing the buyer's reusable probes would compromise subsequent checks.
2. **Buyer to itself.** [The driver](../../scripts/epoch27/driver.rs#L27) optionally recomputes every projection locally. [The transcript](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L403) checks a hash chain, monotone positions, model-plan consistency and token linkage. A prover can change the final token and compute a fresh tip. The [existing regression](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L12371-L12396) constructs that chain and accepts it under `verify()`. It fails [sampling verification](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L369) against independently supplied logits. Supplying the prover's own logits would still leave their origin unresolved.
3. **Prover to third party.** The [SiLU regression](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L17624-L17726) uses the same weights but substitutes a bilinear gate. Both projection bundles pass the [spot check](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L2974). Their first divergent input is the down matrix. [Stateful replay](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6526-L6595) reconstructs the correct input and rejects the changed program. This small regression isolates a missing relation that applies to every layer. Existing replay needs access to the prompt and model, and its stapled arithmetic and inverse-CDF sample are separate from the epoch driver's per-column arithmetic and greedy draw.

## Proposed statement

The verifier pins the job identifier, model and [execution plan](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L1633), arithmetic version, prompt length, output count, sampling policy and a hiding commitment to the intended prompt supplied before service. The verifier also pins genesis or a previously verified state commitment, and the claimed output or a hiding commitment to it. Use fresh randomness for each commitment. Keep raw activation hashes, the prompt, seeds that must stay private and the DRGVTOK2 transcript inside the witness. A deterministic hash of a guessable prompt permits a dictionary check.

The buyer commits to an ordered trace before any projection challenge. Include each matrix identifier, position, shape, signed integer input and output, the scales, intervening data and state. A zero-knowledge proof must open that same commitment internally and enforce all of the following.

* Derive every embedding, rotation, normalization, attention and recurrent update, gate, residual and [absmax quantization](../../hfhss/crates/bonsai-model/src/fast_lm_head.rs#L416) under the pinned portable arithmetic. Enforce the exact rounding order of [dequantization](../../scripts/epoch27/io.rs), including the activation and column scales. The slot masks never enter this semantic relation.
* Connect every integer product to the randomized check below. Constrain the projection **input** to the value computed by the preceding operation, and the **output** to the integer used for the next operation. Include the local output head. Constrain embedding indices, state positions, row order and lengths. A change at the eighth-position ChunkBuf flush must propagate to the ninth input.
* Enforce the [actual pass schedule](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L11728-L11804). The prefill consumes five tokens, so pass start positions are 0, 5, 6, 7 and 8. The [output head](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L11432-L11454) consumes only the last hidden row per pass. At zero temperature enforce [greedy selection with lowest-index tie breaking](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L311). For seeded sampling one must also bind the seed, step, temperature and exact portable Gumbel draw. Choosing a seed after seeing logits invalidates a fair-draw claim.
* Feed the selected token into the next pass. Commit the full new recurrent, convolution and KV state, position and pending token. The last selected token has not yet been consumed. A continuation must open this prior state or recursively verify its production. Activation hashes of the [embedding and layer outputs](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L11312-L11354) alone do not constrain all stored state.

## One linear check across different matrices

Each public matrix $W_m$ uses the [integer ColMaxNorm7 conversion](../../scripts/epoch27/weights.rs), with $K_m$ inputs and $N_m$ outputs. For each execution row $i$ of matrix $m(i)$, the claim is $y_i=x_iW_{m(i)}$. Range-check signed inputs in $[-511,511]$, weights in $[-127,127]$ and outputs in $[-511·127·K_m,511·127·K_m]$. The largest bound is 1,129,726,976. Thus equality over the [proof field](../../dsig-v2/crates/dsig-field/src/fp.rs#L14) $p=2^{61}-2^{54}+1$ uniquely determines the integer result. This check does not equate encrypted residues modulo the stream prime with proof-field elements.

After binding the trace, draw independent uniform $a_i$ per execution row and a shared uniform vector $b$ of length 248,320. Use its first $N_m$ coordinates for matrix $m$. Anyone with the pinned weights can compute $d_m=W_m b_{1:N_m}$ once per distinct matrix, independently of the private trace. The verifier must recompute these public vectors or verify a separate proof against the exact model commitment. Accepting unchecked vectors from a worker breaks soundness.

Inside the buyer proof enforce

$$
\sum_i a_i\left(\langle y_i,b_{1:N_{m(i)}}\rangle-\langle x_i,d_{m(i)}\rangle\right)=0.
$$

The dot products and individual residuals stay hidden. Pad residuals by zeros to form a matrix $R$ with one row per claim. For any fixed nonzero $R$, $Rb=0$ has probability at most $1/p$. Otherwise $a^T Rb=0$ has probability $1/p$. Hence the miss probability is at most $2/p-1/p^2$ for the entire batch. Three independent repetitions against the same fixed trace give a bound below $2^{-179}$ for this algebraic step. This is conditional on binding, fresh challenges and correctly authenticated $d_m$. A public noninteractive implementation still needs a sound challenge derivation, grinding analysis, commitment and ZK argument. A challenge known before trace binding would let a prover choose errors orthogonal to it.

### Whole-model arithmetic budget

| Quantity | Count |
|---|---:|
| Distinct matrices including the head | 257 |
| Execution rows, 256 × 9 + 5 | 2,309 |
| Original dense integer multiply-adds | 225,299,660,800 |
| Public weight entries per repetition | 25,598,361,600 |
| Private input and output coefficients per repetition | 55,825,920 |
| Public $d_m$ values per repetition | 2,167,808 |

The public vectors occupy 17,342,464 bytes per repetition at eight bytes each. They change with the challenge. The benefit is that the public worker can handle the large weight scan while the buyer proves fewer equations on private rows. Proving exact nonlinear arithmetic, hashing or committing the witness, opening the model and checking the public vectors all cost extra. Waiting for a full batch delays the transferable verdict. Keep the existing immediate private checks for live decoding.

### Falsifiers and attribution

Over $p=7$ I enumerated all 2,401 pairs of two-dimensional challenge vectors. Opposite errors in two rows, $R=((1,0),(-1,0))$, passed 637 pairs, exactly the bound. The identity matrix passed 385. With $b$ disclosed first a nonzero row $(-b_2,b_1)$ passes for every nonzero $b$, and any row works for zero $b$. All 49 choices can therefore be defeated with adaptive rows. Challenge order matters even if every projection uses honest weights.

The next integration test should change one down input after omitting SiLU and then recompute every downstream projection and sample honestly. The linear test alone should accept. The combined private transition proof must reject. Separately, keep the model trace intact and substitute a different worker's response. The semantic proof should still accept, while an attribution proof must fail.

For attribution, bind a worker-signed ordered digest of the job, model, worker identity, matrix indices, epochs, slots, key-upload digests, ciphertext queries and answers. Prove that the buyer used those exact ciphertexts, correctly generated the keys and masking material, and that the decrypted integers equal the trace rows. Do not treat a prover-selected private sketch as a public soundness witness. The current local harness has no such signed service transcript. Even a valid signature establishes who endorsed the bytes, not which physical machine computed them.

# Verifying the encrypted C127 stack

For synchronized readback and an optimized clear GPU denominator see the [matched pipeline measurements](whole-bonsai.md#single-server-fhe-and-cpugpu-overlap). The ratios below use encrypted evaluation alone as the denominator.

The [checker](../../hfhss/crates/dark-pouw/src/single_server_fhe/folded.rs) verifies the actual ciphertexts coming out of three biased gated feed-forward blocks before the client decrypts anything. It authenticates the deterministic Fast30 arithmetic against the client's original input, public model and evaluation keys. One fresh private challenge checks all coefficients in a channel combination. The public model and keys are trusted local inputs. The evaluator's output is untrusted.

The benchmark uses 9,216 packed positions, width 64, intermediate width 128, degree 18,432 (18 planes of 1,024), ten data primes and one special prime. These polynomial blocks omit SiLU, attention, token selection and bootstrapping. The result establishes no 27B encrypted inference, public proof, hidden model or mobile deployment.

## How the fold works

The earlier stage checker ends its tensor in a marker. Continuing through key switching and rounding used an opaque step. The new stack check uses exact re-evaluation only where the rounding depends on individual channels and where a nonlinear tensor must be reconstructed.

Let S denote the special prime, H the prime dropped after the gate and G the prime dropped after the output projection. The untrusted server sends a ciphertext per block. No digit tables or key-switch witnesses cross the wire.

1. Compute both affine projections and their three tensor components from the previous block ciphertext. Invert the transform of component two on its own primes, then center its coefficients exactly.
2. Compute the switch at S in full. Recover the centered correction for both key components. At H subtract those corrections, divide by S, add the direct product terms and derive the gate correction. At G do both reductions, apply the output weights and the same integer scale graft, and derive the final rounding correction. These three primes determine every rounding decision.
3. For a private output probe r, use W_out r as the coefficients of the hidden-channel combination. Fold the already centered digits over the integers. Basis extension to each surviving prime, its forward transform and evaluation-key multiplication now run on seven combinations rather than 128 hidden channels. The same trick transports each exact correction through the reductions.
4. Check every surviving prime, component and transform position against the probe of the claimed output minus the original residual and the output bias. Validate canonical residues, levels, dimensions and the entire client-derived numerical metadata. Fail closed outside the single-special, one-prime-per-rescale profile.

For a fixed incorrect trace take its first changed layer. Some output coordinate has a nonzero error across channels over a prime p. Given all other random coordinates, at most one choice of the corresponding probe entry makes the dot product vanish. The 2²⁰ possible signed entries are distinct modulo p. Under ideal independent draws seven probes give at most 2⁻¹⁴⁰ per fixed incorrect trace. The implementation draws a fresh OS seed and expands it locally. Repeated attempts need their own budget. The argument assumes faithful implementation, fresh unpredictable probes and immutable statements. The checker shares evaluator code with the server. It cannot rule out common implementation errors.

The checked client consumes the session and holds a borrow of the verified output plus the locally computed budget until one-shot decryption. The final-only alternative recomputes the encrypted prefix locally and folds the last block. It requires no auxiliary ciphertext traffic, at the price of almost a second evaluation.

## CPU and GPU measurements

The numerator is elapsed evaluation plus serial checking. The denominator is the same encrypted evaluation alone. The three consecutive runs below use the same release binary on persvati with fresh encryption on each run, 12 pinned physical CPU cores and the AMD Strix integrated GPU. Times omit setup, output transfer, serialization, network, decryption and plaintext control. Warm Vulkan and CPU agree on every residue and every block's metadata.

| Trial | CPU evaluation | CPU check | Total / CPU | Final-only check | Total / CPU | Warm GPU | CPU check of GPU | Total / GPU |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B | 2855 ms | 1722 ms | 1.60× | 2387 ms | 1.84× | 706 ms | 1735 ms | 3.46× |
| C | 2721 ms | 1734 ms | 1.64× | 2451 ms | 1.90× | 702 ms | 1813 ms | 3.58× |
| D | 2822 ms | 1811 ms | 1.64× | 2472 ms | 1.88× | 699 ms | 1793 ms | 3.56× |

The shared machine varied with concurrent work. A separate fixture-export run during a build took 6649 ms CPU evaluation and 3043 ms checking, with a warm GPU ratio of 6.53×. The three controlled trials' peak process RSS was 2.50–2.55 GiB, including the benchmark's CPU and GPU references. The plain scalar CPU reference took 1021–1037 ms. This is not an optimized plaintext comparison. Even this reference was faster than private CPU checking. A practical comparison must also price local plaintext inference for a buyer who already has the weights.

Returning all three encrypted boundaries takes 70,778,880 + 54,263,808 + 35,389,440 = 160,432,128 bytes by the existing wire estimator. Final-only needs 35,389,440 bytes. The former adds 125,042,688 bytes, which alone would take about 10 seconds at 100 Mbit/s. Neither is a low-bandwidth proof.

The [benchmark](../../hfhss/crates/dark-pouw/examples/verify_encrypted_stack.rs) includes an optional full-size falsifier. A single canonical change to the last word of one ciphertext component after block two, followed by an honest third block, passes a check of the suffix and fails the full stack at block two. The release tests also cover changed components of opposite signs, input, model, key, incomplete traces, malformed shapes and the wide accumulation fallback. This checks a pinned execution with deterministic rounding. A plaintext-equivalent rerandomized ciphertext is outside this contract.

## Reproduce

Use the project's normal host resource wrapper. The benchmark takes the initial CPU affinity count as its worker count. Pin workers separately when the host scheduler concentrates low-priority threads on one core.

```sh
cargo test --release --locked -p dark-pouw --lib -- single_server_fhe::folded --test-threads=1
cargo run --release --locked -p dark-pouw --example verify_encrypted_stack -- --gpu --tamper
VFHE_EXPORT_DIGITS=new-local-directory target/release/examples/verify_encrypted_stack
python3 -B scripts/epoch27/tpu_channel_fold.py --platform cpu --fixture new-local-directory
```

The optional local fixture contains the synthetic output weights and signed centered digits of the actual encrypted product across all 24 source primes of the three blocks. No secret key or fresh challenge is exported. Do not use a private workload as a public benchmark.

## Further combinations and their limits

* The earlier zkml-research experiment in notes/whir-gmask-succinct-proof-compression.md, table at d=4096, recorded about 147 s proving and 65 ms verification for a 2,453 KiB WHIR certificate on an exact-Garner BFV contraction. Those are historical numbers. Its quotient discipline transfers, but C127 separately centers each dropped prime. [The integer test](../../scripts/epoch27/rescale_weld.py) found that naively collapsing two drops to one centered residue failed on 197 of 768 arbitrary double-limb samples. A proposed proof-field lift allowed 19 wrong cases through modular aliasing. Scaling by a public unit chosen from 1 and 2 and bounding the quotient closed all 19 cases on these parameter schedules. This is a scalar test. Committed transforms and shared digits still have to be proven.
* [Verifiable CryptoNets](https://arxiv.org/pdf/2612.12546#page=13) gives a way to check a polynomial fingerprint of an already committed coefficient array with a multilinear opening. This could bind late probes to a public proof, with explicit challenge-degree accounting. Model-hiding proofs are [left open by that work](https://arxiv.org/pdf/2612.12546#page=21).
* Secret weights require a different release path. Even the linear part with input zero and weight +1 versus −1 changes the received mask component. Flooding after the client has received the ciphertext cannot hide it. [The private decoding control](../../scripts/epoch27/circuit_privacy.py) tests ideal committed ternary transfers and joint rounding on a tiny example. It needs a real protocol for the key, evaluation and release, and would be expensive before token selection. [Ciphertext-simulatable BFV](https://opencryptology.org/2025/203) is a second lead with different parameters and assumptions.

# December inference papers against the actual Bonsai operations

15 December 2026. Checked the relevant sections of all three full ePrint PDFs. Timings below are the authors' measurements or projections. No paper benchmark was rerun. None supplies a public proof of correct inference or a recursive validity argument for our stack.

## MatNova and the right operand that survives a token

[MatNova, 2026/3233](https://eprint.iacr.org/2026/3233), §§3.2.3–3.2.4, Theorem 2, §§6.1–6.3, Tables 2, 3 and 5, Appendix B.

The useful comparison is with **authenticated M61 preprocessing**. The famous 2,048 triples of dimension 512 are plain triples over the 31-bit Mersenne field. Table 3 gives 5.75 s on two H100s, one per party, versus 125 s for Troy at that particular point. Table 5 switches to the 61-bit Mersenne field. For 512 triples of dimension 512 it gives 5.15 s on GPUs, with 0.044 GB estimated communication. That communication is twice the per-party seed size. The distributed generation they implemented assumes semi-honest parties. The cost of a maliciously secure distributed setup remains open. Theorem 2 is a square-triple PCG result under QA-DSSD and DPF assumptions. Its instantiation still needs its own security evaluation for any workshop profile.

There are two quite different consumers in this repository.

* The [two-seat matrix generator](../../hfhss/crates/dark-pcg-custody/src/qasd_matrix_pcg.rs) already uses M61. Its `expand_seat` and `verify_matrix_triples_freivalds_m61` are a practical comparison point. The latter consumes live triples and three batches of companion triples per seat, checks the sacrifice and counts actual audit bytes. Benchmark matched outputs and charge setup, audit, materialization and depletion. A PCG yielding MAC shares needs a checked conversion to the consumer's key, sharing and verification conventions.
* [Bonsai's default attention cache](../../hfhss/crates/bonsai-model/src/attn_rns.rs) uses three custodians and two authenticated residue planes. The selected dealer and two evaluators run [`mask_append_a` and `matmul_masked_a`](../../hfhss/crates/dark-3pc-core/src/mpc/ringmpc.rs). For a cached right operand Y, the evaluators open F = Y − B once. Each subsequent multiplication opens E = X − A with a fresh A, using a fresh authenticated C = AB against the **same B**. The identity XY = EF + EB + AF + C explains the savings. Ordinary independent triples with a fresh B every time lose that property. Even equality of one field modulus leaves the other plane, extension representation, sacrifice and dealer model to reconcile.

### A shape test before writing the GPU implementation

In the 27B fixture each of four KV heads computes QKᵀ of shape (6t, 256, T) and EV of shape (6t, T, 256). Here t is the number of new tokens and T includes the cache. A one-token step at T = 512 has **six rows** per product.

MatNova's rectangular extension uses r dividing the inner dimension. For the paper's binary regular-noise partition, t_noise = 64 requires six variables in each outer axis under the direct extension of the square partition. A six-row axis has only three after rounding to eight. Padding that axis to 64 costs 64/6 ≈ 10.67× in product volume before any speed comparison. This is a restriction of that particular parameter transfer. The paper's rectangular discussion does not prove a lower bound for all PCGs. Changing the noise weight, assignment of variables or reuse pattern would need a new justification. The inner axis of EV also changes with context, so r = 64 needs padding or a different choice away from multiples of 64.

**First experiment.** At T = 512 after appending, try a ten-token prefill tile with four dummy rows. This uses 60/64 rows. An eleventh token would give 66 rows and trigger padding to 128. Within one head stack only queries against the same cached right operand. Sample one tall triple and slice its left mask and product by row. Apply the ordinary causal mask before using scores. This explains how one right mask can serve many available rows in one multiplication. The cache grows between decode calls, so the experiment establishes nothing yet about reusing the same B across multiple PCG expansions. Compare against the masked-cache default and the fresh-mask control separately. Charge both QKᵀ and EV, the cost of causal padding, both residue planes, bytes received per custodian and peak resident bytes.

## Fidelis and what a successful read means

[Fidelis, 2026/3276](https://eprint.iacr.org/2026/3276), §§3.1–3.2, Proposition 4.1, Tables 3–6 and §§8.5–8.7.

The experiment on Llama-3-8B at 512 cached tokens measures one decoder block at 127.2 s on 192 cores. Multiplying by 32 gives 67.84 minutes. Full encrypted composition, prefill, the client embedding, final normalization, LM head and token selection are outside that number. The 7.72 GiB weight representation and 0.6 GiB evaluation keys coexist with an estimated 2.6 GiB encrypted KV cache at 512 tokens and 17 GiB at 8,192. The balanced transport estimate is 192 KiB per token after key upload. The server is semi-honest, model confidentiality and computation integrity are outside scope.

A faithful read can return either neighboring integer. The public reliability guard charges larger read errors, conditional on the noise model and read windows. Some 8-bit windows use twice the observed calibration range. A noiseless exact integer model, a noisy adjacent read and the deployed [floating-point absmax quantizer](quantizer-relation.md) are three different contracts. For instance, (41,82) already separates nearest integer rounding of the exact scaled value from Bonsai's binary32 path. The reported 1.4% neighboring reads come from noise simulation in the perplexity experiment, not a measured decryption failure frequency.

**Transfer the accounting method.** [AttnPlan](../../hfhss/crates/bonsai-model/src/attn_rns.rs) already has public bounds, spline windows and scale schedules. [TruncSeg](../../hfhss/crates/dark-3pc-core/src/mpc/rnsgates.rs) already accumulates an opening-distance bound at runtime. Before admitting a requested context and number of steps, derive a histogram N(v) of the proposed truncation widths from the actual gate schedule, including every extension component. With [119 mask bits](../../hfhss/crates/dark-nonlin/src/rns_trunc.rs), compare the exact integer sum Σ N(v)·2^(v+1) against 2^79 for a 2^-40 distance budget. Compare the predicted histogram with actual calls, including alternate softmax plans. At v = 58, 2^20 such terms alone reach that budget. At v = 48 it takes 2^30. This controls the statistical distance of masked openings. Track numerical errors, out-of-window behavior, MAC soundness and client verification separately. A per-token reliability guarantee also needs a session horizon.

## AirShip and the price of precision

[AirShip, 2026/3331](https://eprint.iacr.org/2026/3331), §§2–4, 6 and Tables 2, 4, 6–7.

A secret independent of the Y axis induces the same blind rotation across Y slices. The authors use this to evaluate the rotations together through ciphertext–plaintext matrix operations. The 8.03×–12.32× figures compare single-core CPU results with Shokri and Tsoutsos. GPU Table 6 uses an RTX PRO 6000 with evaluation keys resident. Timings exclude loading them.

| Sixteen complex matrices | GPU time | Output precision, bits | Blind-rotation key |
|---|---:|---:|---:|
| 256 × 256 | 118 ms | 4.13 | 77 MB |
| 512 × 512 | 747 ms | 16.3 | 312 MB |

At the larger shape, blind rotation takes 285 ms and the product tree 339 ms. Even eliminating blind rotation entirely would leave roughly 462 ms. The separate GPU comparison in Table 7 is 1,138 ms for a reimplementation of Crockett et al. versus 747 ms, with somewhat different output modulus and precision.

The [C127 implementation](../../hfhss/crates/dark-pouw/src/c127_bootstrap.rs) spends a level on fixed-point ModDown. It does not perform this refreshing bootstrap. Its [degree-18 Gaussian-period subring and coprime-byte CRT](../../hfhss/notes/crosspollinated-ozaki-subring-matrix-fhe.md) differ from AirShip's full p = 17 cyclotomic W axis. Start by deriving a shared transform for our actual slice basis, checking it against direct slice evaluation, and accounting for key residency and output error. Only compare refresh against the existing leveled schedule at the point where depth otherwise runs out. A 4.13-bit precision result by itself cannot establish correct recovery of a 10-bit integer code.

## PDF editions checked

SHA-256 of the local downloads, in case the ePrint versions change.

```
3233  00dd806f9869438f2fba9ee13a9597dfe66f7914a6cda940d8ac8f8e006cf45d
3276  04e23ec8430b6565e2661e53f729952e9eb93cb2032714ac542587b40eea6c5e
3331  e149e1a7d7e7550d0957072935b6de593a41838c71c3044a66990046579f273d
```

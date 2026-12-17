# Ask for the scalar directly

[The row verifier](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs#L306)
checks σ = dot(Y,w) and then absorbs Y to sample the authenticated fibers.
For a different PCS targeting the same terminal arithmetic, substitute
Yⱼ = Σᵢ λᵢ Fᵢⱼ. The question is σ = Σᵢⱼ (λᵢ wⱼ) Fᵢⱼ.
A raw-bit commitment must precede the claims. Changing this protocol requires
new transcript and hiding arguments. The test uses synthetic 30 × 456 data
with all weights known. The running row lab has 32 rows.

For each of five GF64 limbs take the high bit after multiplying by X^k for
k = 0,…,63. These are independent tests: in descending coefficient order
test k sees coefficient 63-k with unit coefficient and only higher terms
besides it. Reduction of lower terms never reaches degree 63. For a
coefficient a and data word x, the high bit of ax is parity(x & mask(a)).
Modulo X^64 + X^4 + X^3 + X + 1 the only contributing unreduced degrees
are 63, 123, 124 and 126. The second reduction affects only low bits.
Thus with b = reverse_bits(a), mask(a) = b XOR (b << 60) XOR (b << 61)
XOR (b << 63), truncated to 64 bits. The example checks all 4096 basis pairs.

This gives 320 exact integer equations count = bit + 2 carry. Counts are
at most 875,520 and 19 bits suffice for each private carry. All 6,080
carry bits and the data bits need Booleanity. An odd prime above 1,048,575
suffices to rule out wrap for each such bit-constrained equation. The
carry depends on the late weights. It cannot go in the original commitment
without a protocol change. Bind it before combining equations. Never send
unmasked counts. This experiment does not prove these constraints.

Run from the repository root:

    cargo run --release -p dsig-binfield --example row_parity
    DSIG_THREADS=2 cargo run --release -p dsig-lattice-pcs --example bench_outerlab -- --row-control

One release run on the synthetic shape took 6.49 ms for exact scalar
constraint generation and checking, including weight products. All 320
single-bit changes to σ were rejected. Random probes of the entire Y took
11.22 ms for 160, 17.88 ms for 256. Those check a stronger statement.
Neither timing includes a lattice proof or evaluation of a batched
prime-field dual by a succinct verifier.

The Standard128 OuterLab71 capacity control on 2^20 dense bits verified a regular
prime-field MLE. Its body cost 121,839 B, setup 109 ms, commitment 276 ms,
proving 314 ms, verification 49 ms. It does not establish the parity
relation or its hiding. OuterLab71 packs 64 data bits per ring, so the raw
30 × 456 table uses 13,680 rings before padding. Try a dedicated linear
relation with late private carries and measure the commitment and terminal
proof together. Compare with the entire native opening it would replace.

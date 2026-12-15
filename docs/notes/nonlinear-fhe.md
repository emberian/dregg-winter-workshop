# Two nonlinear layers under one encryption

Yes, for the polynomial network in
[`SingleServerEvaluator::eval_stack`](../../hfhss/crates/dark-pouw/src/single_server_fhe.rs#L1389).
The client encrypts a batch once. The evaluator takes the ciphertext, public
quantized weights, a CKKS engine and relinearization and shift keys. Its loop
feeds the first layer's ciphertext into the second. The secret key stays
with the client. This is a local library test of the arithmetic.

## A scalar example with one decryption

Set every weight to 1, omit biases and use a two-token window. For each
sequence let the previous token at its start be zero. Each layer computes

    h[t] = x[t] (1 + x[t]² + x[t−1]²)
    y[t] = h[t] + h[t]²

The second layer uses the first layer's y as x, including for the previous
token. The [scalar test](../../hfhss/crates/dark-pouw/src/single_server_fhe.rs#L1681)
computes this recurrence independently after the client decrypts the final
ciphertext. The [benchmark harness](../../hfhss/crates/dark-pouw/src/single_server_fhe.rs#L1454)
also reads the **final** ciphertext for a client-side noise diagnostic.
Neither path decrypts between layers.

Run both small CPU tests from the workspace root with

```sh
DSIG_THREADS=2 cargo test -j2 --locked --offline -p dark-pouw --lib \
  single_server_fhe::tests::two_ -- --nocapture --test-threads=1
```

Both deterministic fixtures use `SmokeTestOnly`, ring parameter n = 16,
18 sequences of 8 slots and 12 data + 2 special primes. Three rescalings
for attention and two for the FFN leave 12 → 7 → 2 data primes.

| Fixture (model / head / FFN, window) | Positions compared | Max absolute error | Relative L2 error |
| --- | ---: | ---: | ---: |
| Scalar (1 / 1 / 1, 2) | 144 including padding | 6.71e−6 | 6.92e−6 |
| [Quantized network](../../hfhss/crates/dark-pouw/src/single_server_fhe.rs#L1635) (4 / 4 / 8, 3) | 108 active | 2.10e−5 | 6.21e−5 |

These measure CKKS error against the same polynomial in clear arithmetic.
They say nothing about accuracy on a trained model. The larger fixture
reported 27.36 bits of final modulus headroom under the client bound.
Its two output scales were 1,073,296,869 and 1,073,242,702.
[Residual addition](../../hfhss/crates/dark-pouw/src/c127_coeff_gemm.rs#L1967)
averages nearby scales and charges the discrepancy to the error bound.

## What carries over

* The general attention score is a scaled dot product. Multiplication by
  V makes the attention branch cubic. The FFN multiplies two affine maps
  before down-projection and residual addition. The combined degree can
  reach 6 per layer and 36 after two. No softmax, SiLU or RMSNorm runs here.
  Shifts are cyclic within each sequence. The tests zero the first
  `window − 1` slots and use bias-free layers so that padding stays zero
  in the ideal computation. Biases can populate padding. A strictly masked
  model needs a separate boundary check or an explicit mask.
* The [current benchmark](../../hfhss/crates/dark-pouw/examples/single_server_fhe_bench.rs#L192)
  uses `standard128_2layer_attn_ffn` at n = 2048, 18 + 3 primes,
  18 → 13 → 8 data levels, default widths 32 / 16 / 64 and window 4.
  The [historical timings](../../hfhss/docs/SINGLE_SERVER_FHE.md) used
  n = 1024 and 13 primes, outside today's accepted profile. The small
  tests use fixed seeds and provide no production timing or security estimate.
* Use fresh key material for a one-shot private result. The client computes
  its budget from the input bound, circuit and evaluation keys. Changing
  widths, weights or depth requires checking it again. Reusing a key needs
  a separate output policy and accuracy measurement. The evaluator has
  no bootstrap. Neither test authenticates server execution. Binding the
  intended weights and checking relinearization, key switching and rescaling
  remain necessary for an actively verified service.

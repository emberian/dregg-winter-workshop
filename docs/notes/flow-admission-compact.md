# Compact FlowCurve order admission

## What an admission binds

The prover and the verifier use the same `flow_admit.rs` in the node and the
standalone browser prover. The spending wallet has no dependency on the
admission template. Run `scripts/emit-all panzk/private-defi-flow-admit` after
updating. The two generated files in `private_defi` are a packed SLBC4 template
and its specialization offsets. Both files start with `FLAD`. The previous
pair is incompatible. The SHA-256 values of the two files emitted on
`dregg-burst-5` were

| File | SHA-256 |
|---|---|
| `flow_order_admit.slbc` | `59960f35b88cbc5b1c0a25105173c54639cb40ac245caa6945b9e0b563fbec3b` |
| `flow_order_admit.kept` | `a659181bc503b8e421ca11cc26fae4cf0f2f713801da77362acc9786a16b53ae` |

The measurements and relay fixture below used the same bytes after the
four-byte file header. That header is consumed by the embedded template
loader and never appears in the order.

The 12 public words hold the escrow commitment, fee commitment and blinded
digest of the short coefficients. The verifier fixes 16 market and ladder
constants. The v2 transcript binds these, both note commitments, the blinded
digest, the digest of the epoch matrix seed and aggregate key, and the digest of
the exact serialized ciphertext
before any challenges. Each prime gets three independent vectors of 6,656
field elements by rejection sampling. The verifier derives coefficients by
the native adjoint NTT and inserts the resulting weights into the template.
No claimed weights or challenge values travel in the proof.

`FlowOrderAdmissionCompact.lean` builds the original order and note gadgets,
including the DRGPOOL5 preimage, the fee, and the hash chain. It checks the
inclusive bounds 4, 32,772 and 131,076 on the absolute values of r, effective
e1 and effective e2. A funded limit order selects a side and tick with one
positive step of at most 2^30 lots. Per prime, 13 partial sums of 960 short
coefficients leave 576 short coefficients and 256 step coefficients for the
last sum. Each 320-bit weight packs three 100-bit digits. The opening uses
`Destination::Chain` for its smaller encoding with the network's existing
proof profile. The order remains off chain.

`FlowOrderAdmissionSound.lean` proves `Compact.compact_admission` from
satisfaction of the pinned base circuit and these sum rows on the same
trace. With canonical ciphertext coefficients and the specified draws it
gives a bounded admitted order matching the encryption entry, or an actual
failed row whose three draws belong to a set of fraction below 2^-182 for
that prime. `trial_bound` budgets both primes and up to 2^52 uniform trials
below 2^-128. This is a bound on the linear combination test only. It assumes
the committed witness is fixed before the draws, uniform independent
Fiat–Shamir sampling, binding commitments, extraction of the trace, and
agreement of the host NTT and template specialization with the Lean rows. Decompression reduces the
shifted coefficient modulo Q and then into each CRT limb. Canonicality here
concerns those residues. The digest separately binds the compressed bytes.
The Everyday80 proof profile retains its own security level. The theorem
does not verify the Rust implementation or derive trace extraction from
arbitrary proof bytes.

## Paired measurements

The native `prover-wasm` integration fixture
`flow_admit_and_self_settle_jobs_prove_and_verify` ran on the same shared
`lb` host `dregg-burst-2`, with base `2ac5bdc718`, one test thread,
`DSIG_THREADS=1 RAYON_NUM_THREADS=1`, optimized test profile and debug
assertions off. The original fixture ran once. Compact numbers are medians
of three processes on the same Everyday80 fixture. These wall times include
shared-host variation. Admission timing starts at short-witness construction
and ends after proving. Verification starts after header checks and includes
host work and slab verification. The equation and setup timings below
are nested in the verification time. The job also constructs the spend and
ciphertext and checks the admission.

| Everyday80 metric | Previous | Compact |
|---|---:|---:|
| Public words | 106,532 | 12 |
| Circuit words | 404,257 | 115,361 |
| AND rows | 295,080 | 138,684 |
| Multiplication rows | 104,476 | 4 |
| Weighted sum rows | 0 | 28 |
| Total of those rows | 399,556 | 138,716 |
| Admission proving | 5.236 s | 1.861 s |
| First verification | 273 ms | 534 ms |
| Explicit second verification | 258 ms | 630 ms |
| Prover job including first check | 5.658 s | 2.494 s |
| Admission bytes including commitments | 467,040 | 320,240 |
| Spend + ciphertext + admission, binary | 660,160 | 513,360 |
| Same fields as hex, before JSON | 1,320,320 | 1,026,720 |
| Default padded relay request before onion overhead | 2 MiB | 512 KiB |

The multiplication count uses `mosaic_cost_counts().2`. The total number of
multiplication and weighted sum rows comes from `mul_shapes()`. The last two
entries in the cost tuple count reads and calls. Admission bytes use the
complete serialized proof including framing, plus the two 32-byte fields.

The previous code already performed the NTT on the host with four draws per
prime. The historical 81.2 s figure was not reproduced here. Admission proving
improved 2.81× with the compact template, ranging from 1.759 to 2.010 s.
Verification got slower. Deriving the six equations alone took 3.56–4.80 ms
on the first checks, excluding key and ciphertext hashes. Including hashes
and circuit setup took 103–129 ms. Proving, native derivation and wire size
remain above the 1.5 s, 0.3 ms and 120 KB targets. The unchanged spend
(104,920 bytes) plus ciphertext (88,200 bytes) alone exceed the wire target.

One Standard128 run gave 1.575 s proving, 606 ms first verification, 445,400
admission bytes and 174,528 spend bytes, totaling 708,128 bytes with the
ciphertext. This profile needs the 1 MiB floor. The separate wallet build
on `dregg-burst-5` measured 330,502 bytes Brotli. None of the changed
admission or relay sources or generated admission files appear in its
compiler dependency list.

The separate native gate on the same host measured 1.532 s for proving,
477 ms for decoding and verification, and 321,648 bytes on a different
order. Proof size varies. To rerun the gates in a prepared pool checkout,
generate the two artifacts, then run the following commands. The native
gate prints the shape and timers. The browser prover fixture checks the
three serialized sizes and the epoch binding. The paired substep timings
above used temporary timers around the same functions.

```sh
export DSIG_THREADS=1 RAYON_NUM_THREADS=1
cargo test --locked --profile measure -p panzk-zkvm --lib \
  solana_squared::flow_admit::tests:: -- --nocapture --test-threads=1
cargo test --locked --profile measure -p solana-squared-node --test onion_e2e \
  a_wallet_asks_a_sequencer_through_two_relays -- --nocapture --test-threads=1
cd dreggference/web/wallet-ext/prover-wasm
CARGO_PROFILE_TEST_DEBUG_ASSERTIONS=false CARGO_PROFILE_TEST_DEBUG=0 \
  cargo test --locked --test prover flow_admit_and_self_settle_jobs_prove_and_verify \
  -- --nocapture --test-threads=1
```

## Smaller field experiment

A separate test on `dregg-burst-2` put each of the six draws in its own
128-bit accumulator with the same 13 partial sums per draw. This took
115,387 words, four ordinary multiplications, 84 sum rows and 79,894
specialization offsets. All specialized shapes passed `exact_at` at 192
and 320 bits. The Everyday80 prover and verifier succeeded at both widths.

| Experimental field | Admission bytes | With spend and ciphertext |
|---|---:|---:|
| GF(2^192) | 367,160 | 560,280 |
| GF(2^320) | 558,888 | 752,008 |

Both totals exceed the relay budget, and the 320-bit integration fixture
failed at the size assertion after verification. The two measurements ran
under concurrent load. The 192-bit proof took 1.74–1.84 s and the 320-bit
proof 2.10–2.45 s excluding witness preparation. These are exploratory
measurements. The checked circuit retains the 300-bit packing and requires
the 320-bit field. A receiver limited to 192 bits cannot reuse its rows.

## Transport and rollout

Packed POST kind 2 is confined to `/swap` and `/swap/keeper`. It stores
long hex fields as binary with their case and preserves literal gaps. A
lowercase browser epoch key can be referenced by its digest and restored
from the receiving manifest only on an exact digest match. The decoded
body is bounded by the original HTTP size cap. Other endpoints and the
HTTP JSON schema are unchanged. Use the manifest to select the floor on
Standard128 networks. Additional fields, escaped or mixed-case hex and
oversized orders can reach a larger bucket. The bucket is a minimum.

Upgrade proof producers and verifiers together and deploy the new relay
request decoder before sending packed orders. Previous admission proofs
and in-flight orders need the corresponding previous verifier or a fresh
proof. The two-relay fixture on `dregg-burst-5` sent a 1,240,612-byte JSON
request with the full browser key. All 18 captured frames had the same
length of 512 KiB plus header and worker overhead. Direct HTTP, the relay
and the gateway gave the same refusal for an unknown spend root. Successful admission
and ciphertext, key, commitment and proof mutations are covered separately.

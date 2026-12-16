# Binary WHIR on Solana

The [EVM public wrapper](p3-wrapper.md) commits to a table of arithmetic
from an existing proof. I would test its direct packed-word variant as a
shared **public verifier** backend. It keeps the inner proof intact, avoids
a bit ring switch for this opening and handles 64-bit words directly.
The Solana measurements below cover a subset of the decision. They do
not establish a spend, a theorem, a hiding property or an Everyday80 bound.

## Shared base weights

The original results below predate the [Exit2 comparison](p3-exit.md#signed-solana-comparison).
The base tree now computes the interpolation weights once across all
queries. This also applies to the original wallet meter. On a 52,556-byte
rate-8 wallet export the immediate before/after comparison on identical
bytes was 1,358,192 → 1,307,944 CU in 14 signed packets. On the rate-5
65,100-byte wallet export the current program took 1,696,985 CU in 19
packets. Neither figure includes the rest of the decision.

## Signed local results

One run on the actual Osaka product-table exports, using the binary
Keccak preset with 23 variables before packing, log inverse rate 5,
four-bit folds and first reduction 2. Every packet used a 1.4M CU limit.
The maximum signed size was 4,075 B. The extra signature on packet one
creates the account. Fees assume 5,000 lamports per signature and no bid.

| Export | Staged B | Packets | Signed B | Total CU | Peak CU | Fees | Temporary rent |
|---|---:|---:|---:|---:|---:|---:|---:|
| Wallet bits | 65,100 | 19 | 69,541 | 1,790,176 | 1,166,084 | 100,000 | 331,541,120 |
| PanZK bits | 65,132 | 19 | 69,573 | 1,790,878 | 1,166,513 | 100,000 | 331,703,680 |
| Wallet words | 63,532 | 18 | 67,752 | 1,789,834 | 1,167,235 | 95,000 | 323,575,680 |
| PanZK words | 63,372 | 18 | 67,592 | 1,789,070 | 1,165,874 | 95,000 | 322,762,880 |

The first packet creates a fresh account holding a writer key, contiguous
cursor and the uploaded decision bytes. The last write shares the first
tree check. One more transaction checks trees one and two and closes
the stage. The tests reconcile all fees against the payer's final
balance. Both variants run the same sampled computations. The omitted
ring-switch costs cannot be inferred from the small CU difference.

## More encoding, fewer samples

At log inverse rate 8 the code is eight times as long as the rate-5
code. The sample counts fall from 43/31/22 to 27/22/17, while Merkle
depths grow by three. The same 23 variables and 4/4/4/5 folds remain.
The final 17 direct evaluations use points in the 32-bit subfield.
The wallet meter took 244,256 CU for membership and 1,100,047 CU for
folds, 634 selectors and terminal evaluations in isolation. In the
combined run all three trees fit after the last write and before rent
return, without an additional verification packet.

| Word export | Staged B | Packets | Signed B | Total CU | Peak CU | Fees | Temporary rent |
|---|---:|---:|---:|---:|---:|---:|---:|
| Wallet | 52,556 | 14 | 55,857 | 1,346,682 | 1,344,578 | 75,000 | 267,817,600 |
| PanZK | 52,844 | 14 | 56,145 | 1,345,761 | 1,343,657 | 75,000 | 269,280,640 |
| HOL11 | 52,876 | 14 | 56,177 | 1,347,948 | 1,345,844 | 75,000 | 269,443,200 |

These runs leave only about 54–56k CU on their final transaction. This
is a measurement of these sampled frontiers, not a worst-case schedule.
A full verifier can schedule earlier work during uploads or add cranks.
Price prover memory and time separately before choosing the larger code.
The workshop security analysis remains open for either profile.

## What ran at log inverse rate 5

* The [Merkle kernel](../../dsig-v2/crates/dsig-solana-sbf/bench/p3/src/merkle.rs)
  hashes all sampled rows and consumes three exact sibling tapes at depths
  18, 16 and 15. It sorts compact index and position pairs to merge the
  frontier. Hashes stay in place. Repeated draws must match.
* The [fold kernel](../../dsig-v2/crates/dsig-solana-sbf/bench/p3/src/fold.rs)
  uses all 43 + 31 + 22 rows from the **same staged slices**. Each row
  contains 16 values. It converts polynomial-basis words to the existing
  binary tower, prepares four multipliers per tree, evaluates 96 folds
  and checks 948 additive coordinates. It evaluates the staged final
  polynomial on all 22 last-tree points. Those points lie in a small
  subfield, so the final evaluation uses a cheaper multiplication.
* In isolated wallet-word controls, authentication used 285,970 CU and
  the folds, coordinates and final polynomial used 1,500,871 CU. The
  combined packet prices above include the staging lifecycle.
* The harness supplies a separate account of transcript draws and oracle
  results. It poisons that account's duplicate rows and polynomial during
  combined verification. Their only usable copies are in the staged
  decision. Bad roots, rows, draws, siblings, coins and final coefficients
  fail the isolated checks. A changed last sibling rolls back the last
  write in the combined control.

## What remains

A useful control is to change just the first byte of the subject digest
(offset 4) in a private copy of the prepared decision.bin, leaving all
draws and oracle answers fixed. On the rate-8 wallet run the sample
meter still passed. In contrast, changing the last authentication sibling
failed. This isolates the exact limit of the measurement. It says nothing
about acceptance of that altered digest by the EVM decision.

The meter checks a supplied selection against roots in the uploaded bytes.
An actual verifier must derive the challenges and draw positions, reduce
the product claims, check out-of-domain and sumcheck relations, and use
the authenticated readings in the weighted decision. The bit variant
also needs its ring-switch closure. The injected reference account has no
fee or rent charge here. Its contents must be replaced by computed values.
The experiment has no persistent acceptance flag or program authority.

The next falsifier is a *different consistent trace*. A table of zeros
can satisfy every local multiplication. Require the wrapper to refuse it
for a nonzero pinned wallet packet. Bind each source and destination,
the packet's hash preimages, the original opening and the statement.
Only a complete decision can drive a Powercall. Reprice the entire proof
and independent exit at the workshop's target security then. A 63 KB
product certificate might be additional traffic if the design also
requires the underlying 77 KB proof on chain.

## Reproduce

Start with [Plonky3 exports](p3-wrapper.md) including the three row and
boundary files, indices.txt, final-poly.bin and draws.bin from the
[transcript replay](../../dreggference/scripts/p3_transcript.py). Include
shape.json and use distinct export directories. Only a bit-profile export
contains tensor.bin. The exporter
uses Foundry's local cast for Keccak. No RPC is needed.

```sh
export DSIG_THREADS=2
bench=dsig-v2/crates/dsig-solana-sbf/bench/p3
export P3_INPUT="$(mktemp -d)"
python3 -B dreggference/scripts/solana_p3.py "$P3_EXPORT" "$P3_INPUT"
# Add --features rate8 to cargo-build-sbf for log_inverse_rate = 8.
(cd "$bench" && cargo-build-sbf --arch v3 -j2 --sbf-out-dir "$P3_INPUT")
export P3_METER_SO="$P3_INPUT/p3_meter.so"
cargo test -j2 --locked -p dreggference-sdk --test p3_meter -- price_binary_whir_sections --ignored --nocapture
```

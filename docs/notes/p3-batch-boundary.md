# Measured public boundary for a payment batch

The complete native child verifier now consumes only the public
DirectP3Lab packets. It checks outer sumchecks, exact wiring, folded
advice and the upstream PCS, including all Merkle paths. The four rate-5
and rate-8 browser packets passed, with 190 rejected mutation controls.
It takes roughly 4.4–5.4 milliseconds per packet. Live vault state is
outside this verifier. Its source is
[p3_batch_child.rs](../../dreggference/scripts/p3_batch_child.rs).

## The first proposed cut

The new [Lean preprocessing contract](../../dreggference/lean/Dreggference/Evm/P3BatchPacket.lean)
derives outer and PCS challenges and authenticates three Merkle trees.
It returns a typed obligation including the fixed program, packet hash,
outer points, PCS challenges and indices. It cannot authorize a payment.
A deliberately wrong final arithmetic value passes this preprocessing and
changes the obligation. This is a tested outstanding obligation.

All four real public packets ran on local Osaka. Rate-8 preprocessing
costs 2,398,520 and 2,385,660 gas, exactly their calldata floors. Rate 5
costs 2,804,150 and 2,813,260. Changing roots, paths, truncating or
appending bytes fails. All returned challenges and indices agree with
the independent host replay.

This makes it tempting to retain cheap EVM hashing and certify only the
arithmetic. Such a certificate still has to bind its arithmetic inputs
to this exact packet and challenge tape. Merely returning their Keccak
digest does not enforce that binding inside an arithmetic circuit.

## Input binding is expensive

A separate [Lean projector](../../dreggference/lean/Dreggference/Evm/P3BatchProjection.lean)
evaluates a polynomial whose coefficients encode the supplied arithmetic
data and derived challenge tape. It uses the native GF192 field. A real
protocol would commit the arithmetic trace and ordered batch manifest
before deriving the evaluation challenge, then prove that its committed
input vector has exactly this evaluation. Neither that proof nor the
challenge protocol is implemented here. The test challenge is diagnostic.

| Profile | Coefficients | Projection execution gas above intrinsic | Standalone projection gas |
|---|---:|---:|---:|
| Rate 5 | 1,614 | 3,429,999 | 4,066,419–4,066,503 |
| Rate 8 | 1,300 | 2,778,449 | 3,295,529–3,295,541 |

Host field evaluation matches every EVM result. A changed coefficient
changes the evaluation. Truncated encodings fail. The coefficients are
24-byte words, padded canonically to the fixed profile's length.

The rate-8 input-binding execution plus the original packet's intrinsic
gas already costs at least 3,745,313 gas. This excludes the public check's
execution, effects, and the future certificate. It is not a full transaction
measurement and does not sum both standalone calldata charges. This simple
cut cannot meet 2–3M amortized per payment at any batch size.

## Consequence

Prefer compressing the complete public child verifier, or develop a new
input-binding mechanism with an explicit proof and measured cost.
The complete wrapper needs to authenticate transcript hashing and query
paths inside its relation as well as field arithmetic. Moving those checks
out requires paying for agreement across that boundary.

A full compressor does not need the private payment witnesses. All inputs
are the already public packets. Current native verification gives an
independent acceptance oracle for tracing the complete relation. The
[ordinary arithmetic circuit](p3-batch-algebra.md) has 2,409 multiplications,
2,858 XORs and 92 inputs, and was checked on all four packets. It is only
one component. No batch arithmetic proof, full compression certificate,
new hiding claim or amortized payment receipt has been produced.

The [batch authorization design](direct-p3-batching.md) still preserves the
direct fallback, individually consumable payments, stale-row skipping and
atomic trade groups. Native batching of verification work alone grants
no certificate authority.

## Reproduce

Only public packet directories are required. The warm Rust dependency
directory is the existing Plonky3 native target.

```sh
python3 -B dreggference/scripts/p3_batch_child.py --help
DSIG_THREADS=2 LEAN_NUM_THREADS=1 python3 -B \
  dreggference/scripts/p3_batch_packet.py /tmp/dww-direct-v2 --project
```

[Recorded rows](p3-batch-boundary.json) retain byte counts, floors,
intrinsic gas, runtime size and explicit incomplete status.

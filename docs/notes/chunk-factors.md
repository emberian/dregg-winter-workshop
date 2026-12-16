# A triangular check for rounded Bonsai chunks

The [executable](../../scripts/epoch27/chunk_factors.rs) independently
matches all 384 complete recurrent chunks of the 27B teacher fixture.
A verifier can check all writes in parallel given the write matrix D.
With the same inputs it can also reconstruct D by forward substitution,
using a 4 KiB write buffer per head. Both paths batch the sixteen old-state
projections for the eight keys and eight queries over the same matrix rows.

This is a local consistency check given trusted layer inputs, incoming
state and arithmetic. The fixture supplies the queries, keys, values and
gates. Verifying their connection to the input tokens and weights remains
a separate job. Sending raw writes would expose private activations. The
check provides neither a succinct proof nor hiding or authentication.

## Where conventional WY stops working

For one value head, let S = 2²⁰, and define Rᵦ(x) = floor((x + 2ᵇ⁻¹)/2ᵇ).
Q and K are Q16, V and D are Q22, A and B are Q20 decay and write gates.
M is the incoming Q24 matrix. The kernel quantizes floating inputs with
ties away from zero. Internal integer cuts use R, including on negative
values. Key head h mod 16 supplies value head h.

Compute Gₜ from A₀ through Aₜ with R₂₀ after each multiply. Compute Lₜₛ
similarly from Aₛ₊₁ through Aₜ, with Lₜₜ = S. Preserve chronological
order. For each row t and column s, form

    Pₜ = R₁₈(Kₜᵀ M)              QPₜ = R₁₈(Qₜᵀ M)
    Cₜₛ = R₂₀(Lₜₛ R₁₂(Kₜᵀ Kₛ))   for s < t
    Eₜₛ = R₂₀(Lₜₛ R₁₂(Qₜᵀ Kₛ))   for s ≤ t

The diagonal E uses the dot directly since its multiplier is S. For a
supplied D, the verifier checks

    Uₜ = Gₜ Pₜ + Σₛ<ₜ Cₜₛ Dₛ
    Dₜ = R₂₀(Bₜ (Vₜ − R₂₀(Uₜ)))
    Oₜ = R₂₀(Gₜ QPₜ + Σₛ≤ₜ Eₜₛ Dₛ)

Each row is independent to check. In particular the diagonal of C is
zero, so induction gives a unique valid D. Without supplied D the next
row depends on the preceding writes. Convert O to the public API's f32
representation and compare every bit. The flush needs another independent
cut on each suffix-decayed D before the key outer products and the
[decayed residual update](decay-rank.md). The executable reproduces the
full state including peak-bit and wrap telemetry.

A linear triangular equation alone misses two signed residuals. If
e = U − S R₂₀(U) and f = B(V − R₂₀(U)) − S D, the exact equation is

    S² D = B(S V − U) + B e − S f,
    −S/2 ≤ e,f < S/2.

Each residual is defined by its own cut, so simply bounding an aggregate
error would admit extra solutions. The differential tests use the same
incoming M and quantized inputs for each chunk.

| Alternate check | Mismatches across 18,874,368 scalar entries |
| --- | ---: |
| Unrounded real triangular solve in f64, final D rounded to Q22 | 3,028,192 |
| Same calculation, final O rounded to Q22 | 3,249,561 |
| Integer equality S²D = B(SV − U) with all earlier cuts and D correct | 18,874,307 |
| Single R₄₀(B(SV − U)) in place of the nested cuts | 2,307,018 |

The first two comparisons illustrate the conventional real WY-equivalent
solve. The latter two isolate the failure in exact integer arithmetic.

## When the final decay is zero

Of the 521 zero-G heads with a noninitial base, clearing the incoming
base and recomputing the writes changed 507 write histories, 506 Q22
readout histories and 100 final matrices. A zero G at the end erases the
direct old-state term. Earlier writes can still carry a dependence on M
through nonzero prefix G values.

There is also a real write that is invisible at every output and at the
flush. In zero-based indices, add one Q22 unit to layer 0, chunk 1,
head 34, row 0, column 1. The program checks that the readout equation
is unchanged even at that row, then mutates the actual kernel's buffered
write just after the row. Every subsequent write, every readout bit and
the entire final state still agree. The triangular write equation rejects
the altered record. If the statement concerns only those observable
outputs, this particular record has no observable consequence. A claim
about every intermediate write requires the extra check. Truncated
records, a changed initial write and a one-bit readout edit are separate
negative controls.

## Cost and scope

The 64-draw fixture contains 68 processed positions. The benchmark
uses the first 64 positions including the prompt, giving eight complete
chunks in each of 48 recurrent layers. The last four positions never
flush. The executable reads the real GDN inputs from the archive created
by [the full portable teacher run](decay-rank.md).

Each layer-chunk has 49,152 writes. A supplied i32 D takes 192 KiB per
layer-chunk, 72 MiB in aggregate, plus another 72 MiB if the verifier
must receive all intermediate f32 readouts. The no-witness path computes
them locally. Either implementation keeps 12 MiB of base matrix and
residual per live recurrent layer, 576 MiB when all layers are resident.
The test streams one layer at a time. A prepared head occupies 42,688
bytes before write and flush scratch.

Measured seconds on persvati, one CPU thread, one run per setting, rustc
1.99.1 with optimization. Each time sums the 384 chunks. The harness runs
the ordinary public API, then the oracle producing D, then the independent
check and finally the local solve. The diagnostic real-valued calculations,
negative controls, file input and state comparisons are outside these timers.

| Checker overflow checks | Ordinary step_layer_f32 | Oracle with D extraction | Verify D and O | Advance state | Verify + advance | Local solve + advance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Off | 3.979 | 4.011 | 1.356 | 1.139 | 2.495 | 2.431 |
| On | 4.058 | 4.079 | 1.537 | 1.541 | 3.078 | 3.087 |

The no-witness solve used 39% less time than ordinary recurrent execution
in the first run. The effect remained with overflow checks enabled. The
supplied writes allowed independent row checks but gave no measurable
serial benefit over solving locally here. The work includes all old-state
products, readouts and state updates. It excludes model loading, learned
projections, feed-forward layers, full attention, sampling, transport,
encryption and proof generation. These timings do not establish a
whole-inference speedup.

### Integration boundary

The reference is [ChunkBufClear::step_layer_with_flush_policy and
flush_chunk](../../hfhss/crates/bonsai-model/src/layer_rns.rs).
[The speculative API](../../hfhss/crates/bonsai-model/src/lib.rs)
exposes the full pending chunk on the final row. The oracle copies its
writes and then accepts every row. The independent checker starts from
zero and derives each subsequent state itself. Equality with the ordinary
API is a test oracle only.

The natural reuse point is a complete, already-available block of inputs
in [the engine's GDN branch](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs).
`Head::prepare` shares one scan of each base row across all keys and queries.
`Head::solve` produces exact D and readouts and `Head::advance` materializes
the next base. This path also narrows bounded inner products to i64.
Separating the effects of locality and narrower arithmetic would require
an ablation. A live implementation would need a fallback for partial
chunks and different ranges, preserve speculative rollback, and compare
complete model logits. Autoregressive inputs that do not yet exist cannot
be batched by this transformation. No engine behavior changes here.

## Reproduction

Follow the [archive instructions](decay-rank.md#reproduction) with the
64-draw fixture. In the isolated workspace, using the same release build
of bonsai-model and private work directory, run

```sh
export SWARM_MEM_MAX=12G
for overflow in off on
do
    swarm-build taskset -c 0-3 rustc --edition=2021 -O \
        -C "overflow-checks=$overflow" \
        -L "dependency=$build/release/deps" \
        --extern "bonsai_model=$build/release/libbonsai_model.rlib" \
        scripts/epoch27/chunk_factors.rs -o "$work/chunk-factors"
    swarm-build taskset -c 0-3 "$work/chunk-factors" "$work/raw"
done
```

The benchmark asserts finite inputs, the fixture's bound on old entries,
unit-key component bounds, 32-bit write fit and no reported wraps. The
overflow switch applies to the standalone checker, leaving the comparison
library unchanged. The experiment uses W = 8, exact truncation and decayed
error feedback. This implementation is specific to that arithmetic and
has no automatic fallback for different shapes or numerical ranges.

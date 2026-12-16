# Exact RMSNorm certificates for the portable 27B engine

A single 64-bit scalar per row suffices to check the normalization factor without a square root. **Testing the correctly rounded value of 1/√a directly would reject 314 of 1,161 honest factors** on the 27B fixture. The actual computation rounds twice. [Integer checker](../../scripts/epoch27/rms_bracket.rs) · [Capture and independent rational control](../../scripts/epoch27/rms_bracket.py) · [Results](rms-bracket.json)

## Arithmetic contract

Use [the actual scalar kernel](../../hfhss/crates/bonsai-model/src/trunk.rs) `rmsnorm_eps`. Let Rₚ round to IEEE binary p-bit format with ties to even. The notation 32 and 64 denotes the format's storage width. Require the original finite binary32 row x and gains g, D = 5,120 and the model's pinned epsilon, binary64 bits `0x3eb0c6f7a0000000`. That epsilon is the extension of binary32 1e−6. Substituting the binary64 literal 1e−6 changed 1,049 factors.

    S₀ = 0
    Sᵢ₊₁ = R₆₄(Sᵢ + xᵢ²), in input order
    a = R₆₄(R₆₄(S_D / D) + ε)
    s = R₆₄(√a)
    b = R₆₄(1/s)
    yᵢ = R₃₂(R₆₄(R₆₄(xᵢ b) gᵢ))

Each square is exact in binary64. The checker reconstructs the ordered sum from integer significands and binary exponents. For two positive normal binary64 addends, an exponent gap beyond 53 makes the smaller one strictly less than half an upward ULP. Otherwise align exactly and round to even. Divide by 5,120 using quotient and remainder at the normalized output spacing. Add the exact epsilon bits. Nonzero intermediate magnitudes are safely normal binary64 for finite binary32 x,g and this epsilon. The final cast explicitly handles subnormals and signed zero. The implementation rejects nonfinite recorded results.

## Why two brackets are sufficient

For a positive normal binary64 candidate v away from underflow and overflow, let L(v), U(v) be exact midpoints with its immediate predecessor and successor. Include both endpoints when its significand is even, exclude both when odd. The downward spacing at a power of two is half the upward spacing. The exact conditions are

    L(s)² ≤ a ≤ U(s)²
    L(b) s ≤ 1 ≤ U(b) s

with those tie rules on each line. All operands are dyadic, so the comparisons use shifts and integer products (at most 108 significant bits). Monotonicity on positive numbers proves that each accepted bracket picks exactly the specified nearest-even result. Checking s and b takes two 64-bit words and no division for these two predicates.

To send only b, derive the candidate spacing E = ⌊log₂(a)/2⌋ − 52 from the exponent of a. The rounded root is M·2ᴱ with 2⁵² ≤ M ≤ 2⁵³, allowing a carry into the next binade. Intersect that integer range with

    ceil(2⁻ᴱ / U(b)) ≤ M ≤ floor(2⁻ᴱ / L(b)).

For each candidate, run both brackets, including parity. The inverse interval enumeration uses integer divisions by midpoint significands. Its upper to lower ratio is U(b)/L(b) ≤ 1 + 2⁻⁵². After intersection the interval length is at most 2⁵³·2⁻⁵² = 2, so there are at most three integers. For a valid normalized M, the scaled midpoint numerator exponents are at most 107. Larger or negative required powers beyond the integer implementation's domain cannot exclude an honest candidate. On this run 872 intervals contained one integer and 289 contained two. No third candidate was needed.

A prover changing the factor to either adjacent word failed every check. All 2,322 adjacent root substitutions also failed. Additional tests covered 104,192 arguments across binade edges and random significands, plus edge values in the multiplication and rounding chain. A rational independent test checked the one-round alternative with exact squared midpoint products. The first real discrepancy occurred at site zero, position zero. The engine gives `0x40520ddbb0490985`, the one-round alternative `0x40520ddbb0490984`. A floor predicate a b² ≤ 1 < a next(b)² rejected 629 honest factors.

## What was observed

The [instrumented portable trace](../../scripts/epoch27/graph_trace.rs) covered all 64 trunk layers with both the sequential 5+1+1+1+1 schedule and a nine-row batch. Its entire TSV was byte-identical to the uninstrumented-control capture. The probe captures all 128 block input/post-mixer norms and the readout norm on all nine positions. Four readout rows at early prompt positions are diagnostic only. **1,157 live invocations** reproduced all 5,923,840 binary32 outputs with integer arithmetic. Including four extra readout diagnostics gives 5,944,320. This does not include internal GDN or attention normalizations.

Reversing the order of squares changed 1,131 sums and 1,110 factors. No binary32 output changed on the fixture. Increasing every factor by one ULP likewise left all outputs unchanged. Replacing just the factor computation with binary32 changed 5,475,877 outputs. Identical observed outputs do not authorize reassociation. For x = [1, 2⁻²⁷, …, 2⁻²⁷] and gain bits `0x3f8e2202`, the unit coordinate gives `0x429e810d` with the large square first and `0x429e810c` with it last.

Checking 1,157 scalar factors would use 9,256 witness bytes if materialized individually. The row and gains must be independently bound, as must the values handed to subsequent operators. The deterministic argument concerns this arithmetic given those values. The checker still processes every coordinate with the specified order. It is neither a compact proof of those row commitments nor evidence of accelerated inference. A proof backend must separately enforce integer widths, absence of wrap, shifts, rounding and any authenticated openings. The implementation and bounds have not been formally verified.

## Reproduction

In a fresh private directory on Linux use the same warm node, bonsai-model and blake3 rlibs as graph_trace.rs. Set `s` to the absolute scripts/epoch27 directory and `model` to the pinned GGUF. Use a private build target and preserve the build host resource controls. Checkpoint SHA-256 is in the JSON. Raw inputs stay local.

```sh
set -eu
umask 077
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=3
run() { swarm-build taskset -c 12-14 "$@"; }
python3 -B "$s/rms_bracket.py" >observer.rs
run rustc --edition=2021 -O -C overflow-checks=yes -L dependency="$deps" \
  --extern dreggference_node="$node" --extern bonsai_model="$bonsai" \
  --extern blake3="$blake" observer.rs
run ./observer "$model" >trace.tsv
python3 -B "$s/graph_trace.py" trace.tsv --check "$s/../../docs/notes/epoch27-graph-trace.json" >/dev/null
run rustc --edition=2021 --test -O -C overflow-checks=yes "$s/rms_bracket.rs" -o tests
run ./tests --nocapture
run rustc --edition=2021 -O -C overflow-checks=yes "$s/rms_bracket.rs"
run ./rms_bracket rms.bin >rows.csv
python3 -B "$s/rms_bracket.py" --summary rows.csv >summary.json
```

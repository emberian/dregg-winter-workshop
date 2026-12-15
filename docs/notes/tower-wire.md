# Packed tower words on the EVM

Keep SWAR for the isolated low MLE. The existing [tower benchmark](evm-convolution.md)
already changes basis only at the ends. Even free input and output would leave
about 1.22 million gas in the 255 butterflies. A 650,000 gas target needs a
different inner kernel. The larger opportunity is in the repeated point
evaluations, where a smaller domain saved 8,352,986 gas in this experiment.

Run `python3 -B dreggference/scripts/test_tower_wire.py` with Forge and solc
0.8.30 installed. The [test](../../dreggference/scripts/test_tower_wire.py)
creates temporary Forge projects with the repository's Cancun settings,
via IR and 10,000 optimizer runs. Both domain variants passed the low MLE
and all 58 point comparisons. This seeded Quarter fixture has 58 distinct
indices. A 56-query configuration would be a separate measurement.

## Low MLE with packed input and output

Transport the Rust fixture's five-limb coefficients, eight challenges and
expected answer outside the EVM. Serialize each limb as two little-endian
u32s for a + bt, with x³² = x⁷ + x³ + x² + 1 and t² = t + x²⁵. The five
limbs remain in ascending Y order, with Y⁵ = Y² + 1. Start timing after
loading one u64 per EVM word, as in the [SWAR test](../../dreggference/evm/test/BinPcsSwar.t.sol).
The harnesses have different initial memory sizes, so memory expansion
charges can differ.

| Operation | Gas |
|---|---:|
| Spread 1,320 packed limbs and store a, b and a XOR b | 322,060 |
| Fold low coefficients in place | 1,221,205 |
| Gather five packed result limbs | 1,769 |
| Total including instrumentation | 1,545,050 |
| Earlier SWAR measurement with tables | 1,472,631 |

To spread a u32, multiply by the sum of 2^(42i) for i from 0 through 5.
These 32-bit copies do not overlap. Mask out all but the six bits starting
at position 48i in each copy (two in the last). Multiply by the sum of
2^(7i) over the same range. Each group now occupies at most 41 bits.
Keeping bit 8j in the product selects original bit j. Gather with five
shift-and-mask stages. No change of field basis occurs inside the timer.

Each butterfly adds the even coefficient to the odd coefficient times the
challenge. The [unchanged product](../../dreggference/scripts/tower_fold.py)
uses three degree-four polynomial products of 15 MULMODs each and five more
for the x²⁵ terms. The loop includes 12,750 MULMODs plus loads, stores,
XORs, masks and stack and loop operations.

## Query coordinates

The separate [final_codeword_at](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3355)
benchmark spreads all 257 coefficients once for 337,306 gas. It preserves
them across queries and uses a 128-element scratch array. For each index
q, take subspace coordinates at steps 6+s and indices q >> s for s from
0 through 8. Fold on the first eight, then add the high coefficient times
the ninth. Each result matches the Python field reference. Timings below
include spreading the supplied coordinates, scratch expansion and gathering
the results. They exclude the one-time coefficient spread.

| Coordinates | MULMODs per limb product | Gas for 58 × 256 × 5 products and surrounding work |
|---|---:|---:|
| Original domain transported into tower coordinates | 4 | 18,722,541 |
| New domain in GF32 | 2 | 10,369,555 |

The original domain maps the wire generator to 0xad3bdf55 + 0x3bfecd82 t.
The new domain uses 1 through x²² with offset x²³. Every coordinate c now
scales both a and b directly. This changes the evaluation points even with
fixed indices. Only the original points correspond to the existing proof.

These are arithmetic measurements. Coordinate derivation, opening
reconstruction, affine fiber folds, transcript, authentication and proof
parsing are outside the timers. The tests use separate memory layouts,
so adding the totals would charge two coefficient spreads. See
[native basis](native-basis.md) for the original fiber cross-check and the
protocol changes and rank checks needed before adopting another domain.

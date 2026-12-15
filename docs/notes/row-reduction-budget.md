# What the extra row reductions cost in soundness

**Keep Standard128 as a native input control.** The short challenges in the experimental EVM route do not support carrying that label through the extra reductions under the workshop's accounting. The browser can still supply the unchanged stronger proof. The missing step is justifying the cheaper verifier of that proof.

## Count the whole decision

[RowError.lean](../../dreggference/lean/Dreggference/Evm/RowError.lean) counts full tapes of independent uniform *interactive* challenges. For a challenge set of size q, a schedule of k degree bounds with sum D and a tree of adaptive decisions, `adaptive_count` proves

    q × number of false-accept tapes ≤ D × q^k.

The tree branches once for every possible next challenge. At any previously clean prefix, it can use a different exceptional set. Every suffix after the first exceptional draw is charged in full. Otherwise the induction continues until a clean leaf must reject a false statement. This permits a prover to choose its next message after the preceding draws. It requires a single pre-draw defect polynomial, shared across all outgoing branches. A prover that discards a whole run and tries another consumes another attempt.

The algebraic entry point is `Defects`. At each clean prefix give a nonzero polynomial of degree at most the local budget and prove that every non-root child stays covered. Given that interface, `roots_cover` uses [the existing Schwartz–Zippel theorem](../../dsig-v2/lean/Dsig/Piop/Core.lean) over the [native binary tower](../../dsig-v2/lean/Dsig/BinField/BinExt.lean). `packedDraw_injective` proves that a 256-bit little-endian value split into four limbs and extended by one zero limb gives distinct tower elements. `pair_packed` combines these results for the two-child schedule. The interface still requires a proof that the actual verifier supplies those defects at every prefix. Neither replaying test vectors nor counting roots discharges that obligation.

| New checks | Draws | D | Why |
|---|---:|---:|---|
| [Six layers](../../dreggference/scripts/row_layers.py) | 2 | 116 | 1 for combining two errors and 115 for the curve |
| [Public leaf](incremental-fold-research.md) | 1 | 22 | Project 23 answers onto powers 0 through 22 |
| [Ordered merge](../../dreggference/scripts/row_stream.py) | 1 | 45 | Sorted degree-45 map on a line |
| [Terminal scalar](phi-reduction.md) per child | 15 | 144 | Nine quadratics and six degree-21 lines |
| Solo layers and scalar | 17 | 260 | No leaf projection or merge |
| Two-child stream | 35 | 493 | One layer check, two leaves, one merge, two scalars |
| 64-child stream, arithmetic only | 1,089 | 13,575 | One layer check, 64 leaves, 63 merges, 64 scalars |

For the layer check, pick one wrong node. Its pair of errors cannot both vanish. At most one beta can cancel that pair. After beta, the relay supplies a quotient with 110 coefficients. The six-node vanishing factor kills its entire contribution at that wrong node. The remaining discrepancy has degree at most max(23 × 5, 14 × 5, 6 + 109) = 115. A fresh draw is needed *after* the quotient. For the first stream leaf the merge parameter is fixed to one and incurs no draw. Each additional child adds 17 draws and 211 to D. At q = 2^256 the pair contributes at most 493 / 2^256. For all stream lengths 1 through 64, `stream_target` bounds the added interactive error by 2^-242 under coverage. These counts exclude the child's own native error, hash collisions and the opening verifier.

## A width check before attempting Fiat–Shamir

The [layer](../../dreggference/scripts/RowLayers.sol.in), [stream](../../dreggference/scripts/RowStream.sol.in) and [scalar](../../dreggference/scripts/RowPhi.sol.in) experiments derive 32-byte challenges and leave eight bytes zero. A 40-byte storage slot does not imply a uniform 320-bit draw.

As a sensitivity calculation only, substitute D / 2^w for the round-by-round input to [accounting.rs](../../dsig-v2/crates/dsig-binfield/src/accounting.rs). Let w be challenge width and h be the digest parameter. Use T = 2^40 or 2^64 in the quantum expression and C = 2^64 for the classical expression. Give these extra rounds zero grinding credit.

    quantum    1.016071 × (320 (T+k+1)(T+k) D / 2^w + 6380 T³ / 2^h)
    classical  C D / 2^w + 4 C² / 2^h

Lean checks the comparisons by integer cross multiplication with kernel reduction. These are bounds on substituted formulas. They do not measure an attack or prove that the formulas apply to these transcripts. In particular h models a hypothetical digest term. It does not certify Keccak, the staged continuations or the stream history as a Merkle construction.

| Extra work only | 80 quantum / 104 classical at w=h=256 | First w clearing 128 quantum / 200 classical at h=384 |
|---|---|---:|
| Solo | passes arithmetic | 273 |
| Two-child stream | passes arithmetic | 274 |
| 64-child stream | passes arithmetic | 279 |

Even with h = 384, one unit of degree at w = 256 misses the stronger arithmetic targets at T = 2^64. Conversely the pair misses with w = 320 if h stays 256 in this formula. Full-width draws and a 384-bit digest parameter clear the arithmetic for all three sizes. Widening only the last squeeze leaves earlier 32-byte commitments to analyze. A stronger experiment should specify all domain-separated transcript and history bindings, bound retries and transcript forks, prove the required round-by-round condition and account jointly for each native child, its opening, disclosure, and the added verification rounds.

The [native row note](../foundations/row-argument.md) separately describes the 42-draw Everyday80 experiment and 56-draw control. Their native draw counts do not change the new checks above.

## Reproduce

From the repository root with the warm Dsig modules already built, run

```sh
cd dreggference/lean
LEAN_PATH=../../dsig-v2/lean/.lake/build/lib/lean LEAN_NUM_THREADS=1 lean -j1 Dreggference/Evm/RowError.lean
```

The `#print axioms` checks report the ordinary Lean axioms for the structural and field results. The four numerical screens use no axioms.

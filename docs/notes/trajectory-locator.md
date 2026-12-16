# Locating sparse transition defects from moments

[Executable harness](../../scripts/epoch27/trajectory_locator.py) · [Cache seam](trajectory.md#one-wrong-state-five-more-right-tokens) · [M31 frequency fold](trajectory-frequency.md)

The proposed Prony/Berlekamp–Massey step is a useful **locator after a residual table has been authenticated**. It does not authenticate that table. In the exact layer-37 cache-switch fixture, it also needs a larger sparsity budget than four if a position means one `(input row, layer)` transition residual: the fixture has **six** invalid rows, all at layer 37. The 27 changed downstream layer outputs are propagated changes; their local transitions pass. A layer-level indicator would have support one, but computing an honest indicator from six row residuals is a separate nonlinear proof obligation.

## Algebra and coordinates

Use M31, `p = 2^31 − 1`, matching the [frequency experiment](trajectory-frequency.md). The seam processes 16 input rows: the first call consumes 10 input tokens and the second consumes six, so the bad suffix rows are absolute input positions **10 through 15**, not positions 0 through 5. There are 64 layers indexed 0 through 63. The public schedule fixes this indexing before any challenge.

For a residual scalar `e[t,l]`, assign `q[t,l] = 7^(t + 16l) mod p`, equivalent to separate row and layer generators `α=7`, `β=7^16`. The harness checks that all 1,024 schedule nodes are distinct. Its moments are

    m[k] = Σ_{t=0..15, l=0..63} e[t,l] q[t,l]^k,  k=0..2s−1.

For support at most `s`, the sequence is a sum of at most `s` exponentials. A degree-`d` annihilating polynomial follows from a Hankel linear solve; scanning the fixed node dictionary finds its roots; a Vandermonde solve recovers amplitudes. The code tries `d=1..s`, checks the recurrence against all `2s` moments, and checks the reconstructed syndrome. This is a univariate Prony method on an injective encoding of the two coordinates. It does not infer arbitrary two-dimensional geometry or a separate token and layer factorization. With a known schedule, the dictionary scan is simple and exact.

The harness decodes one and four synthetic residuals, including a `(10,37)` point, and 60 deterministic random cases of support 0 through 4. It reads `trajectory-seam.json` to assert the fixture's layer-37 count of six. That JSON gives mismatch **counts**, not numerical finite-field residual vectors, so the six-point test uses synthetic nonzero amplitudes on the exact support. It rejects that example under `s=4` and recovers it with `s=6` and twelve moments; no claim of locating the actual floating-point differences follows from this synthetic test.

## What validation must establish

Eight moments can always hide a nonzero dense table: the harness constructs a nine-coordinate vector in the nullspace of the eight-moment map. Its first eight moments equal the zero table's, while the ninth is nonzero. Four further moments and a direct comparison with the locally known residual table reject the controls in the harness. Extra fixed moments alone do not prove sparsity against an adversary who can adapt a larger nullspace vector, and a prover can simply fabricate all claimed syndrome values. A deployed verifier needs commitments to the ordered streams, a proof or authenticated openings of the local transition relation and residual construction, and moment identities bound to that same residual. A verifier challenge issued after the binding can test the reconstructed table with a fresh independent evaluation. Its error bound belongs to that authenticated polynomial identity, including its degree and field size; the locator itself supplies no soundness bound.

The scalar `e[t,l]` needs particular care. A fixed channel vector can annihilate a nonzero residual vector: the harness shows `(1,−1)·(1,1)=0`. A fresh uniform channel vector drawn **after binding** a nonzero vector misses with probability `1/p` for one field projection; repeated independent projections or a suitable larger extension reduce that risk. One channel scalar is not a deterministic certificate for a 5,120-wide layer output, and it does not establish that the input stream or cache was authentic. The existing frequency experiment preserves every output coordinate before its optional scalar fold, and its rank claims concern pre-rounding linear projections, not these nonlinear layer transitions.

Finally, M31 reduction is not injective for arbitrary integers: a coefficient `p` vanishes, as the harness checks. A real protocol must define an exact encoding and bound for the binary32 bit differences or integer transition residuals before reducing them into a field, or prove enough independent limbs to exclude wrap. A bitwise mismatch count cannot silently become a nonzero M31 amplitude.

## Reproduce

```bash
python3 scripts/epoch27/trajectory_locator.py
```

This standalone run needs only Python's standard library and the recorded seam JSON. It performs no model replay and no remote authentication.

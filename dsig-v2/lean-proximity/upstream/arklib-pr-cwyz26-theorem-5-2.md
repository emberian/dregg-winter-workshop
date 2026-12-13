<!--
Proposed title: feat(AffineCombiner): explicit error for row folding, Theorem 5.2 (CWYZ26)
Branch: cwyz26-theorem-5-2, commit COMMIT_C.
Base: main at 9863da872 (#1611). Independent of #1800.
Not sent.
-->

## Summary

`ReedSolomon.foldingMcaError_le_mul` is Theorem 5.2 of [CWYZ26] with the round errors as a hypothesis. `ReedSolomon.interleavedEqualDegreeMcaError_le` bounds one round explicitly. Nothing joined them. `foldingMcaError_le` does: the folding error is at most `r` times the largest round bound (5.4), as the paper states.

Additions only. Independent of #1800.

## Formalized statements

**Theorem 5.2 with explicit error** (`ReedSolomon`, `Folding.lean`). New.

```lean
theorem foldingMcaError_le [Fintype F] (domain : ι ↪ F) {r d A : ℕ} (η : ℕ → ℝ)
    (hdr : d + r < Fintype.card ι) (hη : ∀ j < r, 0 < η j)
    (hη1 : ∀ j < r, η j < 1 - √(((d + j + 1 : ℕ) : ℝ) / Fintype.card ι))
    (hn : ∀ j < r,
      4 / (((d + j + 1 : ℕ) : ℝ) / Fintype.card ι) ≤ Fintype.card ι * η j ^ 2)
    (hA : ∀ j < r,
      ⌈(√(((d + j + 1 : ℕ) : ℝ) / Fintype.card ι) + η j) * Fintype.card ι⌉₊ ≤ A) :
    foldingMcaError domain r d A ≤ r * (range r).sup fun j ↦
      ENNReal.ofReal ((4 / η j + (ℓ j : ℝ)) / Fintype.card F +
        2 ^ 14 * (Fintype.card ι : ℝ) ^ 2 /
          ((((d + j + 1 : ℕ) : ℝ) / Fintype.card ι) ^ 3 * η j ^ 10 * (Fintype.card F : ℝ) ^ 2))
```

with `ℓ j = ⌊n(A_j - 1 - d_j)/((A_j - 1)² - n d_j)⌋₊`, `d_j = d + j + 1`, `A_j = ⌈(√(d_j/n) + η j) n⌉₊`, written out in the statement.

Relation to the paper. Lean round `j + 1`, `j < r`, is the paper's round `j + 1`, at degree `d + j + 1`; it folds `2^(r-1-j)` row pairs. The paper assumes Theorem 5.1 applies in each round at threshold `A` and takes `ε` the largest bound (5.4). Here round `j` has its own slack `η j`, and Theorem 5.1's hypotheses at `d_j` are explicit: `0 < η j < 1 - √ρ_j`, `n η_j² ≥ 4/ρ_j`, `d_j < n`. Its threshold `A_j` need only be at most `A`: `interleavedEqualDegreeMcaError_anti_threshold` covers the gap. `A_j = A` is the paper's case. The `t`-row bound has no factor of `t`, so rows do not enter `ε`.

Statement checks:

1. **Source.** Theorem 5.2 and (5.4) read from the PDF (printed pp. 25–26). The paper page row for Theorem 5.2 is updated.
2. **Satisfiable, and the conclusion says something.** Four words over `𝔽_{2⁶⁴}`, `n = 100`, `d = 15`, `r = 2`, `A = 92`, `η_j = 1/2`: the test proves `foldingMcaError ≤ 2 · 10/2⁶⁴`. Round thresholds are `90` and `92`, each `ℓ_j = 1`.
3. **Boundary.** Round one has `n η² = 4/ρ = 25`, equality in `hn`.
4. **No new definitions.**
5. **Hypotheses.** Each is a hypothesis of `interleavedEqualDegreeMcaError_le` at round `j`, or `A_j ≤ A`, which the threshold step needs. `1 ≤ d_j` holds automatically. Necessity is not shown by counterexample.
6. **Probes.** `trivial`, `simp`, `decide` and `aesop` fail. `exact?` finds only the statement itself.

## Admissions and axioms

None added, none closed. `#print axioms ReedSolomon.foldingMcaError_le` reports `[propext, Classical.choice, Quot.sound]`, pinned with `#guard_msgs`.

## Validation

VALIDATION_C

## Breaking changes

None.

## Known gaps

- The interleaved extension of the linear-claims bound (5.5) still has no Lean statement.
- The unit 10 row of the paper page's port ledger is unchanged; it sits next to the unit 9 line that #1800 edits.

## Related work

Joins `foldingMcaError_le_mul` and `interleavedEqualDegreeMcaError_le`. The existing two-round test in `ArkLibTest/.../Folding.lean` derives the same bound by hand. No open pull request or issue covers it (searched `Theorem 5.2`, `foldingMcaError`, `folding`, `interleavedEqualDegree`, `equal-degree`, `FoldingRound`, and by changed path, on 2026-12-12). #1800 also edits `docs/kb/papers/CWYZ26.md`, on other lines.

Produced with Claude (Anthropic) under the author's direction. Checked by the Lean kernel and the validation above.

## Checklist

- [ ] I searched the open pull requests and issues for overlapping work.
- [ ] I did the applicable statement checks in CONTRIBUTING.md, "Statement Correctness".
- [ ] The description matches the code and the evidence.
- [ ] The pull request contains no working files from a tool session.

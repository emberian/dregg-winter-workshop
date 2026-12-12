<!--
Proposed title: feat(AffineCombiner): state Theorem 4.10 under the paper's interpolation hypotheses (CWYZ26)
Branch: cwyz26-paper-interpolation, commit f160cb9f8654aeaae28caa5cfbeccecb3f9f8c16.
Base: cwyz26-floored-johnson (#1800) at 370f108738ec0cbf06ec4c561ce8e840f16d52dc. Open after #1800 merges, or as a stacked pull request against it.
Not sent.
-->

## Summary

Theorem 4.10 of [CWYZ26] sets `M` by (4.1), assumes `M ≥ 1`, and assumes (4.5). ArkLib states it with `M` free and a stronger interpolation condition that counts constraints for every order `s < m`; (4.5) stops at `min(m - 1, M)`. The paper page argued in prose that the two agree for `M` from (4.1). This proves it, and states Theorem 4.10 with the paper's hypotheses.

Stacked on #1800: the new statement carries its floored Johnson factor. Additions only.

## Formalized statements

**(4.5) is equivalent to the full-constraint surplus** (`ReedSolomon`, `InterpolationParams.lean`). New.

```lean
theorem mul_card_constraintSupport_lt_card_monomialSupport_iff {n d A m D M : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hM : M = min D ((m * A - D - 1) / d)) :
    n * (constraintSupport m (D + 1)).card <
        (monomialSupport d (m * A - D) (M + 1) (D + 1)).card ↔
      n * ∑ s ∈ Finset.range (min (m - 1) M + 1), (m - s) * (D - s + 1) <
        ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1)
```

The right side is (4.5) as the paper writes it. Under `hM` no subtraction in it truncates.

**Theorem 4.10 with the paper's hypotheses** (`ReedSolomon`, `Theorem.lean`). New.

```lean
theorem affineMcaError_le_of_sum_lt [Fintype F] (domain : ι ↪ F) {d m D M : ℕ} {η : ℝ}
    (hdn : d < Fintype.card ι) (hη : 0 < η) (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hM : M = min D ((m * affineThreshold d (Fintype.card ι) η - D - 1) / d)) (hM1 : 1 ≤ M)
    (hsum : Fintype.card ι * ∑ s ∈ Finset.range (min (m - 1) M + 1), (m - s) * (D - s + 1) <
      ∑ j ∈ Finset.range (M + 1),
        (m * affineThreshold d (Fintype.card ι) η - D - d * j) * (D - j + 1))
    (hJ : Fintype.card ι * (d + 1) < affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2) :
    affineMcaError domain d (affineThreshold d (Fintype.card ι) η) 1 ≤ ...
```

The conclusion is that of `affineMcaError_le_of_interpolation` after #1800: bound (4.13) with `⌊ℓ⌋`. The hypotheses are the paper's: `0 < η < 1 - √ρ`, `M` by (4.1), `M ≥ 1`, (4.5), `B² > n(d + 1)`. `d < n` is ArkLib's standing assumption. The paper's positive `m`, `D` and `d` follow from `M ≥ 1`.

Statement checks:

1. **Source.** (4.1), (4.5) and Theorem 4.10 read from the PDF (printed pp. 13, 15, 22). The paper page rows for (4.5) and Theorem 4.10, and its gaps section, are updated.
2. **Satisfiable, and the conclusion says something.** At `d = 16`, `n = 100`, `η = 1/2`, `q = 2⁶⁴`, `m = 4`, `D = 42`: (4.1) gives `M = min 42 ⌊317/16⌋ = 19`, (4.5) holds (`decide`), and the test proves `affineMcaError < 3/2⁶⁵`.
3. **Edge case.** At `n = 2`, `d = 1`, `A = 3`, `m = 5`, `D = 1`, (4.1) gives `M = D = 1 < m - 1`: (4.5) sums two constraint rows, the full count five, and the equivalence gives the surplus (`28 < 41`).
4. **No new definitions.**
5. **Hypotheses.** Each hypothesis of the equivalence is needed; a test exhibits (4.5) true and the surplus false without it: `d ≤ n` (`n = 1`, `d = 3`, `A = 2`, `m = 3`, `D = 2`, `M = 1`), `1 ≤ d` (`d = 0`, `M = 0`), (4.1) (`n = 2`, `d = 1`, `A = 2`, `m = 1`, `D = 0`, `M = 1`). In Theorem 4.10, `M ≥ 1` serves only to give `1 ≤ d`.
6. **Probes.** `trivial`, `simp`, `decide` and `aesop` fail on both statements. `exact?` finds only the statement itself.

## Admissions and axioms

None added, none closed. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for `ReedSolomon.mul_card_constraintSupport_lt_card_monomialSupport_iff` and `ReedSolomon.affineMcaError_le_of_sum_lt`. The tests pin this with `#guard_msgs`.

## Validation

Lean v4.36.0, Linux x86-64, after `lake exe cache get`. All at the final commit `f160cb9f`.

- `./scripts/validate.sh --axioms`: exit 0, no warnings in `ArkLib` or `ArkLibTest`, `axiomsweep: check passed`. 29 minutes; load average 17.9 at start, 2.8 at end.
- Against #1800's head `370f1087`: `kb/lint.py`, `check-docs-integrity.py` and `check-writing.py` pass with no suggestions. `pr-scope.py`: 5 files, no generated drift. `source-trust-audit.py`: 5 new `example`s, all under `ArkLibTest/`; no axioms, admissions or native trust. `check-pr-title.py --strict` passes.

## Breaking changes

None.

## Known gaps

- The two counting forms of Theorem 4.10 (`exists_affineExceptional_finset_card_le_of_interpolation`, `..._map_le_of_interpolation`) have no paper-hypothesis variant; the equivalence applies to them the same way.

## Related work

Stacked on #1800. Replaces the prose argument on the CWYZ26 paper page with a theorem. No open pull request or issue covers it (searched `CWYZ26`, `interpolation inequality`, `4.5`, `constraintSupport`, `monomialSupport`, `InterpolationParams`, `AffineCombiner`, and by changed path, on 2026-12-12).

Produced with Claude (Anthropic) under the author's direction. Checked by the Lean kernel and the validation above.

## Checklist

- [ ] I searched the open pull requests and issues for overlapping work.
- [ ] I did the applicable statement checks in CONTRIBUTING.md, "Statement Correctness".
- [ ] The description matches the code and the evidence.
- [ ] The pull request contains no working files from a tool session.

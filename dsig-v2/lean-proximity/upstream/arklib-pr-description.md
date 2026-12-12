<!--
Title: feat(AffineCombiner)!: floor the Johnson factor and take the paper's hypotheses in Theorem 4.10 (CWYZ26)
Branch: emberian:cwyz26-floored-johnson, head f160cb9f8654aeaae28caa5cfbeccecb3f9f8c16 (two commits: 370f1087, f160cb9f), base main at 3470fb8379b9e195829cf3c5fb5d632792a68811.
Opened 2026-12-12 as https://github.com/Verified-zkEVM/ArkLib/pull/1800 on ember's go; the second commit and this description were added the same day on her instruction.
-->

## Summary

This closes the two recorded differences between ArkLib's Theorem 4.10 and [CWYZ26]. One commit each.

**The floor.** Bound (4.13) uses `⌊ℓ⌋`, where `ℓ = n(B - d - 1)/(B² - n(d + 1))`. The Lean statements used `ℓ`. The quantity bounded is a count, so the Johnson argument already gives the floor. The proof now stays in `ℕ` where it used to pass to `ℝ`. The statements are strengthened in place. Each implies its predecessor. The one caller, Theorem 1.1, keeps its statement.

**The hypotheses.** The paper sets `M` by (4.1) and assumes (4.5), which counts constraints up to order `min(m - 1, M)`. ArkLib leaves `M` free and assumes a surplus over every order `s < m`. The paper page argued in prose that the two agree under (4.1). That is now a theorem, and Theorem 4.10 is added in the paper's form. Additions only.

## Formalized statements

**Lemma 3.2 with fibers, floored** (`Finset`). New. The real-valued lemma keeps its statement and is now derived from this one.

```lean
theorem card_le_div_mul_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ}
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    C.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) * M
```

**Lemma 4.5, floored** (`ReedSolomon`). Stronger than the paper, which floors only in (4.13). `d + 1 ≤ B` is no longer needed.

```lean
theorem card_isAffineExceptional_persistent_map_le {K E : Type*} [Fintype K] [Field E]
    [DecidableEq E] (domain : ι ↪ E) (f g : ι → E) (φ : K ↪ E) {d A B : ℕ}
    (hJ : Fintype.card ι * (d + 1) < B ^ 2) :
    #{c : K × K | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
        IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P} ≤
      Fintype.card ι * (B - (d + 1)) / (B ^ 2 - Fintype.card ι * (d + 1)) *
        max (Fintype.card K) ((Fintype.card ι).choose 2)
```

**Theorem 4.10, bound (4.13).** In `ReedSolomon.affineMcaError_le_of_interpolation` and its two counting forms (`exists_affineExceptional_finset_card_le_of_interpolation`, `exists_affineExceptional_finset_card_map_le_of_interpolation`), the first summand becomes

```lean
((n * (B - (d + 1)) / (B ^ 2 - n * (d + 1)) * max q (n.choose 2) : ℕ) : ℝ) / (q : ℝ) ^ 2
```

with `n = Fintype.card ι`, `q = Fintype.card F` and `B = affinePersistenceThreshold d n 1 η`. Nothing else in those statements changes.

**(4.5) is equivalent to the full-constraint surplus** (`ReedSolomon`). New. The right side is (4.5) as the paper writes it; under `hM` no subtraction in it truncates.

```lean
theorem mul_card_constraintSupport_lt_card_monomialSupport_iff {n d A m D M : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hM : M = min D ((m * A - D - 1) / d)) :
    n * (constraintSupport m (D + 1)).card <
        (monomialSupport d (m * A - D) (M + 1) (D + 1)).card ↔
      n * ∑ s ∈ Finset.range (min (m - 1) M + 1), (m - s) * (D - s + 1) <
        ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1)
```

**Theorem 4.10 with the paper's hypotheses** (`ReedSolomon`). New. Hypotheses: `0 < η < 1 - √ρ`, `M` by (4.1), `M ≥ 1`, (4.5), `B² > n(d + 1)`; `d < n` is ArkLib's standing assumption. Conclusion: (4.13) with `⌊ℓ⌋`.

```lean
theorem affineMcaError_le_of_sum_lt [Fintype F] (domain : ι ↪ F) {d m D M : ℕ} {η : ℝ}
    (hdn : d < Fintype.card ι) (hη : 0 < η) (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hM : M = min D ((m * affineThreshold d (Fintype.card ι) η - D - 1) / d)) (hM1 : 1 ≤ M)
    (hsum : Fintype.card ι * ∑ s ∈ Finset.range (min (m - 1) M + 1), (m - s) * (D - s + 1) <
      ∑ j ∈ Finset.range (M + 1),
        (m * affineThreshold d (Fintype.card ι) η - D - d * j) * (D - j + 1))
    (hJ : Fintype.card ι * (d + 1) < affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2) :
    affineMcaError domain d (affineThreshold d (Fintype.card ι) η) 1 ≤
      ENNReal.ofReal
        (((Fintype.card ι * (affinePersistenceThreshold d (Fintype.card ι) 1 η - (d + 1)) /
            (affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2 - Fintype.card ι * (d + 1)) *
          max (Fintype.card F) ((Fintype.card ι).choose 2) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 +
        (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) /
          (affineThreshold d (Fintype.card ι) η -
            affinePersistenceThreshold d (Fintype.card ι) 1 η : ℕ)) ^ 2) /
          (Fintype.card F : ℝ) ^ 2)
```

Statement checks:

1. **Source.** (4.1), (4.5), Lemma 4.5 and Theorem 4.10 compared with the PDF (printed pp. 13, 15, 18, 22). The paper page rows for Lemma 3.2 with fibers, Lemma 4.5, (4.5) and Theorem 4.10, and its gaps section, are updated.
2. **Satisfiable, and the floor matters.** At `d = 16`, `n = 100`, `η = 1/2`, `q = 2⁶⁴`, `m = 4`, `D = 42`: (4.1) gives `M = 19`, (4.5) holds (`decide`), `A = 90`, `B = 64`, `ℓ = 4700/2396 ≈ 1.96` and `⌊ℓ⌋ = 1`. Tests prove `affineMcaError < 3/2⁶⁵` from both forms of Theorem 4.10. Another shows the real-factor term alone exceeds `3/2⁶⁵`.
3. **Tight, and an edge.** Two 3-subsets of `Fin 5` meeting in one point attain `⌊5/2⌋ = 2`. At `n = 2`, `d = 1`, `A = 3`, `m = 5`, `D = 1`, (4.1) gives `M = 1 < m - 1`: (4.5) sums two constraint rows, the full count five, and the equivalence still gives the surplus (`28 < 41`).
4. **No new definitions.**
5. **Hypotheses.** Without `hJ` the natural-number denominator is zero. Without `hden` the count fails: at `n = 4`, `A = 2`, `D = 1`, take `{0, 1}` and `{2, 3}`. Each hypothesis of the equivalence is needed; a test exhibits (4.5) true and the surplus false without `d ≤ n` (`n = 1`, `d = 3`, `A = 2`, `m = 3`, `D = 2`, `M = 1`), without `1 ≤ d` (`d = 0`, `M = 0`), and without (4.1) (`n = 2`, `d = 1`, `A = 2`, `m = 1`, `D = 0`, `M = 1`). In Theorem 4.10, `M ≥ 1` serves only to give `1 ≤ d`. The other hypotheses are those of the statements replaced.
6. **Probes.** `trivial`, `simp`, `decide` and `aesop` fail on every headline theorem. `exact?` finds only the theorem itself, and times out on the two counting forms.

## Admissions and axioms

None added, none closed. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for each of:

```text
Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le
Finset.card_le_of_fiber_card_le_of_inter_card_le
ReedSolomon.card_isAffineExceptional_persistent_map_le
ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation
ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation
ReedSolomon.affineMcaError_le_of_interpolation
ReedSolomon.exists_affineExceptional_finset_card_map_le
ReedSolomon.affineMcaError_le
ReedSolomon.mul_card_constraintSupport_lt_card_monomialSupport_iff
ReedSolomon.affineMcaError_le_of_sum_lt
```

The tests pin this with `#guard_msgs`.

## Validation

Lean v4.36.0, Linux x86-64, after `lake exe cache get`. Base: `main` at `3470fb83`; `main` has since advanced by three commits that touch none of these files.

- At the head `f160cb9f`: `./scripts/validate.sh --axioms` exits 0, with no warnings in `ArkLib` or `ArkLibTest` and `axiomsweep: check passed`. `kb/lint.py`, `check-docs-integrity.py` and `check-writing.py` pass.
- `source-trust-audit.py`: 10 new `example`s over the two commits, all under `ArkLibTest/`. 9 files changed, no generated drift. `check-pr-title.py --strict` passes.

## Breaking changes

All from the first commit; the second only adds.

- `ReedSolomon.card_isAffineExceptional_persistent_map_le`: the conclusion is in `ℕ` with `⌊ℓ⌋` (was in `ℝ` with `ℓ`). `hdB : d + 1 ≤ B` is removed.
- The three `_of_interpolation` statements: the first summand is the cast of a floored natural number. `Nat.cast_div_le` recovers the real factor.
- No renames. In-repository callers, updated here: the proof of Theorem 1.1, and the tests.

## Known gaps

- The Reed–Muller persistent count and its Theorem 4.10 analogue keep the real `ℓ`, as the paper's appendix does.
- The two counting forms of Theorem 4.10 have no paper-hypothesis variant; the equivalence applies to them the same way.

## Related work

Closes the floored-factor item of unit 9 on the CWYZ26 paper page, and replaces that page's prose argument about (4.5) with a theorem. No other open pull request or issue covers either (searched `CWYZ26`, `Johnson`, `floor`, `interpolation inequality`, `constraintSupport`, `AffineCombiner`, the declaration names, and by changed path, on 2026-12-12).

Produced with Claude (Anthropic) under the author's direction. Checked by the Lean kernel and the validation above.

## Checklist

- [x] I searched the open pull requests and issues for overlapping work.
- [x] I did the applicable statement checks in CONTRIBUTING.md, "Statement Correctness".
- [x] The description matches the code and the evidence.
- [x] The pull request contains no working files from a tool session.

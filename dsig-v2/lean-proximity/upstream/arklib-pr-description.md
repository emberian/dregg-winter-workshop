<!--
Proposed title: feat(AffineCombiner)!: floor the Johnson factor in Lemma 4.5 and Theorem 4.10 (CWYZ26)
Branch: cwyz26-floored-johnson, commit 370f108738ec0cbf06ec4c561ce8e840f16d52dc, base main at 3470fb8379b9e195829cf3c5fb5d632792a68811.
Opened 2026-12-12 as https://github.com/Verified-zkEVM/ArkLib/pull/1800 from emberian:cwyz26-floored-johnson, on ember's go.
-->

## Summary

Bound (4.13) of [CWYZ26] uses `⌊ℓ⌋`, where `ℓ = n(B - d - 1)/(B² - n(d + 1))`. The Lean statements used `ℓ`. This closes that item of "Open Formalization Gaps".

The quantity bounded is a count, so the Johnson argument already gives the floor. The proof now stays in `ℕ` where it used to pass to `ℝ`.

The statements are strengthened in place. Each implies its predecessor. The one caller, Theorem 1.1, keeps its statement.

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

with `n = Fintype.card ι`, `q = Fintype.card F` and `B = affinePersistenceThreshold d n 1 η`. Nothing else in those statements changes. The differences from the paper that remain are the two the paper page records: `M` is free, and the interpolation condition counts every order `s < m`.

Statement checks:

1. **Source.** Compared above. The paper page rows for Lemma 3.2 with fibers, Lemma 4.5 and Theorem 4.10, and its gaps section, are updated.
2. **Satisfiable, and the floor matters.** At `d = 16`, `n = 100`, `η = 1/2`, `q = 2⁶⁴` (budgets `m = 4`, `D = 42`, `M = 19`; `A = 90`, `B = 64`), `ℓ = 4700/2396 ≈ 1.96` and `⌊ℓ⌋ = 1`. A test proves `affineMcaError < 3/2⁶⁵`. A second shows the real-factor term alone exceeds `3/2⁶⁵`.
3. **Tight.** Two 3-subsets of `Fin 5` meeting in one point attain `⌊5/2⌋ = 2`.
4. **No new definitions.**
5. **Hypotheses.** Without `hJ` the natural-number denominator is zero. Without `hden` the count fails: at `n = 4`, `A = 2`, `D = 1`, take `{0, 1}` and `{2, 3}`. The other hypotheses are those of the statements replaced.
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
```

The tests pin this with `#guard_msgs`.

## Validation

Lean v4.36.0, Linux x86-64, after `lake exe cache get`. Base: `main` at `3470fb83`; `main` has since advanced by three commits that touch none of these files.

- `./scripts/validate.sh --axioms`: exit 0, no warnings in `ArkLib` or `ArkLibTest`, `axiomsweep: check passed`. Run at `2e52bd50`, which differs from the final commit by one sentence of `docs/kb/papers/CWYZ26.md`.
- At the final commit `370f1087`: `kb/lint.py`, `check-docs-integrity.py` and `check-writing.py --base origin/main` pass. `pr-scope.py`: 7 files, no generated drift. `source-trust-audit.py`: 5 new `example`s, all under `ArkLibTest/`. `check-pr-title.py --strict` passes.

## Breaking changes

- `ReedSolomon.card_isAffineExceptional_persistent_map_le`: the conclusion is in `ℕ` with `⌊ℓ⌋` (was in `ℝ` with `ℓ`). `hdB : d + 1 ≤ B` is removed.
- The three Theorem 4.10 statements: the first summand is the cast of a floored natural number. `Nat.cast_div_le` recovers the real factor.
- No renames. In-repository callers, updated here: the proof of Theorem 1.1, and the tests.

## Known gaps

- The Reed–Muller persistent count and its Theorem 4.10 analogue keep the real `ℓ`.
- Unchanged, as on the paper page: `M` is free; the interpolation condition counts every order `s < m`.

## Related work

Closes the floored-factor item of unit 9 on the CWYZ26 paper page. No open pull request or issue covers it (searched `CWYZ26`, `Johnson`, `floor`, `AffineCombiner`, the declaration names, and by changed path, on 2026-12-12).

Produced with Claude (Anthropic) under the author's direction. Checked by the Lean kernel and the validation above.

## Checklist

- [x] I searched the open pull requests and issues for overlapping work.
- [x] I did the applicable statement checks in CONTRIBUTING.md, "Statement Correctness".
- [x] The description matches the code and the evidence.
- [x] The pull request contains no working files from a tool session.

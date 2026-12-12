<!--
Proposed title: feat(AffineCombiner)!: floor the Johnson factor in Lemma 4.5 and Theorem 4.10 (CWYZ26)
Branch: cwyz26-floored-johnson, commit 370f108738ec0cbf06ec4c561ce8e840f16d52dc, base main at 3470fb8379b9e195829cf3c5fb5d632792a68811.
-->
<!--
Use the title format in CONTRIBUTING.md, "Title Format".
Delete a section only if it does not apply, and keep the heading of each other section.
-->

## Summary

The bound (4.13) of Theorem 4.10 in [CWYZ26] multiplies `max{q, C(n, 2)}` by the floor of the
Johnson factor `n(B - d - 1)/(B² - n(d + 1))`. The Lean statements used the real factor. Their
bound was therefore larger than (4.13) whenever the factor is not an integer. The paper page listed
this difference under "Open Formalization Gaps".

This pull request states the Reed–Solomon persistent count and the three Theorem 4.10 statements
with the floored factor. The persistent count bounds the number of distinct rational pairs, which
is a natural number, so the Johnson bound gives the floor with the same argument. The change
replaces the statements in place. The floored statements imply the real-valued ones, and the
only caller, the proof of Theorem 1.1, now goes through them.

Changes:

- `Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le` (new): the labelled Johnson count
  with the floor, in `ℕ`. The existing real-valued
  `Finset.card_le_of_fiber_card_le_of_inter_card_le` keeps its statement and is now derived from
  it. The Reed–Muller persistent count still uses the real-valued form.
- `ReedSolomon.card_isAffineExceptional_persistent_map_le`: the floored factor, in `ℕ`. The
  hypothesis `d + 1 ≤ B` is removed, since the floored count does not need it.
- `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation`,
  `ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation` and
  `ReedSolomon.affineMcaError_le_of_interpolation`: the floored factor.
- `ReedSolomon.exists_affineExceptional_finset_card_map_le` (Theorem 1.1, unchanged statement):
  its proof bounds the floor by the real factor through a private lemma, then proceeds as before.
- Acceptance tests and the CWYZ26 paper page.

## Formalized statements

`Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le` is Lemma 3.2 ([MS77, Ch. 17,
Theorem 3], as the paper cites it) for a family whose members carry labels, times the fiber size,
with the floor of the Johnson factor. It is stronger than the real-valued statement it replaces as
the core lemma. It needs no `D ≤ A`: if `A < D`, no set of `A` elements fits in the ambient type.

```lean
theorem card_le_div_mul_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ}
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    C.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) * M
```

`ReedSolomon.card_isAffineExceptional_persistent_map_le` is Lemma 4.5 with the floor of `ℓ`.
The paper states Lemma 4.5 with the real `ℓ` and takes the floor in (4.13); the Lean statement is
the stronger form. As before, it counts every persistent exceptional challenge, including the
paper's excluded set, and takes challenges from a finite type `K` through `φ : K ↪ E`.

```lean
theorem card_isAffineExceptional_persistent_map_le {K E : Type*} [Fintype K] [Field E]
    [DecidableEq E] (domain : ι ↪ E) (f g : ι → E) (φ : K ↪ E) {d A B : ℕ}
    (hJ : Fintype.card ι * (d + 1) < B ^ 2) :
    #{c : K × K | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
        IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P} ≤
      Fintype.card ι * (B - (d + 1)) / (B ^ 2 - Fintype.card ι * (d + 1)) *
        max (Fintype.card K) ((Fintype.card ι).choose 2)
```

`ReedSolomon.affineMcaError_le_of_interpolation` is Theorem 4.10, bound (4.13), with the floor.
The first summand is `⌊n(B - d - 1)/(B² - n(d + 1))⌋ · max{q, C(n, 2)} / q²`, computed with
natural-number division and subtraction under `n(d + 1) < B²`, which also gives `d + 1 < B`.
The remaining differences from the paper are the ones the paper page already records.
`M` is a free parameter: the paper's `M ≥ 1` and formula (4.1) are not assumed.
The interpolation condition counts the constraints of every order `s < m`.
For `M ≥ 1` given by (4.1), it is equivalent to (4.5).

```lean
theorem affineMcaError_le_of_interpolation [Fintype F] (domain : ι ↪ F) {d m D M : ℕ} {η : ℝ}
    (hd : 1 ≤ d) (hdn : d < Fintype.card ι) (hη : 0 < η)
    (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hsurplus : Fintype.card ι * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * affineThreshold d (Fintype.card ι) η - D) (M + 1) (D + 1)).card)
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

`ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation` and
`ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation` are the counting forms
of the same bound, over `F` and for challenges from `K` through `φ : K ↪ E`. Their first summand
is the same floored natural number, cast to `ℝ`.

Statement checks (CONTRIBUTING.md, "Statement Correctness"):

1. Source comparison: above, and in the paper page rows for Lemma 4.5, Theorem 4.10 and
   "Lemma 3.2 with fibers", and in "Open Formalization Gaps".
2. Satisfiable hypotheses: the acceptance tests apply each headline theorem at concrete
   parameters. The Theorem 4.10 test takes `d = 16`, `n = 100`, `η = 1/2` and the paper's budgets
   (`m = 4`, `D = 42`, `M = 19`, from `AffineParams.surplus`), with `A = 90` and `B = 64`.
3. Bound below one, and the floor exercised: at those parameters and `q = 2⁶⁴`, the real factor is
   `4700/2396 ≈ 1.96` and its floor is `1`. The floored bound gives
   `affineMcaError < 3/2⁶⁵`. A second test shows that the persistent term with the real factor
   alone exceeds `3/2⁶⁵`, so the real-valued statement cannot give this bound. The generic count
   is tested where the floor is attained: two 3-subsets of `Fin 5` meeting in one point, with
   bound `⌊5/2⌋ = 2`. The persistent-count test over `𝔽₄ ⊂ 𝔽₁₆` now gives `6` in place of `48/5`.
4. No new definitions.
5. Hypotheses: the floored statements drop `d + 1 ≤ B`. `hJ` (`n(d + 1) < B²`) is necessary: without
   it the natural-number denominator is zero and the bound is zero. For the generic count, a probe
   showed the conclusion fails at `n = 4`, `A = 2`, `D = 1` (so `nD = A²`) for the halves `{0, 1}`
   and `{2, 3}`, with every other hypothesis true (`decide`). The other hypotheses of the
   Theorem 4.10 statements are unchanged.
6. In a probe file outside the repository, `trivial`, `simp`, `decide` and `aesop` fail on each
   headline theorem (`simp` makes no progress or leaves the goal, `decide` rejects free variables,
   `aesop` fails). `exact?` finds only the theorem itself for the generic count, the persistent
   count and `affineMcaError_le_of_interpolation`; it times out at the default heartbeats on the two
   counting forms of Theorem 4.10.

## Admissions and axioms

No admissions added or closed. `#print axioms` on the branch:

```text
'Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Finset.card_le_of_fiber_card_le_of_inter_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.card_isAffineExceptional_persistent_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.affineMcaError_le_of_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.exists_affineExceptional_finset_card_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.affineMcaError_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The acceptance tests also check these with `#guard_msgs`.

## Validation

All commands ran on a Linux x86-64 machine (32 cores) with Lean v4.36.0, after
`lake exe cache get`.

- `./scripts/validate.sh --axioms` on commit `2e52bd50e762a862d3713264766b0ce1ed167aa3`: exit 0,
  ending with `axiomsweep: check passed (no sorry or non-standard axioms).` and
  `All requested validation checks passed.` The warning budgets printed
  `No ArkLibTest warnings (including admissions) found.` and
  `No ArkLib non-sorry warnings found.`
- That commit differs from the final commit `370f108738ec0cbf06ec4c561ce8e840f16d52dc` by one
  sentence in `docs/kb/papers/CWYZ26.md`, split after the writing check. On the final commit:
  `scripts/kb/lint.py` (`Knowledge base lint passed.`), `scripts/check-docs-integrity.py`
  (`All documentation integrity checks passed.`) and `scripts/check-writing.py --base origin/main`
  (`No writing suggestions.`).
- `scripts/pr-scope.py summary --base origin/main`: seven changed files, no deleted paths, no drift
  under `docs/kb/_generated/`, no untracked files. `scripts/pr-scope.py stale-refs`: no output.
- `scripts/source-trust-audit.py --base-ref origin/main`: five added `example`s, all in
  `ArkLibTest/`; `explicit_axiom` and `native_trust` unchanged at 0; no admissions added.
- `scripts/check-pr-title.py --strict` on the title: correct format.

## Breaking changes

- `ReedSolomon.card_isAffineExceptional_persistent_map_le`: the conclusion is now a
  natural-number inequality with the floored factor, in place of a real inequality with the real
  factor. The hypothesis `hdB : d + 1 ≤ B` is removed.
- `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation`,
  `ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation`,
  `ReedSolomon.affineMcaError_le_of_interpolation`: the first summand of the bound is the cast of
  the floored natural number. A caller that needs the real factor can bound the floor by it with
  `Nat.cast_div_le`.
- In-repository callers: the proof of `ReedSolomon.exists_affineExceptional_finset_card_map_le`
  (updated) and the acceptance tests (updated). No declaration is renamed.

## Known gaps

- The Reed–Muller persistent count `ReedMuller.card_isAffineExceptional_persistent_le` and the
  Reed–Muller analogue of Theorem 4.10 keep the real factor `ℓ`. This pull request does not change
  them.
- The remaining Theorem 4.10 differences recorded on the paper page are unchanged: `M` is a free
  parameter, and the interpolation condition counts constraints of every order `s < m`.

## Related work

The paper page listed the floored factor as the open part of unit 9 and in "Open Formalization
Gaps"; this pull request closes that item. `gh pr list` and `gh issue list` on
Verified-zkEVM/ArkLib (open, searches `CWYZ26`, `Johnson`, `floor`, `AffineCombiner` and the changed
declaration names), on 2026-12-12, found no open pull request for this target and no open pull
request that changes the edited files. The open issues found (#1602, #1753, #893) do not cover it.

Tools: the change was produced with Claude (Anthropic) under the author's direction. The Lean
kernel checked the proofs, and the validation above ran on the branch.

## Checklist

- [ ] I searched the open pull requests and issues for overlapping work.
- [ ] I did the applicable statement checks in CONTRIBUTING.md, "Statement Correctness".
- [ ] The description matches the code and the evidence.
- [ ] The pull request contains no working files from a tool session.

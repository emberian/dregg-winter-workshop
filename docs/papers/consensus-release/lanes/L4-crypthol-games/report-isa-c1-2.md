# C1 v2 secrecy in Isabelle/CryptHOL, second pass: the Hint-RLWE, RLWE and NTRU hops

2026-12-22. Lane `c1-proof`. Nothing in this repository is committed by this lane.
Continues `report-isa-c1.md`. The paper proof these theories follow is `pqtr/docs/c1/v2/theorem.md` (rewritten the same day; its §9 has the table of what is checked and what is a paper proof).

## 1. Build

Session `C1_Release` under its own name, with every theory, on the build host (24 threads, Isabelle2026, AFP afp-2026-12-20), in a copy of `isabelle/` whose `c1/*.thy`, `lattice/*.thy` and `ROOT` are byte-identical to this tree (md5 compared after the build):

```
Finished Consensus_Release_Base (0:01:13 elapsed time)
C1_Release: theory C1_Release.C1_Algebra 100%        C1_Release.C1_Quorum 100%
C1_Release: theory C1_Release.C1_Pool 100%           C1_Release.C1_Shamir_Sim 100%
C1_Release: theory C1_Release.C1_Hybrid 100%         C1_Release.C1_Instances 100%
C1_Release: theory C1_Release.C1_Guess 100%          C1_Release.C1_Hint_Hop 100%
C1_Release: theory C1_Release.C1_Challenge_Hop 100%  C1_Release.C1_NTRU_Hop 100%
C1_Release: theory C1_Release.C1_Secrecy 100%
C1_Release: theory Lattice_Assumptions.Lattice_Assumptions 100%, Lattice_Sampling 100%, Lattice_Rank1 100%
C1_Release: theory Consensus_Coupling.Consensus_Coupling 100%, Tendermint_Model 100%
Finished C1_Release (0:01:00 elapsed time, 0:01:50 cpu time)
```

Log: `isa-c1-2-logs/C1_Release-build-1.log`. The shared session `Lattice_Assumptions` (four theories, `Lattice_Hints` included) also finishes with the added theory: `isa-c1-2-logs/Lattice_Assumptions-build-2.log`. No `sorry`, `oops`, `axiomatization`, `quickcheck` or `nitpick` in `c1/` or `lattice/` (grep count 0 per file).

Not built here: the TSKE sessions that import `lattice/`. `Lattice_Rank1.thy` is a new file and the three existing lattice files are unchanged, so they see no difference.

## 2. Files

New, all untracked like the rest of `c1/` and `lattice/`:

| File | Content |
|---|---|
| `lattice/Lattice_Rank1.thy` | a four-element index type `quad`; the games of `Lattice_Assumptions` at the small dimensions C1 uses; `uniform_plus`; `uniform_fibre` (a uniform u is "f u from the image law, then u uniform on the fibre") |
| `c1/C1_Guess.thy` | the identity guess |
| `c1/C1_Hint_Hop.thy` | the wider game `wide_game`; the order change for it; the game `g5`; the reduction `B5`; the Hint-RLWE hop |
| `c1/C1_Challenge_Hop.thy` | the challenge `chal_real` / `chal_unif`; the reduction `B6`; the RLWE hop and the one-time pad |
| `c1/C1_NTRU_Hop.thy` | a hybrid over the rounds of a round game; the NTRU hops for release blocks and for the challenge block |
| `c1/C1_Secrecy.thy` | the composed bound; locale `c1_hint_hard`; the bound with RLWE only; an instance |

`ROOT`: the five `c1/` theories were added to `C1_Release` and `Lattice_Rank1` to `Lattice_Assumptions`. Nothing else in `ROOT` was touched.

## 3. What is checked, in words (the statements are in the theories; names given)

All of this is inside locale `c1_core` of `C1_Hybrid` (a preimage sampler with error ε_smp; laws D_s, D_1, D_p, D_x; convolution error ε_conv), for every adversary (`A1`, `absorb`, `ask`, `upd`, `fin`) and every number of release rounds n.

1. **The wider game** (`wide_game`). As `core_game`, with two generalisations: the challenge identity block h* is drawn from an arbitrary law `Hs`, and the challenge returns a pair (mu, ch) of which the adversary absorbs ch and the final predicate sees mu. `core_game_wide`: the old game is the instance with `Hs` uniform and mu trivial. `wide_hyb4`: the order change costs n·(2ε_conv + ε_smp) for every `Hs`.
2. **Hint-RLWE hop** (`g5_is_hint_game`, `hyb5`, `hyb4_hyb5`). `g5 rl` is the game after the order change with every release answered from the hint values (u, dec0 u·s + y1, dec0 u·s′ + y0) and the public-key element β − (a·sk + s′k) − (if rl then a·s + s′ else v), v uniform. `wide_sim_g5`: the game after the order change is `g5 True` (this uses `C1_Algebra.preimage_target_from_hints`). `g5_is_hint_game`: `g5 rl` **equals** `hint_rlwe.game D_s D_1 (map_pmf dec0 (pmf_of_set UNIV)) n rl (B5 …)`, the game of `Lattice_Assumptions` with one sample (index type `unit`), n hints and the challenge law "Decomp₀ of a uniform element", run with the explicit reduction `B5`. `B5` receives neither s nor s′; it resamples u from the fibre {u. dec0 u = c} and consumes the n hints in order (`rounds_lazy_list`). So |Pr[after the order change] − Pr[`g5 False`]| = `hint_rlwe.adv … (B5 …)`, for every law of h*.
3. **RLWE hop** (`g5_chal_real`, `g5_chal_unif`, `hyb6`). With h* uniform and the challenge `chal_real M chi post enc`: mu ← M, r and four errors ← chi, the adversary gets `post mu (a·r + e0, b·r + e1, h*·r + e2, t·r + e3 + enc mu)` for arbitrary functions `post` and `enc`. `g5 False` with this challenge **equals** `mlwe.real_game chi (B6 …)` at rank 1 with four samples (rows a, b, h*, t), and `g5 False` with `chal_unif M post` (`post mu` of four uniform elements) **equals** `mlwe.rand_game (B6 …)`: in the uniform world `enc mu` has disappeared. `B6` samples the secrets behind the hints itself.
4. **NTRU hops** (`rounds_hybrid`, `rounds_ntru`, `wide_ntru`, `wide_hstar_ntru`, `g5_hstar_ntru`). `rel_ro` is the release with a uniform identity block and no trapdoor. n rounds of `rel_ro` and n rounds of `rel_real` (blocks from `gen`) differ by at most the sum over the n positions of `trapdoor_ntru_adv gen` of explicit reductions. Changing the law of h* between `map_spmf fst gen` and uniform, in `wide_game` and in `g5`, is exactly one `trapdoor_ntru_adv gen`.
5. **Composition** (`C1_Secrecy.scheme_to_hyb6`). The aggregate game with uniform identity blocks, real-order releases and the real challenge differs in Pr[True] from `g5 False (uniform) … (chal_unif M post)` by at most
   (n + 2) advantages `trapdoor_ntru_adv gen` + n·(2ε_conv + ε_smp) + one `hint_rlwe.adv` (of `B5`, with h* a generated key) + one `mlwe.adv chi` (of `B6`, four samples).
   The order of hops is: h* to a generated key, release blocks to generated keys, order change, Hint-RLWE, h* back to uniform, RLWE. This is the order of theorem.md (statistical and Hint-RLWE steps while every block is a trapdoored key).
6. **Hint-RLWE from RLWE as one named assumption** (locale `c1_hint_hard`, assumption `hint_rlwe_hard`): for a fixed reduction transformer K, `hint_rlwe.adv … Qn 𝒜 ≤ mlwe.adv chi0 (K 𝒜) + 4·ε_hint + 2·δ_hint` for all 𝒜. The comment on it names ePrint 2023/623 Theorem 1 at d = m = 1 with the spectral bound (ePrint 2024/959 Theorem 1) and theorem.md Lemma H, with the hypotheses. `scheme_to_hyb6_rlwe`: the composed bound with a one-sample RLWE advantage + 4ε_hint + 2δ_hint in place of the Hint-RLWE term. The locale has an instance (`uniform_hard`, all laws uniform, every error 0, by `hint_rlwe_uniform_adv`): it shows consistency, it is not the scheme.
7. **The guess** (`C1_Guess.guess_advantage`): if a lossless game outputs (index below Q, win bit) and a second game draws j uniformly below Q and outputs the win bit when the index is j and a fair coin otherwise, then Pr[second = True] − ½ = (Pr[first wins] − ½)/Q.

Assumptions in force for 1 to 5: only those of `c1_core` (`G6_sample_pre`: theorem.md Lemma G; `conv`: Lemma C). Hint-RLWE, RLWE and NTRU appear as advantage terms of the games in `lattice/`, never as hypotheses.

## 4. What remains a paper proof (theorem.md §4)

- **The final game.** `g5 False … (chal_unif M post)` still hands the adversary `post mu` of four uniform elements and lets `fin` see mu. That its winning probability is at most ½ + Adv^AEAD + Q_G·2^-256 is the G_fo and AEAD argument of Hyb8, on paper.
- **The random oracle H_id and the factor Q_id.** The checked games have one challenge identity block and a fresh block per release; there is no H_id oracle. That these are the scheme's programmed H_id values (distinct identities, one release per identity, Q_id queries), the guess of id* and which terms the factor Q_id multiplies are on paper. `guess_advantage` is checked as a statement about any game and is not composed with the chain.
- **Before the aggregate game.** Hyb1 (signatures, envelopes, the law of an honest dealing given its proof, the sum of f+1 honest parts) and the composition of `C1_Shamir_Sim.pool_view_from_aggregates` with the aggregate game.
- **The lattice facts.** Lemma C (ε_conv = ε/(1−ε)), Lemma G (ε_smp = 4ε + 4ε²), Lemma H (4ε + 2δ_hint, with Lemma B for δ_hint), Lemma L, Lemma R, Lemma D: proved or checked against their sources in theorem.md §2, not formalised.
- **The model.** A round-machine adversary; the challenge before the first release; ideal V3S at the aggregate level; no erasure; R_q as a product of fields in `C1_Shamir_Sim`. As in `report-isa-c1.md` §5.3.
- **The pool machine is not composed with the game.** `C1_Pool` is why "a fresh pool and a fresh identity per release" is the right definition; the composition is on paper (theorem.md Hyb1 (a)).

## 5. Findings while doing this

1. `mlwe chi` has one law for the secret and the errors. The code samples r and the four errors at the same width σ_r (`ibe::sample_enc_randomness`), so the game fits.
2. The scheme's challenge has four RLWE samples, one per element of (a, b, h*, t), for (u0, u1, u2, v); theorem.md counts four. 2026/021 Theorem 2 prints an RLWE term with 3 samples; why it has three was not worked out here.
3. The Hint-RLWE hop needs the challenge law of the game to be "Decomp₀ of a uniform ring element", which is 2026/021 Fig. 3 exactly. A challenger that gave the reduction a different law for c₀ (for example a rounded Gaussian) would not match the releases.

## 6. Not read, not checked

- No second, cold reading of the new statements by a reader who did not write them. The lane that launched the mechanisation read every statement in §3 against theorem.md; the same lane wrote theorem.md.
- The efficiency of `B5` (it samples from a fibre of Decomp₀, which is easy for the real Decomp but is not shown) and of `B6`.
- The TSKE sessions were not rebuilt.

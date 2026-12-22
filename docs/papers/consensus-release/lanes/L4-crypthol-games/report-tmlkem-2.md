# Threshold ML-KEM release in CryptHOL, part 2: the two open steps, and concrete Shamir over GF(3329)

21 December 2026. Continues `report-tmlkem.md`. I stopped at the ~700K-token budget, as asked.

## 0. Status

- **Session:** `Threshold_MLKEM_Release`, in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/threshold_mlkem/`.
- **Theories, in build order:** `Sqrt_Bits`, `Sqrt_Bits_3329`, `Exec_Stop` (new), `Threshold_Release`, `Shamir` (new), `GF3329` (new). About 2,240 lines in total.
- **No `sorry` remains in any theory** (`grep -n sorry *.thy` is empty). The ROOT still sets `quick_and_dirty`; nothing relies on it any more, and it can be removed.
- **The session builds green on the build host:** build `u23`, `Finished Threshold_MLKEM_Release (0:00:25 elapsed time)` (log `logs/build-u23.log` in this folder).
  - Builds `u21` and `u22` were red only on obligations inside the `sublocale shamir_release ⊆ threshold_release` proof. In a `show … for dk`, the variable dk received a fresh type with no `finite` sort. Annotating `dk :: "'m ⇒ 'f"` fixed both.
- **Task 3 (C1-Commit game):** not started, apart from reading the first 6 KB of `definitions_and_games.md` (notes in §5).

Build command, run on the build host:

```
cd /home/the build host/lanes/consensus-release-l4/isabelle && SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane consensus-release-l4 \
  /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -D . -o threads=6
```

The Mac script `L4-crypthol-games/build.sh <tag>` rsyncs and builds. The session timeout is 300 s; once the build is green, raise it.

## 1. `guess_sum`: proved

```
lemma guess_sum:
  "(∑g∈slots. spmf (guessed_game True (Some g) False 𝒜) True - spmf (guessed_game False (Some g) False 𝒜) True)
   = spmf (release_game True 𝒜) True - spmf (release_game False 𝒜) True"
```

How it is proved:

- **`Exec_Stop.exec_gpv_stop`** (new, generic). Suppose oracle Q' equals Q followed by "fail if the new state is bad" (`keep`), and bad states are sticky under Q. Then

  ```
  exec_gpv Q' A s = exec_gpv Q A s ⤜ keep (λ(a, s'). ¬ bad s')
  ```

  for every good s. It is proved as two `ord_spmf` inequalities, each by `exec_gpv_fixp_parallel_induct`, combined with `spmf.leq_antisym`.
- **The guessed game is the real game restricted to runs that are not bad for g.** With `bad_g g` defined as: more than d shares of g opened, or g released, or a challenge on another slot.
  - Lemma `guessed_oracle_keep`: one oracle step of the guessed game equals the real step followed by `keep`.
  - Lemma `bad_g_sticky`: `bad_g` is never left.
- **Before the challenge, b plays no role.** Stopping at the challenge gives the same restricted run for b = True and b = False (`nochal_keep`, `nochal_sticky`, `exec_gpv_stop` applied twice).
- **Invariant `chal_inv`.** The challenge slot is in `slots`, is not released, and has at most d opened shares. It holds on every result state (CryptHOL's `callee_invariant_on.exec_gpv_invariant`).
- **`guess_sum_fixed_keys`: measure arithmetic for fixed keys.**
  - On runs with a challenge, exactly one g is good (finite disjoint union, `measure_spmf.finite_measure_finite_Union`).
  - Runs without a challenge cancel between b = True and b = False.
- **Lifting over the keys:** integrate over `f_keygen` (`integral_sum`, `integral_diff`).

## 2. `adaptive_shares_free`: proved

```
lemma adaptive_shares_free:
  assumes "g ∈ slots"
  shows "guessed_game b (Some g) False 𝒜 = guessed_game b (Some g) True 𝒜"
```

On the left, slot g's shares are read from the actual sharing of dk. On the right, they come from a lazily sampled uniform table. The equality holds for any adversary that corrupts and votes adaptively at any time, including after the challenge.

How it is proved (`Threshold_Release.thy`, after `reduction_runs_guessed_game`):

- **`eager_is_full_table`.** The eager game is the lazy oracle started with the full table of the sharing, `full sh = (λj. if j < n then Some (sh ! j) else None)`. Proved by bisimulation.
- **Conditioning.** `condL dk L = cond_spmf (share dk) {sh. agrees L sh}`, where `agrees L sh` means sh is consistent with every share read so far.
  - `measure_agrees`: the probability of agreeing is (1/|Sh|)^|dom L| whenever at most d shares have been read. This follows from `shares_uniform`.
  - `lossless_condL` and `condL_empty`.
- **`condL_next` (disintegration).** If fewer than d shares are known and j is new:

  ```
  condL dk L = spmf_of_set UNIV ⤜ (λu. condL dk (L(j ↦ u)))
  ```

  This is a finite-sum computation over reals. It is the information-theoretic content of "adaptive corruption is free".
- **`lazy_step` (one oracle step).** Drawing the sharing conditioned on what was read, then answering eagerly, equals answering lazily and drawing afterwards. Proved case by case on the query.
  - Invariant `good`: everything read lies in the opened set of g, at most d shares of g are opened, and corrupted parties are below n.
  - `good_step`: the invariant is preserved.
- **`lazy_le1`, `lazy_le2` and `lazy_exec`.** Two one-sided fixpoint inductions over `exec_gpv`, with the CryptHOL `defines` trick (a fixed copy of the other side), then antisymmetry:

  ```
  condL dk L ⤜ (λsh. map drop_table (exec (lazy oracle) 𝒜 (st, full sh))) = map drop_table (exec (lazy oracle) 𝒜 (st, L))
  ```

- **Assembly** through `f_keygen_update` (re-sampling slot g's entry leaves the key table unchanged) and `game_oracle_ignores_guessed_shares`.

The release theorem therefore has no open steps left. It depends only on the locale assumption `shares_uniform`, and the next section discharges that for real Shamir sharing.

```
theorem release_secure: "release_adv 𝒜 ≤ length slot_list * cca_adv (release_reduction 𝒜)"
```

## 3. Concrete Shamir (`Shamir.thy`)

```
shamir_eval s cs x = (λm. poly (Poly (s m # map (λc. c m) cs)) x)          s :: 'm ⇒ 'f, coefficients cs: d vectors
shamir_share xs d s = map_spmf (λcs. map (shamir_eval s cs) xs) (iid d (spmf_of_set UNIV))

theorem shamir_shares_uniform:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite ⇒ 'f"
  assumes "distinct xs" "0 ∉ set xs" "length xs = n" "d < n"
          "distinct js" "set js ⊆ {..<n}" "length js ≤ d"
  shows "map_spmf (λsh. map ((!) sh) js) (shamir_share xs d s) = iid (length js) (spmf_of_set UNIV)"
```

The proof:

- **`shamir_eval_inj`.** For d distinct nonzero points, the map from the coefficients to the d evaluations is injective. In each coordinate, the difference of the two polynomials has degree at most d and has the d + 1 roots 0, p₁, …, p_d, so it is zero (`poly_roots_degree`).
- **`shamir_points_uniform`.** An injective map from the finite set of length-d lists into itself is a bijection, so uniform input gives uniform output (`card_subset_eq`).
- **Restricting to fewer parties.** Extend js to d party indices with indices not in js, then take the prefix (`iid_take`).

Locale `shamir_release` fixes the KEM with `dk :: 'm ⇒ 'f` and points `xs` (distinct, nonzero, length n, with d < n). It proves `sublocale shamir_release ⊆ threshold_release … "shamir_share xs d" …` and the theorem `shamir_release_secure` (the same bound as `release_secure`).

## 4. GF(3329) (`GF3329.thy`; processed with no error in build u21)

- **The field.** `typedef gf3329 = {0..<3329::int}`, with `comm_ring_1` operations modulo 3329, then `finite`, `card_gf3329` (CARD = 3329) and `field`.
  - The inverse is `THE y. x * y = 1`. It exists because multiplication by a nonzero element is injective (3329 is prime: `prime_3329_int`, from `prime_3329`), and an injective map on a finite set is surjective.
- **Points.** `gf_points n = [1, 2, …, n]` is distinct and nonzero for n ≤ 3328 (lemma `gf_points`).
- **Locale `gf3329_release`.** dk's secret is `'m ⇒ gf3329`, with d < n ≤ 3328. `sublocale gf3329_release ⊆ shamir_release … (gf_points n) …` gives:

  ```
  theorem gf3329_release_secure: "release_adv 𝒜 ≤ length slot_list * cca_adv (release_reduction 𝒜)"
  ```

  In English: against the ideal key generation that deals Shamir shares over GF(3329), with degree d and privacy against d < n parties, of each slot's secret vector, the release advantage is at most the number of slots times the IND-CCA advantage of the explicit reduction. This holds with corruption and votes at any time, including after the ciphertexts, as long as at most d shares of the challenge slot are ever opened.
- **Not formalized:**
  - how ML-KEM's dk encodes as `'m ⇒ gf3329`. The intended encoding is the 768 coefficients of s, plus z as bits or field elements. ek and H(ek) are public.
  - the link between `Sqrt_Bits_3329`'s residues and the `gf3329` type.

## 5. C1-Commit game (task 3): not done

I only read the first section of `~/dev/pqtr/docs/c1/definitions_and_games.md`. One observation for the successor. §1.1 says encryption takes only (mpk, id, M), and the perturbation-pool index π is mapped to the consensus view (h, v). Any formal game must therefore model views and timeouts explicitly, and the "single pre-finality exposure" invariant becomes a hypothesis about how the validator maps views to π. The view-0 timeout attack in §1.1 is the same failure as `QVote` for a non-finalizing outcome in our game.

I did not reach the Pre/Rel messages, the commitment on the prevote, Q releases or forks.

## 6. For the successor

1. Remove `quick_and_dirty` from the ROOT (no `sorry` remains), raise the 300 s timeout, and rebuild once to confirm.
2. Some proofs are slow. Watch for `simp`/`unfolding` with rules whose right-hand side re-matches the left: `unfold_lazy`, `game_oracle_ignores_guessed_shares`, `f_keygen_update[symmetric]`. Instantiate them, or use `subst`.
3. Task 3 (C1-Commit game) is untouched.

## 7. Processes stopped on the build host

None in this part. The builds ran through `timeout 20m swarm-slot` with Isabelle's own 300 s session timeout; timed-out sessions ended themselves.

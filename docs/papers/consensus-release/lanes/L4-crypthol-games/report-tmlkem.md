# Threshold ML-KEM release in CryptHOL: the root's shortest path, stated, partly proved, corrected

> **Status note, 21 December 2026 (evening). Parts of this report are out of date; read this first.**
>
> - **Nothing is `sorry` any more.** `guess_sum` and `adaptive_shares_free` are proved (see `report-tmlkem-2.md` §1 and §2). Where §0, §1, §4 and §5 below say that these two steps are `sorry`, that the induction for the adaptive adversary is open, or that the ROOT keeps `quick_and_dirty`, they describe the state at 15:19.
> - **The session builds without `quick_and_dirty`,** and a check theory (`Checks.thy`) fails the build if any main theorem depends on an oracle. Build: `Finished Threshold_MLKEM_Release (0:00:17 elapsed time)`, 18:17 on 21 December, the build host.
> - **The locale in §2 has changed.**
>   - Decapsulation is `decaps ek dk c`: the public ek and the shared secret part are separate arguments, so only the secret vector is shared.
>   - The assumptions `d < n`, `lossless_encaps`, `lossless_kem_key_gen` and `length_share` are gone from `threshold_release` (the proof never used them, and `lossless_encaps` was false for FIPS 203).
>   - The IND-CCA game now lives in a locale `kem`.
>   - `shamir_release` and `gf3329_release` can be interpreted globally (their assumption names no longer clash).
> - **§3 (square-root bits) is now connected to the release theorem** (`MLKEM_Keygen.thy`): the key generation of the release game is a function of fair bits, the MPC's keys have exactly that distribution, and the theorem is stated for an adversary that is also given every opened square.
> - **Two further steps are stated and proved** (`KEM_Steps.thy`): from keys built on true random bits to seeded FIPS 203 key generation under a pseudorandom-generator advantage, and from z derived by a random oracle to uniform z at the cost of a key-recovery term.
> - **Still open:** the derived-z step is proved for the single-key IND-CCA game, not yet carried through the release reduction; §6 below (what the theorem does not cover) still applies.
> - Theories: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/threshold_mlkem/`.

21 December 2026. Isabelle2026 + AFP 2026 on the build host, as set up in `report.md`.

## 0. Answer

The path is the right shape. With four corrections it gives a formal reduction whose only open parts are two generic probability steps, plus the citation of the MPC.

1. **"Reduce to multi-key IND-CCA by a hybrid over slots" is wrong as stated.** A released slot hands out dk, which is a key corruption, so multi-key IND-CCA without corruptions cannot answer releases. With one challenge, the correct reduction is to **single-key** IND-CCA by guessing the challenge slot, at a loss factor of M, the number of slots. That is what I state; the reduction itself is proved exact. A hybrid over slots would be for many challenges, and would need the same guessing inside each step.
2. **The game must count honest shares published in votes for outcomes that do not finalize.** The root's game shows the adversary dk of released slots and its corrupted parties' shares. Votes carry shares, so a slot can also have honest shares published while it never finalizes. My game has a `QVote` query, and the hypothesis is "at most d shares of the challenge slot are ever opened, corrupted or voted". Section 6 shows this is where the real risk sits.
3. **A decapsulation oracle is not needed, but it is free.** No party decapsulates an unreleased slot, so IND-CPA would suffice for secrecy. The assumption is IND-CCA anyway, so I give the adversary decapsulation under every slot except on the challenge ciphertext. That covers non-malleability for applications that open adversarial ciphertexts after release.
4. **Item 3 must be a joint statement.** "Four bits give exactly CBD₂" is true, but the MPC *opens every square*. The lemma it needs is that the opened squares and the key are independent, with the key exactly distributed. That is proved (§3). It covers x uniform on the nonzero residues only. How x = 0 is handled, and that x is uniform at all, belong to the cited MPC.

**"Adaptive corruption below the threshold costs nothing" holds in the ideal world, even after the ciphertexts are seen**, provided at most d shares of the challenge slot are opened over its whole lifetime. The release theorem's bound is exactly M · Adv_IND-CCA, with no factor that depends on when or whom the adversary corrupts.
- The information-theoretic core is proved: the next share is uniform and independent of dk and of every share already seen.
- The induction that lifts this to an adaptive adversary is `sorry`.

Unlike construction A, there is no selective-opening problem here. A share is not encrypted under anything; it is an information-theoretic Shamir share, so a simulator can sample it at corruption time.

The claim does *not* cover:
- the MPC protocol itself, which must be adaptively secure, with erasures;
- an adversary that accumulates more than d openings of a slot over time. Proactive refresh changes what counts.
- packed sharing above D − ℓ + 1 parties.

## 1. Files and build

- New session `Threshold_MLKEM_Release` in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/threshold_mlkem/`, declared in the existing `isabelle/ROOT` as `session Threshold_MLKEM_Release in threshold_mlkem = Game_Based_Crypto`. Isabelle does not allow two sessions in one directory, hence the subdirectory.
- Theories:
  - `Sqrt_Bits.thy`: square-root bits, iid, CBD₂.
  - `Sqrt_Bits_3329.thy`: the instance for 3329.
  - `Threshold_Release.thy`: the functionality, the game, the reduction and the theorem.
- Not committed.
- Built on the build host under `swarm-slot` (lane `consensus-release-l4`):

  ```
  cd /home/the build host/lanes/consensus-release-l4/isabelle && SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane consensus-release-l4 \
    /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -D . -o threads=6
  ```

  The last build was green: `Finished Threshold_MLKEM_Release (0:00:08 elapsed time)` (`build-t26.log`). Logs are in `<scratch>`. The ROOT keeps `quick_and_dirty` because of the two `sorry` steps, and sets a session timeout of 300 s.
- **Stopped processes.** One early build hung on a slow proof, and I stopped it myself.
  - `kill -- -75311`: the `timeout 1h swarm-slot …` group from my own ssh command.
  - `kill -- -75600`: the leftover Isabelle `poly` process group. Before killing it I read its command line and checked that its working directory was `/home/the build host/lanes/consensus-release-l4/isabelle/threshold_mlkem`.

  Nothing else was touched.
- **Pratt certificate dropped.** I first used the AFP Pratt certificate for the primality of 3329. That pulled HOL-Number_Theory into every build, so I replaced it with a kernel proof: no divisor in 2..57, and 58² > 3329.

## 2. The ideal functionality and the assumptions (`Threshold_Release.thy`, locale `threshold_release`)

```
fixes keygen :: "('ek × 'dk) spmf"  encaps :: "'ek ⇒ ('c × 'k) spmf"  decaps :: "'dk ⇒ 'c ⇒ 'k option"
      kem_key_gen :: "'k spmf"  n d :: nat  share :: "'dk ⇒ 'sh list spmf"  slot_list :: "'slot list"
assumes distinct slot_list, slot_list ≠ [], d < n, lossless keygen/encaps/kem_key_gen/share,
        length_share: sh ∈ set_spmf (share dk) ⟹ length sh = n,   finite (UNIV :: 'sh set),
        shares_uniform: ⟦distinct js; set js ⊆ {..<n}; length js ≤ d⟧ ⟹
          map_spmf (λsh. map ((!) sh) js) (share dk) = iid (length js) (spmf_of_set UNIV)

key_and_shares = do { (ek, dk) ← keygen; sh ← share dk; return (ek, dk, sh) }
f_keygen = map_spmf (λks. map_of (zip slot_list ks)) (iid (length slot_list) key_and_shares)
```

**In English.** For every slot in a fixed enumerated list, F_keygen samples a key pair from the KEM's key generation, makes ek public, and deals n shares of dk. `shares_uniform` says that any d or fewer shares are independent uniform values, whatever dk is.
- Shamir with a uniformly random degree-d polynomial, applied coordinate-wise to dk's secret field vector (s and z), has this property; I did not formalize Shamir itself.
- Packed Shamir has it only for D − ℓ + 1 shares, so set d = D − ℓ + 1 there.
- Keys are sampled ahead, matching L9's key pools.

**Non-vacuity, proved.** `interpretation xor_example` instantiates the locale with n = 2 and d = 1: dk is a bit shared as (r, dk ⊕ r), with a trivial KEM. So the assumptions are consistent with a real threshold (`xor_shares_uniform` is proved).

The KEM is abstract. ML-KEM IND-CCA stays an assumption, as item 4 says; `keygen` is meant to be ML-KEM's ideal key distribution (§3).

## 3. Item 3: square-root bits and CBD₂ (`Sqrt_Bits.thy`, `Sqrt_Bits_3329.thy`), all proved

Locale `odd_prime p`, with residues {0..<p}:
- `units = {1..<p}` and `sq x = x·x mod p`;
- `half = (p−1)/2` and `bit x ⟷ x ≤ half`;
- `squares = sq ` units`;
- `croot y`, the unique c in [1, half] with sq c = y.

**Statements:**

```
theorem square_and_bit:
  map_spmf (λx. (sq x, bit x)) (spmf_of_set units) = pair_spmf (spmf_of_set squares) coin_spmf
corollary bit_uniform: map_spmf bit (spmf_of_set units) = coin_spmf
lemma card_squares: card squares = half
lemma bit_iff_croot: x ∈ units ⟹ (bit x ⟷ x = croot (sq x))
theorem squares_and_bits:
  map_spmf (λxs. (map sq xs, map bit xs)) (iid k (spmf_of_set units))
  = pair_spmf (iid k (spmf_of_set squares)) (iid k coin_spmf)
theorem mpc_keygen_exact:
  map_spmf (λxs. (map sq xs, kf (map bit xs))) (iid k (spmf_of_set units))
  = pair_spmf (iid k (spmf_of_set squares)) (map_spmf kf (iid k coin_spmf))
lemma spmf_cbd2: spmf cbd2 v = (if v = 0 then 3/8 else if v = ±1 then 1/4 else if v = ±2 then 1/16 else 0)
lemma iid_cbd: map_spmf cbd_coeffs (iid (4 * m) coin_spmf) = iid m cbd2
lemma prime_3329: prime (3329 :: nat)          interpretation mlkem_field: odd_prime 3329
lemma mlkem_card_squares: card mlkem_field.squares = 1664
theorem mlkem768_secret_and_error_exact:
  map_spmf (λxs. (map sq xs, cbd_coeffs (map bit xs))) (iid (4 * 1536) (spmf_of_set {1..<3329}))
  = pair_spmf (iid (4 * 1536) (spmf_of_set squares)) (iid 1536 cbd2)
```

**In English.**
- For x uniform on the nonzero residues mod an odd prime, the opened square x² and the bit are independent. The square is uniform over the (p−1)/2 nonzero squares and the bit is a fair coin. The bit is 1 exactly when x is the canonical root of its square, which is the MPC's (c⁻¹x + 1)/2.
- For k independent such x, the opened squares are independent of the bit vector. So any key built deterministically from the bits by `kf` has exactly the distribution of `kf` applied to fair coins, and it is independent of everything opened during bit generation.
- `cbd2` is FIPS 203's SamplePolyCBD with η = 2, (b0 + b1) − (b2 + b3), with probabilities 1/16, 1/4, 3/8, 1/4, 1/16. Consecutive 4-bit groups give i.i.d. CBD₂ coefficients.
- For ML-KEM-768, the 1536 coefficients of s and e built from 6144 square-trick bits are i.i.d. CBD₂ and independent of the 6144 opened squares.

**What "exactly as the abstract KeyGen" means.** Take `kf` to be the deterministic map from (ρ bits, s and e bits, z bits) to (ek, dk). Then `mpc_keygen_exact` says the MPC's key equals FIPS 203's key generation *with its PRF and XOF replaced by fair coins*. That is the distribution FIPS 203's own failure bound assumes (L9 §3.1), and the one QROM proofs model. It is not FIPS 203 Algorithm 19 in the standard model; FIPS keys are pseudorandom images of these. ρ must come from bits as well, or from a beacon modelled as a random oracle.

## 4. The release game and the theorem (`Threshold_Release.thy`)

**Queries:**
- `QEk s`: the public key of a slot.
- `QCorrupt j`: corrupt party j. At most d parties are ever corrupted. After the challenge, a corruption is refused if it would open more than d shares of the challenge slot.
- `QShare j s`: a corrupted party's share of any slot.
- `QVote j s`: an honest party's share of any slot published in a vote. After the challenge, it obeys the same limit of d opened shares for the challenge slot.
- `QRelease s`: dk of any slot except the challenge slot.
- `QDecaps s c`: decapsulation under any slot's dk, except on the challenge ciphertext.
- `QChallenge s`: one real-or-random KEM challenge, for a slot that is not released and has at most d opened shares.

Corruption and votes are allowed **at any time, including after the challenge**. `opened st s` is the set of corrupted parties plus the parties that voted on s.

```
release_game b 𝒜 = guessed_game b None False 𝒜
   (K ← f_keygen; exec_gpv (game_oracle b None False K) 𝒜 init; output 𝒜's bit)
release_adv 𝒜 = |Pr[release_game True 𝒜] − Pr[release_game False 𝒜]|

cca_game b 𝒜 = do { (ek, dk) ← keygen; exec_gpv (cca_oracle b ek dk) (𝒜 ek) None }
   (two-stage IND-CCA: decapsulation before and after one real-or-random challenge; the
    challenge ciphertext is refused after it is issued)

theorem release_secure:
  release_adv 𝒜 ≤ length slot_list * cca_adv (release_reduction 𝒜)
```

**In English.** Against an ideal key generation that deals Shamir shares of each slot's dk, consider any adversary that:
- corrupts at most d parties at any time;
- sees honest parties' shares in votes;
- sees dk of every released slot;
- may decapsulate under every key;
- and asks for a real-or-random challenge on a slot that stays unreleased with at most d opened shares.

Its advantage is at most M times the IND-CCA advantage of an explicit reduction, where M is the number of slots. The proof gives equality.

**The reduction (`release_reduction`, defined explicitly).**
- It guesses the challenge slot g uniformly and puts the IND-CCA public key there.
- It generates every other slot's key and sharing itself.
- It answers reads of g's shares by lazily sampling uniform values.
- It forwards decapsulation and the challenge for g to its own challenger.
- It gives up if g is released, if more than d of g's shares are opened, or if the challenge is for another slot.

**The proof, in three steps** (the top-level arithmetic is proved):

| Step | Lemma | Status |
|---|---|---|
| guessing | `guess_sum`: Σ over g of the guessed games' differences = the release game's difference | `sorry` |
| adaptive shares | `adaptive_shares_free`: guessed game with real shares of g = guessed game with lazily uniform shares of g | `sorry`; its core (`next_share_uniform`) is proved |
| reduction | `reduction_runs_guessed_game`: `cca_game b (release_reduction 𝒜) = spmf_of_set slots ⤜ (λg. guessed_game b (Some g) True 𝒜)` | **proved** |

**Proved lemmas used for the reduction step:**
- `f_keygen_update`: re-sampling one slot's key and shares leaves the key table's distribution unchanged.
- `iid_update` and `map_of_zip_update`.
- `game_oracle_ignores_guessed_shares`.
- A bisimulation between the IND-CCA oracle with the reduction and the game oracle, through `exec_gpv_inline`, with the relation "the IND-CCA challenge state equals the game's recorded challenge ciphertext, and only slot g can be challenged".

**The adaptive-corruption core (proved):**

```
lemma next_share_uniform:
  ⟦distinct (j # js); set (j # js) ⊆ {..<n}; length js < d⟧ ⟹
  map_spmf (λsh. (map ((!) sh) js, sh ! j)) (share dk)
  = pair_spmf (iid (length js) (spmf_of_set UNIV)) (spmf_of_set UNIV)
lemma seen_shares_independent_of_dk:  ... map_spmf (λsh. map ((!) sh) js) (share dk) = ... (share dk')
```

In English: given dk, once fewer than d shares of a slot have been seen, the next share (any index, chosen in any way) is uniform and independent of the ones seen. And the shares seen do not depend on dk.

## 5. What is `sorry`, and why

1. **`guess_sum`.** This is the standard guessing argument. If the run has a challenge, exactly the guess g equal to the challenge slot survives, and it never fails: the challenge slot is never released, and its opened set was at most d at the challenge and can only grow within d afterwards. If the run has no challenge, b is never used, so the run is the same for both values of b and cancels.

   A formal proof needs an "identical until the guess fails" coupling across the whole interaction. CryptHOL has `exec_gpv_oracle_bisim_bad` for this, but setting up the bad event takes more than I had time for.

2. **`adaptive_shares_free`.** This is the chain-rule step. By `next_share_uniform`, each share read, conditional on dk and the earlier reads, is uniform; so an adaptive sequence of at most d reads has the distribution of lazy uniform sampling.

   Formally this is an eager-versus-lazy sampling argument over an adaptive gpv adversary. It needs a fixpoint induction over `exec_gpv`, with the eager sharing conditioned on the reads so far. It is generic probability, not cryptography: the cryptographic content is the proved `next_share_uniform`.

   Doing it as a bisimulation needs a lazily conditioned share oracle (`cond_spmf`), and I stopped there.

I believe both are true as stated; I have checked them against the definitions by hand. No statement was weakened. No theorem has a premise that makes it trivial: `release_secure` has none beyond the locale, which `xor_example` shows satisfiable with d = 1.

## 6. The cold question

> "Does your release theorem still hold if the adversary may corrupt parties after seeing ciphertexts, and if not, what exactly breaks?"

**It holds, in the ideal F_keygen world.** The game lets the adversary corrupt parties, and see honest vote shares, at any time, including after the challenge, and the bound stays M · Adv_IND-CCA.
- The reason is information-theoretic. A share is a Shamir share, not a ciphertext, so when a party is corrupted after the challenge, its share of the challenge slot can be sampled fresh and uniform, as long as fewer than d of that slot's shares were opened before (`next_share_uniform`).
- Construction A failed here because opening a validator revealed a KEM secret key that the challenge's share was already encrypted under. Nothing is encrypted under per-party keys here.

**What breaks, precisely:**
1. **More than d openings of the challenge slot over its lifetime.** The hypothesis counts corrupted parties *and* honest parties whose share of that slot was published.
   - With release shares carried in finality votes, an outcome can collect honest vote shares and still not finalize. For example, the adversary withholds its own votes: in a Tendermint-style protocol, an outcome with 2f+1 prevotes gets honest precommits from up to 2f honest validators, and fails if the f Byzantine ones abstain.
   - With threshold d + 1 = f + 1, as in L9's privacy-first design, f + 1 honest precommit shares already reveal dk of (round, X) without X finalizing.
   - The game models this (`QVote`), and the theorem then correctly says nothing. So the system claim "sealed under every outcome that does not finalize" holds only if the vote rule publishes shares in a message that is sent *after* finality (a commit certificate), or if the threshold is at least the finality quorum.
   - With degree 2f and 3f + 1 validators, the f Byzantine plus 2f honest precommits still reach 2f + 1 shares while the adversary withholds finality. So only "publish shares after the commit" closes the gap.
   - This is my derivation from the vote rule, not checked against a specific consensus specification.
2. **Accumulating openings over time.** The count is over the slot's whole lifetime. Proactive refresh (L9 §2.5) resets what a corruption reveals and would need its own game.
3. **The MPC realization.** The theorem is about F_keygen. The protocol must realize it against *adaptive* corruptions, in the erasure model:
   - a party keeps only its shares of s and z, and erases x, the bits, e, the masks and the pairs;
   - otherwise a party corrupted later reveals generation-time state.

   L9 notes that adaptive security of the HIM/king/verification stack is unchecked.
4. **Packing.** With ℓ > 1, `shares_uniform` holds only for D − ℓ + 1 shares. Between that and D, partial leakage starts (L9 §4.2), and the theorem's d must be D − ℓ + 1.

## 7. The interface the cited MPC must provide

A protocol among n parties must UC-realize the following functionality against an adversary that corrupts at most d parties adaptively, with secure erasures, with statistical error ε per key, so that the release theorem becomes `release_adv ≤ M · Adv_IND-CCA + M · ε`. The last term is my estimate; it is not formalized.

1. **Generation.** For each enumerated slot, the functionality samples (ek, dk) from ML-KEM's ideal key distribution, that is, `map_spmf kf (iid N coin_spmf)` with all bits, ρ included. It outputs ek to everyone, then deals a degree-d Shamir sharing of dk's secret vector (s and z, coordinate-wise over GF(3329)) with a fresh uniformly random polynomial. Each party's output is its share; this is `f_keygen`.
2. **Corruption.** On corrupting party j at any time, the adversary gets j's shares of every slot that is not yet released, and nothing else of j's past state.
3. **Release.** On a party's release for slot s, the functionality gives the adversary that party's share. When enough honest parties have released, it outputs dk; this corresponds to `QVote` and `QRelease`.
4. **Aborts.** The adversary may abort a generation only before ek is output. If the protocol allows an abort after ek is seen followed by a re-run (L9's identifiable abort with up to f re-runs), the slot's key becomes the adversary's choice among up to f + 1 independent keys. The IND-CCA term then gains a factor f + 1, since the reduction guesses which run survives. This is not formalized.
5. **Distribution.** Exactness of the bits is what `mpc_keygen_exact` proves, *given* that:
   - each x is uniform on the nonzero residues (at least one honest contribution in each HIM output);
   - the only values opened are the squares, values masked by uniform sharings, and t̂;
   - x = 0 is replaced by an independent spare bit.

   The citation must provide these three facts. The lemma covers only what follows from them.

The protocol L9 names, DIK10 (perfect, adaptive, 1/3 − ε), claims the right kind of guarantee. Its fit to the HIM/king/square-and-open circuit at threshold f is not checked.

## 8. What I did not do

- I did not prove `guess_sum` or `adaptive_shares_free` (§5).
- I did not formalize Shamir over GF(3329). The AFP `Polynomial_Interpolation` could carry `shares_uniform`.
- I did not formalize packed sharing, the MPC, UC composition, aborts, proactive refresh, resharing, or the robust decoder used at release.
- I did not prove ML-KEM IND-CCA, which stays an assumption.
- I did not tie FIPS 203 byte encodings to `kf`; `kf` is any deterministic function of the bits.
- I did not check the consensus-coupling issue in §6 against a concrete CometBFT or Tendermint specification.

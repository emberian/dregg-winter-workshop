# isa-mpc-5: the packed session as an instance; the late-corruption bound; `complete`

22 December 2026. Lane `mpc-proof5`, successor of `mpc-proof4` (`report-isa-mpc-4.md`). Subject: `~/dev/pqtr/crates/pqtr-mpc` and the theories in `docs/papers/consensus-release/isabelle/`. Private copy: `/tmp/o55-mpc-9d63f557/` (sessions `O55_Threshold`, `O55_Coupling`, `O55_Adaptive`, `O55_Active` = the tree's sessions under private names; `O55_Work`, `O55_Prox` hold the new theories while they are worked on). Builds on the Mac through the slot guard, one at a time.

This file is written as the work goes; the status table is updated at each green build.

## 0. Status

| Item | Result |
|---|---|
| 1. Packed session as an instance of `chunk_keygen` | **Proved** (`Packed_Chunk.thy`, `Packed_Chunk_Toy.thy`, build `pc6`). See section 1. |
| 2. Late-corruption bound | **Proved per first check, at the code's numbers, nothing ideal** (`c1_error_caught_late_3329`: (R·((2e + k + 1)·e + 1) + e)/3329^13; builds `px3`, `gf7`, `lc3`). L0–L3 (`Proximity_Gap.thy`), L4 (`Proximity_Ext.thy`, locale `ext_basis`), the field GF(3329)[X]/(X^13 − 2) as a type with X^13 − 2 proved irreducible (`GF3329_Ext.thy`), the model-shape theorem (`Late_Check.thy`). **Not done:** the staged game, i.e. `core_active_secure` restated for a deviating set that grows inside an attempt (section 2.6). |
| 3. `complete` | **Unpacked mode: proved for a functional model of the honest program** (`mpc_active/Complete_Unpacked.thy`, build `cu4`): `uplan ⊆ ud: dispute …` with `complete` a theorem, so `unpacked_failed_check_names_someone` holds with no hypothesis on the programs. **Packed mode: not done** (section 3.4). |
| 4. Squaring step as `packed_session` | **Proved** (`mpc_active/Packed_Code_Session.thy`, build `pcs3`): `code_squaring ⊆ cps: packed_session`, `code_chunk ⊆ cpc: packed_chunk`, `code_packed_real_is_ideal`; toy instance `toy_code`. |

## 1. The packed session is a session of several keys (`mpc_active/Packed_Chunk.thy`)

### What failed before, and the fix

The predecessor's two failing steps had one cause: the definitions `pssh`, `pkp`, `pkview` of `Packed_Session` and the new `zview`, `zkp`, `zssh`, `zopn`, `zsopn`, `JK` were written without type annotations, so each was generalised over the element type of the stored blocks and of z (a type variable not tied to the locale's `'tb`, `'w`). In `zview_res` the rewrite `kview pts C q = …` stated for the locale's `'w` did not apply to the generalised `zview`; in the sublocale proof the local `LA` got its own type variable and could not be applied to `pmu`. Fix: two type synonyms `pkr` (the randomness of `Packed_Session`) and `pzr` (with the sharings of z) and type constraints on the new definitions and on `LA`, `RA`. One more step (the simulated side at a point, `jr`) failed once the earlier ones went through: `simp` rewrote `map fst (map T' …)` to `map (fst ∘ T') …` before the fact about it could apply; replaced by `simp only` with the two facts. No statement was changed.

### The statement

```isabelle
locale packed_chunk = packed_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
    τ bs ls blk sgen xsl pubof bitsof bsh ygen + fixes κ :: nat
  assumes pc_dvd: "length bs dvd length slot_list"  and pc_sgen: "lossless_spmf sgen"

pshare dk = (blocks of the secret vector on the first ls slot points with d uniform free values) ⊕ (z by Shamir at degree d)
sublocale packed_chunk ⊆ pr: threshold_release bits_keygen encaps decaps kem_key_gen n d pshare slot_list
sublocale packed_chunk ⊆ ch: chunk_keygen bits_keygen encaps decaps kem_key_gen n d pshare slot_list
    "length bs" "iid (length bs) rho_gen" "map rho_of" zmu zview zres "λ_. True" zkp zssh zopn
    "iid TT (spmf_of_set UNIV)" zsopn ztr "{}" κ

theorem (in packed_chunk) packed_chunk_real_is_ideal: "ch.real_game b σ 𝒜 = pr.release_game b (ch.sim σ 𝒜)"
lemmas  (in packed_chunk) packed_chunk_secure = ch.chunk_secure
   -- ch.real_adv σ 𝒜 ≤ length slot_list * pr.cca_adv (pr.release_reduction (ch.sim σ 𝒜))
```

In English. Run `length slot_list div ℓ` packed sessions (ℓ = `length bs` keys each), each with up to κ + 1 attempts. Before any opening the adversary corrupts members (at most d in all) and aborts attempts adaptively, seeing at every step the seeds, every aborted attempt in full, and for every corrupted member its shares of the bit candidates, the reduced rows, the re-randomiser, the stored blocks of every key and every key's z. Then every session opens its public vectors, and the adversary plays the release game on the single keys, in which a member keeps per key its shares of the stored blocks and of z. That game is equal to the release game on independent ideal keys run by an explicit simulator; so the advantage is at most the number of keys times the IND-CCA advantage of the release reduction. The ideal functionality shares each key by itself (`pshare`); every link between keys of a session is in the view and the opening, and the simulation covers it.

Every assumption, by name:
- of `core_session` (unchanged from the unpacked session): `cs_distinct_slots`, `cs_slots_nonempty`, `cs_d_less_n` (d < n), `cs_n_le` (n ≤ 3328), `cs_lossless_rho`, `bl` (the bit list enumerates the bit type once), `lin` (`Ls`, `Le`, `A ρ` linear), `se_surj`, `enc_rho`, `enc_that`;
- of `packed_session`: `ps_points` (slot points and member points all different), `ps_slots` (ℓ > 0), `ps_ls` (ls ≤ ℓ), `ps_tau` (d ≤ τ, τ + ℓ ≤ n), `ps_blk` (a key's blocks are ls blocks), `ps_xsl` (ℓ rows of bit candidates), `ps_split` (public data and the ℓ keys' bits independent, the bits fair coins), `ps_bits` (the bit rows are polynomials of degree τ + 2ℓ − 2), `ps_bit_slot` (the bit row at slot u is key u's bit vector);
- of `packed_chunk`: `pc_dvd` (the slot list is a whole number of sessions), `pc_sgen` (the selection is lossless).

`ok` is constantly true and `C0 = {}`: this is the adaptive theorem without checks (every attempt the adversary does not abort is accepted). The active form (`chunk_active`, with the packed checks as `csound`) is not instantiated; see section 5.

### Instance (`mpc_active/Packed_Chunk_Toy.thy`)

`toy_packed`: a global interpretation of `packed_chunk` on the toy core session (4 members, degree 1), three slot points (the fifth to seventh field points), τ = 1, one stored block per key, three keys in one session; the squaring step is the identity (the bit candidates are the bit vectors). `toy_packed_real_is_ideal` is the theorem above for it. It shows the three assumptions on the squaring step (`ps_split`, `ps_bits`, `ps_bit_slot`) and the rest can hold together with three keys on one sharing; it is not the code's squaring step (item 4).

### Builds

```
pc1  O55_Work FAILED  (line 392: the jr step; the two old failures gone)
pc3  Finished O55_Work (0:00:30)                      Packed_Chunk
pc6  Finished O55_Work (0:00:19)                      Packed_Chunk, Packed_Chunk_Toy        rc 0
     (base: Finished O55_Threshold 0:01:03, O55_Adaptive 0:00:39, O55_Active 0:01:49; logs/base1.log)
```

## 2. The first check against corruptions after its challenge

### 2.1 The statement, and what it replaces

`mpc_active/Late_Check.thy`:

```isabelle
theorem c1_error_caught_late_3329:
  fixes X :: "'b::finite ⇒ gf3329 poly" and B :: "'k::finite ⇒ gf3329 poly" and err :: "'b ⇒ 'i ⇒ gf3329"
    and eb :: "'i ⇒ 'k ⇒ gf3329" and pt :: "'i ⇒ gf3329"
  assumes "CARD('k) = 13" "finite H" "inj_on pt H" "2 * e + k + 1 ≤ card H"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'b ⇒ gf3329) set)))
           {γ. ∃S. S ⊆ H ∧ card S ≤ e
               ∧ (∃b0. (λi. poly (X b0) (pt i) + err b0 i) ∉ deg_on k (H - S) pt)
               ∧ (∀c. (λi. poly (B c) (pt i) + eb i c + (∑b∈UNIV. γ c b * (poly (X b) (pt i) + err b i)))
                      ∈ deg_on k (H - S) pt)}
         ≤ real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / 3329 ^ 13"
```

In English. The first check of the model (`Degree_Check.c1_error_caught`): every row is an honest sharing `X b` of degree at most k plus an error `err b` that a deviation put on it, each of the 13 coordinates c has a blind `B c` (plus its error `eb`), and the challenge γ (13 coordinates × the rows) is uniform. H is the set of members honest when the challenge is revealed. After seeing γ the adversary corrupts up to e more members of H, a set S of its choice; the check binds the members of H − S. The probability that some such S lets every coordinate of the check pass on H − S while some row is off degree on H − S is at most (R·((2e + k + 1)·e + 1) + e)/3329^13, R = `CARD('b)` the number of rows. Rows, errors and blinds are fixed before γ (they are dealt before the coin); S may depend on γ arbitrarily. There is no family of candidate sets and no binomial.

It replaces, for this event, `c1_error_caught_later_sets` (number of candidate sets / 3329^13). The hypothesis `2e + k + 1 ≤ card H` holds at the protocol's numbers (`late_room`: n = 3f + 1, degree k = f, a corruptions before the coin, e = f − a: 2(f − a) + f + 1 ≤ 3f + 1 − a). At n = 2000, e = k = 666, R = 6192 the numerator is below 2^33 and 3329^13 > 2^152 (`late_numbers_2000`), so the bound is below 2^-119 per first check.

The generic form, for any field with a basis (`Late_Check.thy`):
```isabelle
theorem (in ext_basis) c1_error_caught_late:   (same event, 'f the subfield, 'k the basis index)
   ≤ real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / real (CARD('f) ^ CARD('k))
corollary c1_error_caught_late_one:            the same with 'k = unit (instance self_basis): / CARD('f)
```

### 2.2 The proof, step by step, and where each step is

All of `Proximity_Gap.thy` and `Proximity_Ext.thy` import only `HOL-Computational_Algebra.Polynomial`, `HOL-Library.FuncSet`, `HOL-Library.Cardinality`; they do not import `Wire_Active` or anything of the protocol.

- L0 `homogeneous_solution`, `kernel_nonzero`: a homogeneous linear system with more unknowns than equations has a non-zero solution (induction on the equations, one elimination step).
- `bw_core` (locale `rs_gap pt H k e`, assumptions `finite H`, `inj_on pt H`, `2e + k + 1 ≤ card H`): on a set H0 of 2e + k + 1 positions there are polynomials Λ_z (degree ≤ e in X), B_z (degree ≤ e + k) with coefficients polynomial in z, `Λ_z(x_j)·(u0 j + z·u1 j) = B_z(x_j)` for all z and j ∈ H0, and Λ_z ≠ 0 outside a set of at most e values of z. The count: (e + 1)² + (e + k + 1)(e + 2) unknowns, (2e + k + 1)(e + 2) equations, one more unknown than equations.
- L1 `line_gap`: if `u0 + z·u1` is e-close to the code for at least (2e + k + 1)·e + 2 values z, then u0 and u1 agree with polynomials of degree ≤ k outside one common set T of at most e positions. (Error locator vanishes on the errors of every good z; two good z outside the roots of the non-zero locator columns give the two polynomials on H0 − S*; a counting step over the affine forms z ↦ (u0 j − Q0(x_j)) + z·(u1 j − Q1(x_j)) carries the common set from H0 to H.)
- L2 `rows_gap` (locale `rs_gap_fin`, the field finite): if `card {γ. w0 + ∑ γ b · w b is e-close} · q > (R·τ1 + e)·q^R`, τ1 = (2e + k + 1)·e + 1, then w0 and every row agree with polynomials outside one common set of at most e positions. Induction on the rows: peel one row, a counting step gives many γ' whose line has more than τ1 close points, L1 for those, the induction hypothesis for the rest, and a union over the error positions (each is a non-constant affine form in γ', `affine_zero_count`) picks a γ' whose error set is exactly the union of the rows' error sets.
- L3 `check_gap`: `card {γ. ∃S ⊆ H, |S| ≤ e: the combination is a polynomial on H − S and some row is not} · q ≤ (R·τ1 + e)·q^R`. Either L2's conclusion fails (then even closeness has at most that count), or all rows are right outside one set T; then by uniqueness of the close codeword the combination's error is the γ-combination of the rows' errors, and a row wrong at a position of T that stays honest leaves a non-constant affine form in γ that must vanish: at most e·q^(R−1).
- L4 `Proximity_Ext.thy`, locale `ext_basis iota bas`: `iota :: 'f ⇒ 'K` additive, multiplicative, `iota 1 = 1`; `bas :: 'k ⇒ 'K` with `a ↦ ∑c. iota (a c) * bas c` a bijection. `rs_on_coords`: K words over 'f are all on degree ≤ k on D iff their combination `∑c iota (v c) · bas c` is on degree ≤ k over 'K at the points `iota ∘ pt` (decompose the coefficients of the 'K-polynomial in the basis). `rs_on_iota`: a word over 'f is on degree ≤ k iff its image is. `late_check_count`: the bad event over 'f with K coordinates is the bad event of `check_gap` over 'K under the bijection `G γ b = ∑c iota (γ c b) * bas c`, so its count is bounded by `check_gap`'s with q = |'K| = |'f|^K (`card_K`). Instance `self_basis` (K = 1).
- The field (`GF3329_Ext.thy`). `fm = X^13 − 2` over GF(3329); `fm_irreducible`. Proof: ζ = 2^256 = 1492 has order 13 (`zeta_13`, `zeta_pow_ne`, by computation in the field); if g is a monic factor of degree m, 0 < m < 13, the product P of the 13 twists g(ζ^i X) is invariant under X ↦ ζX (`coeff_pcompose_linear`), so its coefficients off multiples of 13 vanish and P = h(X^13) (`coeff_pcompose_xpow`); P divides fm^13 = ((Y − 2)^13)(X^13), so h divides (Y − 2)^13 (`pcompose_dvd_reflect`, by division with remainder and degrees); Y − 2 is prime and h is monic of degree m, so h = (Y − 2)^m (`divides_primepow`); at 0, g(0)^13 = (−2)^m; raising to the 256th power and Fermat in GF(3329) (`finite_field_pow_card`) give ζ^m = 1, against the order of ζ. Then `typedef gf13 = {p :: gf3329 poly. degree p < 13}` with + and × mod fm and the inverse from the Bézout coefficients (`fm_coprime`): `instance gf13 :: field`, `instance gf13 :: finite`. `gf13_basis`: `ext_basis (λx. abs13 [:x:]) (λc. abs13 (monom 1 (ix c)))` for any bijection ix from a 13-element type onto {..<13}. (GF(3329) is given the Euclidean-ring instances of `Field_as_Ring`, as the library does for the reals, so that its polynomials have gcd and Bézout coefficients.)

`ext.rs` computes in GF(3329)[X]/(X^13 − 2) (its irreducibility test at lines 308ff); `fm_irreducible` is the machine-checked counterpart of that test. The model's thirteen coordinates are independent uniform values over GF(3329); the field is used only inside the proof.

### 2.3 What was wrong in the predecessor's file

Nothing in the argument. The five failing steps of `bw_core` were simp steps (a missing `sum_distrib_left`, a `case m` that needed splitting, one ring identity); after them three more steps failed in parts that had never been checked (`affine_zero_count`'s first case, the empty case of `rows_gap`, one `distrib_right`). No statement of `Proximity_Gap.thy` was changed.

### 2.4 Literature

The proof is the predecessor's (bivariate Berlekamp–Welch by counting, then induction over the rows), not the proof of Ben-Sasson–Carmon–Ishai–Kopparty–Saraf (ePrint 2020/654, local copy `/Users/ember/archive/IACR-eprint-mirror/2020/654.pdf`, Theorem 4.1: n/q for a line in the unique-decoding radius), and its constant is worse (τ1 = (2e + k + 1)·e + 1 per row against their n per line). I did not compare it with that paper line by line; it is machine-checked on its own and needs no result from the literature.

### 2.5 Negative control

Because `O55_Prox` finished in 4 s, a false lemma (`card (UNIV :: bool set) = 3`) was appended to `Proximity_Ext` and the session rebuilt: it failed at that line (build `px4`); the file was restored.

### 2.6 Not done: the staged game

`c1_error_caught_late_3329` is the bound for the first check. The theorem the paper would quote for the protocol, `core_active_secure` for an adversary that corrupts between the coin and the check posts, is not restated: that needs the staged game on the core session (an instance of `staged_views` of `Staged_Index.thy` for the core session with errors, the identity for every schedule, and `Attempts` redone with the index extended by a schedule per slot), as the `-dev2` section of `report-isa-mpc-4.md` lists. The term it would carry is 2·M·(κ+1)·(R·((2e + f + 1)·e + 1) + e)/3329^13 in place of 2·M·(κ+1)/3329^13 (where the first check is used; the square check's term would need the same treatment, which is not done either). Until it is written, a paper may state: the per-check bound against corruption after the challenge is machine-checked (this section); the composed active theorem is machine-checked for a deviating set fixed before the attempt only.

### 2.7 Builds

```
px1  O55_Prox FAILED (3 steps in Proximity_Gap, name errors in Proximity_Ext)
px3  Finished O55_Prox (0:00:04)                Proximity_Gap, Proximity_Ext
px4  O55_Prox FAILED at the control lemma        (negative control; file restored)
lc2  Finished O55_Work (0:00:21)                 + Late_Check (generic and K = 1)
gf7  Finished O55_Work (0:00:57)                 + GF3329_Ext  (zeta_pow_ne: 23 s of field arithmetic)
lc3  Finished O55_Work (0:01:49)                 + c1_error_caught_late_3329        rc 0
```

## 3. `complete`

### 3.1 What it is

`complete` is the one hypothesis of locale `dispute` (`coupling/Dispute.thy`) about the protocol: whenever every participant's messages and posts are its program's on some seed and on an inbox containing what the others' programs sent it, the public check passes. Through it, `failed_check_names_someone` (an abort on a failed check names somebody) and everything built on it (`abort_names_faulty`, the fifth conclusion of `good_session_outcome`) were conditional. Before this lane only the algebraic half existed (`Check_Complete.thy`: honest polynomials pass the checks).

### 3.2 The model (`mpc_active/Complete_Unpacked.thy`)

Code read [READ]: `protocol.rs` at the crate's last commit (`6f4ec59`; `protocol.rs` unchanged since `615b990`): `Party::step` (unpacked key-generation arms), `deal`, `receive_deals`, `squares`, `pair_mask`, `announce`, `commit`, `reveal`, `check`, `check_values`, `ext_degree_and_value`, `Plan::square_basis` and its construction in `Plan::new`, `pair_seed_sender`, `carries_pair_seed`.

Locale `uplan` (the plan): participants `parts` (finite) with points `pt` (injective on them), degree d with `2d < card parts`; extraction (`V t r i`, `chk`, `ex`: row ρ of type t is `∑ dealers i. V t (ex t ρ) i · share of i's chunk chk t ρ`); which rows the checks use (`bl0`, `bl1`, `sb` the 13 blind rows of the type-0 check, the type-1 check and the square check; `C0`, `C1` the combined rows, finite; `xr m` the m-th main row); collectors `col m` of the `main` rows, each a participant; bases `Bs q ⊆ parts` with `2d < card (Bs q)`; the pair-seed sender `psnd`, symmetric and one of the two; mask streams `mstream seed collector row`; commitment `com`; the challenges `gam` as a function of the reveals. The program `uprog p s I P` (seed s, inbox I, posts P), round by round:
- `UDeal`: to every participant q, the values at q of the dealt polynomials of every type and chunk (`dpoly`: type 0 degree ≤ d from d + 1 coefficients of the seed; type 1 the zero sharing `pCons 0 …` of degree ≤ 2d), with the pair seed if p is the pair's sender (`carries_pair_seed`).
- `USquare`: to every collector q whose basis contains p, for each row q collects, `lag0 · x_m(p)² + zmask` with the pair masks drawn from the stream of the pair's seed (`Party::squares`, `Wire_Active.sqmsg`).
- `UAnnounce` (collectors): the sum over the basis of the square messages. `UCommit`, `UReveal`: the coin's commitment and value.
- `UCheck` (only if every participant's coin opens): per coordinate of the extension, blind row + challenge combination for types 0 and 1, and the square check blind + `∑ γ (x_m² − y_m)`; the complaint flag for a missing deal, a missing square message (collectors) or a missing announced square.
The program reads its inbox only at the messages it expects (`uprog` runs on `restr p I`, the inbox restricted to `expects`). `ucheck_fails` is `check_values`: a participant's check post missing or flagged; or, for some coordinate, the type-0 values not on degree d over the participants, the type-1 or square values not on degree 2d with value 0 at 0; or too few participants. `ucoin_fault` is `CoinFault::file`'s rule: no well-formed commitment, else a reveal missing or not opening it.

```isabelle
theorem (in uplan) unpacked_complete:
  assumes "⋀p r q b. p ∈ parts ⟹ fst (uprog p (σ p) (I p) P) r q = Some b ⟹ I q r p = Some b"
    and   "⋀p k x. p ∈ parts ⟹ snd (uprog p (σ p) (I p) P) k = Some x ⟹ P k p = Some x"
  shows "¬ ucheck_fails P"
sublocale uplan ⊆ ud: dispute uvalid rel expects parts uprog ucoin_fault ucheck_fails
theorem (in uplan) unpacked_failed_check_names_someone:
  "ucheck_fails (posts C) ⟹ ∃p. ud.blamed C p ∨ ud.silent C p"
global_interpretation toy_uplan: uplan "{0, 1, 2}" … 1 … code_psnd …      (3 members, degree 1, the code's pair-seed rule)
```

In English. For any seeds, if every participant's messages arrived as its program sent them and every participant's posts are its program's, the public check of the unpacked key generation passes. Proof: every row a participant extracts is the value at its point of one polynomial (the extraction applied to the dealt polynomials; degree ≤ d for type 0, ≤ 2d and 0 at 0 for type 1); both members of a pair use the seed of the pair's sender (`PS_sym`); so each collector's sum is `x_m(0)²` (`announce_no_error`, Lagrange at 0 over the 2d + 1 basis points and cancellation of the pair masks); so every check value is the value of one explicit polynomial of the required degree (and 0 at 0); the flags are false because every expected message and post is there; every coin opens, so every participant posts its check. With the program's other properties (`dispute_rules`: it sends and reads only expected messages, posts both rounds of the coin, and a coin fault with a readable post means a post differs from the program's) the model is an instance of `dispute`, so a failed check names somebody, now unconditionally for this program. The toy interpretation shows the plan's assumptions are satisfiable (with `code_psnd`, the code's `pair_seed_sender`, which meets `psnd_sym` and `psnd_in`: `code_psnd_sym`, `code_psnd_in`).

### 3.3 What is abstracted, against the code

- Message bodies are structured values (shares indexed by type and chunk, an optional pair seed; square values by row), not flat `Vec<F>` with offsets. A body of the wrong length, on which the code raises its complaint flag, is not representable; for completeness this is no loss (the honest bodies have the right length), for the converse direction (who is blamed) the existing `Dispute`/`Replay_Read` theories are about the bodies as bytes.
- The seed is taken to be its expansion (dealt coefficients, pair seeds, coin); every expansion gives polynomials of the right shape, so `complete` holds for every seed. The commitment, the stream of a pair seed and the map from reveals to challenges are parameters.
- `ext_degree_and_value` (interpolation on the first `degree + 1` points, comparison on the others, coordinate by coordinate since interpolation is GF(3329)-linear) is taken as "on degree k over the participants" (`deg_on`, `deg0_on`), as `Degree_Check` does. That the two agree when there are at least `degree + 1` points is not proved here.
- Two families (types 0 and 1) and one committee, as in the unpacked key generation; refresh and resharing (several committees, `CrossMismatch`) are not modelled.

### 3.4 The packed mode: not done

`complete` for the packed mode needs the same for `packed::step`: roots, the storage step with kings (`TSend`/`TReturn`), coins `Coin(i)`, the compression levels with kings (`MulSend`/`MulReturn`), the ten check values. Its algebraic halves exist (`Check_Complete`: values 0, 1, 2–4, 5, 9; `Packed_Square.packed_square_complete`: 6–8). The programs as functions are not written. And by F6 of `report-isa-mpc-4.md` the statement can hold only outside the exposing fold challenge (`615b990` aborts there, with probability ≤ n_in/|K|), so the packed instance of `dispute` would need `complete` weakened to "for every coin outside the exposing event", which is not the locale's hypothesis: it would be a new locale, `dispute` with `complete` relative to a predicate on the posts. Not started.

## 4. The code's squaring step is a `packed_session` (`mpc_active/Packed_Code_Session.thy`)

`packed_session` asks three facts of the squaring step (`ps_split`, `ps_bits`, `ps_bit_slot`, section 1). The refill fork proved them for the code's step (`Round::Roots`, the dead-slot refill, the closure `bit` of `Round::TSend`) in locale `refill` of `Packed_Refill.thy`; until now they had only been compared with the locale by hand. Now:

```isabelle
locale code_squaring = core_session … bl … + rf: refill β bl sl +
  fixes ul :: "'u list" and τ ls :: nat and blk :: "('m ⇒ gf3329) ⇒ ('tb::finite ⇒ gf3329) list"
  assumes ul: "distinct ul" "set ul = UNIV"
    and slot_pts: "distinct (map β ul @ gf_points n)"
    and tau: "d ≤ τ" "τ + length ul ≤ n"  and ls_le: "ls ≤ length ul"  and blk_len: "length (blk s) = ls"
sublocale code_squaring ⊆ cps: packed_session … τ "map β ul" ls blk rf.sgen xsl rf.sqf bitsof rf.bsh rf.ygen
   -- xsl x = map (λu r. x (r, u)) ul;  bitsof x i = map (rf.bitf x (ul ! i)) bl
lemma (in refill) lossless_sgen: "lossless_spmf sgen"
locale code_chunk = code_squaring + fixes κ assumes code_dvd: "length ul dvd length slot_list"
sublocale code_chunk ⊆ cpc: packed_chunk … κ
theorem (in code_chunk) code_packed_real_is_ideal: "cpc.ch.real_game b σ 𝒜 = cpc.pr.release_game b (cpc.ch.sim σ 𝒜)"
lemmas  (in code_chunk) code_packed_secure = cpc.packed_chunk_secure
global_interpretation toy_code: code_chunk … (toy core session, one slot at the fifth field point, one spare, τ = 1, three sessions of one key)
```

In English. With the selection the code makes (the table of slot values of the bit rows and the spares, uniform given that the announced squares are sufficient), the squares as the public data, the slot points β of an enumeration of the slots, and key i's bits read off slot `ul ! i`, the packed session satisfies `packed_session`, and with the stored blocks and z it satisfies `chunk_keygen`: the adaptive theorem of section 1 is a theorem about the packed session with the code's squaring step. The plan's facts are assumptions: slot points different from member points, d ≤ τ, τ + ℓ ≤ n (`Packed::new` asserts them), ℓ divides the number of keys. `lossless_sgen`: the all-ones table is sufficient (no dead slot), so the conditioned selection has weight 1.

`ps_split` is `refill_S1_lists` (with `map (bitsof s) [0..<ℓ] = map (λu. map (bitf s u) bl) ul`); `ps_bits` is `refill_S2` on the table read off the polynomial (`slotv cs = sec` from the slot values), with degree `τ + ℓ + CARD('u) − 1 − 1 = τ + 2ℓ − 2`; `ps_bit_slot` is `bsh_slot` with `bvec`'s index. `refill` is imported with the mandatory qualifier `rf` because both it and `core_session` define a constant `bsh`.

What this does not add: the storage step's king view (`storage_sim`) composed with `packed_static`; the dealing of the packed session (the session's sharings are drawn as uniform sharings, as before); the active form (`chunk_active` with the packed checks).

## 5. What a paper may now state, and what not

- **Packed mode, adaptive security without checks:** machine-checked for the packed session with the code's squaring step (`code_packed_real_is_ideal`, `code_packed_secure`), as an instance of the several-keys theorem; assumptions as listed in sections 1 and 4. The dealing is idealised (uniform sharings), the checks are not in this theorem (ok = True).
- **Corruption between the check coin and the check posts:** the first check's soundness against a set chosen after the challenge is machine-checked at the code's numbers: (R·((2e + k + 1)·e + 1) + e)/3329^13 (`c1_error_caught_late_3329`), with the field GF(3329)[X]/(X^13 − 2) constructed and X^13 − 2 proved irreducible. The composed active theorem (`core_active_secure`) is still for a deviating set fixed before the attempt; the staged composition is not written (section 2.6).
- **`complete`, unpacked mode:** discharged for a functional model of the honest program (`unpacked_complete`), so "a failed check names somebody" (`unpacked_failed_check_names_someone`) holds with no hypothesis on the programs, for that model (abstractions in section 3.3). **Packed mode:** not discharged; can only hold outside the exposing fold challenge (section 3.4).

## 6. Files, builds, processes

New theories, all in `docs/papers/consensus-release/isabelle/mpc_active/`, session `MPC_Active`, ROOT lines appended after `Chunk_Ext` in this order (no other line of ROOT touched; ROOT re-read before each edit):
`Packed_Chunk`, `Packed_Chunk_Toy`, `Proximity_Gap`, `Proximity_Ext`, `GF3329_Ext`, `Late_Check`, `Complete_Unpacked`, `Packed_Code_Session`. No existing theory was changed. Not committed.

Drift check before the sync: every theory of `threshold_mlkem/`, `coupling/`, `mpc_adaptive/`, `mpc_active/` in the tree was byte-identical (modulo the session renaming) to my copy taken at 15:56; no new theory in those directories. The only other class instance on `gf3329` in the tree is `equal` (`export/threshold/Conf_GF3329.thy`); `GF3329_Ext` adds `unique_euclidean_ring`, `normalization_euclidean_semiring`, `normalization_semidom_multiplicative`, `euclidean_ring_gcd`, `field_gcd` for `gf3329`, visible only to theories that import it.

Integration builds of the layout as synced (all eight theories inside `O55_Active` = the tree's `MPC_Active` under a private name, imports as in the tree), Mac, through the slot guard:
```
int1  Finished O55_Active (0:05:07)   + Packed_Chunk … Late_Check                      rc 0
int2  Finished O55_Active (0:00:58)   + Complete_Unpacked                              rc 0
int3  Finished O55_Active (0:01:14)   + Packed_Code_Session; all eight theories 100%    rc 0
```
Not built: `Release_E2E` and later sessions (no theory there imports the new ones and no existing theory changed); nothing under the sessions' real names (the heap store is shared). Logs: `isa-mpc-5-logs/` beside this file (`base1`, `pc6`, `px3`, `px4` = the negative control, `gf7`, `lc3`, `cu4`, `pcs3`, `int1`–`int3`). Private copy `/tmp/o55-mpc-9d63f557/` (can be deleted; heaps `O55_*` in the Mac's heap store can be deleted).

Processes: every build was started in the foreground of a wrapper that waited for it (own process group, PID file in the copy's `logs/`); none is running. I stopped nothing.

# isa-mpc-sync: the pqtr-mpc proofs moved to the code as built

22 December 2026. Lane `mpc-proof-sync` (bus peer; forks `-g3` … `-g6` and three helper agents). Subject: `~/dev/pqtr/crates/pqtr-mpc` and the theories in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/` (`threshold_mlkem/`, `coupling/`, `mpc_adaptive/`, `mpc_active/`, `e2e/`). Continues `report-isa-noroacle.md`, `report-isa-small.md`, `report-isa-adaptive-2.md`; answers `audit/audit-4.md` P1-1, P1-2, P1-4, P2-6, P2-7 and `audit/audit-4-astra.md` P1-1, P1-3, P2-1, P2-3. Nothing is committed in either repository.

The code moved five times while this was written (`f98527c` → `9838691` → `b621674` → `2c69eea` → `cc352b8`, code lanes `mpc-caveats` then `mpc-open`). Each gap says which commit its model is of.

## 0. Status

| Gap | Result | Code commit modelled |
|---|---|---|
| 1. z | **Proved.** The chain is restated for z = int(r) mod 2²⁵⁶: the G terms are replaced by twice the exact statistical distance (`z_eps 34 < 2^-148`), no oracle, no assumption on a generator. r is a uniform kept sharing under the first check; the secrets of rows extracted from dealt sharings are uniform given any f members' shares, against rushing dealers. Not joined into one statement: the session draws r's sharing as one uniform sharing; the dealers are not parties of the session model. | `f98527c` (unchanged since for this gap) |
| 2. The composed instance | **Proved.** `core_session` has separate index types; the session keeps r and publishes nothing over it; `cr_indep` is a lemma, not an assumption; the extra bit is gone. Every theory on `core_session` rebuilt, every theorem kept. | `f98527c` |
| 3. Availability with the code's decoder | **Unpacked: proved.** `release_attributed` and `decode_columns` are modelled with their control flow, for an arbitrary error locator: what is released is (ŝ, r) and stands on 2f + 1 true shares; fewer than 2f + 1 true shares never release; with 2f + 1 true shares among at most 3f + 1 votes the key is released and exactly the wrong voters are named (this last needs the row decoder correct: Berlekamp–Massey is specified, not modelled). Connected to the Tendermint model. **Packed: soundness proved** for the whole release function; the parameter rule (`gs_params`, `smallest_agreement`, the stepping over multiplicities) is modelled and the reach condition proved; **availability is not provable for the code as it is** (finding 6), and the report's limits 96 of 100 and 1,904 of 2,000 are proved to be facts about `gs_params` and proved not to be release conditions since the 2f + 1 rule (finding 7). Guruswami–Sudan is one stated assumption. | `2c69eea` |
| 4. Dispute rules as coded | **Proved for the rules of `2c69eea`** (blamed and silent as two sets, closed rounds, per-committee bounds): an in-time honest party is in neither set; no honest party, late ones included, is blamed, given that it read the chain as final; at most Σf aborts with exclusion; no in-time honest party is excluded, the pair count included. "A failed check names someone" still rests on the named hypothesis `complete` (an honest run passes the checks). One finding (a stale chain view gets a late honest party blamed; not reachable in `run_session`). `cc352b8` not modelled. | `2c69eea` |
| 5. Deviating parties | **Proved for the unpacked checks**, with errors as vectors on honest positions and secret shifts: C1 and the square check both discharge the dichotomy; rushing check posts cannot make a check pass. **Finding:** the square check is blind with only 2f honestly posting members; answered in the code (`2c69eea`). Not done: a deviating set that grows inside an attempt; deviations on the rows of r inside the game (the check-level statement is proved); the map from wire messages to error vectors; packed mode. | `f98527c` |
| 6. The packed obligation | **Not proved.** Proved pieces: the programmed-commitment step as a game hop (error = a hit event, not yet bounded by q/3329²²), the sharing algebra for several slot points, the pool lemma for sessions that yield several keys. What blocks `pre_open_static`, by round, is in §6.4. | `f98527c` |

Builds: every statement cited below is in a session that built green; the integrated build of the whole `ROOT` (all thirteen sessions, lane-private names `MSF_*`) is in §7.

Protocol findings, in the order found (details in the gap sections and §8):
1. Square check needs 2f + 1 honest posts (gap 5). Fixed in code, `2c69eea`.
2. A complaint that misses its round, then a late delivery, got an honest party blamed (gap 4). Fixed in code, `b621674`.
3. Unsalted Merkle leaves (gap 6). Fixed in code, `b621674`.
4. A stale chain view gets a late honest party blamed (gap 4, F2). Open: an obligation on whatever drives `Party` outside `run_session`; sent to `mpc-open`.
5. With late parties not counted in f, the pair-count rule excludes an in-time honest party (gap 4, F4): the model must count corrupt and late together, as the code lane states.
6. Packed release can fail with every honest vote present: `list_decode_columns` returns the first candidate that passes `KeyValid`, and corrupt voters can place their f votes on a polynomial with the right slots that reaches 2f − 1 columns; if it sorts first the release ends `Uncorrectable` (gap 3; by reading, not run; liveness only). Change that makes availability provable: accept a candidate only if it also has 2f + 1 agreeing columns. Open; sent to `mpc-open`.
7. `docs/reports/pqtr-mpc-pk.md` §9.1 states release limits "96 of 100 and 1,904 of 2,000 with f wrong votes". Since `f98527c` a release needs 2f + 1 right votes, so with f wrong votes it needs all 3f + 1 voters (100 of 100; 1,999 of 2,000). The stated numbers are limits of the list-decoder parameters only (gap 3). Sent to `mpc-open`.

## Gap 1. z as the code computes it

Code: `crates/pqtr-mpc` at `f98527c` (unchanged for this gap at `9838691`). `release::z_from_shared` (release.rs:85), `Z_ELEMS = 34`, `Party::keygen_output` (protocol.rs: the rows of r are `x(main_rows + k·34 + i)`, extracted rows of type 0, used as they are), `Party::check` (the type-0 value combines every row after the blind, so the rows of r are under the same blind and challenge as the bit candidates), `Params::keygen_plan` (`rows: BLIND + main_rows + keys·Z_ELEMS`).

Theories: `e2e/Shared_Z.thy`, `e2e/Coupled_Shared_Z.thy`, `e2e/Composed_Shared_Z.thy` (rewritten in place for the code's form; the square-root-bit r and the pseudorandom G are gone, with their locale `mpc_shared_z` restated), `threshold_mlkem/Shamir.thy` (`vjoin`, `vsplit` moved here), `mpc_adaptive/Dealt_Rows.thy` (new, see 1.4).

### 1.1 The distance of z from uniform (`Shared_Z.thy`, proved)

```
primrec zint :: "gf3329 list ⇒ nat"      zint [] = 0 | zint (x # xs) = gf_res x + 3329 * zint xs
definition z_of wl r = zint (map r wl) mod 2 ^ 256
definition z_eps k = real ((3329^k mod 2^256) * (2^256 − 3329^k mod 2^256)) / real (3329^k * 2^256)

lemma mod_uniform_dist:   0 < M ⟹ 0 < N ⟹
  dist_adv (map_spmf (λx. x mod M) (spmf_of_set {..<N})) (spmf_of_set {..<M}) D ≤ real ((N mod M) * (M − N mod M)) / real (N * M)
lemma zint_uniform:       distinct wl ⟹ set wl = UNIV ⟹
  map_spmf (λr. zint (map r wl)) (spmf_of_set UNIV) = spmf_of_set {..<3329 ^ length wl}
theorem z_of_uniform:     distinct wl ⟹ set wl = UNIV ⟹
  dist_adv (map_spmf (z_of wl) (spmf_of_set UNIV)) (spmf_of_set {..<2 ^ 256}) D ≤ z_eps (length wl)
lemma z_eps_34:           z_eps 34 < 1 / 2 ^ 148
```

In English. `wl` lists the coordinates of r in the code's order; `z_of wl r` is the integer Σ rᵢ·3329ⁱ modulo 2²⁵⁶, which is `z_from_shared` (z as a number below 2²⁵⁶ instead of 32 little-endian bytes: the byte encoding is a bijection and is not modelled). For uniform r that integer is uniform below N = 3329^k. For every distinguisher D, bounded or not, the advantage between z and a uniform value below 2²⁵⁶ is at most b(2²⁵⁶ − b)/(N·2²⁵⁶) with b = N mod 2²⁵⁶. This is the exact statistical distance (the proof bounds every D by it; that some D attains it is not stated). For k = 34: b = 1094569605899567568354501766090072631874349267901198845332114468977010981377, the distance is 2^-148.57 (computed with exact rationals outside Isabelle), and `z_eps_34` proves it is below 2^-148 by numeral arithmetic in the kernel. The code comment's 2^-143.8 is the cruder bound 2²⁵⁶/(4N); the code report's 2^-148.57 is this number.

### 1.2 The release bound and the two Tendermint statements (proved)

```
locale int_z_release = shared_z_release … "z_of wl" … keys0 "spmf_of_set UNIV" "spmf_of_set {..<2 ^ 256}" + assumes distinct wl, set wl = UNIV
  iz_bound ℬ = kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen ℬ + 2 * z_eps (length wl)
  theorem int_z_cca:          cca_adv ℬ ≤ iz_bound ℬ
  theorem int_z_leak_secure:  leak_adv 𝒜 ≤ length slot_list * iz_bound (leak_reduction 𝒜)

locale mpc_shared_z (restated): key_of (ρ, r) bs = (fst (key_of0 ρ bs), vjoin (snd (key_of0 ρ bs), r)),  rgen = spmf_of_set UNIV
  sublocale sz: shared_z_release "pair_spmf rho_gen rgen" key_of nbits0 … keys0 rgen zgen      -- r_indep is proved, not assumed
locale mpc_int_z = mpc_shared_z … "z_of wl" … "spmf_of_set {..<2 ^ 256}" …
  int_bound seed_gen expand ℬ = kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen ℬ
      + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True ℬ) + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False ℬ)
      + 2 * z_eps (length wl)
  theorem mpc_int_z_leak_secure: sz.leak_adv 𝒜 ≤ length slot_list * int_bound seed_gen expand (sz.leak_reduction 𝒜)

locale tendermint_mpc_int_z (Coupled_Shared_Z.thy)
  theorem tendermint_sealed_while_undecided_int_z:
    tmz.tsz.tm.undecided.leak_prot_adv True 𝒜 ≤ length slot_list * int_bound seed_gen expand (tmz.tsz.tm.undecided.prot_red 𝒜)
  theorem tendermint_sealed_once_decided_otherwise_int_z:
    tmz.tsz.tm.otherwise.leak_prot_adv False 𝒜 ≤ length slot_list * int_bound seed_gen expand (tmz.tsz.tm.otherwise.prot_red 𝒜)
```

In English. In the ideal key generation r is now what the code makes it: an independent uniform vector of field elements, with no squares opened for it (the squares the adversary is given are those of the bits of s and e only). In the release game the shared secret is (ŝ, r) as one vector, a share is a share of both, and decapsulation uses z = `z_of wl r`. For n = 3f+1 parties in the Tendermint model, shares of degree d ≥ f released after decision: for a challenge on a value nobody has decided (deciding it refused), and for a challenge on a value such that another value is decided (nothing refused), the advantage is at most

M × ( IND-CCA advantage of an explicit adversary against the KEM with seed-expanded key and uniform z + the two seed-expansion terms + 2·z_eps(k) ),

and 2·z_eps(34) < 2^-147. No random oracle, no assumption about a generator, no key-recovery or non-termination term. The general forms with an arbitrary G (`shared_z_step`, `shared_z_cca`, `tendermint_sealed_*_std`, `tendermint_sealed_*_seeded`, `std_bound`) are kept; `mpc_int_z` is their instance for the code's G.

Instances: `toy_sz` (one field element, boolean z), `toy_iz` (one element, integer z), `toy_iz34` and `toy_tm_iz` (r indexed by the 34-element type `34`, where `z_eps_code` applies), `toy_tm_sz`.

### 1.3 The session that generates r, and that at most f shares leave it uniform (proved for the session model; see gap 2)

`mpc_adaptive/Core_Protocol.thy`:
```
lemma kept_sharing_static:     evpts (map ((!) xs) js) ⟹ distinct js ⟹ C ⊆ set js ⟹
  map_spmf (λq. (kview xs C q, fst q, map (ksh xs q) [0..<n])) (pair_spmf (spmf_of_set UNIV) (iid (length js) (spmf_of_set UNIV)))
  = map_spmf (λqq. (kview xs C (fst qq), fst (snd qq), map (λk. trsh xs js C (ksh xs (fst qq)) (ksh xs (snd qq)) k (ksh xs (snd qq) k)) [0..<n]))
      (pair_spmf (pair_spmf (spmf_of_set UNIV) (iid (length js) (spmf_of_set UNIV))) (pair_spmf (spmf_of_set UNIV) (iid (length js) (spmf_of_set UNIV))))
```
In English: for a sharing of degree d of a uniform vector, and a set C of at most d parties: the shares of C, the secret, and every party's share are jointly distributed as the shares of C in an independent sharing, a fresh uniform secret, and a fresh sharing of that secret moved onto the shares C holds. So C's shares say nothing about r, and a party corrupted later can be shown a share consistent with any r. This is the fact the session's simulation uses for the rows of r (`core_static_z`, gap 2).

In `Full_State.thy` the first check value now carries the rows of r as in the code: `fviewz` adds `cmb γr (share of r)` to every party's C1 under the same blind, with a challenge `γr` drawn with the others, and `full_ext_z` proves that this view (all three check openings of every party, square messages, blinds and mask shares of corrupted parties, their shares of r) is a function of the core view and independent uniform values. So the one published value that depends on r is covered: it is a one-time pad.

### 1.4 r as a sum of dealt sharings (`mpc_adaptive/Dealt_Rows.thy`)

Code: `sharing::vandermonde_extractor` (M[j, i] = α_i^j at the dealer points α_i = i + 1), `Party::receive_deals` (per chunk, `rows.push(dot(vmat row r, col))` with `col[di]` the share from dealer `di`; k = members − corrupt bound rows per chunk), `Party::deal` (one uniform polynomial of degree f per chunk and dealer).

```
definition vext as xs = map (λj. λc. ∑i<length as. (as ! i) ^ j * (xs ! i) c) [0..<length as]
theorem vext_uniform:  distinct as ⟹ map_spmf (vext as) (iid (length as) (spmf_of_set UNIV)) = iid (length as) (spmf_of_set UNIV)

definition dsh d = pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV))             -- one dealer's sharing: a value per chunk, degree d
definition dview xs C Ps = map (kview xs C) Ps                                           -- what C received from each of the k dealers
definition xsec as oth xs C Ps = map (λj. λc. (vext as (map fst Ps) ! j) c + oth (dview xs C Ps) j c) [0..<length as]
theorem dealt_secrets_uniform:
  evpts (map ((!) xs) js) ⟹ distinct js ⟹ C ⊆ set js ⟹ distinct as ⟹
  map_spmf (λPs. (dview xs C Ps, xsec as oth xs C Ps)) (iid (length as) (dsh (length js)))
  = pair_spmf (map_spmf (dview xs C) (iid (length as) (dsh (length js)))) (iid (length as) (spmf_of_set UNIV))
theorem (in core_session) dealt_rows_secrets_uniform:
  C ⊆ {..<n} ⟹ card C ≤ d ⟹ distinct as ⟹
  map_spmf (λPs. (dview pts C Ps, xsec as oth pts C Ps)) (iid (length as) (dsh d))
  = pair_spmf (map_spmf (dview pts C) (iid (length as) (dsh d))) (iid (length as) (spmf_of_set UNIV))
```
Proved (all three; instance lemmas `dealt_rows_instance_hyps`, `dealt_rows_instance` at four parties, two dealers).

In English. Take k honest dealers at distinct points `as`, each dealing an independent uniform sharing of degree d (one field element per chunk index). `vext` is the k by k Vandermonde block of the extraction matrix on their values; it sends k independent uniform values to k independent uniform values. Let C be any set of at most d members, `dview` everything C received from those dealers, and `oth v j` the total contribution of all other dealers to the secret of extracted row j, an arbitrary function of that view (so the other dealers, corrupt or not, may be rushing: they choose after seeing C's shares). Then the secrets of the k extracted rows are uniform and independent of the view. With the 34 rows of r among the extracted rows: at most f shares of every dealt sharing leave r uniform, whatever the corrupt dealers deal.

What is not joined: the session theorems draw the sharing of r as one uniform sharing (`rmu`). `Dealt_Rows` shows that the secrets of rows extracted from dealt sharings have that law given what C received, against dealers that choose on-degree contributions after seeing C's shares; an off-degree contribution is the first check's business (gap 5, `c1_error_caught`, which covers the rows of r). A corrupt dealer can still choose the shares that corrupt parties hold of an extracted row, so the extracted sharing is uniform in its secret and in the honest parties' degrees of freedom, not in C's shares; the session instance with the dealers inside it (per-dealer inbox in the view) is not written. For the bit candidates the same remark is gap 5's valid deviation (`valid_honest_share`, `valid_secret`).

### 1.5 Not covered
- The byte encoding of z and of the vote payload (`Share::payload`, 12 bits per element).
- Packed mode: there r is a dealt family of its own (`packed::FZ`) with a tenth check value; the algebra is the same (plain degree-f Shamir), the packed session is not an instance (gap 6).
- Refresh and resharing of r (`pool.rs`).
- The seed expansion that deals the sharings (`Tape`, SHAKE) is ideal randomness in the model.

## Gap 2. The composed instance

Code: the unpacked session, `Party::keygen_output` (stores shares of ŝ then of r; posts shares of t̂ only), `run_session` (the output phase posts `t_hat`, 768 values per key, nothing over r).

`core_session` (`mpc_adaptive/Core_Protocol.thy`) now has separate index types: the public vector and ŝ over `'m`, the randomness r over `'w`, and the kept vector over `'m + 'w`:
```
locale core_session = fixes … and decaps :: "'ek ⇒ ('m + 'w::finite ⇒ gf3329) ⇒ 'c ⇒ 'k option" …      -- assumptions unchanged
  key_ofz (ρ, r) bs = (fst (key_of ρ bs), vjoin (snd (key_of ρ bs), r))
  sublocale mpc_release "pair_spmf rho_gen (spmf_of_set UNIV)" key_ofz "length bl" encaps decaps …
  rmu = pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV));   smuz = pair_spmf smu rmu
  cviewz C rq = (cview C (fst rq), kview pts C (snd rq));  csshz π rq k = vjoin (cssh π (fst rq) k, ksh pts (snd rq) k)
  ckpz π rq = (fst (ckp π (fst rq)), vjoin (snd (ckp π (fst rq)), fst (snd rq)));  copnz π rq = copn π (fst rq)
  lemma core_static_z (the obligation pre_open_static for this session)
  sublocale adaptive_keygen bits_keygen … rho_gen rho_of smuz cviewz cresz ckpz csshz copnz caux csopnz ctrz
```
The session holds the sharing of r, gives a corrupted party its shares of x and of r, keeps (share of ŝ, share of r) and opens shares of t̂ only: `copnz` does not read the r part of the randomness, so nothing about r is published. Every theorem of `Core_Protocol`, `Attempts`, `Full_State`, `Full_Wire`, `Core_Active`, `Composed_Keygen` is kept under its name and is now about this session (`core_real_is_ideal`, `core_adaptive_secure`, `core_attempts_real_is_ideal`, `full_state_real_is_ideal`, `full_ext` and the new `full_ext_z`, `core_active_secure`, `core_tendermint_is_ideal`, `core_tendermint_sealed_*`). `core_static` is kept as the statement for the bit candidates and is used by `core_static_z`.

`e2e/Composed_Shared_Z.thy` (rewritten):
```
locale tendermint_core_shared_z = tendermint_core … encaps "dec_shared decaps_z G" … + fixes zgen       -- no assumption (cr_indep is gone)
  keys0c = do { ρ ← rho_gen; bs ← iid (length bl) coin_spmf; return_spmf (key_of ρ bs) }
  lemma core_r_indep: bits_keygen = do { (ek, s) ← keys0c; r ← spmf_of_set UNIV; return_spmf (ek, vjoin (s, r)) }
  theorem core_tendermint_shared_z_while_undecided / _once_decided_otherwise        (bound csz.sz_bound, any G)
locale tendermint_core_int_z = tendermint_core_shared_z … "z_of wl" … "spmf_of_set {..<2 ^ 256}" + assumes distinct wl, set wl = UNIV
  theorem core_tendermint_int_z_while_undecided:
    tk.und.comp_adv True σ 𝒫 ≤ length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim σ (tk.und.wrap 𝒫)))
  theorem core_tendermint_int_z_once_decided_otherwise:
    tk.oth.comp_adv False σ 𝒫 ≤ length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim σ (tk.oth.wrap 𝒫)))
```
In English: one game. n = 3f+1 parties generate one key per value by the modelled session, which includes the sharing of r under the first check; the adversary corrupts adaptively and aborts attempts before the opening and gets the `Full_State` view of what it corrupts; all sessions open and honest parties keep (ŝ share, r share) only; then the Tendermint model runs on those keys with the same parties corrupted, f in total, shares released after decision, decapsulation with z the integer of r. The advantage is at most M × (IND-CCA advantage of an explicit adversary against the KEM with key generation `keys0c` and uniform z + 2·z_eps(k)). The instances `toy_tm_core_sz` and `toy_tm_core_iz` (r of 34 elements) keep r and publish nothing over it: the public vector is over `unit`, the kept vector over `unit + unit` and `unit + 34`. The extra bit per coordinate of r is gone.

Restrictions that remain (unchanged from `report-isa-noroacle.md` §2.5 unless noted): passive before the opening in this composed statement (the deviation bound of gap 5 is a theorem about the same session but is not composed with consensus); all sessions open before consensus starts; rule (a); one challenge; the pre-opening view is `Full_State`'s (now with the shares of r and the term for r in C1; still no dealt polynomials, per-dealer inbox or pair seeds); `Full_State` models dealt masks O for the square messages where the code has pair streams (gap 5 §5.1); x is uniform nonzero by assumption (`Row_Select` not wired).
## Gap 3. Availability with the code's decoder

Lane fork `mpc-proof-sync-g3`, 22 December 2026. Code modelled: `pqtr` `crates/pqtr-mpc/src/{release.rs,gs.rs,sharing.rs}` at **2c69eea** (written against f98527c, then moved to 2c69eea; the one difference in these files is the floor of the list decoding, now `max(m − f, degree + 1, 2f + 1)`). Line numbers in the theory text are those of f98527c.

New theory `e2e/Release_Decoder.thy` (2,193 lines, imports `Availability` and `Polynomial_Interpolation.Lagrange_Interpolation`). `Availability.thy`: header text only (it now points to the new theory); every theorem kept. `ROOT`: `Release_Decoder` added to session `Release_E2E`, and `Polynomial_Interpolation` to its `sessions` (needed for the Lagrange import).

Build (lane-private names, the workshop tree as of 04:19 for every file I did not change, including the parent's landed files):
`THREADS=3 lane-g3.sh <lane> G3 build E2E` → `Finished G3_E2E (0:04:18 elapsed time, 0:04:55 cpu time)`, rc 0, log `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/mpcsync-g3/logs/build-26.log` line 190. `Release_E2E` has not been built under its own name by me.

### Status in one table

| Item | Result |
|---|---|
| A. Unpacked `release_attributed` + `decode_columns`, control flow as coded, arbitrary error locator | modelled |
| A(i) soundness; fewer than 2f+1 right votes never release | **proved**, for every locator output and every row decoder whose results pass the code's own tests |
| A(ii) availability, wrong voters listed exactly | **proved**, given a correct row decoder (locale `row_decoder`) |
| A(iii) consensus model, relation to `vec_decode` | **proved** |
| `rs_decode_row_f` | modelled as coded after the locator (`row_decode`); Berlekamp–Massey and the syndrome test are **specified, not modelled** |
| B. `gs_params`, `smallest_agreement` (binary search), the loop over multiplicities | modelled as coded; the search is proved to return the least decodable agreement |
| B. 96 of 100 and 1,904 of 2,000 | **proved as facts about `gs_params`; proved NOT to be release conditions** since the 2f+1 rule (finding 2) |
| B. reach condition that does hold (n = 100, 2000; general form for admitted widths) | **proved** |
| B. packed soundness of the whole release function | **proved**, for arbitrary candidates, weights, locators |
| B. packed availability | **proved for `list_decode_columns` under three hypotheses, one of which the code does not meet** (finding 1); **not carried through `release_packed`** |

### A. Unpacked release

Model. `release_unpacked rd L pts n f kv votes` is `Params::release_attributed` for `ell_s = 1` (release.rs): `Insufficient` below 2f+1 votes; `vote_check` (index out of range → `InvalidShare`, repeated index → `Duplicate`); `decode_columns` at k = f+1 on the whole vector (ŝ, r); `KeyValid` (`kv`, a predicate parameter) → `InvalidKey`; `Uncorrectable` if fewer than 2f+1 votes agree; else the decoded vector, the indices of disagreeing voters, the number agreeing. `decode_columns rd L xs k cols` is release.rs `decode_columns`: `None` if fewer than k columns or none; fast path = Lagrange interpolant of the rows through the first k columns outside `L`, accepted iff `bad ⊆ L` and `2·|bad| + k ≤ m`; otherwise `slow_path` (every row through `rd`, union of the listed positions). Length and range tests on share elements hold by typing.

Modelling choices, stated in the theory:
- **The located set `L` is a free parameter** (stands for `rs_locate_errors_ext` on the hashed combination; `None` is `L = {}` as in the code's `unwrap_or_default`). Sound because the code never uses `L` unverified. Every statement is for all `L`. The combination, the hashed weights and Berlekamp–Massey over GF(3329¹³) are therefore not modelled and nothing depends on them.
- **Row decoder.** Locale `row_decoder_checked rd`: a result `(p, b)` has `degree p < k`, `k + 2·|b| ≤ m`, and every position outside `b` on `p`. For a row with nonzero syndrome this is exactly what `rs_decode_row_f` tests before returning (sharing.rs lines 268, 271–282). Locale `row_decoder` adds `rd_exact` (a listed position is an error) and `rd_complete` (a codeword within the radius is decoded): **not tested by the code; this is the Berlekamp–Massey theorem, assumed**. Instances: `rd_spec` (by specification), and `row_decode loc` = `rs_decode_row_f` as coded with the roots of the locator as an arbitrary parameter `loc`; `row_decode_checked` proves the first locale for every `loc`, `locator.row_decode_full` the second for a locator that finds the errors (locale `locator`, instance `loc_spec`). In `row_decode` the test "all syndromes zero" is modelled as "the row is a codeword": that `rs_parity_checks` is a parity-check matrix is **not proved**.

Statements (all in `Release_Decoder.thy`; `sh ∈ set_spmf (shamir_share pts f s)`, `pts` distinct of length n):

1. `row_decoder_checked.release_unpacked_sound` — **proved.**
   `card {i. i < length votes ∧ snd (votes ! i) ≠ sh ! fst (votes ! i)} ≤ f ⟹ release_unpacked rd L pts n f kv votes = Inr (out, B, a) ⟹ out = s ∧ 2*f+1 ≤ a ∧ a ≤ card {i. … snd (votes ! i) = sh ! fst (votes ! i)}`.
   If at most f votes present are not true shares, whatever is released is (ŝ, r), and it stands on at least 2f+1 votes all of which are true shares; for every locator output, every `kv`, every choice of wrong votes. Rust: `release_attributed`, `decode_columns`.
2. `row_decoder_checked.no_release_below_quorum` — **proved.** Same hypotheses and fewer than 2f+1 true shares among the votes ⟹ the result is an error. This is the statement pqtr-mpc-improve.md §11.1 point 4 says is missing. (`release_unpacked_below_quorum`: fewer than 2f+1 votes ⟹ `Insufficient`, no hypothesis.)
3. `row_decoder.release_unpacked_available` — **proved.** Distinct in-range voters, at most 3f+1 votes, `kv s`, at least 2f+1 true shares ⟹ `release_unpacked … = Inr (s, fst ` {v ∈ set votes. snd v ≠ sh ! fst v}, card {true shares})`. Uses `rd_complete` only when the fast path does not accept.
4. `row_decoder.release_unpacked_names_the_wrong` — **proved.** Under 1's hypotheses the listed validators are exactly those whose vote is not their share (needs `rd_exact` on the slow path).
5. `row_decoder_checked.release_unpacked_is_vec_decode` — **proved**, no hypothesis on the votes: any released vector equals `vec_decode pts f (map_of votes)`. Where the code releases, it releases what the specified decoder of `Availability` returns.
6. In `release_after_decision_mlkem`: `released_key_by_release` (2f+1 honest senders in a reachable state, d = f, board consistent, votes = the board as a list ⟹ the code's function returns `dk_of K s`, the validators showing a wrong value, the count showing the right one), `released_key_by_release_all_honest`; in `tendermint_shared_z`: `tendermint_key_released` (the analogue of `tendermint_key_available`) — **proved.**
7. `below_quorum_the_decoders_differ` — **proved.** On a board with `d + c < h` and fewer than 2f+1 values shown, `vec_decode` returns the key and the code returns `Insufficient`. With 2 and 5 this is the full relation: the code's function is `vec_decode` restricted to boards on which 2f+1 votes lie on the decoded polynomials.

Also proved and used: `coded.*` — statements 1, 2, 5 instantiated for `row_decode loc`, every `loc` (so soundness of the unpacked release rests on no assumption about Berlekamp–Massey, only on the syndrome test).

### B. Packed release

Parameter rule (gs.rs), as coded: `gs_monomials`, `gs_fits`, `gs_params` (first multiplicity up to `cap` whose monomial count exceeds `m·s·(s+1)/2`), `bsearch` and `smallest_agreement` (the binary search), `stages` / `release_stages` (the loop of `list_decode_columns`: multiplicities 1..24, each asked for `smallest_agreement(m, d, max floor (d+1), s)` only if below what was reached), `release_floor m f d = max (max (m − f) (d + 1)) (2f + 1)` (2c69eea).

8. `gs_fits_mono`, `gs_params_mono`, `gs_fits_fewer`, `smallest_agreement_Some` — **proved.** What a multiplicity decodes grows with the agreement and with fewer votes; hence the binary search returns the least decodable agreement from the floor on (the code comment claims the monotonicity; it is now a theorem).
9. `right_votes_reached` — **proved.** `max fl (d+1) ≤ a ⟹ a ≤ m ⟹ ((∃(s, a') ∈ set (release_stages m d fl). a' ≤ a) ⟷ gs_params m d a 24 ≠ None)`. The loop runs the decoder at an agreement the a right votes have iff the parameter rule admits a among m.
10. `below_quorum_not_reached` — **proved.** With the 2c69eea floor no stage asks for fewer than 2f+1.
11. `admitted_width_is_reached` — **proved.** `gs_params nn d q 24 ≠ None`, `max q (2f+1) (d+1) ≤ a ≤ m ≤ nn`, `m − a ≤ f` ⟹ reached. For q = n − f the first premise is the admission test of `Params::with_widths`: this is the header's "whenever every honest validator has voted".
12. `limit_100`, `limit_2000` — **proved** by `simp` on numerals through a closed form of the monomial count (`gs_monomials_closed`; 97 explicit multiplicity witnesses at n = 2000): `gs_params m 40 (m − 33) 24` exists for m = 96..100 and not for 95; `gs_params m 793 (m − 666) 24` exists for m = 1904..2000 and not for 1903. These are the report's numbers and the test `stated_release_limits_and_admitted_widths_are_the_decoders`.
13. `stated_limits_are_below_the_quorum` — **proved.** At m = 96 (33 wrong) and m = 1904 (666 wrong) no stage is run at an agreement the right votes have. **Finding 2**: the report's "release needs 96 of 100 and 1,904 of 2,000 with f wrong votes" has not been a release condition since f98527c; with f wrong votes a release needs 3f+1 votes (100 of 100; 1,999 of 2,000).
14. `release_reach_100`, `release_reach_2000` — **proved.** n = 100 (f = 33, d = 40): `67 ≤ a ≤ m ≤ 100`, `m − a ≤ 33` ⟹ reached. n = 2000 (f = 666, d = 793): `1333 ≤ a ≤ m ≤ 2000`, `m − a ≤ 666` ⟹ reached. This is the condition that follows from the coded rule at the default widths: 2f+1 right votes among any votes with at most f wrong.

List decoding. Locale `list_decoder ld` with the single assumption `ld_exact`: when `gs_params` exists for the agreement asked, `gs::list_decode` returns exactly the codewords of degree ≤ d that agree with the row in at least that many positions (Guruswami–Sudan for gs.rs, **assumed**; instance `ld_spec` by specification).

15. `list_decoder.true_codeword_is_a_candidate`, `candidates_are_codewords` — **proved.**
16. Model of the packed path: `agreement`, `decode_agreeing`, `first_accepted`, `ldc_loop` (stages, up to eight draws, a pass repeated while a candidate did not decode), `iter_cands` (stable sort by agreement), `list_decode_columns`, `packed_blocks` (unique decoding if its key is valid, else list decoding), `release_packed` (blocks, rows of r at degree f, `KeyValid`, 2f+1 on `bad ∪ bad_r`). Weights per draw (`wts`) and all located sets are parameters.
17. `row_decoder_checked.release_packed_sound` — **proved.** Block polynomials T of degree < f + ℓ_s, r polynomials of degree ≤ f, slot points distinct from member points, at most f votes present wrong, `kv` admits only the true slot values ⟹ any release is (slot values of T, r(0)) and stands on 2f+1 votes. No assumption on `ld`, on the weights, on the located sets or on Berlekamp–Massey. (`packed_block_fixed`, `packed_row_fixed`: 2f+1 agreeing votes with at most f wrong fix a block with its bound slots, and a row of r.)
18. `row_decoder.list_decode_columns_available` — **proved under three hypotheses.** `list_decode_columns … = Some (T, the columns on T)` if (a) some stage's agreement is reached by the columns on T (9, 11, 14); (b) `hid`: in every draw the wrong columns hidden on T's candidate are within the unique radius of its agreeing set (the 1/3329 case, as `decode_agreeing` handles it: `true_decodes`); (c) `quorum`: no candidate is accepted on fewer than 2f+1 columns after `decode_agreeing`.

**Not proved:**
- Hypothesis (c) is **not a property of the code** (finding 1 below). With the one-line change proposed there it holds by construction (`accepted_is_true` is that argument).
- Hypothesis (b) is a condition on the draws; its probability (the report's C(e,14)·3329⁻¹⁴) is not formalized. Nor is the retry accounting beyond the loop's shape.
- 18 is about `list_decode_columns`. The step to `release_packed` returning the key (the unique-decoding branch cannot return a wrong valid polynomial when 2f+1 votes are right: such a polynomial has at least f+2 errors; then `decode_columns_complete` for the rows of r and the count) is **not written**.

### Findings sent to the code lane

Sent to `mpc-caveats` (08:18Z) and, updated for 2c69eea, to `mpc-open` (09:27Z). No reply yet.

1. **Packed release can fail with every honest vote present** (by reading; not run). `list_decode_columns` returns the first candidate whose decoded slot values pass `KeyValid`. Corrupt voters who vote after seeing d+1 honest votes can put all f votes on `P' = T + Z_slots·Z_S·g` (S = f−1 honest points): right slots, 2f−1 columns. If two or more further honest columns agree with P' in the one drawn combination (1/3329 each), P' is in the list at agreement ≥ 2f+1 (the 2c69eea floor does not exclude it: it bounds agreement in the combination, not the columns left after `decode_agreeing`); if it sorts before T's candidate it is returned, and `release_attributed` then counts 2f−1 agreeing votes and returns `Uncorrectable`. Liveness only; a retry draws new weights. Rough size, inferred: about 5·10⁻⁵ per release at n = 100, 10⁻³ at n = 2000. So the header's "packed: iff a ≥ 2f+1 and the list decoder reaches the right votes" holds only up to this event. **Change that makes it provable:** accept a candidate only if `accept(&out) && good.len() >= 2f + 1` (2f suffices).
2. **The stated limits 96 / 1,904** (pqtr-mpc-pk.md §9.1, test `stated_release_limits…`) are facts about `gs_params`, not release conditions (statements 12–14).

### Assumed, not proved (complete list)

- `rd_exact`, `rd_complete` / `loc_exact`: correctness of the Berlekamp–Massey locator in `rs_decode_row_f`. Needed for availability and exact naming only; soundness does not use them.
- In `row_decode`: zero syndromes ⟺ codeword.
- `ld_exact`: Guruswami–Sudan for `gs::list_decode`. Needed for 15 and 18 only.
- `KeyValid` as a predicate that holds of the true ŝ (availability) and admits one ŝ (packed soundness): the second is uniqueness of the short solution for ek, a lattice fact not proved here.
- `sharing::interpolate` is taken to compute the Lagrange interpolant; the barycentric code is not modelled.
- Hashing of weights, constant-time and zeroization aspects: outside the model.
## Gap 4. Dispute rules as coded (`blamed` and `silent`, at `2c69eea`)

Lane `mpcsync-g4b`, 22 December 2026. Code modelled: `~/dev/pqtr` `crates/pqtr-mpc` at commit **`2c69eea`** (`9838691` for the two sets, `b621674` for closed rounds, salted leaves and the member test in `readable`, `2c69eea` for the assertion in `Plan::new`). Theories rewritten in place: `coupling/Dispute.thy`, `mpc_active/Abort_Blame.thy`, `mpc_adaptive/Replay_Read.thy`; `coupling/Coupling_Audit.thy` follows the new names. The model of `f98527c` (outbox rules, one blamed set) is gone. All three sessions build.

`cc352b8` landed on the crate while this was being finished and is **not** modelled (see §4.6).

L below is `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/mpcsync-g4b`.

### 4.1 Findings

No rule at `2c69eea` puts an honest party that is in time into `blamed` or `silent`, and no abort other than too few rows names nobody (for the failed check under the hypothesis `complete`, as before). Four things to know, none of which is of those two kinds.

**F1. The finding of §4.3 is closed by `b621674`.** `Party::complaints` puts the round into `closed` (protocol.rs:912) and `Party::receive` drops a message whose round is closed (protocol.rs:873). The trace of §4.3 (complaint post misses its round, the withheld message arrives afterwards) now ends with the late party in `silent` and not in `blamed`: lemma `late_complaint_run` in `Dispute.thy`. The old theorem `late_complaint_blames_honest` is deleted; the theory text names the commit that closed it. The property is a clause of the honest party's definition (`honest_late`, last clause), not a hypothesis. It also holds on relayed links and for answers, because neither the party (`inbox_map`) nor the resolver reads the inbox on a relayed or complained slot. One condition is the driver's and not `Party`'s: `run_session` calls `Party::complaints(r)` (in `Net::settle`) before any step that reads round r. `Party::step` itself would read round r before it is closed if called in another order.

**F2. `blamed ⊆ corrupt` for late honest parties needs one more hypothesis, which `Party` cannot check: the party read the chain as it is.** Theorem `stale_view_blames_honest` (kept as a theorem, it is about the code as built):

```
theorem stale_view_blames_honest:
  "toy.honest_late stale_chain stale_view True True (λ_. [])"
  "¬ toy.view_current stale_chain stale_view True"
  "toy.post_differs stale_chain True"  "toy.blamed stale_chain True"
```

Trace: a sends honest q nothing in round r. q complains in time, a answers in the answer round. q is stepped on a chain that does not yet contain the answer round, reads nothing for the slot and posts its check on zeros; that post reaches the chain. q stored nothing late. The resolver reads the answer, replays q on it, and q's check post differs from the replay: q is in `blamed`. The header of protocol.rs (line 35) states the rule that excludes this, "it acts on a round of the chain only once that round is final", and `run_session` keeps it (every party is stepped on the whole chain). But `Party::step_stored`, `Party::complaints`, `Party::answers` and `inbox_map` take the `&Chain` they are handed and have no way to tell whether a round is complete in it. So the theorem carries it as the named hypothesis `view_current`. **Change that would make it a property of the code:** the chain type records which rounds are final, and `Party::step_stored` produces nothing for a round whose inputs are not final. Until then it is an obligation on whatever drives `Party` in a deployment.

**F3. A corrupt sender can have a late honest recipient excluded without being named itself.** In `late_complaint_run` the corrupt party withholds a message, the honest recipient's complaint misses its round, the check fails, and the resolver's outcome is `blamed = {}`, `silent = {recipient}` (`toy_late_aborts`: `toy.abort_blamed ACheck late_chain = {}`, `toy.abort_silent ACheck late_chain = {True}`). This is the rule as designed (an expected message that its recipient neither complained about nor presents puts the recipient in `silent`), and the excluded party is late, so the bound holds. It does mean an abort can cost the adversary nothing but one of the late parties.

**F4. If late parties are not counted in `f`, the bound and the pair count both fail.** Lemma `late_not_counted` (`Abort_Blame.thy`): threshold 1, party 3 corrupt, party 2 honest and late. After party 2 is excluded as silent, `bounds[c] = 0` while the corrupt party is still a member; then one false complaint by party 3 about party 0 makes the pair-count rule exclude party 0, which is honest and in time. So `f` has to bound corrupt and late parties together, as the code lane states.

### 4.2 The model

| Isabelle (`Dispute.thy`, locale `dispute_rules`) | Rust at `2c69eea` (`protocol.rs` unless noted) |
|---|---|
| `valid m`, assumption `valid_parts` | `readable` (member, canonical, opens with its salt under the signed root) |
| `expects`, `parts`, `relayed` | `Plan::expects`, `Plan::participants`, `Plan::relayed` |
| `posts C k p`, `malformed C k p`, `posted C k p` | `Chain::get`, a first post that is not canonical, `Chain::posted` |
| `roots C r p ∈ {NoRoot, SignedRoot, OtherPost}` | `Chain::posted` and `Chain::signed_root` for a point-to-point round |
| `complained C r a b` | `Plan::complained` |
| `rel C r a b = pick (relays C r a) r a b`, `ans … (answers C r a) …` | `Chain::carried` via `Chain::relay`, `Chain::answer` |
| `wrongly C ms r a b`, `chan`, `chan_wrong` | `Chain::carried_wrongly` |
| `reading C ms p r a` | `inbox_map` |
| `rev`, `seed_of`, `inb` (no outbox) | `DisputeReveal { seed, inbox }` |
| `rinbox`, `expected` | inbox reconstruction and `replay` in `resolve_dispute` |
| `coin_fault P p = Some k`, `coin_wrong`, `coin_missing` | `public_coin`, `packed::coin_among`, `CoinFault::file` (k is the round whose post failed) |
| `unanswered`, `answered_wrongly` | `Net::settle` |
| `wrong_reveal`, `no_reveal` | `resolve_dispute`: a post in the dispute round that is not a reveal; no post there |
| `double_in` | two different readable messages for one slot in a recipient's inbox |
| `replay_differs` | direct slot: the recipient's copy differs. Chain slot: the carried message differs, or none and `carried_wrongly` |
| `not_carried` | chain slot: none carried and not `carried_wrongly` |
| `withheld_copy` | direct slot, expected, the recipient has a reveal and presents no copy |
| `post_differs`, `post_missing` | a chain post of the replay: different and `posted`; not `posted` |
| `blamed = wrong_reveal ∨ double_in ∨ replay_differs ∨ post_differs` | `DisputeResult::blamed` |
| `omitted = no_reveal ∨ not_carried ∨ withheld_copy ∨ post_missing`, `silent = omitted ∧ ¬ blamed` | `DisputeResult::silent` after `settled` |
| `odd_pair`, `cpair` | the not-expected pair branch; `Plan::complaint_pairs` |

| Isabelle (`Abort_Blame.thy`) | Rust |
|---|---|
| `abort_fires`, `abort_blamed`, `abort_silent`, `abort_excluded`, `abort_pairs` for `ACoin`, `AUnanswered r`, `ACheck` | `run_session` abort arms, `excluded_from_the_chain`, `DisputeResult::excluded`, `settled` |
| records `report` (`excl`, `slsh`, `absn`, `prs`), `outcome` (`oblamed`, `osilent`, `opairs`) | lib.rs `RunReport` / `FaultRecord`; `DisputeResult` |
| `gone com X c`, `bound com f X c`, `remaining com f X` | lib.rs:452 `bounds[c] = f[c] − gone`; lib.rs:440 closure `remaining` |
| `partners`, `after_abort`, `run` | lib.rs `run_with_elimination`, `Aborted` arm (pair count at lib.rs:491) |

| Isabelle (`Replay_Read.thy`, locale `reading`, on post lists) | Rust |
|---|---|
| `readable` (now with `member`), `cpost`, `cget`, `cposted`, `rooted` | `readable`, `Chain::get`, `Chain::posted`, `Chain::signed_root` |
| `ccarried`, `crelay`, `canswer`, `cwrongly` | `Chain::carried`, `relay`, `answer`, `carried_wrongly` |
| `cnamed`, `complained`, `missing`, `held`, `inbox` | `Plan::complained`, `Party::complaints`, `inbox_map` |
| `party_run cl ms events` with `Recv m`, `Close r` | `Party::receive` with `closed`, `Party::complaints` |

**Honest behaviour**, three predicates:
- `honest_late C V p s held`, an honest party that may be late. p is a participant; every valid message from p is one its program sent (unforgeable signature, binding root); a public post of p that is on the chain is its program's and well formed; its post of a point-to-point round, if any, is its signed root; what it posts as a relay is a message it committed to; its dispute post, if any, is its reveal with its seed, and its inbox is, for every round r, `held r` followed by messages of other rounds. Nothing says a post of p is on the chain. `V` is the chain as p saw it.
- `honest_live C p s held`, in time: `honest_late C C p s held`, and what is due is there: it complained about exactly the expected direct senders of which `held r` has no valid copy, it relayed, it answered every counted complaint with a valid copy, every public post of its program is on the chain.
- `honest_run` adds the dispute reveal.

**Does the Rust make a late party stop posting?** No. At `9838691` that was only the stated model: `Party` has no state by which it stops. At `2c69eea` the doc sentence is replaced by the two rules of F1 and F2. So a late party is modelled as going on: whatever of its later posts reaches the chain is there.

### 4.3 Statements

All proved unless marked.

**(b) An honest party in time is in neither set, in every abort.**
```
theorem honest_never_blamed:  "honest_view C p ⟹ ¬ blamed C p"
theorem honest_never_silent:  "honest_view C p ⟹ ¬ omitted C p"   and   "… ⟹ ¬ silent C p"
theorem honest_answers:       "honest_live_view C p ⟹ ¬ unanswered C r p"
theorem honest_opens_coins:   "honest_live_view C p ⟹ ¬ coin_wrong C p"   and   "… ⟹ ¬ coin_missing C p"
theorem (in dispute) abort_names_faulty:   -- second conclusion
  "⟦abort_fires w C; ⋀p. p ∈ H ⟹ honest_live_view C p; w = ACheck ⟹ (⋀p. p ∈ H ⟹ honest_view C p)⟧
   ⟹ abort_excluded w C ∩ H = {}"
```
Whatever the others post, sign, present and complain about. No delivery of point-to-point messages is assumed. Assumes: the locale assumptions on programs (below) and the clauses of `honest_live`. One clause deserves a flag, as in the previous report: "it answered every counted complaint with a valid copy" presumes the honest program sends every expected message. I checked this for the unpacked program; for packed `MulSend(l)` it holds in a session that got past `Coin(l)`.

**(c) `blamed ⊆ corrupt`, late honest parties included.**
```
theorem late_never_blamed:
  "⟦honest_late C V p s held; view_current C V p⟧ ⟹ ¬ blamed C p"
theorem late_not_wrong_from_chain:
  "honest_late C V p s held ⟹ ¬ coin_wrong C p"   and   "… ⟹ ¬ answered_wrongly C r p"
theorem (in dispute) abort_blames_corrupt:
  "⟦⋀p. p ∈ Hl ⟹ late_live_view C p; w = ACheck ⟹ (⋀p. p ∈ Hl ⟹ late_view C p)⟧
   ⟹ abort_blamed w C ∩ Hl = {}"
```
For the coin and unanswered aborts nothing is asked of a late party beyond `honest_late`. For the dispute it must have read the chain as it is (`view_current`, inside `late_view`): see F2, and `stale_view_blames_honest` shows it cannot be dropped. The carrying lemma is `read_is_rinbox_late`: the resolver reconstructs what the party read on every slot, whether or not its complaint is on the chain.

**(d) Every abort names somebody; only faulty parties; the run.**
```
theorem (in dispute) failed_check_names_someone: "check_fails (posts C) ⟹ ∃p. blamed C p ∨ silent C p"
theorem (in dispute) abort_names_faulty:   -- first conclusion:  abort_excluded w C ≠ {}
lemma   abort_sets_disjoint:       "abort_blamed w C ∩ abort_silent w C = {}"
theorem abort_blames_participants: "abort_excluded w C ⊆ parts"
theorem complaint_has_corrupt_end:   -- unchanged statement; H is now "honest and in time"
theorem abort_pairs_have_corrupt, abort_spares_honest   -- as before, for abort_excluded
```
**Conditional part, not hidden:** for `ACheck`, `abort_excluded ≠ {}` rests on the locale hypothesis `complete` of `dispute` ("if every participant's messages and posts are its program's on some seed and on an inbox that contains what the other programs sent it, the check passes"), through `failed_check_names_someone`. It is still a hypothesis; discharging it needs the programs as functions, as said in the previous report. The coin and unanswered cases are unconditional. `complaint_has_corrupt_end` uses delivery between parties that are in time (its second hypothesis), and nothing else does.

The run, per committee (`com p` the committee of p, `f c` its threshold, `faulty_bound com f H`: at most `f c` members of c are outside H):
```
lemma bound_is_sound:
  "⟦faulty_bound com f H; X ⊆ - H⟧ ⟹ card {p ∈ - H - X. com p = c} ≤ bound com f X c"   and   "… ⟹ gone com X c ≤ f c"
lemma honest_partners_bound:
  "⟦faulty_bound com f H; X ⊆ - H; ∀(a, b) ∈ R. a ∉ H ∨ b ∉ H; p ∈ H⟧ ⟹ card (partners R X p) ≤ remaining com f X"
theorem run_bound:
  "⟦faulty_bound com f H; H ⊆ Hl; run_inv H Hl st; ok_run H Hl com f st as⟧
   ⟹ run_inv H Hl (run com f st as) ∧ excl_aborts as + card (excl st) ≤ card (- H)"
corollary at_most_f_aborts_with_exclusion:
  "excl_aborts as + card (excl st) ≤ (∑c∈UNIV. f c)"      "excl (run com f st as) ∩ H = {}"
  "slsh (run com f st as) ∩ Hl = {}"                       "gone com (excl (run com f st as)) c ≤ f c"
corollary attempt_budget: "… length (filter (λa. oblamed a ∪ osilent a = {}) as) ≤ k ⟹ length as ≤ (∑c∈UNIV. f c) + k"
```
With at most `f c` faulty members per committee: at most `total_f` sessions abort with exclusion; no honest party in time is ever excluded, the pair-count rule with the code's bound included; no honest party is ever slashed; the bound handed to the next plan covers the faulty members that remain; the driver never returns `TooManyFaults` for a committee. The start state is any record that satisfies the invariant, so the bound is one for the life of a `FaultStore` record. Two limits. `ok_run` states of each aborted session what the session theorems conclude (nobody blamed in Hl, nobody named in H, named parties not excluded before, pairs with a member outside H); it is a hypothesis of the run theorem, not derived inside Isabelle from a model of consecutive sessions. And a party slashed in an output phase is added to the record by the driver; that it is corrupt is another lane's statement.

**Why the bound is lowered for silent parties too.** Proved here: under the assumption each excluded party is one of the `f c` (`bound_is_sound`). Cited, not proved here: the square check opens degree `2·degree` among the members and needs `2·degree + 1` honest ones; `Plan::new` now asserts `members − corrupt_bound ≥ 2·degree + 1` (protocol.rs:547), which with n = 3f + 1, one member gone and the bound left at f would fail. **If late parties are not counted in f:** F4.

**(e) Instances** (each is a lemma):
- `dispute_rules` / `dispute`, a party deviates and the session aborts: `toy_run` (blamed by its replay), `junk_answer_run` (wrong answer), `coin_run` (reveal does not open); as aborts in `toy_aborts`.
- same locales, a party is only late, silent and not blamed: `late_run` (check post missing), `late_complaint_run` (complaint missing), `silent_run` (answer missing), `coin_late_run` (commitment missing); as aborts in `toy_late_aborts`.
- the run: `toy_run_of_aborts` (corrupt party blamed, excluded and slashed), `late_run_of_aborts` (late party silent, excluded, absent, not slashed), `toy_pair_count`, `late_not_counted`.
- `reading`: `toy_wrong_answer_example` (an unreadable answer is `cwrongly`), `toy_no_answer_example` (no answer is not), `toy_late_example` (a message that arrives after the round is closed is not stored and not read), beside the two older examples.

**Reading rule on post lists (`Replay_Read.thy`), new:** `closed_round_kept` (after `Close r`, whatever follows, the party holds what it held plus messages of other rounds), `closed_reading_stable`, `closed_round_read` (so the rule reads the same from the later inbox, with no hypothesis about the complaint), `no_post_is_omission`, `honest_relay_not_wrong`, `inbox_member`. `Dispute.thy` and `Replay_Read.thy` are still two theories with the same rule written twice, not linked by an interpretation.

**Locale assumptions on programs** (`dispute_rules`): `valid_parts`, `sends_expected`, `reads_expected`, `expects_parts`, and for coins `coin_posts` (a program posts in both rounds of a coin on every input) and `coin_sound` (a coin fault with a readable post in its round means some post of the party is not its program's, on any seed). The last two replace `coin_ok`; I checked them against `public_coin`, `packed::coin_among`, `Party::commit`/`reveal` and the packed `Commit`/`Coin(i)` arms by reading, they are not proved from a model of those functions.

**Not covered:** the order of rounds (the model's sets are per abort reason, the code takes the first that fires); that a program's round-k output reads only earlier posts (stated in the theory text); the output phase, `benched`, `OutputUndecodable`; the probability of too few rows.

### 4.4 Names

Kept with the same meaning: `no_pair_from_a_replay`, `honest_never_blamed`, `honest_answers`, `honest_opens_coins` (now two conclusions), `read_is_rinbox`, `did_expected`, `no_complaint_about_a_delivered_message`, `complaint_has_corrupt_end`, `pair_has_corrupt`, `many_pairs_corrupt`, `blamed_is_participant` (no hypothesis now, five conclusions), `failed_check_names_someone` (conclusion `blamed ∨ silent`), `abort_pairs_have_corrupt`, `abort_spares_honest`, `abort_blames_participants`, `honest_partners_bound`, `after_abort_inv`, `after_abort_excludes`, `run_bound`, `attempt_budget`, `toy_run`, `silent_run`, `toy_run_of_aborts`, `toy_pair_count`, and every theorem of `Replay_Read.thy`.

Renamed: `abort_names_corrupt` → `abort_names_faulty` (it names a corrupt or late party; `abort_blames_corrupt` is the new statement about `blamed`); `at_most_f_aborts_with_blame` → `at_most_f_aborts_with_exclusion`; `blame_aborts` → `excl_aborts`; `abort_blame` → `abort_blamed`, `abort_silent`, `abort_excluded`; `coin_blamed` → `coin_wrong`, `coin_missing`; `m_honest`, `m_corrupt` → `m_T`, `m_F` (both parties are honest in some instances).

Deleted: `double_out`, `copies_differ`, `sent`, `outb`, `sent_SomeD`, `sent_presented`, `outb_parts` (the outbox is gone from `DisputeReveal`); `carried`, `carried_SomeD` (carried messages are now the first valid one of a list of relay posts, `chan_SomeD`); `late_complaint_blames_honest` (F1); assumption `coin_ok`.

### 4.5 Builds

Final files, `THREADS=3 …/mpcsync/bin/lane.sh L G4B build <Sess>`:
- `Coupling`: `Finished G4B_Coupling (0:00:45 elapsed time)`, log `L/logs/build-12.log`.
- `Adaptive`: `Finished G4B_Adaptive (0:00:37 elapsed time)`, log `L/logs/build-9.log` (`Replay_Read.thy` unchanged since; build 13 found it up to date, rc 0, `L/logs/build-13.log`).
- `Active`: `Finished G4B_Active (0:00:48 elapsed time)`, log `L/logs/build-11.log`.

### 4.6 Commit, files, and the code lane's messages

**Commit modelled: `2c69eea`.** `git -C ~/dev/pqtr log --oneline -3 -- crates/pqtr-mpc` now shows `cc352b8` on top of it, and the working tree has further uncommitted edits. `cc352b8` leaves `resolve_dispute`, `carried_wrongly`, `Net::settle`, lib.rs and faults.rs unchanged. It changes two things in the model's range, not modelled: `Party::receive` now also drops a message that is not for this party, on a relayed link, of the wrong length (`Plan::body_len`), not readable when it arrives, or a third version for its slot; and a `Complain` post must be strictly increasing or `Chain::get` treats it as malformed (no complaint, but `posted`). The last clause of `honest_late` keeps its form under the first. The second needs a look at whether a malformed complaint post can matter to a rule (none reads `posted` for a complaint round at `2c69eea`).

**Files changed** (only these; nothing written outside L, no bus, no git):
- `L/work/coupling/Dispute.thy` (1639 lines)
- `L/work/coupling/Coupling_Audit.thy` (theorem list)
- `L/work/mpc_adaptive/Replay_Read.thy` (549 lines)
- `L/work/mpc_active/Abort_Blame.thy` (666 lines)

`lane.sh L G4B changed` lists exactly these four. Also in L: this report as `L/report-section.md`, and extracts of the Rust at the two commits in `L/src/` and `L/src2/`. Processes stopped: none.

**Where the code lane's messages and the Rust differ.**
1. "LANDED 9838691", stated model: "an honest party that misses a round stops posting in that session". Not in the Rust at `9838691` or later; `Party` cannot stop. Replaced in the doc at `b621674` by the two rules of F1 and F2, of which the first is code and the second is not enforced by `Party`.
2. b621674 note (1): "the inbox a party presents is the inbox it read, without the hypothesis that its complaint is on the chain". True in `run_session`; it depends on `complaints(r)` being called before any step reads round r, which `Party` does not enforce (F1).
3. Same note, protocol.rs header: "its posts are then its program's output on the inbox it presents, whenever they arrive". True only if the party also read the chain as final (F2). The header says so in the same sentence; the claim "is never blamed" in the doc of `resolve_dispute` (around protocol.rs:1648) gives only the inbox reason.
4. "Every abort (except InsufficientRows) has blamed+silent nonempty": for the coin and unanswered aborts by construction; for the failed check under `complete`, which neither the code nor these theories prove.
5. Item D: the bound is lowered for parties excluded by the pair-count rule as well, not only for blamed and silent ones (they are in `report.excluded`). The message does not say; the model follows the Rust.

### 4.7 History inside this lane

A first pass modelled the rules of `f98527c` (complaint and answer rounds, one blamed set, the outbox in the reveal) and proved the same four properties for them; it produced the late-complaint finding that `b621674` closed. That model is replaced by the one above, as the code replaced those rules. The design document `docs/mpc-blame-by-reveal.md` (blame without seeds) was not built by the code lane (steps 1 and 2 are dropped; the seed stays in the reveal), so its obligations §5.4 items 5 and 6 are met in this form: item 5 by `read_is_rinbox_late` and `abort_names_faulty` for the seed replay; item 6 (κ ≤ f) by `at_most_f_aborts_with_exclusion`, which is not wired into `Attempts.thy`, where κ is still a parameter.
## Gap 5. Deviating parties: what the checks as coded catch

Fork `mpc-proof-sync-g5`, 22 December 2026, 02:25–03:00. Code read: `~/dev/pqtr` at `f98527c`, unpacked mode,
`crates/pqtr-mpc/src/protocol.rs` and `lib.rs`. Theories changed: `mpc_active/Degree_Check.thy`,
`mpc_active/Active_Checks.thy`, `mpc_active/Core_Active.thy` (synced to the workshop tree, not committed).

### 5.0 Finding (protocol, conditional): the square check needs 2f + 1 honest MEMBERS

- **Statement.** `check_values` (`protocol.rs`) accepts the square check iff all members' values lie on one polynomial
  of degree 2f with value 0 at 0. The corrupt members post after they have read the challenge and the honest values
  (`Net::round`: the adversary acts last in `Round::Check`). If at most 2f members post honestly computed values,
  every vector of honest values extends to a passing one, so **every wrong square passes with probability 1**.
- **Proved** (`Degree_Check.thy`):
  ```
  theorem zero_check_blind:
    assumes "finite H" "inj_on pt H" "⋀i. i ∈ H ⟹ pt i ≠ 0" "card H ≤ k"
    shows "∃u∈deg_evals0 k pt. ∀i∈H. u i = v i"
  corollary zero_check_blind_on:  (same hypotheses)  "deg0_on k H pt = UNIV"
  lemma zero_check_blind_instance: "∃u∈deg_evals0 2 (λi. gf_points 4 ! i). ∀i∈{1, 2}. u i = v i"
  ```
  English: over any field, for at most k positions at distinct nonzero points and any values v there, some polynomial
  of degree ≤ k with value 0 at 0 takes those values. With k = 2f that polynomial gives the other members the values
  to post. The instance is n = 4, f = 1, two honest members at points 2 and 3.
- **When it happens.** Under the code's invariant (only corrupt parties are excluded, at most f corrupt) the members
  that post honestly are at least n − f ≥ 2f + 1 and the check is sound (5.2). The invariant fails when one honest
  validator is excluded at n = 3f + 1:
  - today: a validator that a round bound did not reach in the abortable phase (no coin reveal, unanswered complaint,
    no dispute reveal) is blamed and excluded by `run_with_elimination` (`lib.rs`); the pk report §9.9 item 1 lists
    this as an open decision, as a question of slashing only;
  - planned: `docs/mpc-blame-by-reveal.md` §4.1 item 2 excludes silent parties without lowering the corrupt bound.
    That keeps the extraction private and leaves the next session with 2f honest members.
- **Trace** (n = 4, f = 1): P3 silent and excluded; members P0, P1, P2; P0 corrupt and collector of row m. P0 announces
  y = g²·x² for a g of its choice. In `Round::Check` it reads P1's and P2's square values, takes the q of degree 2
  with q(0) = 0 through them, posts q(1). `check_values` returns `Ok`. P1 and P2 then compute the bit share as
  (x·u′ + 1)/2 with u′ = ±1/(g·c): an affine image of the bit that P0 chose.
- **Gain.** In every row a corrupt collector owns (a 1/members share of the rows each), s and e leave the CBD range by
  an amount the adversary chooses; `ek` is published and accepted; `KeyValid` fails only at release. The slot's key
  can never be released and nobody is blamed at key generation. Not run against the Rust: no test exists for it.
- **Change that closes it.** A session must not start unless
  `members − (f − excluded with slashable evidence) ≥ 2·degree + 1`; `Plan::new` should assert that in place of
  `2·degree + 1 ≤ members`. A party excluded for silence counts as possibly honest in this bound. At n = 3f + 1 this
  means: wait for a silent party, or do not exclude it.
- **Sent** to `mpc-caveats` and `mpc-proof-sync` on the bus at 02:37 (`send#18559` is the copy to the parent).
  **No answer: `mpc-caveats` had announced at 02:23 that its lane stops.** The finding has reached no code lane.

No other class of deviation was found that the unpacked checks miss.

### 5.1 The code's three check values and the theories' names

| Code (`Party::check`, `check_values`) | Tested | Theory name |
|---|---|---|
| type-0 value: 13 rows as blind + combination of all other extracted rows (bit candidates, then 34 rows of r per key) | degree f | C1 |
| type-1 value: 13 rows as blind + combination of 13 further rows (the blind of the square check) | degree 2f, 0 at 0 | none. `Full_State`'s C2 checks dealt masks O of the square messages; the code has no such masks (pair streams), and this value tests blinds only |
| square value: second type-1 blind + combination of (share² − announced square) over the bit candidates | degree 2f, 0 at 0 | C3 |

The type-1 value is not needed for any statement below: `c3_wrong_square_caught` holds for every blind, including one
the corrupt dealers chose. It serves blame (a bad blind makes an honest run fail).

### 5.2 The checks on the honest positions (`Degree_Check.thy`, new section; generic in field, row index and positions)

`deg_on k H pt` = vectors that agree on the set H with a polynomial of degree ≤ k; `deg0_on` adds value 0 at 0.

| Statement | English | Code |
|---|---|---|
| `posts_pass_only_if_honest_pass`, `…0`: `u ∈ deg_evals k pt ⟹ (⋀i. i ∈ H ⟹ u i = v i) ⟹ v ∈ deg_on k H pt` | Rushing in the check round (class 3): if the whole posted vector passes, the honestly computed values pass. A corrupt post can make a check fail, never pass. | `check_values`, `ext_degree_and_value` |
| `c1_error_caught`: rows `X b` and blind `B c` of degree ≤ k, any errors `err b i`, `eb i c` on the honest values; `err b0 ∉ deg_on k H pt` ⟹ `measure … {γ. ∀c. (λi. poly (B c) (pt i) + eb i c + (∑b. γ c b * (poly (X b) (pt i) + err b i))) ∈ deg_on k H pt} ≤ 1 / CARD('f) ^ CARD('k)` | Class 1: if what corrupt dealers added to the honest parties' shares of one row is not on a polynomial of degree f, the type-0 check passes with probability ≤ 3329⁻¹³. The row index is any finite type, so rows of r are covered. | `Party::deal`, `receive_deals`, type-0 value |
| `c3_wrong_square_caught`: `finite H`, `inj_on pt H`, `2 * k < card H`, rows of degree ≤ k, `y b0 ≠ poly (X b0) 0 * poly (X b0) 0`, any `bl` ⟹ `measure … {γ. ∀c. (λi. bl i c + (∑b. γ c b * (poly (X b) (pt i) * poly (X b) (pt i) − y b))) ∈ deg0_on (2 * k) H pt} ≤ 1 / CARD('f) ^ CARD('k)` | Class 2: with more than 2f honest members and rows of degree f, one wrong announced square makes the square check pass with probability ≤ 3329⁻¹³, for every blind. | `squares`, `announce`, square value |
| `square_row_iff`, `const_deg0_on`, `poly_eq_on` | A row's square term is in the tested space iff the announced square is the square of the shared value (needs > 2k honest positions). | |
| `zero_check_blind` (5.0) | With ≤ 2f honest members the square check tests nothing. | |

All proved. Existing `deg_evals`, `degree_check_sound`, `degree_zero_check_sound` are kept.

### 5.3 The dichotomy for the core session (`Core_Active.thy`; locale `core_active`, theorem names kept)

- **Deviation** = four error objects on the honest positions `HS = {..<n} − A0`: `rerr δ j b` (added to party j's
  share of row b; any vector), `berr`, `qerr` (the same for the two blinds), `yerr δ b` (added to the announced
  square). The rule `Δ` sees the shares `A0` received and the public squares, not the challenges.
- **New assumption** `honest_quorum: 2 * d + card A0 < n` (5.0 shows it is needed).
- `avalid δ ⟷ rows_ok δ ∧ (∀k. (λj. berr δ j k) ∈ deg_on d HS ptf) ∧ yerr δ = (λ_. 0) ∧ (∀k. (λj. qerr δ j k) ∈ deg0_on (2 * d) HS ptf)`,
  with `rows_ok δ ⟷ (∀b. (λj. rerr δ j b) ∈ deg_on d HS ptf)`.
- `apass` = both checks on the errors and honest positions. `c1_posts_pass_iff` and `c3_posts_pass_iff` prove that
  this is the test on the values the honest parties post (honest sharing plus error; for C3 with the announced
  square = secret² + `yerr`).
- **Discharged** (sublocale `ac: active_checks`): every `δ` with `¬ avalid δ` passes with probability
  ≤ `1 / 3329 ^ CARD('kk)` over the two challenges, for every tape: off-degree row by C1, wrong square by C3, a bad
  blind with certainty. One error term per attempt, not one per check.
- `core_active_secure` (statement unchanged): advantage ≤ M · IND-CCA + 2 · M · (κ + 1) / 3329^K.

What a valid deviation leaves (all proved):

```
theorem valid_honest_share:
  assumes "rows_ok δ" "length (snd h) = d" "j ∈ HS"
  shows "xsh (ash δ h) j = (λb. gsh δ h j b + rerr δ j b)"
theorem valid_deviating_share:   (j ∈ A0)  "xsh (ash δ h) j = (λb. xsh h j b + poly (rint δ b) (ptf j))"
theorem deviating_parties_receive: "j ∈ A0 ⟹ gsh δ h j = xsh h j"
theorem valid_secret: "x0 (fst (ash δ h)) = x0 (fst h)" "sqs (fst (ash δ h)) = sqs (fst h)"
lemma gpol: … "poly (gpol δ h b) 0 = x0 (fst h) b − poly (rint δ b) 0"  "gsh δ h j b = poly (gpol δ h b) (ptf j)"
lemma selected_secret_law: "map_spmf (λx. x − s) (spmf_of_set gf_units) = spmf_of_set {x. x + s ≠ 0}"
theorem following_is_valid: "avalid dev0"      theorem following_changes_nothing: … "xsh (ash dev0 h) j = xsh h j"
```

English: an honest party ends with its share of the honest part of the row plus the error it was given, and that is
its share in an honest run on the tape `ash δ h`. So an error changes an honest value in the model (audit-4 P2-6).

**Secret shifts are valid, not excluded.** The error polynomial `rint δ b` may have any value s at 0. The core
session holds the selected rows (uniform nonzero secrets). A row to which dealers add secret s is selected iff
(honest part) + s ≠ 0, so the honest part g has a secret uniform on the field without −s (`selected_secret_law`). The
model's tape is h = g + s·LA, with LA the polynomial of degree |A0| that is 1 at 0 and 0 on the points of `A0`: h has
a uniform nonzero secret and `A0` holds the same shares of h and g. The row after the deviation is
h + (`rint` − s·LA), a translation by a sharing of zero, which is what `ash` does.
**Not proved:** that the selected rows of a session have this law. That is `Row_Select`, composed with the core
session nowhere.

**Class 4.** `A0` is fixed. A party of `A0` may follow the protocol for as long as the rule says
(`following_is_valid`, `following_changes_nothing`), so "deviates from some round on" is covered for parties named
in advance, whose state the adversary holds from the start. **Not covered:** a deviating set chosen during the
session. It needs an attempts game with stages inside an attempt; the rule's input would then have to be the view of
the set corrupted so far, and `pre_open_ok` is stated per fixed set. A party corrupted after the challenge can make a
check fail (σ's abort) and can post a wrong share of t̂, which `decode_open` corrects; the model's opening is the
honest one.

### 5.4 `active_checks` (`Active_Checks.thy`)

- Three new parameters `dkp`, `dssh`, `dopn`: what an attempt hands on if it passes with an error. Nothing is assumed
  on them and `active_secure`'s right-hand side does not mention them (audit-4-astra P1-3). In `core_active` they are
  computed from the deviated values: `Ls (dbsh δ h j)`, with `dbsh` the bit share from share + `rerr` and
  squares + `yerr`; the key is the tape's (no key is defined by inconsistent shares).
- **Unchanged, stated in the theory text:** one rule `Δ` for every attempt of every slot (audit-4 P2-7 i); a failed
  verdict does not start the next attempt by itself, σ aborts it (P2-7 ii). Neither was formalized.

### 5.5 Instance

`toy_active`: 7 parties, degree 2, `A0 = {0}` (one corruption left for σ), three slots, three attempts, challenges
in F². `toy_rule`: party 0 adds the sharing 1 + X·(its own share of the second row) to both rows (a secret shift of 1
and a change of every honest share), and adds 1 to every announced square if the first public square is 1.
`toy_rule_rows: toy_active.rows_ok (toy_rule w)`; `toy_rule_valid: toy_active.avalid (toy_rule w) ⟷ snd w False ≠ 1`.
An attempt is valid unless the first square is 1 (2 of 3,328 secrets; this count is read off, not proved), which
answers audit-4-astra P2-3.

### 5.6 Build

```
THREADS=3 <scratch>/mpcsync/bin/lane.sh <scratch>/mpcsync-g5 G5 build E2E
Finished G5_Active (0:00:51 elapsed time)    Finished G5_E2E (0:01:17 elapsed time)    rc=0
log: <scratch>/mpcsync-g5/logs/build-6.log
```
`<scratch>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`.
Built against the tree as of 02:25, before the parent's change to `core_session`. `G5_Coupling` was not built (no
coupling theory changed).

### 5.8 Not done

- Views of `Full_State` under deviation (the instance's view is the core view plus challenges).
- A deviating set that grows; a rule that depends on the attempt, the slot or earlier attempts.
- Forced retry after a failed verdict as a move of the game.
- The map from the code's messages to the four error vectors (`Adversary::act` to `rerr`, `berr`, `yerr`, `qerr`).
- After an abort the code runs the next attempt among fewer members with a lower corrupt bound; the model's attempts
  are identical.
- Packed mode.

Processes stopped: none. Heaps `G5_Threshold`, `G5_Adaptive`, `G5_Active`, `G5_E2E` are in the shared Mac heap
store and can go.

### 5.9 After the fork (parent)

- **The finding of §5.0 is answered in the code.** Commit `9838691` lowers the corrupt bound for silent (late) exclusions as well as blamed ones, giving this as its reason, and `2c69eea` makes `Plan::new` assert `n - com.corrupt_bound >= 2 * degree + 1` ("the square check needs 2 * degree + 1 honest members", mutant M36). With the bound counting corrupt and late members together, the hypothesis `honest_quorum: 2 * d + card A0 < n` of `core_active` is what the planner now enforces. What the model's `A0` does not contain is a late member that posts nothing: the theorems here are for members that post.
- **Merged onto the session with r** (gap 2). `Core_Active.thy` now instantiates `attempt_keygen`, `leak_ext` and `active_checks` with the session that holds the sharing of r (`smuz`, `cviewz`, `ckpz`, `csshz`, `copnz`, `ctrz`); the deviation acts on the bit candidates (`ashz δ h = (ash δ (fst h), snd h)`), and an attempt that passes with an error hands on `vjoin (Ls (dbsh …), share of r)`. No theorem statement changed; `core_active_secure` and `core_exact_is_ideal` are about the session with r. Build: `Finished CA_Active (0:00:46)`, `<scratch>/mpcsync-ca/logs/build-1.log`, and in the integrated builds below.
- **Rows of r under the first check** (`Degree_Check.thy`, new, proved):
  ```
  corollary c1_error_caught_r_rows:
    assumes "⋀b. degree (X b) ≤ k" "⋀w. degree (R w) ≤ k" "⋀c. degree (B c) ≤ k" "rerr w0 ∉ deg_on k H pt"
    shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'b + 'w ⇒ 'f) set)))
             {γ. ∀c. (λi. poly (B c) (pt i) + eb i c + (∑b∈UNIV. γ c b * (poly (case_sum X R b) (pt i) + case_sum xerr rerr b i))) ∈ deg_on k H pt}
           ≤ 1 / real (CARD('f) ^ CARD('k))"
  ```
  In English: with the bit candidates X and the rows R of r under one blind and one challenge vector, as `Party::check` has them, shares of a row of r given to honest members off the degree pass the first check with probability at most 3329^-13, whatever else is wrong. Nothing else tests r, and an on-degree change of a row of r is an input choice (r stays uniform by `dealt_secrets_uniform`, gap 1.4). **Not done:** `core_active`'s deviation type has no component for the rows of r, so `core_active_secure` covers deviations on the bit candidates only; the statement above is the check-level fact, not yet part of the game.
## Gap 6. The packed protocol's obligation (`pre_open_static`, chunk form, commitment as a programmed oracle)

Fork `mpc-proof-sync-g6`, 22 December 2026, 02:55. Code read: `crates/pqtr-mpc/src/packed.rs` at `f98527c`.

**Not closed.** `pre_open_static` for the packed session is not stated as an instance and not proved. What is proved: the random-oracle step for the opening commitment with the error as an explicit event (not yet as a number), the sharing algebra for several slot points, and the pool lemma for sessions that yield several keys. What blocks the rest is listed per round in §6.4.

### 6.0 Status

| Part | Result |
|---|---|
| 1. Interface in chunk form | `chunk_pool_static` proved (the pool for a fixed corrupted set). The session-level theorem is **not** proved: the simulator of `Adaptive_Sim` reads session i for slot i. No new locale was added. |
| 1. Where the error term goes | Finding: it cannot go into `pre_open_static`. See §6.1. |
| 2. Commitment as a programmed oracle | `commit_program_step` proved, with adaptive opening (a party corrupted between `Commit` and the opening). The error is `commit_hit + (1 − weight)`. **The bound `commit_hit ≤ q / 3329^22` is not proved.** |
| 3. Algebra for packed shapes | `pev_inj`, `pev_uniform`, `packed_slots_shares_uniform`, `packed_fixed`, `rerand_uniform` proved. The linked three-component storage triple is not. |
| 4. The packed session as an instance | Not done. Blockers by round in §6.4. |

### 6.1 Part 1: the interface

`mpc_adaptive/Adaptive_Core.thy` (appended, outside the locale):

```
lemma chunk_pool_static:
  assumes "map_spmf real p = map_spmf ideal q"
  shows "map_spmf (λzs. (map (λz. fst (real z)) zs, map (λz. fst (snd (real z))) zs,
                        map_of (zip slots (concat (map (λz. snd (snd (real z))) zs))))) (iid k p)
       = map_spmf (λws. (map (λw. fst (ideal w)) ws, map (λw. fst (snd (ideal w))) ws,
                        map_of (zip slots (concat (map (λw. snd (snd (ideal w))) ws))))) (iid k q)"
```

In English: if what one session gives (the view of a fixed set, its opening, its list of table entries, one per key) has the same law as what the simulation gives, then so do the lists of views and openings of k independent sessions together with the key table over the slots, in which every session fills the entries of its own ℓ slots. This is `pool_static` for sessions of several keys. Code: `Params::generate_keys_in` (`lib.rs`), which returns all keys of a session, and `Packed::keys_t_hat`.

**Not proved: the form of `real_is_ideal` for such sessions.** `Adaptive_Sim.thy` defines the simulator by slot position (`pv`, `os`, `simf`, lemma `by_index`, then `real_is_ideal`), and `Attempts.thy` does the same (`sview`, `spost`, `spost'`). For ℓ keys per session these have to read session `i div ℓ`. That is a change to those definitions and to the proofs of `exec_sim2`, `by_index`, `real_is_ideal`, `attempts_real_is_ideal`; it needs no new idea and no second simulator, and it was not started. I found no way to get it by instantiating the existing locale: with a chunk as one slot the release game would release and challenge ℓ keys at once, which is a different game.

**The error term does not belong in `pre_open_static`.** The brief asked for the obligation "with an error term ε". `pool_static` lifts a statement about a fixed set C to adaptive corruption only because it is an equality (the views of nested sets are functions of one sample). A statistical distance ε for each fixed C does not lift that way: the adversary chooses C adaptively and the naive bound is ε times the number of sets. The step with an error has to be a hop of the whole game, with the adversary and its corruptions inside it. `commit_program_step` is stated that way (any adversary, any rest of the game). The order is: real game → game with programmed commitment strings (error: the flag) → exact `pre_open_static` for the session whose posted strings are independent of the committed values. `leak_ext` is an exact view extension and has no error term; in the programmed game the commitment strings are independent draws and fit it as it is.

### 6.2 Part 2: the commitment (`mpc_active/Commit_Program.thy`, new, 393 lines)

Model. A point is a hash input; `pts` lists one point per party (the party index is part of the input, so they are distinct); `cs` are the posted strings. The adversary is one `gpv` with three kinds of query: to the rest of the game (`Q`, any oracle with a state), a hash query, and "open the commitment of party j", which returns `pts ! j`. Opening is one query kind for both a corruption before the opening and the opening itself.
- `creal`: the hash table holds `pts ! j ↦ cs ! j` for every party from the start.
- `cprog`: the table starts empty and the entry of party j is written when j is opened. A hash query at the point of a party that is not open is answered with a fresh value and sets a flag.

```
locale commit_program = fixes zgen Q ini assumes "(pts, s0) ∈ set_spmf ini ⟹ distinct pts"

commit_real 𝒜 = ini ⤜ (λ(pts, s0). iid (length pts) zgen ⤜ (λcs.
    map_spmf fst (exec_gpv (creal zgen Q pts) (𝒜 cs) (map_of (zip pts cs), s0, {}))))
commit_prog 𝒜 = ini ⤜ (λ(pts, s0). iid (length pts) zgen ⤜ (λcs.
    map_spmf (λ(b, t). (b, cbad t)) (exec_gpv (cprog zgen Q pts cs) (𝒜 cs) (Map.empty, s0, {}, False))))
commit_hit 𝒜 = measure (measure_spmf (commit_prog 𝒜)) {x. snd x}

theorem commit_program_step:
  "¦spmf (commit_real 𝒜) True − spmf (map_spmf fst (commit_prog 𝒜)) True¦
   ≤ commit_hit 𝒜 + (1 − weight_spmf (commit_prog 𝒜))"

lemma cq_fresh: "distinct xs ⟹ set xs ∩ dom T = {}
   ⟹ cq zgen xs T = map_spmf (λys. (ys, T ++ map_of (zip xs ys))) (iid (length xs) zgen)"
lemma commit_real_q: "commit_real_q 𝒜 = commit_real 𝒜"
```

In English. For every adversary and every rest of the game: the probability of output True when the posted strings are the oracle's values at the committed points differs from that when the strings are independent draws and the oracle is programmed at a point when that point is shown, by at most the probability that the adversary hashes a point before it is shown, plus the probability that the programmed game does not end. Nothing is assumed about the adversary. `commit_real_q` says the real game is the one in which the parties make their commitments by hash queries, one after the other, on a table that starts empty. The proof is one use of `exec_gpv_flag` (`Random_Function.thy`) with the state map "add the entries of the parties that are not open".

Code: `packed::opening_commitment` (`sha3_256` over tag, session, party, body), `opening_body` (salt, blind share, shares of t̂), the `Round::Commit` arm of `packed::step`, `Kept::opening`. The same statement covers `coin_commitment`, whose point holds the 32-byte coin.

Instance: `toy_commit` (two parties, points 0 and 1, strings fair bits, a rest of the game that answers nothing).

**Not proved: `commit_hit 𝒜 ≤ q / 3329^22`** for an adversary with q hash queries, when a point holds a uniform salt of 22 field elements that the rest of the game uses only in the answer to "open j". What it needs: a second hop in which the salt of party j is drawn at "open j" instead of in `ini`, and the flag is replaced by "the point is already in the table when it is written". In that game the count is immediate (the salt is independent of the table: at most `card (dom T)` of `3329^22` values hit, and distinct party indices make the union over parties cost nothing, so the bound is q and not q times the number of parties). The two games do not correspond state by state, so this is a resampling argument and not another use of `exec_gpv_flag`. Also not done: the bound on `card (dom T)` by the number of queries (`interaction_bounded_by`).

Classical adversary only. Against a quantum adversary the step is an adaptive reprogramming of the oracle; the theory text says so and nothing is proved.

### 6.3 Part 3: the algebra (`mpc_adaptive/Share_Through.thy`, section "Sharings with several slot points", appended)

`pev cs x` is the value at x of the polynomial with coefficient list `cs`, coordinate by coordinate; `pev (s # cs) x = shamir_eval s cs x` (`pev_shamir`).

```
lemma pev_inj:      "distinct qs ⟹ length qs = k ⟹ inj_on (λcs. map (pev cs) qs) {cs. length cs = k}"
lemma pev_uniform:  "distinct qs ⟹ length qs = k
   ⟹ map_spmf (λcs. map (pev cs) qs) (iid k (spmf_of_set UNIV)) = iid k (spmf_of_set UNIV)"
lemma packed_slots_shares_uniform: "distinct (bs @ as) ⟹
   map_spmf (λcs. (map (pev cs) bs, map (pev cs) as)) (iid (length bs + length as) (spmf_of_set UNIV))
   = pair_spmf (iid (length bs) (spmf_of_set UNIV)) (iid (length as) (spmf_of_set UNIV))"
lemma packed_fixed: "distinct (bs @ as) ⟹ length cs = length bs + length as ⟹ length cs' = length bs + length as
   ⟹ map (pev cs) bs = map (pev cs') bs ⟹ map (pev cs) as = map (pev cs') as ⟹ cs = cs'"
lemma rerand_uniform: "distinct as ⟹ (⋀a. a ∈ set as ⟹ z a ≠ 0) ⟹
   map_spmf (λrs. map (λa. λm. t0 a m + z a * pev rs a m) as) (iid (length as) (spmf_of_set UNIV))
   = iid (length as) (spmf_of_set UNIV)"
```

In English, with what each is for:
- `packed_slots_shares_uniform`, `packed_fixed`: for slot points `bs` and the points `as` of some parties, all distinct, a sharing with `length bs + length as` uniform coefficients has slot values and those parties' shares independent and uniform, and it is fixed by them. Stored block: `bs` the ℓ_s slots, `as` any f parties, degree f + ℓ_s − 1 (`Packed::new`, class `(all, ds, ell_s, 0)`; `Kept::stored`). Fresh sharing: ℓ slots and τ parties.
- `rerand_uniform`: a row plus Z·r, with r uniform of `length as` coefficients and Z nonzero at the points `as`, has uniform values at `as`, whatever the row is. With `packed_fixed` the opened row of t̂ is the uniform polynomial of degree D_c with its slot values, so a simulator can put it through the ideal key's slots and the run's shares at up to τ corrupted parties (`Round::Commit`: `t = e_hat + z[me] * ext[FTM]`; class `(all, dc − ell, 0, 0)`, which has D_c − ℓ + 1 coefficients). With z = 1 it is the row a storage king or a level king reads (`Round::TSend`, `Round::MulSend`).
- The premise in all of them is that slot points and party points are distinct, which `Packed::new` asserts (`alpha.iter().all(|a| !beta.contains(a))`).

Already in the tree and not repeated: the one-time pads of the check values (the fingerprint Φ_fp = blind + Σ η·t̂ on a blind of degree D_c; the tenth value φ_z = blind + Σ ζ·r on a blind of degree f) are `sadd_uniform`, `vadd_uniform`, `shamir_vadd`, `c1_shape` of `Full_State.thy`, which do not depend on the degree. The rows of r (family `FZ`) are plain sharings of degree f with the secret at 0, so `trsh_through` and the parent's lemma for a kept uniform sharing apply to them as they are; I wrote no second statement.

Not proved: the storage triple as one object. Its components are linked (`Comp::link`: ℓ_s rows at D_c, the same slot values at D, the ℓ columns at D_s), and the stored block is (king's column) − (dealt column). The law "the king's view, the reduced rows and the stored blocks are a fresh sharing of the same slot values" needs the three polynomials jointly; only the facts about one polynomial are here.

### 6.4 Part 4: what has no proved law, by round

1. **`Deal`, seeded dealing.** With `prf = true` (chosen whenever it is cheaper, `Packed::new`) a free member's shares are a SHAKE expansion of a 22-element stream seed (`Tape::stream`, `sends_seed`). Every lemma above assumes uniform coefficients. This needs a distinguishing term per pair of honest dealer and recipient; with `with_seeded_dealing(false)` it is exact.
2. **`Deal`, extraction.** That the `k = dealers − t` extracted objects of a family (`Family::vmat`) are uniform given the objects of t corrupt dealers is not in the tree for either protocol: `Core_Protocol` starts from the extracted sharing. `uniform_hom_image` is the tool; the Vandermonde rank fact is missing.
3. **`Square`, `Announce`, `Roots`.** The collector's 2D + 1 values of x² + Z·r follow from `rerand_uniform` and `packed_fixed`; not assembled. The public squares with dead slots refilled from spare rows (`Packed::announced`, `patches`, the `bit` closure in `Round::TSend`) have no proved law: `sq_bits` is for nonzero x, and `Row_Select` is the unpacked selection.
4. **`TSend`, `TReturn`.** The linked triple (§6.3, last paragraph).
5. **`Commit`.** `commit_program_step`; its flag bound (§6.2).
6. **`Coin(0)`, `MulSend(l)`, `MulReturn(l)`, `Coin(l)`, and the three values `ga[0]`, `gb[0]`, `gz` of `Check`.** The compression of the square check (`gs_advance`, `Level::fold`, the random pair in family `FX`). That the three opened values are uniform subject to A·B = C′ on the slots, independent of the rows, has no counterpart in the tree (the unpacked check opens one blinded combination). This is the largest missing piece.
7. **`Check`, storage values.** Φ_in, Φ_red, Φ_out share one blind tile across the linked components; same obstacle as 4.
8. **Signed round roots.** `Msg::leaf_bytes(session, round, from, to, body)` has no salt. The roots of honest-to-honest messages are in the view before the opening, the bodies are erased, and the kept shares a simulator shows later are not the ones under the roots. `commit_program_step` covers a hash whose input holds a hidden uniform value; a leaf has none. Change that would make it provable: a salt per leaf, drawn by the sender, sent with the message, erased with inbox and outbox. Sent to `mpc-caveats` (below).
9. **The salt and the seeds are a SHAKE expansion of the party seed** (`Tape::new(session, seed, b"opening-salt")`). The model takes the salt as uniform. Exact once randomness is drawn when used (step 1 of `docs/mpc-blame-by-reveal.md` §7).
10. **The interface** (§6.1).

### 6.5 Build

```
cd <lane> && THREADS=3 <scratch>/mpcsync/bin/lane.sh <lane> G6 build Active
Finished G6_Threshold (0:00:33 elapsed time)   logs/build-1.log line 94
Finished G6_Adaptive (0:00:33 elapsed time)    logs/build-4.log line 82
Finished G6_Active (0:00:24 elapsed time, 0:00:43 cpu time, factor 1.81)   logs/build-6.log line 98, rc=0
```

`<lane>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/mpcsync-g6`, `<scratch>` its parent. `G6_Active` has the eleven theories of `MPC_Active` and `Commit_Program`; `G6_Adaptive` the five of `MPC_Adaptive`. Six builds; the second ran a looping `simp` for 398 s until Poly/ML interrupted it. `G6_E2E` and `G6_Coupling` were not built: nothing they contain was changed, and `e2e` sees the two appended files only through new names. The Mac's load was between 100 and 157 during these builds.

### 6.6 Files (workshop tree, synced after the green build; nothing committed)

- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Commit_Program.thy` (new).
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Share_Through.thy` (appended: `pev`, `pev_shamir`, `pev_inj`, `pev_uniform`, `iid_append`, `packed_slots_shares_uniform`, `packed_fixed`, `rerand_uniform`; nothing existing changed). The workshop file equalled my snapshot when I copied.
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Adaptive_Core.thy` (appended: `chunk_pool_static`). Same.
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/ROOT`: one line, `Commit_Program` after `Full_Wire` in `MPC_Active`.

For the parent's merge:
- `iid_append` exists twice (`Share_Through.thy`, `mpc_active/Row_Select.thy:22`); the third copy, `iid_add` in `e2e/Shared_Z.thy`, went with the bit-made r. The two do not clash.

### 6.7 Code lane

Sent to `mpc-caveats` at 02:45 (bus): (1) the round roots have no salted leaves, so they are not covered by the commitment step; is a per-leaf salt planned with the blame-by-reveal change, and at what length; (2) the opening salt is a SHAKE expansion of the party seed and becomes exact with step 1 of its design. **No answer by 02:55.**

### 6.8 Other

- Processes stopped: none. Heaps left in `~/tools/isabelle/home/.isabelle/Isabelle2026/heaps/polyml-5.9.2_arm64_32-darwin/`: `G6_Threshold`, `G6_Adaptive`, `G6_Active` with their `log/G6_*` files. I deleted nothing.
- I stopped at about 350K tokens of context.

### 6.9 After the fork (parent)

- **Item 8 of §6.4 is answered in the code**: `b621674` gives every Merkle leaf a 32-byte salt (`LEAF_SALT`, carried in `Msg`, zeroized in `Party::erase`). The signed round roots can now be treated by `commit_program_step` like the opening commitment; that instance is not written.
- **From the code lane, for any statement about the opened key in packed mode** (`mpc-open`, 03:22; RAN there, not checked here): `Packed::claim_accepted` is sound only while the honest members that take part in the opening number at least D_c + 1, which holds under corrupt + late ≤ t. With t corrupt in the opening and more than m − 2t − D_c − 1 honest members late, a false claim is accepted (their test at n = 10, t = 3, D_c = 5). A packed `pre_open_static` must carry the hypothesis corrupt + late ≤ t for the session, or the guard has to become ready ≥ t + D_c + 1. Reported by that lane to ember as an open decision.
- `chunk_pool_static`, `Commit_Program` and the packed-sharing lemmas build in the integrated sessions below. The two copies of the append lemma (`iid_append` in `Share_Through` and in `Row_Select`) were left as they are.
## 7. Build

Per-gap builds are in the gap sections (Mac, Isabelle2026, AFP 2026-12-20, private copies under lane-private session names). For gaps 1 and 2 on the Mac:
```
THREADS=4 <scratch>/mpcsync/bin/lane.sh <scratch>/mpcsync MS build E2E
Finished MS_Threshold (0:00:26)   Finished MS_Adaptive (0:00:18, with Dealt_Rows: logs/build-17.log)
Finished MS_Active (0:01:16, with Core_Active on the new session and c1_error_caught_r_rows: logs/build-20.log)
Finished MS_E2E (0:01:23, logs/build-16.log)
```

The integrated build is of the workshop tree itself, copied to hbox, every session of `ROOT` renamed `MSF_<name>` (the heap store is shared), `SWARM_MEM_MAX=16G swarm-slot isabelle build -v -b -d . -o threads=8 <all sessions>`, detached with a time limit and a PID file (`<scratch>/mpcsync/bin/hb-full.sh`; work directory `hbox:/tank/lanes/mpc-sync-isa`):

```
build 2 (04:30–04:47, the tree after the last merge):
Finished MSF_MPC_Adaptive (0:01:22)        Finished MSF_MPC_Active (0:02:02)       Finished MSF_Release_E2E (0:05:49)
Finished MSF_Consensus_Coupling (0:00:58)  Finished MSF_C1_Release (0:01:03)       Finished MSF_TSKE_Release (0:00:47)
(MSF_Threshold_MLKEM_Release and MSF_Consensus_Release_Base were up to date from build 1, 03:55–04:08: 0:01:15 and 0:01:08.)
MSF_Consensus_Release_A ended with return code 143 (a termination signal, no proof error) and took MSF_Function_Release with it.
build 3 (04:48–05:10, same sources in the five directories of this lane, checked by md5; every session of ROOT as targets, the nine above up to date):
Finished MSF_Consensus_Release_A (0:03:11)  Finished MSF_Function_Release (0:00:29)  Finished MSF_Consensus_Models (0:02:44)
Finished MSF_FO_Transform (0:00:33)         Finished MSF_Lattice_Assumptions (0:00:36)   Finished MSF_TSKE_CCA (0:01:01)
Finished MSF_TSKE_Compose (0:01:03)         no failed or unfinished session
```
Logs: `hbox:/tank/lanes/mpc-sync-isa/logs/build-2.log`, `build-3.log`. So all fifteen sessions of `ROOT` as it stood at 04:48 build on the tree this lane leaves, including the sessions other lanes added on top of `Release_E2E` and `Threshold_MLKEM_Release` while this lane ran (`TSKE_Compose`, `FO_Transform`, `TSKE_CCA`, `Consensus_Models`). An earlier all-sessions build on persvati (the tree of 03:19) finished `Release_E2E`, `TSKE_Release` and `C1_Release` before it was stopped.

`Release_E2E` and the other sessions have not been built under their own names by this lane (other lanes' heaps of those names are in the shared stores).
## 8. Findings sent to the code lane

Sent on the bus to `mpc-caveats` (which stopped at 02:23) and again to its successor `mpc-open` (03:05, with the three items together):

1. **The square check needs 2f + 1 honestly posting members** (gap 5 §5.0, `zero_check_blind`). Conditional on an honest member being excluded at n = 3f + 1. Answered: `9838691` lowers the corrupt bound for silent parties too, and `2c69eea` makes `Plan::new` assert members − corrupt bound ≥ 2·degree + 1.
2. **A late complaint got an honest party blamed** (gap 4 at `f98527c`). Answered in `b621674` by the change proposed (a closed round takes no more messages); the theories model it as a rule of the honest party.
3. **Unsalted Merkle leaves** kept the programmed-commitment step from covering the signed round roots (gap 6). Answered in `b621674` (32-byte salt per leaf).
4. **A stale chain view gets a late honest party blamed** (gap 4b F2, `stale_view_blames_honest`). Open. Not reachable in `run_session`; `Party` cannot tell whether a round is final in the chain it is handed. Sent 04:25.
5. **Packed release: first accepted candidate** (gap 3 finding 1). Open. Sent by the fork at 04:27.
6. **The limits 96 / 1,904 in `pqtr-mpc-pk.md` §9.1** are not release conditions (gap 3 finding 2). Sent by the fork at 04:27.
7. Smaller notes sent: the doc of `resolve_dispute` gives only the inbox reason for "never blamed"; `cc352b8` is not modelled (gap 4b §4b.6).

No finding of this lane contradicts a statement of `docs/reports/pqtr-mpc-improve.md` §11.1; its two numbers for z (2^-143.83 as the general bound, 2^-148.57 as the exact distance) are both right, and the second is the one now proved.

## 9. Coordination, files, processes

- Working copies: `<scratch>/mpcsync` (gaps 1, 2, integration) and `<scratch>/mpcsync-g3`, `-g4`, `-g4b`, `-g5`, `-g6`, `-ca`, `-dr` (forks and helpers), `<scratch>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`. Scripts: `<scratch>/mpcsync/bin/lane.sh` (stage a copy under lane-private session names and build), `detach.sh`, `pv-full.sh` (the whole `ROOT` under names `MSF_*` on persvati).
- Synced to the workshop tree, each file compared with the copy it was derived from before it was written; nothing committed. `ROOT`: `Dealt_Rows` added to `MPC_Adaptive`, `Commit_Program` to `MPC_Active`; `Release_Decoder` to `Release_E2E`, which also gains `Polynomial_Interpolation` under `sessions` (the Lagrange interpolant is imported from it); no other line touched.
- Heaps left in the shared stores (they can go): on the Mac `MS_*`, `G3_*`, `G4_*`, `G4B_*`, `G5_*`, `G6_*`, `CA_*`, `DR_*` under `~/tools/isabelle/home/.isabelle/Isabelle2026/heaps/polyml-5.9.2_arm64_32-darwin/`; on persvati `MSF_*` under `/home/ember/mdpool/isabelle/home/.isabelle/Isabelle2026/heaps/` and the work directory `/home/ember/mdpool/isabelle/work/mpc-sync/`; on hbox `MSF_*` under `~/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/` and the work directory `/tank/lanes/mpc-sync-isa/`. Nothing was deleted.
- Processes stopped, all this lane's own: (a) by me: On persvati the first launch of the all-sessions build (process group 1525304, started 03:19 with a wrongly rewritten `ROOT`; it had already failed) was stopped with `kill -- -1525304` from its PID file before the relaunch. An earlier launch wrote a wrapper's PID to the PID file; that job had ended by itself before anything was stopped, and the launcher was corrected so that the PID file holds the group leader. (b) by me, after the coordinator said persvati was overloaded: the relaunched persvati build, process group 1534217, `kill -- -1534217` from its PID file at 03:54 while it was on `MSF_Consensus_Release_A` (it had finished `MSF_Release_E2E`, `MSF_TSKE_Release`, `MSF_C1_Release` green on the tree of 03:19); the build moved to hbox. (c) by the gap-3 fork: PID 80586 (`timeout 25m isabelle build … G3_Dec`, a `metis` step that did not end; command line read first) and its detached process group 98613 through its `job.pid`.
- The papers were not edited. What they can now say: paper 2's "the implicit-rejection value is derived from the key" (p2:66, 216) and paper 1's z = H(ek, ŝ) (p1:729) describe neither the code nor the theories any more; the statement to cite for the code's key is `tendermint_sealed_*_int_z` (ideal key generation) or `core_tendermint_int_z_*` (composed with the modelled session), with the restrictions of gap 2.

# TSKE: the end-to-end theorem with its constants discharged, the two tail inequalities, and the hash in generation

22 December 2026. Lane `tske-proof5`, continuing `report-isa-tske-4.md`. Isabelle2026 + AFP 2026-12-20 on the Mac, through the queueing launcher. The workshop tree is not committed.

Tags: **[PROVED]** in a green build named in §6. **[READ]** read at the place named. **[ARGUED]** my argument, not machine-checked. **[NOT DONE]**. **[IN PROGRESS]** written, not yet through a build.

This file is written as the work goes; the status of each item is the status at the time of the last edit.

## 0. Answer (as of the last edit)

- Step 1 (one locale that plugs the proved pieces in): `tske_code/TSKE_E2E_Code.thy`, locale `tske_e2e_code`, theorems `code_sealed_while_undecided`, `code_sealed_once_decided_otherwise`, instance `toy_code`. [IN PROGRESS]
- Step 2 (the two tail inequalities): `tske_tails/TSKE_Tails.thy`. [IN PROGRESS]
- Step 3 (hashes in generation): §4. [IN PROGRESS]
- Step 4 (every dealer's dealing): [NOT DONE]

## 1. The joined locale

`tske_e2e_code` fixes the parameters of the sign rule (`tske_sign_rule`), of the slot KEM and of the session, and assumes:

| Assumption | What it renders |
|---|---|
| `detection` (with `detection_nonneg`) | the detection lemma: a contribution that is not short passes under the projection matrix with probability at most ε, for every mask (paper Lemma "detection", Corollary "rho"; Result "projection lemma") |
| `coefficient_tail` | one coefficient of the noise is outside what the decoder absorbs with probability at most δ1, under a key within the bound (paper Result "decryption failure", the sub-Gaussian bound before the union over coefficients) |
| `decode_okc`, `finite_I` | the decoder absorbs a noise every coefficient of which it tolerates |
| `proj_add`, `proj_neg`, `accept_proj`, `short_good`, `honest_good`, `D_pos` | shape of the sign rule, as in `tske_sign_rule` |
| `e2_*`, `oth_ll` | shape of the session, as in `tske_e2e` |

Sublocales: `SR: tske_sign_rule` and `E: tske_e2e` with

- δ := card I · δ1 (`tail_union`),
- γ := Max (range (pmf chi)) (`ct_spread_max`),
- ε_k := N · ε (`key_norm_signs`),
- the slot key generation the sign rule's (`srest`, `scs`, `stau`, `svec`), `sel` the unit (one candidate).

No numeric constant is an assumption any more; the two tail errors ε and δ1 are.

## 2. The two tail inequalities

`TSKE_Tails` (session over HOL-Probability).

## 3. What remains on paper

## 4. Hashes in generation

## 5. Every dealer

## 6. Files and build

## 7. Process

- Builds on the Mac through the queueing launcher, in a private copy of the isabelle directory with every session of the chain renamed with the prefix `T5K_` (qualified imports renamed with it). At 18:04 another lane started a fresh build (`-b -f`) of its own sessions, which rebuilt Pure and HOL in the shared heap store; every library heap (HOL-Analysis, HOL-Probability, CryptHOL, Game_Based_Crypto) then had to be rebuilt before anything of this lane could be checked. My first build (b1) had started building HOL alongside it; I stopped it by its process group after four minutes, before it wrote a heap.
- 19:02: my second build (t1, the tails session alone) failed at the end of HOL with `SQLITE_CONSTRAINT_PRIMARYKEY ... isabelle_sources`: another build finished HOL into the shared build database at the same moment. No heap of mine was written. Three other lanes were then rebuilding the library heaps (load about 95 on 12 cores). 19:15: build c1 (`T5K_TSKE_Tails` and `T5K_TSKE_Code`, which pulls in the whole chain) queued.

# Beyond Johnson over prime fields: what is proved, and whether an outer Goldilocks code helps

Lane `pcs-capacity`, 2026-11-30. The proposal under test (a reply from another model on the
opening floor): escape the binary-field counterexamples to beyond-Johnson proximity gaps
(Dao-Kominers-Thaler-Zheng, ePrint 2026/2424) by ring-switching the committed bits to an outer
Reed-Solomon code over Goldilocks, "unlocking the `1 - R - eps` capacity regime", citing
Brakensiek-Chen-Putterman-Zhang-Zheng (arXiv 2609.08005).

Our budget decides everything below. WHIR's challenges live in `F_{p^5}`, `p = 2^61 - 2^54 + 1`
(305 bits), and a 128-bit QROM target needs about 264.4 round-by-round bits, so every term of the
form `count / |E|` must have `count <= 2^40.6`. The shipped regime, Johnson-linear, charges
DKT26 Thm 5.12 (count `8 n t^3 / (3 rho_-)`, machine-checked in ArkLib `a5aa267`).

## 1. What is proved, at which radius, field and combiner

| result | radius (agreement) | field | combiner | error / list | constants | Lean |
|---|---|---|---|---|---|---|
| BCPZZ, arXiv 2609.08005 | capacity `1 - R - gamma` | prime | none: **list decoding only** | list `poly(n)`, deterministic decoder | not concrete | no |
| Jeronimo, arXiv 2609.05870, Thms 1.1-1.2 | `1 - k/n - gamma` | prime `q >= n`; Sec. 8.4: any field of char `p > max(k-1, B_gamma)` | scalar line (curves of degree `l`) | MCA `n^{C(gamma)} / q`, no agreement loss; list `n^{C_list}` | effective but "not optimized; no competitive numerical exponent claimed"; needs `n >= n0(gamma)` | no |
| Harsha-Kumar-Saptharishi, arXiv 2610.08610 | as Jeronimo | large characteristic | scalar | exposition of BCPZZ and Jeronimo | none new | no |
| DKT26 (ePrint 2026/2056) Thm 1.2 / 6.8 | `rho + delta` | char 0 or `p > k - 1` | scalar line | list `C_delta n^{d_delta}`, MCA count `C_delta n^{d_delta + 1}`, `d_delta = ceil(exp(1.5/delta))` for `delta < 0.24` | explicit, `n >= N_delta` | partly (`Capacity/`) |
| DKT26 Thm 5.13 | `rho + delta`, `delta >= 0.24` | as above | scalar line | list `307 n`, MCA count `1325775 n^2` | explicit | partly |
| DKT26 Thms 5.7-5.8 (first order) | `a1(rho) + eta`, `a1` 1.5-3.45 points below `sqrt(rho)` | char 0 or `p > max(k-1, B_d)` | scalar line; multilinear folds via Cor. 7.8 | list `O(n/eta^2)`, MCA `O(n^2/eta^4)` | explicit; ArkLib bound `140 C(rho)^6 n^2 / eta^4`, `C >= 1` | **yes**, `firstOrderBranch_finiteLength_mcaError_le` |
| DKT26 Thm 5.12 (shipped) | Johnson `sqrt(rho_-) + eta_0` | every field | scalar line | MCA `8 n t^3 / (3 rho_-)` | explicit | **yes** |
| Chiesa-Weissenberg-Yogev-Zheng, arXiv 2611.15128 | up to Johnson `sqrt(rho) + eta` only | every field, binary included | **affine** `f + (alpha + beta x) g` | MCA `O_{rho,eta}(1/q + n^2/q^2)` with one coordinate of agreement loss | asymptotic, `n` large | no |
| Frolov-Thaler-Yogev-Zheng, ePrint 2026/3053, Thm 3.1 | any radius with a list bound `L` | any | independent uniform coefficients, two batches of out-of-domain samples | `delta/(eta q) + delta n/(q^2 - 1) + 2^{lambda/3} K (mu/q)^{t_2/3}`: `L` enters through `log L` | explicit | no; the authors say the results were obtained with AI; not stated round by round; WHIR's fold coefficients are not independent |
| Crites-Stewart, ePrint 2025/2046 | above the Elias radius | prime, smooth | scalar | **refutes** the up-to-capacity CA/MCA conjectures | | |
| Krachun-Kazanin-Haboeck, ePrint 2026/782 | gap `eta = Theta(1/log n)` to capacity | prime, multiplicative subgroups | scalar | **refutes**: a line with `2^{Omega(1/eta)}` close points, not entirely close | | |
| DKTZ, ePrint 2026/2424 | below Johnson | binary additive domains | scalar | **refutes** beyond-Johnson gaps (and poly lists) there | | Lean-checked by its authors |

The coordinator's caveat holds: 2609.08005 proves list decoding, not proximity gaps. The
proximity-gap results up to capacity are Jeronimo's and DKT26's, both for a **fixed** gap to
capacity, with exponents that grow like `exp(1.5/delta)` (DKT26) or are not instantiated
(Jeronimo). Near capacity, in the `1/log n` window, the gap is refuted on exactly our kind of
domain.

## 2. What it means for us, checked in code

1. **The near-capacity window fails over our field.** `crates/dsig-whir/tests/near_capacity_line.rs`
   builds the KKH line on a smooth subgroup of `Fp`: at `s = 16` every one of the 12870 subsets
   gives a line point within distance `1/2` of a rate-`7/16` code, while `u1` agrees with no
   codeword there, so all `(3^8+1)/2 = 3281` distinct challenges are exceptional (checked, no
   collision mod `p`). At `s = 32` the count over `C` is `(3^16+1)/2 ~ 2^24.4`; its count in `Fp` is the
   pending box run of section 4.
   At our budget this bites only at `s = 64` (`~2^49.7` if the sums stay distinct mod `p`, which
   is not checked). So the literal "unlocks `1 - R - eps`" is false in our field; the window it
   refutes (gap `1/s`) is not one any proposal would ship.
2. **Capacity at a fixed gap does not fit.** DKT26's exponent `d_delta = ceil(exp(1.5/delta))`
   makes both the MCA count and (through ACFY24's linear `l` terms) the list size astronomically
   large for `delta < 0.24`; at `delta >= 0.24` the agreement `rho + delta` beats Johnson's `sqrt(rho)` only
   where `sqrt(rho) - rho > 0.24`, i.e. `rho` in `(0.16, 0.36)`, and there by at most one point. Jeronimo's `C(gamma)` would
   have to be at most about 1.57 at `n = 2^26`, and is not claimed to be.
3. **The first-order regime is the only proved beyond-Johnson statement that applies, and the
   checked bound does not fit our shipped codes.** `crates/dsig-whir/tests/first_order_mca.rs`
   walks all 727 codes the shipped schedules meet: with the largest `eta` that would still beat
   the shipped agreement, `140 n^2 / eta^4` fits the `2^40.6` slack on at most 32 codes, all of at most
   `2^8` points in non-hiding unique-decoding rows; no hiding schedule has one; the nearest
   other code misses by 0.8 bits. The slack is the whole round-by-round room, which the MCA term
   shares with other terms, so the real boundary is no wider. The DKT26 finite certificates are tighter than the ArkLib closed
   form; the box sweep in section 4 checks them. Independently, ACFY24 charges the list linearly
   (`3 l / |E|` per fold variable, 18 of them at `2^25`), which leaves room for `l <= ~2^34.9`;
   the two DKT26 certificates computed here at `n = 4096`, rate 1/2 (agreements 0.7065 and
   0.696) give `l/n = 2^7.7` and `2^10.8`, so if `l/n` holds `l ~ 2^33.7..2^36.8` at `n = 2^26`:
   under that room just past Johnson, over it at agreements that save queries.
4. **The outer Goldilocks code buys nothing here.** Our WHIR already runs over a large prime
   characteristic, so the ring switch adds nothing it lacks. For BinPcs (`GF(2^64)` codes,
   `GF(2^320)` challenges, numerator room `2^56`), Johnson is available in-field (DKT26 Thm 5.12
   holds in every characteristic); what binary loses is only the beyond-Johnson shell, which in
   a prime field is the first-order regime of item 3, and moving the challenges to `F_{p^5}`
   would shrink BinPcs's room from `2^56` to `2^40.6`. FTYZ 2026/3053 also shows out-of-domain
   samples bypass the binary obstruction without changing fields. BinPcs moving from unique
   decoding to Johnson-linear in its own field is the lever, and it needs no outer code.

## 3. What would make a beyond-Johnson regime pay, and what it would cost

- **A larger challenge field.** In `F_{p^6}` (366 bits, room `2^102`) the ArkLib first-order
  bound fits at `n = 2^26` (about `2^79` at `eta = 0.0345`), and the list terms fit too. The
  ceiling of the gain is the agreement gap, 6-10% more bits per query, on the ~85% of an
  opening's bytes that scale with queries, against +20% on the 14% that are extension values:
  a net of a few percent per opening at most, before re-planning, for a migration of the whole
  stack's extension field. Not built; this is the costed option.
- **2026/3053 adapted to WHIR.** Out-of-domain samples could replace the `n^2` MCA count by
  `log L`; it would need a round-by-round theorem for WHIR's one-challenge multilinear fold
  (FTYZ use independent coefficients) and still pays ACFY's linear `l` terms unless Theorem 5.2
  is replaced too. Open; it only matters on a code that already wins while `l` is charged.

## 4. Open

- `near_capacity_line_at_order_32` (box) and the DKT26 certificate sweep over `n = 2^12..2^15`,
  rates `1/2..1/128` (box): results to be added here.
- No Lean statement links the first-order bound to `WhirShipped`; none is needed while no shipped
  code can use it.

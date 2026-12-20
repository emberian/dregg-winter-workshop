# Twist: a read/write memory argument over the binary tower

`crates/dsig-twist` implements the Twist memory-checking PIOP of Setty and Thaler
("Twist and Shout: Faster memory checking arguments", ePrint 2025/105, Figure 9 and Section 8)
over `GF(2)` bit columns with challenges in `BinExt = GF(2^320)`.

Sections 1 to 4 fix the construction, section 5 states what is mechanised in
`lean/Dsig/Piop/Twist*.lean` and what is not, section 6 has the measurements, and section 7
says how a zkVM consumes the crate. Anything unfinished is marked OPEN where it belongs.

## 1. Statement

A memory has `K = 2^kappa` cells holding elements of `GF(2^64)` (64-bit words) and starts as
`Init`. A trace has `T = 2^tau` cycles. Cycle `j` first reads cell `ra_j`, obtaining `rv_j`,
and then writes `wv_j` to cell `wa_j`:

    mem_0 = Init,   rv_j = mem_j[ra_j],   mem_{j+1} = mem_j[wa_j := wv_j].

A read-only cycle is the special case `wa_j = ra_j, wv_j = rv_j`; a write-only cycle ignores
`rv_j`. The argument proves that committed columns encoding `(ra, rv, wa, wv)` satisfy this
relation for a verifier-known `Init`.

## 2. Field and commitment

Characteristic 2, on the bit commitment `dsig_binfield::pcs` (`BinPcs`).

* Every committed object is a bit. One-hot address columns are bit columns by nature, so the
  commitment is exactly as large as the data, and Booleanity needs no sum-check at all: the
  commitment only holds elements of `GF(2)` (the paper makes the same remark for Binius-style
  commitments). Over `Fp61/Ext5` each one-hot bit would cost a 61-bit field element plus a
  Booleanity sum-check.
* Twist only needs an abelian group for values: `Val = Init + sum of increments`. In
  characteristic 2 the increment of a write is `Inc_j = wv_j XOR (old value)`, a 64-bit word.
* `eq(x, y) = 1 + x + y` is *linear* in characteristic 2, so a one-bit address digit needs no
  one-hot column: the committed address bit itself is the digit column.
* Challenges are in `BinExt`, so every Schwartz–Zippel and sum-check term is at most
  `degree / 2^320`.

What characteristic 2 costs: `sum_k A(k, j) = 1` only says that the Hamming weight of
`A(., j)` is odd. Digits wider than one bit therefore also get an orthogonality check
(section 4.2), which the paper's large-characteristic Hamming-weight check does not need.

## 3. Columns

Addresses are split into `d` digits; digit `i` has `c_i >= 1` bits and `sum_i c_i = kappa`
(low digit first, little-endian). All columns are multilinear in their index bits with the
low variables first.

| column                 | variables       | content                                                |
|------------------------|-----------------|--------------------------------------------------------|
| `ra_i`, `wa_i`, `c_i=1`| `tau`           | the address bit of cycle `j`                           |
| `ra_i`, `wa_i`, `c_i>1`| `c_i + tau`     | bit `(k, j)` is 1 iff digit `i` of the address is `k`  |
| `rv`, `wv`, `inc`      | `6 + tau`       | bit `(u, j)` is bit `u` of the word of cycle `j`       |
| `ra_bit_b`, `wa_bit_b` | `tau`           | bit `b` of the address, for each bit `b` of a digit with `c_i > 1` |

`inc_j = wv_j + Val(wa_j, j)` is the only column that exists purely for Twist. It is one word
per cycle (not a `K x T` table as in Figure 9 of the paper, which relies on a commitment that
is free on zeros): the paper's `Inc(k, j)` is the virtual product `wa(k, j) * inc(j)`.

The address bit columns of one-hot digits are the addresses a system constrains elsewhere
(the machine's register indices and pointers); the argument ties each one-hot column to them
(identity (L) below). For a one-bit digit the digit column is itself the address bit, so no
separate bit column exists.

For a digit column `A_i` write `A_i~(x, y)` for its multilinear extension; a one-bit digit
with address bit column `a` has `A_i~(x, y) = 1 + x + a~(y)`. The address indicator is
`ra(k, j) = prod_i ra_i(k_i, j)` and similarly `wa`. A word column `W` has the word-valued
extension `W^(y) = sum_u X^u W~(u, y)` with `X` the generator of `GF(2^64)`.

The memory at time `j` is the virtual polynomial

    Val(k, j) = Init(k) + sum_{j' < j} wa(k, j') * inc(j').

## 4. Protocol

The caller has absorbed the commitment(s) to all columns into the transcript. All sums are
over Boolean cubes; `+` and `-` coincide.

### 4.1 Pointwise identities

For every cycle `j`:

    (R)  rv(j)            = sum_k ra(k, j) * Val(k, j)
    (W)  wv(j) + inc(j)   = sum_k wa(k, j) * Val(k, j)

and for every digit column `A_i` with `c_i > 1`, every `j`, and all `x, y`:

    (S)  sum_k A_i(k, j) = 1
    (O)  A_i~(x, j) * A_i~(y, j) = sum_k A_i(k, j) * eq(x, k) * eq(y, k)
    (L)  a_b(j) = sum_k A_i(k, j) * k_t        for each bit b = off_i + t of digit i

(S) and (O) together hold iff `A_i(., j)` is a unit vector: (O) is an identity of polynomials
multilinear in `x` and in `y`, and comparing it on Boolean `(x, y) = (k, l)` gives
`A_i(k, j) A_i(l, j) = [k = l] A_i(k, j)`, so at most one entry is 1; (S) makes the number of
ones odd. For a unit vector at `k*`, (L) says `a_b(j) = k*_t`: the binary address bits name the
cell the one-hot column selects. Without (L) the one-hot columns would define addresses of
their own, unrelated to the address bits the rest of a system checks. (S) and (L) alone do not
exclude a vector of weight three whose indices XOR to the address, e.g. `{k* ^ 1, k* ^ 2,
k* ^ 3}`; that is what (O) is for (test `regression_address_column_of_weight_three`). Given unit
vectors, (R) and (W) for all `j` hold iff the trace is consistent (induction on `j`; Lean:
`Dsig.Piop.Twist`).

### 4.2 Sum-checks

1. The verifier draws `r' in E^tau`, `rho, sigma in E^kappa` and batching scalars. The prover
   sends `rv^(r')`, `wv^(r')`, `inc^(r')`, for each wide digit column `A` the value
   `L_A = sum_j eq(r', j) A~(rho_i, j) A~(sigma_i, j)`, and for each bit `b` of its digit the
   value `a_b~(r')` of the matching address bit column.
2. **Address-and-cycle sum-check** over `(k, j)`, `kappa + tau` rounds, address bits first:

       sum_{k, j} eq(r', j) * [ ra(k, j) Val(k, j) + g * wa(k, j) Val(k, j)
            + sum_A ( g_{A,1} + g_{A,2} q_i(k_i) + sum_t lambda_{A,t} k_(off_i + t) ) * A(k_i, j) * Z_i(k) ]
       = rv^(r') + g * (wv^(r') + inc^(r')) + sum_A ( g_{A,1} + g_{A,2} L_A + sum_t lambda_{A,t} a_b~(r') )

   with `q_i(k_i) = eq(rho_i, k_i) eq(sigma_i, k_i)` and `Z_i(k) = prod_{b not in digit i} (1 + k_b)`
   (the selector of `k = 0` outside digit `i`; summing a digit-`i` term over the other address
   bits without it would multiply by a power of two, which is zero here). The link form
   `sum_t lambda_t k_(off_i + t)` is linear in the digit bits, so it does not raise the degree,
   which is 3 in
   address rounds (2 with no wide digit) and `d + 2` in cycle rounds. It ends at
   `(r_addr, r_cycle)` with prover-supplied `ra_i~(r_addr_i, r_cycle)`,
   `wa_i~(r_addr_i, r_cycle)` and `v = Val~(r_addr, r_cycle)`.
3. **Cycle sum-check** over `j`, `tau` rounds, degree `max(d + 2, 3)`:

       sum_j [ wa~(r_addr, j) * inc^(j) * LT~(j, r_cycle)
               + sum_A z_A * eq(r', j) * A~(rho_i, j) * A~(sigma_i, j) ]
       = v + Init~(r_addr) + sum_A z_A * L_A

   `LT~` is the multilinear extension of `j' < j`. It ends at `r_2` with prover-supplied
   `wa_i~(r_addr_i, r_2)`, `inc^(r_2)`, `A~(rho_i, r_2)`, `A~(sigma_i, r_2)`. The verifier
   evaluates `Init~(r_addr)` itself (`O(K)` for an explicit image, `O(1)` for zero memory).
4. **Lane reduction.** The word claims `W^(y) = v` (on `rv`, `wv`, `inc` at `r'`, `inc` at
   `r_2`) are batched and reduced by one 6-round degree-2 sum-check over the lane index `u` to
   one multilinear claim per word claim at a common lane point.

The output is a list of claims `(column, point, value)` on committed bit columns, which the
caller opens against its commitment in one batch.

### 4.3 Prover

The one-hot tables are never materialised; the prover works from the address digits.

* Address rounds: one pass over the cycles per round. The pass keeps the memory with its bound
  address bits folded (`K / 2^m` entries in round `m`) and applies each cycle's increment as it
  goes, so a round costs `O(T)` field multiplications and the phase `O(T kappa + K)`
  (Section 8.2.5 of the paper).
* Cycle rounds: a dense sum-check over `2d + 2` tables of length `T`, `O(d^2 T)`.

## 5. Soundness

Mechanised in `lean/Dsig/Piop/Twist.lean`, `TwistSumcheck.lean`, `TwistMultilinear.lean`,
`TwistZeroCheck.lean`, `TwistDigits.lean`, `TwistCycle.lean`, `TwistClosedForms.lean`,
`TwistNodes.lean`, `TwistFirstCycle.lean`, `TwistMleAlgebra.lean`, `TwistOneBit.lean`,
`TwistEndToEnd.lean` and `TwistEndToEndBinExt.lean` (no Mathlib, no `sorry`, no added axioms).

### 5.1 The relation (proved)

`Twist.lean` works over any commutative ring of values, with Val defined by recursion on the
cycle index from an *arbitrary* column `inc`.

* `twist_identities_iff`: (R) and (W) hold on the first `T` cycles **iff** `inc` is the true
  increment sequence (`inc j = wv j - mem_j[wa j]`) and every read returns the last write
  (`rv j = mem_j[ra j]`). Both directions are by the induction `Val(., j) = mem_j`; there is
  no circularity because (W) at cycles `< j` already determines `Val(., j)`.
* `val_eq_valOrd_lt`: the recursive Val equals `init k + sum_{j' < T, j' < j} [wa j' = k] inc j'`,
  the form the cycle sum-check uses, for every `j <= T`.
* `unitVector_iff_orth_sum`: over a ring with `1 != 0`, a 0/1 vector is a unit vector iff its
  distinct entries multiply to zero (the Boolean-point form of (O)) and it sums to one (S).
* char2 sum one weight3, char2 sum one not unit,
  char2 orth rejects weight3: over `GF(2)` the vector `(1,1,1,0)` passes (S), is not a
  unit vector, and fails (O). This is why wide digits carry the orthogonality check.

Falsifiers (namespace `Twist.Falsifiers`, two-cycle traces over the integers), each a kernel-checked pair
"rejected by the identities / accepted by one weakening":

| forgery                         | rejected                         | accepted by                                  |
|---------------------------------|----------------------------------|----------------------------------------------|
| stale read                      | stale read rejected      | no (R): `..._passes_without_read_check`      |
| increment against another cell  | wrong cell rejected      | no (W): `..._passes_without_write_check`     |
| forged initial memory           | forged init rejected     | prover-chosen init: `..._passes_with_free_init` |
| cycles exchanged                | reordered rejected       | order `>` for `<`: reordered passes with gt |

### 5.2 Sum-check and multilinear extensions (proved, generic)

Over any integral domain with decidable equality; the challenge set is any duplicate-free list
`S`; all bounds are exact counts, cross-multiplied.

`TwistSumcheck.lean`:

* `sumcheck_round_agree_le`: if the message `s` has at most `deg + 1` coefficients and passes
  `s(0) + s(1) = claim`, and the true round polynomial `g` (degree at most `deg`) does not sum
  to `claim`, then at most `deg` elements `r` of `S` have `s(r) = g(r)`.
* `rbr_count`: a Boolean state function with per-round flip bounds `degAt` has, from a dead
  state, at most `(sum of degAt) * |S|^(n-1)` live challenge tuples.
* `sumcheck_sound`: the same for a sum-check against any prover strategy, given the true
  partial sums and their univariate restrictions as hypotheses.

`TwistMultilinear.lean` (tables are `Nat -> R`, bound low variable first as in
`dsig_field::poly::fold`):

* `mle_bits`: the extension agrees with the table on Boolean points.
* `zero_flip_bound`, `mle_zero_count`: a table on `n` variables that is not identically zero
  has at most `n * |S|^(n-1)` zeros of its extension in `S^n`.
* `roundPoly_length`, `roundPoly_eval`, `cubeSum_succ`: for a summand that is a sum of scalar
  multiples of products of tables, the round polynomial is a `UniPoly` with at most (number of
  factors of a term that depend on the round's variable) + 1 coefficients, and the partial sums
  satisfy the hypotheses of `sumcheck_sound`.
* `sumcheck_sound_terms`: sum-check soundness for that class with **no polynomial
  hypotheses**. For any prover strategy and any `claim` different from the cube sum, the round
  checks and the final check against the summand on the factors' extensions (`evalMle`) pass
  on at most `(sum_i D i) * |S|^(N-1)` tuples, where `D i` bounds the factors depending on
  variable `i`. The only side condition is `TermsValid`: a factor flagged independent of a
  variable is (`Factor.full` flags nothing and is always valid).

`TwistZeroCheck.lean`:

* `batched_zero_count`: for tables `v_0, ..., v_k` not all identically zero, the challenges
  `(r, g_1..g_k)` with `v_0~(r) + sum g_c v_c~(r) = 0` number at most `(n + k) * |S|^(n+k-1)`.
* `sum_eq_mul_eq_mle`: `sum_x eq(r, x) v(x) = v~(r)`.
* `twist_read_write_zero_check`: if a trace on `2^tau` cycles is not consistent or its `inc`
  column is not the true one, then `D_R~(r') + g * D_W~(r') = 0` for at most
  `(tau + 1) * |S|^tau` challenges `(r', g)`, where `D_R`, `D_W` are the defect tables of (R)
  and (W). This is the first two schedule rows of 5.3 (without wide digits), proved from the
  semantics through `twist_identities_iff`.

`TwistDigits.lean` (a digit column `A k j`, `k < 2^c`, `j < 2^tau`, entries in `{0, 1}`):

* `bit_pair_unitVector`: for a bit `b` the pair `(1 - b, b)` is a unit vector, so one-bit
  digits need no check.
* `digit_defect_of_not_unit`: if some cycle's digit vector is not a unit vector, then the
  (S)-defect table `sum_k A k j - 1` or the (O)-defect table
  `A x j * A y j - [x = y] A x j` on `(x, y, j)` is non-zero somewhere.
* `twist_digit_zero_check`: in that case `g_1 S~(r') + g_2 O~(rho, sigma, r') = 0` for at most
  `(2c + tau + 2) * |S|^(2c + tau + 1)` of the challenges `(rho, sigma, r', g_1, g_2)`. The
  bound has `+ 2` because both scalars are drawn, as in the verifier. `mle_padLow` identifies
  the (S)-defect on `2c + tau` variables with `S~(r')`.

`TwistCycle.lean` (the second sum-check with no wide digit):

* `twist_cycle_sumcheck_sound`: for arbitrary tables `lt`, `inc` and digit tables `w_1..w_d`
  on `tau` variables, any prover strategy and any claim different from
  `sum_j (prod_i w_i(j)) inc(j) lt(j)`, the round checks at degree `d + 2` and the final check
  `(prod_i w_i~(r_2)) * inc~(r_2) * lt~(r_2)` pass on at most `tau (d + 2) |S|^(tau-1)` tuples.
  `cycleTerms_evalMle` shows the final value is exactly the verifier's
  `product(wa_evals2) * inc_eval2 * lt` when those are the extensions of the tables. No
  hypotheses beyond the tables.

`TwistClosedForms.lean` (the two polynomials the verifier evaluates itself, modelled as
`sumcheck.rs` computes them, with `eq(a, b) = a b + (1 - a)(1 - b)` in any characteristic):

* `mle_eqTab`: `eq_points(a, b)` is the multilinear extension at `b` of the table `eqTab a`,
  the table of `sum_eq_mul_eq_mle`; `eqPoints_bits` is its Boolean-point form.
* `ltPoints_bits`: on Boolean arguments (little-endian bits of `j'` and `j`) `lt_points` is the
  indicator of `j' < j`.
* `mle_ltTab`: for an arbitrary second argument `y`, `lt_points(r, y)` is the multilinear
  extension in `r` of the table `j' -> lt_points(bits j', y)`.
* `twist_cycle_sumcheck_sound_lt`: the cycle sum-check of `TwistCycle.lean` with that table at
  the verifier's `r_cycle`; its final check is literally
  `product(wa_evals2) * inc_eval2 * lt_points(r_2, r_cycle)`.
* `cycle_sum_eq_val_sub_init`: at a Boolean `r_cycle = bits j` and the indicator table of a
  Boolean address `k`, the sum that sum-check proves is `val k j - init k`, through
  `val_eq_valOrd_lt`.

`TwistNodes.lean` (round messages as the Rust sends them, over any field, with nodes distinct,
`n_0 = 0` and `n_1 = 1`; for `GF(2^64)` the node `i` is the element with bit pattern `i`):

* `lagrangePoly_length`, `lagrangePoly_eval_node`, `lagrangePoly_eval`, `eval_eq_interpAt`: the
  interpolant through `n >= 1` distinct nodes has at most `n` coefficients, takes the values at
  the nodes, is unique, and `interpAt` (the formula of `interpolate_at`) is its evaluation.
* `nodeRound_sound`: a non-empty message `[s(n_0), s(n_2), .., s(n_deg)]`, decoded as
  `decode_round_evals` does (`s(n_1) = claim - s(n_0)`), interpolates to a polynomial that the
  coefficient-form check accepts, with the node verifier's next claim.
* `nodeRound_complete`: every polynomial the coefficient-form check accepts is sent by the
  message of its values at the nodes, with the same next claim.
* `scRunNodes_eq_scRun`, `sumcheck_sound_terms_nodes`: the node-value verifier against any
  node-value strategy is the coefficient-form verifier against a derived strategy, so
  `sumcheck_sound_terms` holds for it with the same bound.

`TwistFirstCycle.lean` (the cycle rounds of the first sum-check, after the address rounds):

* `twist_first_cycle_sumcheck_sound`: for tables `Val`, `ra_i`, `wa_i` on `tau` variables and
  scalars `read`, `write`, `linR_i`, `linW_i` fixed before these rounds, the summand
  `eq(r', j) ((read prod ra_i + write prod wa_i) Val + sum_i (linR_i ra_i + linW_i wa_i))` has
  sum-check soundness at degree `d + 2` per round. `firstCycleTerms_evalMle` shows its final
  value is the verifier's `eq_points(r', r_cycle) * (rw * val_eval + linear)`. `wideCoef` is
  the verifier's one-hot coefficient `Z (g_1 + g_2 q + sum_t lambda_t x_t)`, link form included.

### 5.3 The Twist error bound

`twistSchedule kappa tau d wide` lists, in the order `verify_mode` draws them, a flip bound for
every challenge (`wide` = number of one-hot digit columns over `ra` and `wa` together). A
state is *dead* when some outstanding claim is false; the entry bounds how many values of the
challenge can make every outstanding claim true again.

| challenges                         | count        | bound each | identity it is a Schwartz–Zippel bound for |
|------------------------------------|--------------|------------|---------------------------------------------|
| `r'`                               | `tau`        | 1          | defects of (R), (W), (S), (O), each multilinear in the coordinates of `r'` |
| `rho`, `sigma`                     | `2 kappa`    | 1 (0 if `wide = 0`) | defect of (O), multilinear in each coordinate; nothing depends on them without wide digits |
| `g`, then `g_1, g_2` per column    | `1 + 2 wide` | 1          | batched defect `D_R + g D_W + sum (g_1 D_S + g_2 D_O)`, linear in each scalar (the read term has coefficient 1) |
| `lambda_t` per digit bit of each one-hot column | `links` | 1 | link defect `sum_t lambda_t (a_b~(r') - true a_b~(r'))` added to the same batch, linear in each `lambda_t` |
| first sum-check, address rounds    | `kappa`      | 3 (2 if `wide = 0`) | round polynomial of section 4.2 step 2 |
| first sum-check, cycle rounds      | `tau`        | `d + 2`    | `eq * prod of d digit tables * Val`        |
| `z` per column                     | `wide`       | 1          | `(v - Val~) + sum z_A (L_A - true L_A)`, linear in each `z_A` |
| second sum-check                   | `tau`        | `max(d+2, 3)` (`d+2` if `wide = 0`) | section 4.2 step 3 |
| lane scalars                       | 4            | 1          | `sum_c e_c (claimed word value - true word value)` |
| lane sum-check                     | 6            | 2          | lane weight times batched lanes            |

`twist_error_numerator` proves that the schedule sums to

    2*kappa + (d + 2)*tau + (d + 3)*tau + links + 17                  if wide = 0,
    5*kappa + (d + 3)*tau + max(d + 2, 3)*tau + 3*wide + links + 17   otherwise,

where `links` is the number of link scalars `verify_mode` draws (one per digit bit of each
one-hot column, so `links = 0` when `wide = 0`), so the soundness error is at most that over `|F| = 2^320`. `twist_rbr_sound` turns a state
function with these flip bounds into the `RatProb` inequality
`accepting tuples / |S|^n <= numerator / |S|`.

### 5.4 Proved, assumed, open

**One-bit digits: proved end to end.** `TwistEndToEnd.lean` (with `TwistMleAlgebra.lean` and
`TwistOneBit.lean`) models `verify_mode` with `Mode::SOUND` for `wide = 0` step by step. The
model covers the challenges `r'`, `rho`, `sigma` and `g`, the word evaluations, the first
sum-check over address and cycle with its final check, `init.eval`, the second sum-check with
its final check, the four lane scalars and the lane sum-check with `lane_weight`. Round
messages are values at nodes, and every prover message is an arbitrary function of the
challenges drawn before it. `ClaimsHold` is the list `assemble_claims` returns, each claim
holding on the columns' extensions.

```
twist_one_bit_sound (I : TwistInst R) (S) (hS : S.Nodup) (node) (h0 : node 0 = 0)
    (h1 : node 1 = 1) (hnd : NodesDistinct node (kappa + 3))
    (hra hwa : addresses below 2^kappa on the 2^tau cycles) (hlw : 6 lane bits)
    (P : TwistProver R)
    (hbad : ¬ (TrueInc init trace inc (2^tau) ∧ Consistent init trace (2^tau))) :
  #{t ∈ S^n : Accepts I P node t ∧ ClaimsHold I P t} * |S|
    ≤ twistErrorNumerator kappa tau kappa 0 0 * |S|^n
```

This holds over any `LawfulField` with decidable equality. `twist_one_bit_sound_binExt` is the
same statement at `BinExt320`, with `S` the whole field and `domain_node(i) = GF2_64(i)`,
assuming `kappa + 3 <= 2^64`. `#print axioms` lists `propext`, `Classical.choice` and
`Quot.sound`. The proof chains five stages with `count_compose`; each stage's state is "every
outstanding claim is true".

1. `r'`, `rho`, `sigma`, `g`: the batched read/write defect at `r'` (`stage1`, `tau + 1`).
2. The first sum-check, written as `mainTerms` with dependence flags: degree 2 per address
   round and `kappa + 2` per cycle round. Its cube sum is the extension at `r'` of
   `Val(ra j, j) + g Val(wa j, j)` (`mainTerms_cubeSum`), and its final value is the
   verifier's (`mainTerms_evalMle`).
3. The second sum-check, through the field-point `Val` identity `mle_valTab`.
4. The four lane scalars batching the word claims (`lin_zero_count`, 4).
5. The lane sum-check (12), through `mle_laneVal` and `mle_laneFold`.

The model differs from the Rust in these respects:

* **Characteristic-2 forms (proved equal).** The model states its closed forms for any
  characteristic: `eq(a, b) = ab + (1-a)(1-b)`, `x - y`, the `lt` step `(1 - a) b + eq(a, b) lt`,
  `lane_weight = Π ((1 - x_i) + x_i w_i)`, the MLE fold `lo + r (hi - lo)`, and the digit claim
  `eq(x, a~(y)) = value`. `TwistChar2.lean` defines each Rust formula the way the Rust writes it,
  as a left fold over the zipped slices: `eqPointsRs`, `ltPointsRs`, `laneWeightRs`,
  `productRs`, `mleRs`. It proves that each equals the model's form when `1 + 1 = 0`, as do
  `x - y = x + y` and `eq(x, c) = v ↔ c = v + 1 + x`. `TwistEndToEndChar2.lean` writes the
  checks of `verify_mode` (`wide = 0`) and the digit claims of `assemble_claims` in those forms
  (`AcceptsRs`, `ClaimsHoldRs`). In any characteristic-2 field it proves them equivalent to
  `Accepts` and `ClaimsHold` (`acceptsRs_iff`, `claimsHoldRs_iff`), and it shows
  `binExt_char2 : 1 + 1 = 0` in `BinExt320` by kernel evaluation.
  **`twist_one_bit_sound_binExt_rs`** is the GF(2^320) theorem stated over `AcceptsRs` and
  `ClaimsHoldRs`, with the Rust lane weights `GF2_64(1 << (1 << i))` (`rustLaneWeights`). It
  holds under the same hypotheses as `twist_one_bit_sound_binExt`.
* **Shapes and zero terms.** The prover's evaluation vectors are functions indexed below their
  length, so the shape check is built in. The verifier's `linear`, `orth` and one-hot claim
  terms are omitted; they are zero when `wide = 0`.
* **Prefix semantics.** Each stage check reads only the challenges and messages before it.
* **Interpolation (proved equal).** `interpAt` is the Lagrange formula. The Rust's
  prefix/suffix-product, batched-inversion evaluation of it is `interpRust`.
  `interpRust_eq_interpAt` (`TwistInterp.lean`) proves the two equal for distinct nodes, and
  `sumcheck_sound_terms_rust` is the sum-check bound over the Rust evaluation. The only
  hypothesis is that the nodes are distinct. For `domain_node(i) = GF2_64(i)` the BinExt320
  theorems discharge it (`binNode_distinct`, for `kappa + 3 <= 2^64`).

**Assumed:** nothing beyond the statement's hypotheses. `twist_rbr_sound` (5.3) is no longer
on the path; the one-bit theorem does not use it.

**One-hot (wide) digits: proved end to end.** `TwistWideVerifier.lean` models `verify_mode`
with `Mode::SOUND` for any digit widths `cs` (`kappa = Σ cs`, `d = |cs|`). The challenge tuple is
`r' · rho · sigma · g · (g₁, g₂) per one-hot column · λ per digit bit of each one-hot column ·
first sum-check · z per one-hot column · second sum-check · e · lane rounds`. The verifier
carries the batched claim with `wide_claim` and the final check with `linear`, and `ClaimsHold`
is the list `assemble_claims` returns: the digit claims (`digClaim`: on the one-hot table for a
wide digit, on the address bit column for a one-bit digit), the two orthogonality claims per
column, the address bit claims at `r'` and the lane claims. `linear` is written as a sum over
the one-hot columns; `wide_coefficients` puts the same coefficients at the columns' digits and
zero elsewhere.

```
twist_wide_sound (I : WInst R) (S) (hS : S.Nodup) (node) (h0 : node 0 = 0) (h1 : node 1 = 1)
    (hnd : NodesDistinct node (d + 3)) (hwide : 0 < wide) (hw : every width positive)
    (h01 : one-hot tables 0/1-valued on the cube) (hra hwa : addresses below 2^kappa)
    (hlw : 6 lane bits) (P : WProver R)
    (hbad : ¬ (every one-hot digit vector is a unit vector ∧ (L) ∧ TrueInc ∧ Consistent)) :
  #{t ∈ S^n : Accepts I P node t ∧ ClaimsHold I P t} * |S|
    ≤ twistErrorNumerator kappa tau d wide links * |S|^n
```

`twist_wide_sound_binExt` is the same statement at `BinExt320` with `domain_node(i) =
GF2_64(i)`, assuming `d + 3 <= 2^64`. `#print axioms` lists `propext`, `Classical.choice` and
`Quot.sound`. The proof chains six stages with `count_compose` (`TwistWideStages.lean`,
`TwistWideEndToEnd.lean`):

1. `stage1`: `r'`, `rho`, `sigma`, `g`, the `(g₁, g₂)` and the `λ`s
   (`tau + 2 kappa + 1 + 2 wide + links`), through `twist_wide_zero_check`. `batched_eq` gives
   the identity: when the word, orthogonality and link values are true, the first claim minus
   the cube sum of `mainTermsW` is the batched defect combination.
2. `stage2`: the first sum-check (`3 kappa + (d + 2) tau`). Its final value is the verifier's,
   through `mainTermsW_evalMle` and the digit claims.
3. `stagez`: the `z` weights (`wide`). The term is `(val_eval - Val~) + Σ_A z_A (L_A - true
   L_A)`, bounded by `batched_zero_count` with no point coordinates.
4. `stage3`: the second sum-check with the orthogonality terms (`max(d + 2, 3) tau`,
   `secondTerms` in `TwistWideCycle.lean`). Its cube sum (`cycle_cube`) is
   `Val~(r_addr, r_cycle) - Init~(r_addr)` plus the `z`-weighted true `L_A`. It uses the
   product rule `wa~(x, j) = Π_i wa_i~(x_i, j)` (`mle_digitProd`, `mle_indTab`) and `Val` from
   the committed write columns at a field point (`mle_vtW`).
5. `stage4`, `stage5`: the lane scalars (4) and the lane sum-check (12), as for one-bit digits.

The building blocks are as before:

* `TwistWideTerms.lean`: the first sum-check's summand `mainTermsW`, its flags, its degrees
  (3 per address round, `d + 2` per cycle round), `z_collapse`, `mainTermsW_cubeSum` and
  `mainTermsW_evalMle`.
* `TwistWideDefects.lean`: `mle_oTab` (from `orth_lhs` to `O~ = 0`), `wide_onehot`,
  `indTab_onehot` and `vtW_eq_val`.
* `TwistWideZeroCheck.lean`: `wide_defect_of_bad` and `twist_wide_zero_check`.

**Characteristic 2 for one-hot digits (proved equal).** `TwistWideChar2.lean` writes the checks
of `verify_mode` for any digit widths as the Rust computes them (`V.AcceptsRs`). `wide_claim`,
`linear`, `orth` and the `claim2 += z_A L_A` updates are left folds over the one-hot columns.
`wide_coefficients` is `z (g₁ + g₂ q + link)`, where `z` is the fold of `1 + r_addr[b]` over the
bits outside the digit (`zSelRs`), `q` is `eq_points(rho_i, x) eq_points(sigma_i, x)` and `link`
is the fold of `λ_t x[t]`. `init.eval`, `lt_points` and `lane_weight` are the binary-field
forms. `V.ClaimsHoldRs` states the one-bit digit claims as `value + 1 + x` (`digClaimRs`). In
any characteristic-2 field both are equivalent to `Accepts` and `ClaimsHold` (`acceptsRs_iff`,
`claimsHoldRs_iff`, through `zSelRs_eq` and `wideCoefRs_eq`). **`twist_wide_sound_binExt_rs`**
is the GF(2^320) theorem over them with the Rust lane weights (`rustLaneWeights`), under the
hypotheses of `twist_wide_sound_binExt`. One difference from the Rust remains: the Rust's
`linear` loops over the digits, `lin_r[i] ra_evals[i] + lin_w[i] wa_evals[i]`, with zero
coefficients at the one-bit digits; the model sums the same products over the one-hot columns.

**OPEN:**

1. **No Law #1 descriptor.** `PiopDescriptor` describes row constraints over `Fp61` tables and
   has no construct for a characteristic-2 sum-check over a virtual polynomial.

## 6. Measurements

Harness: `crates/dsig-twist/tests/twist_bench.rs` (ignored test, one JSON object per shape of `TWIST_SHAPES`, a list of `log_t,log_k,d`). Traces are uniformly random (addresses and values), which is the
worst case for the address rounds; the initial memory is a random image. The commitment is
`BinPcs` at rate 1/4, 128-bit classical target. `prove` is the Twist sum-checks only; `open` is
the batched opening of the claims Twist leaves; `verify` is both.

Sections 6.1 and 6.2 were measured at commit 31b29da and section 6.3 at 06afb07, before the
link term of identity (L) existed. Rows with one-bit digits are unchanged by it. Rows with
one-hot digits now carry `2 log K` more committed bits per cycle (the address bit columns:
340 instead of 320 for `K = 2^10`, `d = 2`; 488 instead of 448 for `K = 2^20`, `d = 4`),
`2 log K` more claims, and a few more multiplications per cycle in the address rounds.

### 6.1 Field multiplications

Multiplications in `GF(2^320)` by the Twist prover per cycle (`--features opcount`; one cycle is
one read and one write), next to the paper's worst-case count for its alternative algorithm,
`(5 log K + 2 d^2 + 4 d + 4) T` (Section 8.3), which excludes the one-hot checks (`6 d T` more
there, none needed here for one-bit digits):

| `K`    | `d` | digit bits | this prover, ext x ext | ext x `GF(2^64)` | paper formula |
|--------|-----|------------|------------------------|------------------|---------------|
| `2^10` | 1   | 10         | 153                    | 35               | 60            |
| `2^10` | 2   | 5          | 212                    | 68               | 70            |
| `2^10` | 10  | 1          | 530                    | 385              | 294           |
| `2^16` | 4   | 4          | 438                    | 182              | 132           |
| `2^16` | 16  | 1          | 1125                   | 901              | 660           |
| `2^20` | 4   | 5          | 490                    | 186              | 152           |
| `2^20` | 20  | 1          | 1656                   | 1365             | 984           |

So this prover does 1.7x to 3.3x the paper's count. Known reasons: the address rounds keep three
weight vectors (seven multiplications per cycle per address bit instead of five); the cycle
rounds evaluate every round polynomial at all `d + 2` nodes with no use of the `eq` factor's
structure; and the counts above include the sum-is-one and orthogonality terms. None of this
changes the asymptotics, `O(T (log K + d^2) + K)`.

### 6.2 Time and size, 2 threads (Apple M2 Max)

| `T`    | `K`    | `d` | committed bits/cycle | commit s | prove s | open s | verify ms | Twist proof | opening |
|--------|--------|-----|----------------------|----------|---------|--------|-----------|-------------|---------|
| `2^16` | `2^10` | 10  | 212                  | 0.08     | 0.61    | 0.88   | 45        | 18.2 kB     | 564 kB  |
| `2^16` | `2^10` | 2   | 320                  | 0.09     | 0.22    | 0.96   | 34        | 7.9 kB      | 597 kB  |
| `2^16` | `2^20` | 4   | 448                  | 0.08     | 0.35    | 1.66   | 74        | 12.4 kB     | 634 kB  |
| `2^18` | `2^10` | 10  | 212                  | 0.23     | 1.61    | 3.54   | 54        | 20.1 kB     | 718 kB  |
| `2^18` | `2^10` | 2   | 320                  | 0.48     | 0.72    | 4.20   | 39        | 8.5 kB      | 763 kB  |
| `2^18` | `2^20` | 4   | 448                  | 0.35     | 1.29    | 7.29   | 90        | 13.3 kB     | 808 kB  |
| `2^20` | `2^10` | 10  | 212                  | 0.93     | 7.41    | 14.3   | 60        | 22.0 kB     | 912 kB  |
| `2^20` | `2^10` | 2   | 320                  | 1.41     | 2.29    | 15.1   | 43        | 9.2 kB      | 951 kB  |
| `2^20` | `2^20` | 4   | 448                  | 1.63     | 4.76    | 26.1   | 90        | 14.3 kB     | 994 kB  |

Reading it:

* The Twist proof itself is 8 to 22 kB and its verifier takes under a millisecond, except for
  the `O(K)` evaluation of an explicit `2^20`-cell memory image (about 13 ms).
* Time and size are dominated by the commitment opening, not by Twist: the opening is 65% to
  85% of prover time and over 97% of the proof. Twist leaves `3 d + 4 w + 2 sum_wide c_i + 4`
  claims, `w` being the number of one-hot digits: `3 d + 4` with one-bit digits, `3 d + 4 d +
  2 log K + 4` when every digit is one-hot (38 for `K = 2^10`, `d = 2`, which the table of
  section 6.3, measured before the link term, lists as 18). `BinPcs` pays one pass over the table and 2.56 kB of lane values per claim. A system that opens Twist's claims together with everything
  else it has (section 7) pays the opening once.
* At `T = 2^20`, `K = 2^10`, `d = 2` the Twist sum-checks run at about 460 000 cycles per second
  on two threads; commit, prove and open together at about 56 000.

### 6.3 Time, size and memory on 32 cores (AMD EPYC Milan)

Measured with `bench/run-twist-sweep.sh` at 06afb07 (before the link term: one-hot rows lack
their `2 sum c_i` link claims), built with `-C target-cpu=native` (`PCLMULQDQ` inline). A first
run at ede8e3d was built without it, measured the bit-serial fallback (15x to 45x slower
everywhere) and is discarded. The single-thread pass stops at `T = 2^20`.

32 threads:

| `T` | `K` | `d` | claims | commit s | prove s | open s | verify ms | Twist proof | opening | peak RSS |
|---|---|---|---|---|---|---|---|---|---|---|
| `2^16` | `2^10` | 10 | 34 | 0.13 | 0.53 | 0.49 | 45 | 18.2 kB | 0.56 MB | 0.4 GB |
| `2^16` | `2^10` | 2 | 18 | 0.16 | 0.47 | 0.53 | 28 | 7.9 kB | 0.60 MB | 0.5 GB |
| `2^16` | `2^16` | 16 | 52 | 0.14 | 0.73 | 0.84 | 65 | 27.1 kB | 0.61 MB | 0.6 GB |
| `2^16` | `2^16` | 4 | 32 | 0.16 | 0.69 | 0.78 | 58 | 11.9 kB | 0.63 MB | 0.8 GB |
| `2^16` | `2^20` | 20 | 64 | 0.12 | 1.03 | 0.91 | 116 | 33.0 kB | 0.64 MB | 0.7 GB |
| `2^16` | `2^20` | 4 | 32 | 0.15 | 0.63 | 0.87 | 77 | 12.4 kB | 0.63 MB | 0.8 GB |
| `2^18` | `2^10` | 10 | 34 | 0.28 | 1.18 | 1.24 | 54 | 20.1 kB | 0.72 MB | 1.7 GB |
| `2^18` | `2^10` | 2 | 18 | 0.31 | 1.06 | 1.40 | 34 | 8.5 kB | 0.76 MB | 2.1 GB |
| `2^18` | `2^16` | 16 | 52 | 0.27 | 1.93 | 1.68 | 70 | 30.0 kB | 0.76 MB | 2.4 GB |
| `2^18` | `2^16` | 4 | 32 | 0.30 | 1.70 | 2.18 | 55 | 12.8 kB | 0.80 MB | 3.2 GB |
| `2^18` | `2^20` | 20 | 64 | 0.28 | 2.56 | 2.19 | 106 | 36.5 kB | 0.78 MB | 2.9 GB |
| `2^18` | `2^20` | 4 | 32 | 0.34 | 2.14 | 2.09 | 109 | 13.3 kB | 0.81 MB | 3.2 GB |
| `2^20` | `2^10` | 10 | 34 | 0.63 | 3.24 | 3.77 | 52 | 22.0 kB | 0.91 MB | 6.7 GB |
| `2^20` | `2^10` | 2 | 18 | 0.75 | 2.43 | 4.46 | 35 | 9.2 kB | 0.95 MB | 8.0 GB |
| `2^20` | `2^16` | 16 | 52 | 0.77 | 5.63 | 5.39 | 83 | 32.8 kB | 0.96 MB | 9.6 GB |
| `2^20` | `2^16` | 4 | 32 | 0.73 | 4.29 | 6.90 | 61 | 13.8 kB | 0.99 MB | 12.6 GB |
| `2^20` | `2^20` | 20 | 64 | 0.79 | 8.29 | 6.03 | 118 | 40.0 kB | 0.98 MB | 11.8 GB |
| `2^20` | `2^20` | 4 | 32 | 0.77 | 5.54 | 7.24 | 82 | 14.3 kB | 0.99 MB | 12.6 GB |
| `2^22` | `2^10` | 10 | 34 | 1.82 | 10.78 | 20.62 | 59 | 24.0 kB | 1.09 MB | 26.6 GB |
| `2^22` | `2^10` | 2 | 18 | 2.37 | 7.98 | 24.98 | 40 | 9.8 kB | 1.16 MB | 32.0 GB |
| `2^22` | `2^16` | 16 | 52 | 2.25 | 18.75 | 31.04 | 90 | 35.7 kB | 1.13 MB | 38.4 GB |
| `2^22` | `2^16` | 4 | 32 | 2.36 | 13.26 | 41.32 | 67 | 14.8 kB | 1.19 MB | 50.4 GB |
| `2^22` | `2^20` | 20 | 64 | 2.54 | 26.20 | 34.89 | 142 | 43.6 kB | 1.17 MB | 46.3 GB |
| `2^22` | `2^20` | 4 | 32 | 2.44 | 16.73 | 38.67 | 88 | 15.2 kB | 1.21 MB | 50.4 GB |

1 thread against 32:

| `T` | `K` | `d` | prove s, 1 thread | prove s, 32 | speed-up | open s, 1 | open s, 32 | speed-up |
|---|---|---|---|---|---|---|---|---|
| `2^18` | `2^10` | 10 | 3.89 | 1.18 | 3.3x | 4.25 | 1.24 | 3.4x |
| `2^18` | `2^10` | 2 | 1.39 | 1.06 | 1.3x | 4.70 | 1.40 | 3.4x |
| `2^18` | `2^16` | 16 | 8.27 | 1.93 | 4.3x | 6.47 | 1.68 | 3.8x |
| `2^18` | `2^16` | 4 | 2.88 | 1.70 | 1.7x | 8.84 | 2.18 | 4.1x |
| `2^18` | `2^20` | 20 | 12.26 | 2.56 | 4.8x | 7.75 | 2.19 | 3.5x |
| `2^18` | `2^20` | 4 | 3.22 | 2.14 | 1.5x | 8.76 | 2.09 | 4.2x |
| `2^20` | `2^10` | 10 | 15.35 | 3.24 | 4.7x | 18.17 | 3.77 | 4.8x |
| `2^20` | `2^10` | 2 | 5.59 | 2.43 | 2.3x | 20.98 | 4.46 | 4.7x |
| `2^20` | `2^16` | 16 | 32.94 | 5.63 | 5.9x | 27.06 | 5.39 | 5.0x |
| `2^20` | `2^16` | 4 | 11.55 | 4.29 | 2.7x | 37.41 | 6.90 | 5.4x |
| `2^20` | `2^20` | 20 | 49.60 | 8.29 | 6.0x | 32.25 | 6.03 | 5.4x |
| `2^20` | `2^20` | 4 | 12.88 | 5.54 | 2.3x | 37.55 | 7.24 | 5.2x |

Reading it:

* The Twist sum-checks prove `2^22` cycles on `2^10` cells (`d = 2`) in 8.0 s, about 525 000
  cycles per second; commit, prove and open together run at about 119 000. With one-bit digits
  (`d = log K`) the prover is 1.3x to 1.6x slower because the cycle rounds have degree
  `log K + 2`.
* Thirty-two threads buy 1.3x to 6.0x on the Twist prover. The rows with few digits gain least:
  their cycle rounds are cheap and the address rounds, which run on one thread (section 6.4),
  take most of the time. The opening gains 3.4x to 5.4x.
* Peak memory is about 12 kB per cycle (12.6 GB at `T = 2^20`, 50 GB at `2^22`) against 27 to 56
  bytes of committed bits per cycle. Most of it is the opening, which keeps one `eq` table of
  `2^(n-6)` extension elements per claim until it combines them (32 claims x 335 MB at
  `T = 2^20`); the fix belongs to `dsig-binfield` and is reported there. Twist's own tables are
  `2 d + 2` (first sum-check) and up to `d + 3 + 2 w` (second) extension elements per cycle.
* Verification takes 28 to 142 ms, almost all of it the opening; the Twist verifier is under
  1 ms except for evaluating an explicit memory image (3 ms for `2^16` cells, 20 to 30 ms for
  `2^20`). The proof is 1.0 to 1.2 MB, of which the Twist part is 8 to 44 kB.

#### After the parallel address rounds (404d56f, same box, 32 threads)

Measured against the run above, so one-hot rows now also carry their link claims:

| `T` | `K` | `d` | claims | prove s at 06afb07 | prove s now | speed-up | open s now | peak RSS now |
|---|---|---|---|---|---|---|---|---|
| `2^18` | `2^10` | 2 | 38 | 1.06 | 0.82 | 1.29x | 2.18 | 3.7 GB |
| `2^18` | `2^10` | 10 | 34 | 1.18 | 0.92 | 1.28x | 1.15 | 1.7 GB |
| `2^18` | `2^16` | 4 | 64 | 1.70 | 1.30 | 1.31x | 3.71 | 5.8 GB |
| `2^18` | `2^16` | 16 | 52 | 1.93 | 1.62 | 1.19x | 1.51 | 2.4 GB |
| `2^18` | `2^20` | 4 | 72 | 2.14 | 1.44 | 1.48x | 4.02 | 6.5 GB |
| `2^18` | `2^20` | 20 | 64 | 2.56 | 2.23 | 1.15x | 1.89 | 2.9 GB |
| `2^20` | `2^10` | 2 | 38 | 2.43 | 1.35 | 1.81x | 7.49 | 14.6 GB |
| `2^20` | `2^10` | 10 | 34 | 3.24 | 2.24 | 1.45x | 3.60 | 6.7 GB |
| `2^20` | `2^16` | 4 | 64 | 4.29 | 2.68 | 1.60x | 11.71 | 23.1 GB |
| `2^20` | `2^16` | 16 | 52 | 5.63 | 4.14 | 1.36x | 5.11 | 9.6 GB |
| `2^20` | `2^20` | 4 | 72 | 5.54 | 3.14 | 1.76x | 13.19 | 25.8 GB |
| `2^20` | `2^20` | 20 | 64 | 8.29 | 5.52 | 1.50x | 6.16 | 11.6 GB |
| `2^22` | `2^10` | 2 | 38 | 7.98 | 3.41 | 2.34x | 27.69 | 58.2 GB |
| `2^22` | `2^10` | 10 | 34 | 10.78 | 6.69 | 1.61x | 11.94 | 26.6 GB |
| `2^22` | `2^16` | 16 | 52 | 18.75 | 12.55 | 1.49x | 18.10 | 38.4 GB |

The Twist prover is 1.15x to 2.3x faster from `T = 2^18` up, most where the address rounds
dominated (few digits, long traces: `2^22` cycles, `d = 2`, from 8.0 s to 3.4 s, about 1.2
million cycles per second). The opening is unchanged per claim, but one-hot rows have more claims
now, and its peak memory grows with them: 58 GB at `T = 2^22`, `K = 2^10`, `d = 2`. The job's
64 GB memory cap then terminated it during the next row, so the three remaining `2^22` rows
(`K = 2^16`, `d = 4`; `K = 2^20`, `d = 20` and `d = 4`) have no measurement at this commit.

### 6.4 How it maps onto hardware, and where it stalls

* Every multiplication is in `GF(2^64)` or its degree-5 extension: carryless 64x64 products
  (`PCLMULQDQ` on x86, `PMULL` on Arm) plus reduction. Builds without the instruction used to
  fall back to a bit-serial loop 15x to 45x slower; `dsig-binfield` now detects it at run time,
  and the harness reports which path it measured.
* Folding a table at a challenge, `v[2j] + r (v[2j+1] - v[2j])`, and stepping a round to the
  next node (`diff * node(x)`) multiply every entry by one fixed field element. That is a
  `GF(2)`-linear map: a 320x320 bit matrix for a `GF(2^320)` challenge, five 64x64 blocks for a
  `GF(2^64)` node. Over a whole table it is a bit-matrix GEMM, `(N x 320) . (320 x 320)` mod 2,
  which int8 matrix units (MXU, AMX, `v_dot4`) can run as integer GEMM followed by `& 1`. None
  of this is implemented; on the CPU it is a loop of `clmul`s.
* The products of different table entries in the round polynomials (`eq * Val * prod of
  digits`) are not linear in any fixed operand and stay `clmul`-bound: `O(d^2 T)` per
  sum-check, the prover's dominant cost with one-bit digits (`d = log K`).
* The address rounds are a sequential pass over the cycles that scatters increments into a
  folded memory of `K / 2^m` cells. It is neither GEMM-shaped nor data-parallel over cycles
  without a sort by address. The crate splits it by cell pairs (a counting sort of the cycles'
  events per pair) or, when the folded memory is small, by time blocks with prefix-summed
  memory deltas; both are scatter-heavy and not GEMM-shaped. This is where a GPU port would
  stall first.
* The commitment opening (`BinPcs`) is an additive FFT plus Merkle hashing (Keccak), not GEMM.

### 6.5 Primary source

OPEN: the archived copy of the paper is an earlier ePrint revision. The current one adds
implementation results (its Section 11) and a correction about one-hot checking in
small-characteristic fields; ePrint refused scripted download, so neither has been read. The
orthogonality check of section 4.1 was derived here and is justified by
`unitVector_iff_orth_sum` and the characteristic-2 falsifiers, not by the paper.

## 7. Use from a zkVM

Twist does not commit to anything. The caller owns one bit table and one transcript:

1. Place the columns of section 3 in the table and absorb the table's commitment.
2. `dsig_twist::prove(&params, &init, &witness, &mut transcript)` returns the proof and a list
   of `ColumnClaim { column, point, value }`; `dsig_twist::verify` returns the same list or an
   error.
3. Map each claim to a table claim (append the column's selector bits to the point) and open
   all of them, with the system's other claims, in one batch. The trace is consistent only if
   that opening verifies.

`crates/dsig-twist/src/layout.rs` does this for a table holding nothing but Twist, and
`crates/dsig-spine/src/twist.rs` (`TwistCo`) does it inside the semantic zkVM's shared table,
with one-bit digits: the read- and write-address bit columns, `rv` and `wv` are columns the
machine's own constraints already talk about, and `inc` is the only column added for Twist. The
machine's wiring is what ties `ra`, `rv`, `wa`, `wv` to instruction semantics; Twist only says
that those four columns are a consistent memory history from `Init`.

Choosing `d`:

* `d = log K` (one-bit digits) adds 64 committed bits per cycle and no one-hot checks. Its
  cost is the degree `log K + 2` of the cycle rounds, quadratic in `log K` for the prover.
  Right for small memories such as register files, and wherever committed bits are the scarce
  resource.
* Fewer, wider digits cut the degree to `d + 2` and cost `2 d 2^(log K / d)` committed bits per
  cycle for the one-hot columns, plus the address bit columns `ra_bit_b`, `wa_bit_b`
  (`ColumnId::RaBit`, `ColumnId::WaBit`) which a machine has anyway. Identity (L) ties the
  one-hot columns to those bits (the characteristic-2 counterpart of the paper's `raf`
  evaluation), so the address the machine constrains is the one Twist uses.

Limits of the present crate, all OPEN:

* One read and one write per cycle. Several read ports per cycle (two source registers) need
  one more batched read term per port; not implemented.
* In the plain protocol (`prove` / `verify`) and legacy `prove_zk`, the initial memory is public
  to the verifier (`O(K)` evaluation). In the zero-knowledge continuation variant
  (`prove_zk_continuation` / `verify_zk_continuation`, section 8.5), both initial (`Init::Committed`)
  and final memory are committed via hiding polylogarithmic-verifier `umem` commitments (`ZkBaseFold`
  or `ZkBitPcs` over `6 + log K + 1` variables), giving `O(log K)` verifier time and segment
  chaining (`Turn 1.final_root == Turn 2.init_root`) with zero in-circuit boundary hashing.
* `prove` / `verify` are not zero-knowledge (`BinPcs` is not hiding and the sum-check messages
  are unmasked). `prove_zk` / `verify_zk` (section 8) are, for one-bit digits and traces long
  enough for the span condition; one-hot digits have no zero-knowledge variant.
* Cells are 64-bit words. Nothing in the argument depends on the width, but narrower cells are
  not a parameter.

## 8. Zero knowledge (one-bit digits: implemented and tested; one-hot digits OPEN)

The protocol above is not zero-knowledge: it sends evaluations of witness columns at random
points (`word_evals`, `orth_lhs`, `link_evals`, the final evaluations of each sum-check) and
unmasked round messages. This section fixes the zero-knowledge variant `prove_zk` /
`verify_zk` for one-bit digits (`d = log K`), the configuration the semantic zkVM uses,
implemented in `crates/dsig-twist/src/zk.rs` (other parameters are refused with
`TwistError::Params`); one-hot digits follow the same pattern with more terms and are not
designed yet.

### 8.1 Ingredients

* **Blinded columns.** Every committed column `C` gets a top variable `b`: `C'(x, 0) = C(x)`,
  and `C'(x, 1)` is uniform bits that no relation reads. The hiding bit-table commitment
  (`dsig_binfield::zk_bitpcs`) opens a claim `C'~(z, z_b)` with `z_b != 0` by revealing values
  of the form `(1 + z_b) D + z_b beta`, with `beta` a `GF(2)`-linear functional of the blinding
  bits; they are uniform when the functionals span (`blinding_spans`).
* **Masked sum-checks.** Every sum-check runs through `dsig_binfield::zk_sumcheck`: its
  transcript depends on the witness only through the claimed sum `H` and the final value
  `f(r)` (`ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`). The mask queries are
  returned to the caller, which opens them with its mask commitment, absorbed before Twist's
  first challenge.
* **Zero-checks with the factor `1 + b`.** A pointwise identity `D(k, j) = 0` is proved as
  `sum_{k, j, b} (1 + b) eq(r', j) D'(k, j, b) = 0`. Over the Boolean cube the factor keeps only
  `b = 0`, so the identity checked is the original one, the claimed sum is the public constant
  0, and the final point carries a uniform `b*`.

### 8.2 Protocol (one-bit digits)

Columns: the address bit columns `ra_b'`, `wa_b'`, the word columns `rv'`, `wv'`, `inc'`, all
with the variable `b`. No new column.

1. The verifier draws `r'` and `g`. Nothing is sent before the first sum-check.
2. **First sum-check** (masked) over `(k, j, b)`, `kappa + tau + 1` rounds, claimed sum 0:

       sum (1 + b) eq(r', j) [ (prod_i ra_i'(k_i, j, b) + g prod_i wa_i'(k_i, j, b)) Val'(k, j, b)
                                + Z_0(k) (rv'^(j, b) + g (wv'^(j, b) + inc'^(j, b))) ]

   `Z_0(k) = prod_b (1 + k_b)` keeps the `k`-independent terms from being summed `2^kappa`
   times (which is 0 here). At `b = 0` this is `(R) + g (W)` summed against `eq(r', .)`; the
   `rv` term moves from the claimed sum into the summand, which is why no word value is sent.
   Degrees: 2 per address round, `d + 2` per cycle round, `d + 2` in the `b` round. It ends at
   `(r_addr, r_cycle, b*)` with the prover's `ra_i'~`, `wa_i'~` (digit form, as in 4.2), the
   words `rv'^`, `wv'^`, `inc'^` at `(r_cycle, b*)`, and `v = Val'~(r_addr, r_cycle, b*)`.
3. **The virtual `Val'`.** Its `b = 0` half is the memory, `Init(k) + sum_{j' < j} wa(k, j')
   inc(j')`. Its `b = 1` half, which the first sum-check never reads (factor `1 + b`), is defined
   as `Init(k) + sum_{j' < j} inc'(j', 1)`: the increment column's own blinding word. Then

       v = Init~(r_addr) + (1 + b*) S_0 + b* N,   N = sum_j' inc'^(j', 1) LT~(j', r_cycle),

   and `N` is a `GF(2)`-linear functional of `inc`'s blinding bits, so `v` is uniform whenever
   that functional spans jointly with `inc`'s other revealed functionals. (A product
   `wa'(., 1) inc'(., 1)` there instead would make `v` quadratic in blinding bits, outside the
   bijection argument.)
4. **Second sum-check** (masked) over `(j', beta)`, `tau + 1` rounds, claimed sum
   `v + Init~(r_addr)`:

       sum eq(b*, beta) LT~(j', r_cycle) inc'^(j', beta) [ (1 + beta) prod_i wa_i'~(x_i, j', beta) + beta ]

   which is `(1 + b*) S_0 + b* N` by the definition in 3. Degrees `d + 2` per cycle round,
   `d + 3` in the `beta` round. It ends at `(r_2, beta*)` with `wa_i'~` and `inc'^` there.
5. **Lane reduction** (masked) of the word claims `rv'^, wv'^, inc'^` at `(r_cycle, b*)` and
   `inc'^` at `(r_2, beta*)`, as in 4.2, ending at a lane point `l`.
6. Output: the digit claims at `(r_cycle, b*)` and `(r_2, beta*)`, the lane claims at
   `(l, r_cycle, b*)` and `(l, r_2, beta*)`, and the three sets of mask queries.

Soundness is that of section 4 plus the `b` rounds: one more round of degree `d + 2` and one of
degree `d + 3`, and the masked sum-checks' own terms (the mask commitment's binding and the
`rho` challenge, `zk_sumcheck` module documentation).

### 8.3 Why it is zero-knowledge, and the span condition

The view is: three masked sum-check transcripts, the prover's final values, and what the
caller's openings reveal. The masked transcripts are simulated from `(H, f(r))` of each; `H_1 = 0`
is public, `f_1`, `H_2 = v + Init~`, `f_2`, `H_3`, `f_3` are functions of the final values and
public coins. The final values are, for every column, `GF(2)`-linear functionals of that column's
blinding bits scaled by `b*` or `beta*` (both nonzero except with probability `2 / 2^320`), and
`v`, whose blinding part is `b* N` with `N` a functional of `inc`'s blinding bits. Blinding bits
of different columns are independent. So the view is simulatable whenever, for each column, the
`GF(2)`-linear map from its blinding bits to all its revealed functionals is onto. For `inc` with
the hiding opening's 64 lanes per claim, the functionals of lane `u`'s blinding bits are
`eq(r_cycle, .)`, `eq(r_2, .)` and `LT~(., r_cycle)`: rank 960 out of the segment's `T` blinding
bits per lane, so `T >= 960` is necessary and the prover checks the rank at run time, refusing
(costing completeness, never hiding) when it fails. In particular a 32-cycle trace cannot be
proved in zero knowledge this way; the address bit columns, whose low six variables are cycle
bits, need `T / 64 >= 640` per lane for two claim points.

**The check as implemented.** After the second sum-check the prover forms, for each cycle `j`,
the vector `(eq(r_cycle, j), eq(r_2, j), LT~(j, r_cycle))` of `GF(2)^960` (three `GF(2^320)`
values as bit strings) and refuses with `TwistError::BlindingSpan` unless these `T` vectors have
rank 960 and `b*`, `beta*` are nonzero. Rank 960 is exactly "the map from one lane's `T` blinding
bits to the three functionals is onto"; the functionals are the same for every lane, so one rank
serves all 64, and lanes have disjoint blinding bits. This is per lane, which is stronger than
needed for `LT~`: `v` reveals only `sum_u X^u` of the lanes' `LT~` values. The list of 8.3 is
complete for `inc`: the words `inc'^` that the prover sends at `(r_cycle, b*)` and `(r_2, beta*)`
and the lane-reduction values are functions of the lanes the two openings reveal, and every
sum-check value is a function of the final values and public coins. At `T = 512` the prover
refuses; at `T = 1024` random points reach 960 (and `r_2 = r_cycle` stops at 640).

The address bit columns and `rv`, `wv` reveal nothing in Twist beyond the lanes their openings
reveal (the digit and word values sent are functions of those lanes). `wa` has two claims, at
`(r_cycle, b*)` and `(r_2, beta*)`:

* Under trace-packed / OTP-blinded openings (`ZkSlab`, `ZK-Ligero`, `ZkBaseFold`), which never
  reveal individual lanes, `wa_blinding_rank(&eq_cycle, &eq_r2) == 640` (`T >= 640`, `log T >= 10`)
  is enforced directly inside `prove_zk` / `prove_zk_continuation` (and also checked by
  `dsig-slab`'s `check_regions`).
* Under 64-lane `zk_bitpcs` openings, `ZkSpanMode::LaneRevealing` (`prove_zk_with_span_mode` /
  `prove_zk_continuation_with_mode`) enforces `wa_joint_blinding_spans` (per-lane joint rank 640
  over `wa`'s `T / 64` blinding bits per lane, `T >= 40960`, `log T >= 16`) directly inside the
  prover, closing the caller-side footgun.

### 8.4 Implementation and tests

`prove_zk(params, init, witness, masks, t)` takes a `ZkWitness` (the trace and its blinding
halves in the layout of `TwistWitness`) and three `Char2Mask` of degrees `mask_degrees(params)`:
the first sum-check has `log K` address rounds of degree 2 and `log T + 1` rounds of degree
`d + 2`, the second `log T` rounds of degree `d + 2` and one of degree `d + 3`, the lane reduction
six of degree 2. It returns the proof, the claims on the blinded columns (last coordinate `b`)
and the three `MaskQueries`; `verify_zk` returns the same two lists. The caller absorbs the column
and mask commitments before the call, opens the claims with a hiding opening and the mask queries
against the mask commitment. The address rounds of the first sum-check are the plain prover's
(`O(T log K)` per round, no `K x T` table) plus the `Z_0` term in closed form; the cycle, `b`, and
second sum-check rounds are dense over `(j, b)`, `5 + 2d` tables of `2T` extension elements.

Tested (`crates/dsig-twist/src/zk_tests.rs`, `T = 1024` and `2048`):

* honest round trips on zero and random images; every claim holds on the blinded columns and
  fails with the blinding half replaced by the data; the mask queries are `g_k(r_k)`;
* the round degrees are exact (every honest round polynomial has a nonzero leading coefficient
  at the degree of `mask_degrees`);
* the first sum-check's round polynomials equal those of the summand of 8.2 transcribed over
  explicit tables on `(k, j, b)`, with `Val'` built cell by cell from its definition;
* falsifiers: the stale read, the misplaced write, the forged image and the reversed trace are each
  rejected, and each is accepted with exactly the one check that catches it dropped (`ZkMode`);
  a prover that moves its mask values after the rounds is accepted by `verify_zk` with true
  claims and caught only by the mask queries; a prover that forges the final values is accepted
  by `verify_zk` with matching mask queries and caught only by the claims; changing any element
  of an honest proof is rejected;
* the span refusal at `T = 512`, and the rank function on independent and on coinciding points;
* each of the three masked transcripts of an honest run is the output of `zk_sumcheck::simulate`
  on the public `(H, f(r))` for the run's coins, under the mask the bijection
  (`char2_masked_sumcheck_simulator_bijection`) assigns to the prover's.

### 8.5 Committed `Init -> Final` zero-knowledge `umem` continuations

`prove_zk_continuation` / `verify_zk_continuation` (with `crates/dsig-twist/src/umem.rs` and
`dsig_slab::twist::UmemTwistZk`) eliminate both the `O(K)` cleartext `Init` scan and any
in-circuit boundary hashing:

* Both `Init'` and `Final'` are blinded `6 + log K + 1`-variable bit tables (`M(u, k)` in `b = 0`,
  uniform `B(u, k)` in `b = 1`), committed with hiding `ZkBaseFold` (`log K >= 3`, supporting
  one-shot multi-claim openings across adjacent turns) or `ZkBitPcs` (`log K >= 11`, QROM-128).
* In the first sum-check, `Val'(k, j, 1) = Init'(k, 1) + sum_{j' < j} inc'(j', 1)` so `Val'`
  remains linear in the independent blinding halves `(B_init, B_inc)`.
* After absorbing `v = Val'~(r_addr, r_cycle, b*)`, the verifier draws a batching challenge `h`
  and runs ONE unified second sum-check over `(j', beta)` (claimed sum `v`, same `mask_degrees`,
  zero extra rounds or claims on `wa`/`inc`):

      sum eq(b*, beta) [ Z_0(j') Init'^(r_addr, beta) + LT~(j', r_cycle) inc'^(j', beta) ((1 + beta) prod_i WA_i' + beta) ]
        + h (1 + beta) [ Z_0(j') (Final'^(r_addr, beta) + Init'^(r_addr, beta)) + inc'^(j', beta) prod_i WA_i' ]

  Querying `Init'` and `Final'` ONLY at `(r_addr, beta*)` (never at both `b*` and `beta*`) avoids
  any 2-point unblinding leak on `M_init~(r_addr)`, while `inc`'s independent `b* N` keeps `v`
  jointly uniform with `Init'^(r_addr, beta*)`. The lane reduction batches `[rv, wv, inc1, inc2,
  final (, init)]` into one 6-round sum-check, leaving `BoundaryClaim`s at `(lane, r_addr, beta*)`.
* `boundary_blinding_rank` enforces full joint `GF(2)`-rank `640` (single turn, `log K >= 4`) and
  `1280` (two chained turns opening one shared `R_1`, `log K >= 5`) before opening any commitment.

OPEN:

* the one-hot variant (orthogonality and link terms, the address bit columns' blinding);
* a Lean statement of the composed simulator (the three masked sum-checks, the final values and
  the openings), and a test of a whole simulated proof: the simulation is checked per sum-check
  for fixed coins, not for the Fiat–Shamir proof;
* a prover without the dense tables of the cycle rounds, which hold `(5 + 2d) 2T` extension
  elements at once.

# Twist: a read/write memory argument over the binary tower

`crates/dsig-twist` implements the Twist memory-checking PIOP of Setty and Thaler
("Twist and Shout: Faster memory checking arguments", ePrint 2025/105, Figure 9 and Section 8)
over `GF(2)` bit columns with challenges in `BinExt = GF(2^320)`.

Sections 1 to 4 fix the construction. Section 5 (soundness, mechanised in
`lean/Dsig/Piop/Twist*.lean`), section 6 (measurements) and section 7 (how a zkVM consumes
the crate) are filled in as those pieces land; anything not yet done is marked OPEN.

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

`inc_j = wv_j + Val(wa_j, j)` is the only column that exists purely for Twist. It is one word
per cycle (not a `K x T` table as in Figure 9 of the paper, which relies on a commitment that
is free on zeros): the paper's `Inc(k, j)` is the virtual product `wa(k, j) * inc(j)`.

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

(S) and (O) together hold iff `A_i(., j)` is a unit vector: (O) is an identity of polynomials
multilinear in `x` and in `y`, and comparing it on Boolean `(x, y) = (k, l)` gives
`A_i(k, j) A_i(l, j) = [k = l] A_i(k, j)`, so at most one entry is 1; (S) makes the number of
ones odd. Given unit vectors, (R) and (W) for all `j` hold iff the trace is consistent
(induction on `j`; Lean: `Dsig.Piop.Twist`).

### 4.2 Sum-checks

1. The verifier draws `r' in E^tau`, `rho, sigma in E^kappa` and batching scalars. The prover
   sends `rv^(r')`, `wv^(r')`, `inc^(r')`, and for each wide digit column `A` the value
   `L_A = sum_j eq(r', j) A~(rho_i, j) A~(sigma_i, j)`.
2. **Address-and-cycle sum-check** over `(k, j)`, `kappa + tau` rounds, address bits first:

       sum_{k, j} eq(r', j) * [ ra(k, j) Val(k, j) + g * wa(k, j) Val(k, j)
            + sum_A ( g_{A,1} + g_{A,2} q_i(k_i) ) * A(k_i, j) * Z_i(k) ]
       = rv^(r') + g * (wv^(r') + inc^(r')) + sum_A ( g_{A,1} + g_{A,2} L_A )

   with `q_i(k_i) = eq(rho_i, k_i) eq(sigma_i, k_i)` and `Z_i(k) = prod_{b not in digit i} (1 + k_b)`
   (the selector of `k = 0` outside digit `i`; summing a digit-`i` term over the other address
   bits without it would multiply by a power of two, which is zero here). Round degree is 3 in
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

OPEN: filled in with the Lean development.

## 6. Measurements

OPEN.

## 7. Use from a zkVM

OPEN.

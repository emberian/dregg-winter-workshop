import Dsig.Crypto.Ring71CrtChunks0
import Dsig.Crypto.Ring71CrtChunks1
import Dsig.Crypto.Ring71CrtChunks2
import Dsig.Crypto.Ring71CrtChunks3
import Dsig.Crypto.Ring71CrtChunks4
import Dsig.Crypto.Ring71CrtMutations

/-!
# `Dsig.Crypto.Ring71Crt` — the 144-slot product circuit of `ring71.rs` is the product of `Phi_71`

`crt_forward` evaluates a reduced element at 144 points (`<w_128>` and the coset `w_2048 <w_16>`),
the slots are multiplied pointwise, and `crt_reduce` maps the 144 slots back to 70 coefficients.
`Dsig.Crypto.Ring71CrtData` holds the points and the columns `crt_reduce(e_s)`, generated from the
Rust maps by `ring71::tests::crt_certificate_is_the_lean_data`, which also checks that the Rust
maps are those data on a basis (both are linear).

* `crt71_chunk_k`, `k < 35`: the kernel checks `sum_s x_s^d • col_s = X^d` in `K m71` for
  `4k <= d < 4k + 4`, one declaration per chunk. One declaration for all 140 degrees was killed at
  20 GB; a chunk starts from `x_s^(4k)` by `Nat.pow` and `X^(4k)` by `K.mulX` (`stFast`,
  `iterMulX`), which `stAt_eq_stFast` and `npow_X_eq_iterMulX` identify with `stAt` and `npow`.
  The chunks live in `Ring71CrtChunks0`–`4` (seven each) so that `lake` checks them in parallel;
  the shared definitions are in `Ring71CrtCore`, the mutations in `Ring71CrtMutations`.
* `crt71_mul`: hence for all `a, b` in `Fp61[X] / Phi_71` the circuit computes `a * b`
  (`Dsig.BinField.circ_eq_mul_of_chunks`; products of reduced elements have 139 coefficients, and
  the check covers 140 degrees).
* Rejected mutations: one column coefficient off by one, one point off by one, and the 128 slots
  of `<w_128>` without the coset (a modulus of degree 128 < 139) each fail chunk 0.
-/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunks : ∀ k, k < 35 →
    chkLoop m71 4 (stAt m71 crt71 (4 * k)) (npow (K.X m71) (4 * k)) = true := by
  intro k hk
  rw [stAt_eq_stFast, npow_X_eq_iterMulX]
  match k, hk with
  | 0, _ => exact crt71_chunk_0
  | 1, _ => exact crt71_chunk_1
  | 2, _ => exact crt71_chunk_2
  | 3, _ => exact crt71_chunk_3
  | 4, _ => exact crt71_chunk_4
  | 5, _ => exact crt71_chunk_5
  | 6, _ => exact crt71_chunk_6
  | 7, _ => exact crt71_chunk_7
  | 8, _ => exact crt71_chunk_8
  | 9, _ => exact crt71_chunk_9
  | 10, _ => exact crt71_chunk_10
  | 11, _ => exact crt71_chunk_11
  | 12, _ => exact crt71_chunk_12
  | 13, _ => exact crt71_chunk_13
  | 14, _ => exact crt71_chunk_14
  | 15, _ => exact crt71_chunk_15
  | 16, _ => exact crt71_chunk_16
  | 17, _ => exact crt71_chunk_17
  | 18, _ => exact crt71_chunk_18
  | 19, _ => exact crt71_chunk_19
  | 20, _ => exact crt71_chunk_20
  | 21, _ => exact crt71_chunk_21
  | 22, _ => exact crt71_chunk_22
  | 23, _ => exact crt71_chunk_23
  | 24, _ => exact crt71_chunk_24
  | 25, _ => exact crt71_chunk_25
  | 26, _ => exact crt71_chunk_26
  | 27, _ => exact crt71_chunk_27
  | 28, _ => exact crt71_chunk_28
  | 29, _ => exact crt71_chunk_29
  | 30, _ => exact crt71_chunk_30
  | 31, _ => exact crt71_chunk_31
  | 32, _ => exact crt71_chunk_32
  | 33, _ => exact crt71_chunk_33
  | 34, _ => exact crt71_chunk_34
  | k + 35, h => exact absurd h (by omega)

/-- **The 144-multiplication circuit of `ring71.rs` is the product of `Fp61[X] / Phi_71`.** -/
theorem crt71_mul (a b : K m71) :
    lin m71 crt71 (fun x => mul (peval x a.1) (peval x b.1)) = mul a b := by
  have hb : b.1 ≠ [] := fun h => by
    have := b.2; rw [h, m71_length] at this; exact absurd this (by decide)
  have := circ_eq_mul_of_chunks m71 crt71 4 35 crt71_chunks a.1 b.1 hb
    (by rw [a.2, b.2, m71_length]; decide)
  rwa [red_mk_val, red_mk_val] at this

end Dsig.BinField

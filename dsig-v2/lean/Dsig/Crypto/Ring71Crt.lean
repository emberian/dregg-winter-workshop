import Dsig.Crypto.Ring71CrtPacked
import Dsig.Crypto.Ring71CrtMutations

/-!
# `Dsig.Crypto.Ring71Crt` — the 144-slot product circuit of `ring71.rs` is the product of `Phi_71`

`crt_forward` evaluates a reduced element at 144 points (`<w_128>` and the coset `w_2048 <w_16>`),
the slots are multiplied pointwise, and `crt_reduce` maps the 144 slots back to 70 coefficients.
`Dsig.Crypto.Ring71CrtData` holds the points and the columns `crt_reduce(e_s)`, generated from the
Rust maps by `ring71::tests::crt_certificate_is_the_lean_data`, which also checks that the Rust
maps are those data on a basis (both are linear).

* `crt71_powers`: `sum_s x_s^d • col_s = X^d` in `K m71` for every `d < 140`. The kernel evaluates
  one check, `CrtPack.chkAll`, on integers: each column packed into one number, each degree 144
  products and 70 digits (`Dsig.Crypto.Ring71CrtPacked`, whose `chkAll_sound` is the general
  statement). The list arithmetic over `Fp61` that this replaces took 35 declarations in five
  modules of two to four minutes each.
* `crt71_chunks`: the same fact as the chunk loop `chkLoop` reports it (`chkLoop_complete`).
* `crt71_mul`: hence for all `a, b` in `Fp61[X] / Phi_71` the circuit computes `a * b`
  (`Dsig.BinField.circ_eq_mul_of_chunks`; products of reduced elements have 139 coefficients, and
  the check covers 140 degrees).
* Rejected mutations (`Ring71CrtMutations`): one column coefficient off by one, one point off by
  one, and the 128 slots of `<w_128>` without the coset (a modulus of degree 128 < 139) each fail
  the chunk loop at degree 0.
-/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_powers : ∀ d, d < 140 → lin m71 crt71 (fun x => npow x d) = npow (K.X m71) d :=
  CrtPack.chkAll_sound crt71Pts crt71Cols crt71_data_shape 140 (by decide +kernel)

theorem crt71_chunks : ∀ k, k < 35 →
    chkLoop m71 4 (stAt m71 crt71 (4 * k)) (npow (K.X m71) (4 * k)) = true := fun k hk =>
  chkLoop_complete m71 crt71 4 (4 * k) fun j hj => crt71_powers (4 * k + j) (by omega)

/-- **The 144-multiplication circuit of `ring71.rs` is the product of `Fp61[X] / Phi_71`.** -/
theorem crt71_mul (a b : K m71) :
    lin m71 crt71 (fun x => mul (peval x a.1) (peval x b.1)) = mul a b := by
  have hb : b.1 ≠ [] := fun h => by
    have := b.2; rw [h, m71_length] at this; exact absurd this (by decide)
  have := circ_eq_mul_of_chunks m71 crt71 4 35 crt71_chunks a.1 b.1 hb
    (by rw [a.2, b.2, m71_length]; decide)
  rwa [red_mk_val, red_mk_val] at this

end Dsig.BinField

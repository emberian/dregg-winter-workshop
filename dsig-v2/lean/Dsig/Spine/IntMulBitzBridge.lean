import Dsig.Spine.IntMulBitz
import Dsig.Piop.TwistOneBit

/-!
# `Dsig.Spine.IntMulBitzBridge` — the partial sums of a BitZ front and the zero-check's claims

The zero-check of a BitZ front ends in claims over `Z / q` on the rows' values at a point
`ρ = (ρ_lo, ρ_hi)`; the exponent forest proves integer partial sums of the rows' bits. This module
is the arithmetic between the two (`dsig_slab::intmul::bitz_proto`, steps 2 and 3):

* the bit with weight `abar = (λ 2^s e_lo).val` in column `j` (the canonical representative of
  its weight, a natural below `q`), summed over the bits of a column, is the column's partial sum
  `A j`; the receiver weighs column `j` by `c j = (e_hi j).val`;
* `ofNat_partial_query`: the residue of `Σ_j c j * A j` is `Σ_j e_hi j * Σ_i e_lo i * λ * val(i, j)`
  over `Z / q`, the combined claim `λ ã(ρ)` of the zero-check when `e_lo ⊗ e_hi = eq(ρ, ·)`.

So `query_of_columns` (`Dsig.Spine.IntMulBitz`) turns the forest's columns into the zero-check's
claim, and a false claim there is a false integer query.
-/

namespace Dsig.Spine.IntMulBitzBridge

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.PrimeField
open Dsig.Spine.IntMulBitz (q wsum)

set_option autoImplicit false

/-- `Σ_{i < n} f i` over the naturals. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n

variable {p : Nat} [PrimeModulus p]

/-- The residue map takes sums to sums. -/
theorem ofNat_nsum (f : Nat → Nat) : ∀ n, (PField.ofNat (nsum f n) : PField p) = sumTo (fun i => PField.ofNat (f i)) n
  | 0 => rfl
  | n + 1 => by
    show PField.ofNat (nsum f n + f n) = add (sumTo (fun i => PField.ofNat (f i)) n) (PField.ofNat (f n))
    rw [PField.ofNat_add, ofNat_nsum f n]

/-- An element is the residue of its representative. -/
theorem ofNat_val (a : PField p) : PField.ofNat a.val = a :=
  PField.ext (by rw [PField.ofNat_val, PField.val_of_lt])

/-- The value of the low `w` bits of `v` from its bits. -/
def bitsOf (v : Nat) (w : Nat) : Nat := nsum (fun s => 2 ^ s * (v / 2 ^ s % 2)) w

theorem bitsOf_eq (v : Nat) : ∀ w, bitsOf v w = v % 2 ^ w
  | 0 => by simp [bitsOf, nsum, Nat.mod_one]
  | w + 1 => by
    show nsum (fun s => 2 ^ s * (v / 2 ^ s % 2)) w + 2 ^ w * (v / 2 ^ w % 2) = v % 2 ^ (w + 1)
    have ih : nsum (fun s => 2 ^ s * (v / 2 ^ s % 2)) w = v % 2 ^ w := bitsOf_eq v w
    rw [ih, Nat.pow_succ, Nat.mod_mul, Nat.add_comm]

/-- A bit's weighted residue: `(c 2^s).val * bit` has the residue `c * 2^s * bit`. -/
theorem ofNat_weight_bit (c : PField p) (s b : Nat) :
    (PField.ofNat ((mul c (PField.ofNat (2 ^ s))).val * b) : PField p) = mul c (PField.ofNat (2 ^ s * b)) := by
  rw [PField.ofNat_mul, ofNat_val, PField.ofNat_mul (2 ^ s) b, LawfulCommRing.mul_assoc]

/-- **A word's weighted bits sum to its weighted residue**: with the canonical weights
`(c 2^s).val` on the bits `s < w` of `v`, the residue of the sum is `c * v` for `v < 2^w`. -/
theorem ofNat_word (c : PField p) (v w : Nat) (hv : v < 2 ^ w) :
    (PField.ofNat (nsum (fun s => (mul c (PField.ofNat (2 ^ s))).val * (v / 2 ^ s % 2)) w) : PField p)
      = mul c (PField.ofNat v) := by
  rw [ofNat_nsum]
  have h : ∀ s, (PField.ofNat ((mul c (PField.ofNat (2 ^ s))).val * (v / 2 ^ s % 2)) : PField p)
      = mul c (PField.ofNat (2 ^ s * (v / 2 ^ s % 2))) := fun s => ofNat_weight_bit c s _
  rw [sumTo_congr w (fun s _ => h s), sumTo_mul_left,
    ← ofNat_nsum (fun s => 2 ^ s * (v / 2 ^ s % 2)) w]
  show mul c (PField.ofNat (bitsOf v w)) = _
  rw [bitsOf_eq, Nat.mod_eq_of_lt hv]

/-- **The columns' query is the combined claim.** Column `j`'s partial sum over `L` words of `w`
bits, word `i` of column `j` being `val i j < 2^w` with weight `c i * 2^s` on its bit `s`
(canonical representatives), and the receiver's column weights `(e j).val`: the residue of
`Σ_j (e j).val * A j` is `Σ_j e j * Σ_i c i * val i j`. -/
theorem ofNat_partial_query (e c : Nat → PField p) (val : Nat → Nat → Nat) (L w C : Nat)
    (hv : ∀ i j, val i j < 2 ^ w) :
    (PField.ofNat (wsum (fun j => (e j).val)
        (fun j => nsum (fun i => nsum (fun s => (mul (c i) (PField.ofNat (2 ^ s))).val * (val i j / 2 ^ s % 2)) w) L) C)
      : PField p)
      = sumTo (fun j => mul (e j) (sumTo (fun i => mul (c i) (PField.ofNat (val i j))) L)) C := by
  induction C with
  | zero => rfl
  | succ C ih =>
    show PField.ofNat (wsum _ _ C + (e C).val * nsum _ L) = add (sumTo _ C) _
    rw [PField.ofNat_add, ih, PField.ofNat_mul, ofNat_val, ofNat_nsum]
    congr 2
    exact sumTo_congr L (fun i _ => ofNat_word (c i) (val i C) w (hv i C))

end Dsig.Spine.IntMulBitzBridge

#assert_std_axioms Dsig.Spine.IntMulBitzBridge.ofNat_partial_query Dsig.Spine.IntMulBitzBridge.ofNat_word

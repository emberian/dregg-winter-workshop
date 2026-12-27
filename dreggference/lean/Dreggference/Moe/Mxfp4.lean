-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `MXFP4` weights as integers

The OCP Microscaling format's 4-bit blocks (`dsig_projection::mxfp4`): 32 `E2M1` elements, low nibble first, with one `E8M0` scale
byte `b` for `2^(b - 127)`. Twice an element is a small integer (`twice`), so a weight is an integer in units of `2^(bias - 128)`
(`weight_value`) and a row's product with integers is one integer, with nothing rounded in between.

* `nibbles_repack`: the 32 codes are the 16 bytes, at their places.
* `dot_bound`: `|∑ x w| ≤ n X W`, so the products of a network fit strictly below `p / 2` (`network_fits`).
* `residue_is_integer`: a claimed product that is the true one modulo the proof's prime, both below `p / 2`, is the true one.
* `dot_residue_is_integer`: composes `dot_bound`, `network_fits`, and `residue_is_integer` for rows up to 8,192 columns.
* `divide_nearest`, `nearest_unique`: the rounding between products is to the nearest integer, ties to even, and no other integer
  meets that description. Its executable form is the Rust's `net::divide`.
-/

namespace Dreggference.Moe.Mxfp4
set_option autoImplicit false

/-- Twice the element of a code (Rust `TWICE`). -/
def twice (c : Fin 16) : Int :=
  let m : Int := #[0, 1, 2, 3, 4, 6, 8, 12][c.val % 8]'(Nat.mod_lt _ (by decide))
  if c.val < 8 then m else -m

/-- The element of a code by the specification's fields: sign, two bits of exponent with bias 1, one of mantissa; twice it, to stay in
the integers. A zero exponent is subnormal. -/
def ofFields (sign exponent mantissa : Nat) : Int :=
  (if sign = 1 then -1 else 1) * (if exponent = 0 then (mantissa : Int) else (2 + mantissa) * 2 ^ (exponent - 1))

theorem twice_is_e2m1 : ∀ c : Fin 16, twice c = ofFields (c.val / 8) (c.val / 2 % 4) (c.val % 2) := by decide

theorem twice_bound : ∀ c : Fin 16, (twice c).natAbs ≤ 12 := by decide

structure Block where
  payload : Vector UInt8 16
  scale : UInt8

/-- The code of element `i`. -/
def Block.code (b : Block) (i : Fin 32) : Fin 16 :=
  let byte := (b.payload[i.val / 2]'(by omega)).toNat
  ⟨(if i.val % 2 = 0 then byte else byte / 16) % 16, Nat.mod_lt _ (by decide)⟩

theorem nibbles_repack (b : Block) (i : Fin 16) :
    (b.code ⟨2 * i.val, by omega⟩).val + 16 * (b.code ⟨2 * i.val + 1, by omega⟩).val = b.payload[i].toNat := by
  simp only [Block.code]
  simp only [show 2 * i.val / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega,
    ite_eq_left (show 2 * i.val % 2 = 0 by omega), ite_eq_right (show ¬(2 * i.val + 1) % 2 = 0 by omega)]
  have := b.payload[i.val].toNat_lt
  change _ = b.payload[i.val].toNat
  omega

/-- The scale byte of the unit, and the largest shift above it. -/
def bias : Nat := 103
def maxShift : Nat := 28

/-- Blocks that are weights in this unit. NaN (255) is not. -/
def Block.Ok (b : Block) : Prop := bias ≤ b.scale.toNat ∧ b.scale.toNat ≤ bias + maxShift

def Block.weight (b : Block) (i : Fin 32) : Int := twice (b.code i) * 2 ^ (b.scale.toNat - bias)

/-- The element's value, `twice / 2 * 2^(scale - 127)`, is the weight in units of `2^(bias - 128)`: over the common denominator
`2^128`. -/
theorem weight_value (b : Block) (ok : b.Ok) (i : Fin 32) :
    b.weight i * 2 ^ bias = twice (b.code i) * 2 ^ b.scale.toNat := by
  rw [Block.weight, Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel ok.1]

theorem weight_bound (b : Block) (ok : b.Ok) (i : Fin 32) : (b.weight i).natAbs ≤ 12 * 2 ^ maxShift := by
  rw [Block.weight, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (twice_bound _) (Nat.pow_le_pow_right (by decide) (by have := ok.2; omega))

/-- The checked subtraction and shift limit of the projection decoder. -/
def Block.unitShift (b : Block) : Option Nat :=
  if b.scale.toNat < bias then none
  else
    let s := b.scale.toNat - bias
    if s ≤ maxShift then some s else none

theorem ok_of_unitShift {b : Block} {s : Nat} (h : b.unitShift = some s) :
    b.Ok ∧ s = b.scale.toNat - bias := by
  simp only [Block.unitShift] at h
  split at h
  · contradiction
  split at h
  · exact ⟨⟨by omega, by omega⟩, (Option.some.inj h).symm⟩
  · contradiction

/-- `dsig_projection::mxfp4` also accepts a signed-zero block in a
different unit, with shift zero. Even then 255 is rejected. -/
def Block.decodeShift (b : Block) : Option Nat :=
  match b.unitShift with
  | some s => some s
  | none =>
    if b.scale != 255 && (List.finRange 16).all (fun i => (b.payload[i] &&& 0x77) == 0)
    then some 0 else none

private theorem zero_byte : ∀ v : UInt8, v &&& 0x77 = 0 →
    twice ⟨v.toNat % 16, Nat.mod_lt _ (by decide)⟩ = 0 ∧
    twice ⟨v.toNat / 16 % 16, Nat.mod_lt _ (by decide)⟩ = 0 := by decide

/-- Exact scaled value and range of the integer the decoder uses, in
both branches. A zero payload does not imply that its raw scale fits. -/
theorem decoded_weight {b : Block} {s : Nat} (h : b.decodeShift = some s) (i : Fin 32) :
    let z := twice (b.code i) * 2 ^ s
    z * 2 ^ bias = twice (b.code i) * 2 ^ b.scale.toNat ∧ z.natAbs ≤ 12 * 2 ^ maxShift := by
  unfold Block.decodeShift at h
  cases shift : b.unitShift with
  | some t =>
    rw [shift] at h
    cases h
    obtain ⟨valid, eq⟩ := ok_of_unitShift shift
    rw [eq]
    exact ⟨weight_value b valid i, weight_bound b valid i⟩
  | none =>
    simp only [shift] at h
    split at h
    · next check =>
      have bytes := (Bool.and_eq_true_iff.mp check).2
      let j : Fin 16 := ⟨i.val / 2, by omega⟩
      have zero := zero_byte b.payload[j]
        (beq_iff_eq.mp (List.all_eq_true.mp bytes j (List.mem_finRange j)))
      have elem : twice (b.code i) = 0 := by
        by_cases even : i.val % 2 = 0
        · simp only [Block.code, even, ↓reduceIte]
          exact zero.1
        · simp only [Block.code, even, ↓reduceIte]
          exact zero.2
      simp [elem]
    · contradiction

#assert_std_axioms ok_of_unitShift decoded_weight

def dot (l : List (Int × Int)) : Int := (l.map fun p => p.1 * p.2).sum

theorem dot_bound (X W : Nat) : ∀ l : List (Int × Int), (∀ p ∈ l, p.1.natAbs ≤ X ∧ p.2.natAbs ≤ W) →
    (dot l).natAbs ≤ l.length * (X * W)
  | [], _ => by simp [dot]
  | p :: l, h => by
    have ih := dot_bound X W l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have : (p.1 * p.2).natAbs ≤ X * W := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hp.1 hp.2
    have e : dot (p :: l) = p.1 * p.2 + dot l := rfl
    rw [e, List.length_cons, Nat.succ_mul]
    omega

/-- The proof's prime. -/
def p : Int := 2 ^ 61 - 2 ^ 54 + 1

/-- Strict magnitude bound `⌊p / 2⌋` (`dsig_projection::P61 / 2` in Rust). -/
def maxAbs : Nat := (p / 2).toNat

/-- Rows of up to 8,192 columns, 16-bit activations, any weights of the format: strictly below `p / 2`. -/
theorem network_fits {n X W : Nat} (hn : n ≤ 8192) (hX : X ≤ 2 ^ 15) (hW : W ≤ 12 * 2 ^ maxShift) : n * (X * W) < maxAbs :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hn (Nat.mul_le_mul hX hW)) (by decide)

theorem residue_is_integer {y t : Int} (hy : y.natAbs < maxAbs) (ht : t.natAbs < maxAbs) (same : (y - t) % p = 0) : y = t := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero same
  unfold maxAbs p at *
  omega

/-- End-to-end composition: any bounded inner product of at most 8,192 MXFP4 weights with 16-bit activations
    matches a claimed integer `< maxAbs` whenever their residues agree modulo `p`. -/
theorem dot_residue_is_integer {l : List (Int × Int)} {y : Int}
    (hlen : l.length ≤ 8192)
    (hvals : ∀ q ∈ l, q.1.natAbs ≤ 2 ^ 15 ∧ q.2.natAbs ≤ 12 * 2 ^ maxShift)
    (hy : y.natAbs < maxAbs)
    (same : (y - dot l) % p = 0) : y = dot l :=
  residue_is_integer hy (Nat.lt_of_le_of_lt (dot_bound _ _ l hvals) (network_fits hlen (Nat.le_refl _) (Nat.le_refl _))) same

/-- Without the bound, the product plus the prime is a second integer with the same residue. -/
#tooth tooth_unbounded_product : ((5 + p) - 5) % p = 0 ∧ 5 + p ≠ 5 := by decide

/-! ## The rounding -/

/-- `n / d` to the nearest integer, ties to even. -/
def divide (n d : Int) : Int :=
  let q := n / d
  let r := n % d
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

def Nearest (n d q : Int) : Prop :=
  2 * (n - q * d) ≤ d ∧ -d ≤ 2 * (n - q * d) ∧ ((2 * (n - q * d) = d ∨ 2 * (n - q * d) = -d) → q % 2 = 0)

theorem divide_nearest (n : Int) {d : Int} (hd : 0 < d) : Nearest n d (divide n d) := by
  have h0 := Int.emod_nonneg n (Int.ne_of_gt hd)
  have h1 := Int.emod_lt_of_pos n hd
  have e : n / d * d + n % d = n := by rw [Int.mul_comm]; exact Int.mul_ediv_add_emod n d
  unfold divide Nearest
  dsimp only
  split
  · rw [Int.add_mul, Int.one_mul]
    omega
  · omega

theorem nearest_unique {n d q q' : Int} (hd : 0 < d) (h : Nearest n d q) (h' : Nearest n d q') : q = q' := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  have far : ∀ {u v : Int}, u < v → u * d + d ≤ v * d := fun {u v} l => by
    have := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ v by omega) (Int.le_of_lt hd)
    rwa [Int.add_mul, Int.one_mul] at this
  have next : ∀ {u v : Int}, u + 2 ≤ v → u * d + 2 * d ≤ v * d := fun {u v} l => by
    have := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt hd)
    rwa [Int.add_mul] at this
  rcases Int.lt_trichotomy q q' with l | l | l
  · have f := far l
    by_cases two : q + 2 ≤ q'
    · have := next two; omega
    · have := c (.inl (by omega)); have := c' (.inr (by omega)); omega
  · exact l
  · have f := far l
    by_cases two : q' + 2 ≤ q
    · have := next two; omega
    · have := c' (.inl (by omega)); have := c (.inr (by omega)); omega

/-- Ties: 0.5 to 0, 1.5 to 2, -0.5 to 0, -1.5 to -2. -/
example : [divide 1 2, divide 3 2, divide (-1) 2, divide (-3) 2] = [0, 2, 0, -2] := by decide

#assert_std_axioms twice_is_e2m1 nibbles_repack weight_value weight_bound dot_bound network_fits residue_is_integer
  dot_residue_is_integer tooth_unbounded_product divide_nearest nearest_unique

end Dreggference.Moe.Mxfp4

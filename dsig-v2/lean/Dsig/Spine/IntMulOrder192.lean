import Dsig.Spine.IntMulOrder
import Dsig.BinField.K192

/-!
# `Dsig.Spine.IntMulOrder192` — the generator of `GF(2^192)` has order `2^192 - 1`

The same argument in `K192 = GF(2^64)[Z] / (Z^3 + Z + 1)` (`Dsig.BinField.K192`):
`2^192 - 1 = 3^2 · 5 · 7 · 13 · 17 · 97 · 193 · 241 · 257 · 641 · 673 · 65537 · 6700417 ·
22253377 · (2^64 - 2^32 + 1)`, the last prime by Pocklington over `p - 1 = 2^32 · …` (the
factored part `2^32` exceeds `√p`, base `7`), the others by trial division. The generator is the
least element of full order when an element `c₀ + c₁ Z + c₂ Z^2` is ordered by the integer
`c₀ + 2^64 c₁ + 2^128 c₂` (no element with `c₂ = 0, c₁ = 1, c₀ < 8` has full order; those with
`c₁ = c₂ = 0` lie in `GF(2^64)`): `ofWords 8 1 0`, the Rust
`BinExt192([GF2_64(8), GF2_64(1), GF2_64(0)])`. -/

namespace Dsig.Spine.IntMulOrder.F192

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent (HasOrder)
open Dsig.Sidecar.Prime (IsPrime)
open Dsig.Compiler.SlabSum (order)
open Dsig.BinField.GF64 (spread mulP redS redS_xor)
open Dsig.Spine.IntMulOrder (powGoW hasOrder_of_cert enc frobL pmul_self_char2 gf_char2 nat_xor
  spread_add_val spread_mul_val)

open Dsig.BinField.K192 (ofWords)

/-- The coefficients of a square: `(c₀ + c₁ Z + c₂ Z^2)^2 = c₀^2 + c₁^2 Z^2 + c₂^2 Z^4` reduced by
`Z^4 = Z^2 + Z`. -/
def sqL : List GF2_64 → List GF2_64
  | [c0, c1, c2] => [mul c0 c0, mul c2 c2, add (mul c1 c1) (mul c2 c2)]
  | l => l

/-- The coefficients of a product: schoolbook, then `Z^3 = Z + 1`, `Z^4 = Z^2 + Z`. -/
def mulL : List GF2_64 → List GF2_64 → List GF2_64
  | [a0, a1, a2], [b0, b1, b2] =>
    let p0 := mul a0 b0
    let p1 := add (mul a0 b1) (mul a1 b0)
    let p2 := add (add (mul a0 b2) (mul a1 b1)) (mul a2 b0)
    let p3 := add (mul a1 b2) (mul a2 b1)
    let p4 := mul a2 b2
    [add p0 p3, add (add p1 p3) p4, add p2 p4]
  | l, _ => l

theorem mul_self_eq (a : K192) : (mul a a).1 = sqL a.1 := by
  rw [K.mul_val]
  show modg mK192.low (pmul a.1 a.1) = sqL a.1
  rw [modg_congr mK192 (pmul_self_char2 gf_char2 _)]
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [c0, c1, c2], _ =>
    simp [frobL, modg, mulXmod, addHead, sqL, mK192, padd, psmul, List.dropLast,
      List.getLastD, zero_add, add_zero, mul_zero, mul_one, neg_char2 gf_char2]

private instance : Std.Associative (α := GF2_64) add := ⟨add_assoc⟩
private instance : Std.Commutative (α := GF2_64) add := ⟨add_comm⟩

theorem mul_eq (a b : K192) : (mul a b).1 = mulL a.1 b.1 := by
  rw [K.mul_val]
  show modg mK192.low (pmul a.1 b.1) = mulL a.1 b.1
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  match l, hl, l', hl' with
  | [a0, a1, a2], _, [b0, b1, b2], _ =>
    simp [modg, mulXmod, addHead, mulL, mK192, padd, psmul, pmul, List.dropLast,
      List.getLastD, zero_add, add_zero, mul_zero, mul_one, neg_char2 gf_char2]
    refine ⟨?_, ?_⟩ <;> ac_rfl

/-- `sqL` on spread words. -/
def sqN : List Nat → List Nat
  | [c0, c1, c2] => [redS (mulP c0 c0), redS (mulP c2 c2), redS (Nat.xor (mulP c1 c1) (mulP c2 c2))]
  | l => l

/-- `mulL` on spread words. -/
def mulN : List Nat → List Nat → List Nat
  | [a0, a1, a2], [b0, b1, b2] =>
    let p0 := mulP a0 b0
    let p1 := Nat.xor (mulP a0 b1) (mulP a1 b0)
    let p2 := Nat.xor (Nat.xor (mulP a0 b2) (mulP a1 b1)) (mulP a2 b0)
    let p3 := Nat.xor (mulP a1 b2) (mulP a2 b1)
    let p4 := mulP a2 b2
    [redS (Nat.xor p0 p3), redS (Nat.xor (Nat.xor p1 p3) p4), redS (Nat.xor p2 p4)]
  | l, _ => l

theorem sqN_enc (a : K192) : sqN (enc a) = enc (mul a a) := by
  rw [enc, enc, mul_self_eq]
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [c0, c1, c2], _ =>
    simp only [sqL, sqN, List.map, spread_add_val, spread_mul_val, nat_xor, redS_xor]

theorem mulN_enc (a b : K192) : mulN (enc a) (enc b) = enc (mul a b) := by
  rw [enc, enc, enc, mul_eq]
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  match l, hl, l', hl' with
  | [a0, a1, a2], _, [b0, b1, b2], _ =>
    simp only [mulL, mulN, List.map, spread_add_val, spread_mul_val, nat_xor, redS_xor]

/-- The prime factorization of `2^192 - 1`. -/
def orderFactors : List (Nat × Nat) :=
  [(3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (257, 1), (641, 1),
    (673, 1), (65537, 1), (6700417, 1), (22253377, 1), (18446744069414584321, 1)]

theorem prodPow_orderFactors : Dsig.Sidecar.Prime.prodPow orderFactors = order 192 := by
  decide +kernel

/-- Primality chain for the fifteen primes: `2^64 - 2^32 + 1` by Pocklington with base `7` over
the factor `2^32` of `p - 1`, the others by trial division (`√22253377 < 4718`). -/
def orderChain : List Dsig.Sidecar.Prime.Entry :=
  [.trial 2, .trial 3, .trial 5, .trial 7, .trial 13, .trial 17, .trial 97, .trial 193,
    .trial 241, .trial 257, .trial 641, .trial 673, .trial 65537, .trial 6700417,
    .trial 22253377, .pock 18446744069414584321 7 [(2, 32)]]

private theorem orderChain_check : Dsig.Sidecar.Prime.checkChain [] orderChain = true := by
  decide +kernel

private theorem orderFactors_in_chain :
    orderFactors.all (fun f => Dsig.Sidecar.Prime.memB f.1 (orderChain.map (·.n))) = true := by
  decide

theorem orderFactors_prime : ∀ f ∈ orderFactors, IsPrime f.1 := by
  intro f hf
  have hall := (List.all_eq_true.mp orderFactors_in_chain) f hf
  obtain ⟨e, he, hen⟩ := List.mem_map.mp (Dsig.Sidecar.Prime.memB_sound hall)
  rw [← hen]
  exact Dsig.Sidecar.Prime.checkChain_sound orderChain_check (by simp) e he

/-- `X^3 + Z`, the Rust `BinExt192` generator `[GF2_64(8), GF2_64(1), GF2_64(0)]`. -/
def generator : K192 := ofWords 8 1 0

/-- Fermat: every nonzero element of the field of `2^192` elements has `x^(2^192 - 1) = 1`. -/
theorem generator_pow_order : npow generator (order 192) = one := by
  have h := npow_card_sub_one K192.elems K192.nodup_elems K192.mem_elems
    (a := generator) (by decide)
  rw [K192.length_elems] at h
  exact h

/-- The fifteen cofactor powers `generator^(order / q)`, evaluated on spread words in one
declaration. -/
theorem cofactor_ne : ∀ f ∈ orderFactors,
    powGoW sqN mulN ((order 192 / f.1).log2 + 1) (enc generator) (order 192 / f.1) (enc (one : K192))
      ≠ enc (one : K192) := by
  decide +kernel

/-- **The generator `X^3 + Z` has order `2^192 - 1`.** -/
theorem generator_hasOrder : HasOrder generator (order 192) :=
  hasOrder_of_cert enc sqN mulN sqN_enc mulN_enc (Dsig.Compiler.SlabSum.order_pos (by decide))
    generator_pow_order orderFactors
    prodPow_orderFactors orderFactors_prime cofactor_ne

#assert_std_axioms mul_self_eq mul_eq sqN_enc mulN_enc prodPow_orderFactors orderFactors_prime
  generator_pow_order generator_hasOrder

end Dsig.Spine.IntMulOrder.F192

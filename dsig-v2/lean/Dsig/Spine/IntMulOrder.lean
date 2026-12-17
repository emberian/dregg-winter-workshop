/-
# `Dsig.Spine.IntMulOrder` — the multiplier's generator has order `2^320 - 1`

`Dsig.Spine.IntMulExponent` argues in the exponent of an element `g` of `GF(2^320)` and takes
`HasOrder g M` (`g^k = 1` exactly for the multiples of `M`) as a hypothesis. This module proves it
for the element the Rust uses, `generator_hasOrder : HasOrder generator order` with
`order = 2^320 - 1` (`Dsig.Compiler.SlabSum.order`).

`generator` is `BinExt320.ofWords 1 2 0 0 0`, the element `1 + X Y` of
`GF(2^64)[Y] / (Y^5 + Y^2 + 1)`; under the representation map of `Dsig.BinField.Kat`
(`BinExt([GF2_64(c₀), …, GF2_64(c₄)])` is `ofWords c₀ … c₄`, the element `c₀ + c₁ Y + … + c₄ Y^4`,
the word `c` the polynomial in `X` with coefficients its bits) it is the Rust
`dsig_ring_switch::bitz_bridge::GENERATOR = BinExt([GF2_64(1), GF2_64(2), 0, 0, 0])`. That the
Lean `BinExt320` multiplication is the Rust `BinExt` multiplication rests on the model of
`Dsig.BinField.BinExt` and the known-answer theorems of `Dsig.BinField.Kat`, which compare the
two on pseudorandom inputs; their equality as functions is not proved.

## The argument

* `hasOrder_of_cofactors`: in a commutative ring, if `x^M = 1` and `x^(M/q) ≠ 1` for every prime
  `q ∣ M`, then `x` has order `M`. The exponents `k` with `x^k = 1` are the multiples of the least
  positive one, `d`; `d ∣ M`, and `d < M` would put a prime `q` in `M / d`, so `d ∣ M / q`.
* `generator^order = 1` is Fermat in the field of `2^320` elements
  (`Dsig.BinField.npow_card_sub_one` over `BinExt320.elems`).
* `2^320 - 1` is the product of the sixteen prime powers of `orderFactors` (the Rust
  `ORDER_FACTORS`), each prime by a Pocklington chain checked by
  `Dsig.Sidecar.Prime.checkChain`; so every prime dividing the order is one of them.
* `generator^(order / q) ≠ 1` for each of the sixteen primes, by kernel evaluation. The sixteen
  powers share their work along a remainder tree (Huffman over the primes' bit lengths): a node
  for a set `S` of primes holds `generator^(5 · ∏_{p ∉ S} p)` as a constant, and a child is its
  parent raised to the product of its sibling's primes, so each declaration evaluates one
  exponentiation of at most 200 bits. The constants were found by evaluating the same functions
  and are only checked here.

Kernel evaluation of the ring's own `mul` costs about 0.15 s and 28 MB per product (the
`List`-polynomial product and remainder of `Dsig.BinField.Quot`, over 64-step carryless
products), so a 320-bit power did not fit in 8 GB. `mulK` (schoolbook with the reduction
`Y^5 = Y^2 + 1` written out) and `sqK` (the Frobenius map `(Σ c_i Y^i)^2 = Σ c_i^2 Y^(2i)`)
are proved equal to `mul` and are four and twelve times cheaper; `powS` is square-and-multiply
over them and is proved equal to `npow`.
-/
import Dsig.BinField.BinExt
import Dsig.Spine.IntMulExponent
import Dsig.Sidecar.Prime

namespace Dsig.Spine.IntMulOrder

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent (HasOrder npow_npow npow_one)
open Dsig.Compiler.SlabSum (order)
open Dsig.Sidecar.Prime (IsPrime)

/-! ## Order from the cofactors -/

/-- **An element of order `M`.** If `x^M = 1` and no `x^(M/q)` with `q` a prime divisor of `M`
is `1`, then `x^k = 1` exactly for the multiples of `M`. Hypotheses: for `generator`, `h1` by
`generator_pow_order` and `hq` by `generator_cofactor_ne_one` through `prime_dvd_order`. -/
theorem hasOrder_of_cofactors {R : Type} [LawfulCommRing R] {x : R} {M : Nat} (hM : 0 < M)
    (h1 : npow x M = one) (hq : ∀ q, IsPrime q → q ∣ M → npow x (M / q) ≠ one) :
    HasOrder x M := by
  obtain ⟨d, hd0, hd, hmin⟩ := Dsig.Sidecar.Prime.exists_least (P := fun k => npow x k = one) M hM h1
  have hmul : ∀ c, npow x (d * c) = one := fun c => by rw [← npow_npow, hd, npow_one]
  have hiff : ∀ k, npow x k = one ↔ d ∣ k := by
    intro k
    constructor
    · intro hk
      have hsplit : npow x k = mul (npow x (d * (k / d))) (npow x (k % d)) := by
        rw [← npow_add, Nat.div_add_mod]
      rw [hmul, one_mul, hk] at hsplit
      by_cases h0 : k % d = 0
      · exact Nat.dvd_of_mod_eq_zero h0
      · exact absurd hsplit.symm (hmin _ (Nat.pos_of_ne_zero h0) (Nat.mod_lt k hd0))
    · rintro ⟨c, rfl⟩
      exact hmul c
  have hdM : d = M := by
    obtain ⟨t, ht⟩ := (hiff M).1 h1
    refine Classical.byContradiction fun hne => ?_
    have ht0 : t ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at ht; omega
    have ht1 : t ≠ 1 := by rintro rfl; rw [Nat.mul_one] at ht; exact hne ht.symm
    obtain ⟨q, hqp, s, rfl⟩ := Dsig.Sidecar.Prime.exists_prime_dvd t (by omega)
    have hq0 : 0 < q := by have := hqp.two_le; omega
    apply hq q hqp ⟨d * s, by rw [ht, Nat.mul_left_comm]⟩
    rw [ht, show d * (q * s) = q * (d * s) by rw [Nat.mul_left_comm], Nat.mul_div_cancel_left _ hq0]
    exact hmul s
  intro k
  rw [hiff, hdM]

/-! ## Fast products in `BinExt320` -/

/-- The coefficients of a square: `(Σ c_i Y^i)^2 = Σ c_i^2 Y^(2i)` reduced by
`Y^5 = Y^2 + 1`, `Y^6 = Y^3 + Y`, `Y^8 = Y^3 + Y^2 + 1`. -/
def sqL : List GF2_64 → List GF2_64
  | [c0, c1, c2, c3, c4] =>
    let s4 := mul c4 c4
    let s3 := mul c3 c3
    [add (mul c0 c0) s4, s3, add (mul c1 c1) s4, add s4 s3, mul c2 c2]
  | l => l

/-- The coefficients of a product: schoolbook, then `Y^5 = Y^2 + 1`, `Y^6 = Y^3 + Y`,
`Y^7 = Y^4 + Y^2`, `Y^8 = Y^3 + Y^2 + 1`. -/
def mulL : List GF2_64 → List GF2_64 → List GF2_64
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4] =>
    let p0 := mul a0 b0
    let p1 := add (mul a0 b1) (mul a1 b0)
    let p2 := add (add (mul a0 b2) (mul a1 b1)) (mul a2 b0)
    let p3 := add (add (add (mul a0 b3) (mul a1 b2)) (mul a2 b1)) (mul a3 b0)
    let p4 := add (add (add (add (mul a0 b4) (mul a1 b3)) (mul a2 b2)) (mul a3 b1)) (mul a4 b0)
    let p5 := add (add (add (mul a1 b4) (mul a2 b3)) (mul a3 b2)) (mul a4 b1)
    let p6 := add (add (mul a2 b4) (mul a3 b3)) (mul a4 b2)
    let p7 := add (mul a3 b4) (mul a4 b3)
    let p8 := mul a4 b4
    [add (add p0 p5) p8, add p1 p6, add (add (add p2 p5) p7) p8, add (add p3 p6) p8, add p4 p7]
  | l, _ => l

theorem sqL_length (l : List GF2_64) (h : l.length = 5) : (sqL l).length = 5 := by
  match l, h with
  | [_, _, _, _, _], _ => rfl

theorem mulL_length (l l' : List GF2_64) (h : l.length = 5) (h' : l'.length = 5) :
    (mulL l l').length = 5 := by
  match l, h, l', h' with
  | [_, _, _, _, _], _, [_, _, _, _, _], _ => rfl

def sqK (a : BinExt320) : BinExt320 := ⟨sqL a.1, sqL_length a.1 a.2⟩

def mulK (a b : BinExt320) : BinExt320 := ⟨mulL a.1 b.1, mulL_length a.1 b.1 a.2 b.2⟩

/-- `[c0^2, 0, c1^2, 0, …]`. -/
def frobL {R : Type} [CommRingOps R] : List R → List R
  | [] => []
  | c :: p => mul c c :: zero :: frobL p

/-- In characteristic 2 a polynomial's square has the squared coefficients at even degrees. -/
theorem pmul_self_char2 {R : Type} [LawfulCommRing R] (h2 : Char2 R) :
    ∀ l : List R, PEq (pmul l l) (frobL l)
  | [] => PEq.refl _
  | c :: p => fun n => by
    rw [coeff_pmul_cons]
    cases n with
    | zero => simp only [coeff_cons_zero, frobL]; exact add_zero _
    | succ n =>
      simp only [coeff_cons_succ, frobL]
      rw [pmul_cons_right p c p n, coeff_padd, coeff_psmul, ← add_assoc, add_self_char2 h2,
        zero_add]
      cases n with
      | zero => rfl
      | succ n => exact pmul_self_char2 h2 p n

theorem gf_char2 : Char2 GF2_64 := by decide

theorem mul_self_eq_sqK (a : BinExt320) : mul a a = sqK a := by
  apply K.ext
  rw [K.mul_val]
  show modg mExt.low (pmul a.1 a.1) = sqL a.1
  rw [modg_congr mExt (pmul_self_char2 gf_char2 _)]
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [c0, c1, c2, c3, c4], _ =>
    simp [frobL, modg, mulXmod, addHead, sqL, mExt, extLow, padd, psmul, List.dropLast,
      List.getLastD, zero_add, add_zero, mul_zero, mul_one, neg_char2 gf_char2]

private instance : Std.Associative (α := GF2_64) add := ⟨add_assoc⟩
private instance : Std.Commutative (α := GF2_64) add := ⟨add_comm⟩

theorem mul_eq_mulK (a b : BinExt320) : mul a b = mulK a b := by
  apply K.ext
  rw [K.mul_val]
  show modg mExt.low (pmul a.1 b.1) = mulL a.1 b.1
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  match l, hl, l', hl' with
  | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
    simp [modg, mulXmod, addHead, mulL, mExt, extLow, padd, psmul, pmul, List.dropLast,
      List.getLastD, zero_add, add_zero, mul_zero, mul_one, neg_char2 gf_char2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

/-- Square-and-multiply over `sqK` and `mulK`, as `Dsig.BinField.powGo`. -/
def powGoS : Nat → BinExt320 → Nat → BinExt320 → BinExt320
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => powGoS k (sqK b) (e / 2) (if e % 2 = 1 then mulK acc b else acc)

theorem powGoS_eq : ∀ (k : Nat) (b : BinExt320) (e : Nat) (acc : BinExt320),
    powGoS k b e acc = powGo k b e acc
  | 0, _, _, _ => rfl
  | k + 1, b, e, acc => by rw [powGoS, powGo, ← mul_self_eq_sqK, ← mul_eq_mulK, powGoS_eq k]

/-- `a^e`, the power the kernel evaluates. -/
def powS (a : BinExt320) (e : Nat) : BinExt320 := powGoS (e.log2 + 1) a e one

theorem powS_eq (a : BinExt320) (e : Nat) : powS a e = npow a e := by
  rw [powS, powGoS_eq, ← powBin_eq]
  rfl

/-! ## The factorization of `2^320 - 1` -/

/-- The prime factorization of `2^320 - 1`, the Rust `ORDER_FACTORS`. -/
def orderFactors : List (Nat × Nat) :=
  [(3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (257, 1), (641, 1), (61681, 1),
    (65537, 1), (414721, 1), (3602561, 1), (6700417, 1), (4278255361, 1),
    (44479210368001, 1), (94455684953484563055991838558081, 1)]

theorem prodPow_orderFactors : Dsig.Sidecar.Prime.prodPow orderFactors = order := by
  decide +kernel

/-- Primality chain for the sixteen primes; the three largest by Pocklington's criterion over
`p - 1 = 2^8 · 3 · 5 · 17 · 65537`, `2^10 · 3 · 5^3 · 19 · 6096383` and
`2^7 · 5 · 19 · 263 · 677 · 18061 · 2415507092167373383`, the last factor itself by
`2 · 3 · 296370463 · 1358382719`. Found with PARI/GP. -/
def orderChain : List Dsig.Sidecar.Prime.Entry :=
  [.trial 2, .trial 3, .trial 5, .trial 11, .trial 17, .trial 31, .trial 41, .trial 257,
    .trial 641, .trial 61681, .trial 65537, .trial 414721, .trial 3602561, .trial 6700417,
    .pock 4278255361 11 [(65537, 1), (2, 8)],
    .trial 6096383,
    .pock 44479210368001 7 [(6096383, 1), (2, 10)],
    .trial 1358382719,
    .pock 2415507092167373383 5 [(1358382719, 1), (2, 1), (3, 1)],
    .pock 94455684953484563055991838558081 3 [(2415507092167373383, 1)]]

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

/-- Every prime dividing `2^320 - 1` is one of `orderFactors`. -/
theorem prime_dvd_order {q : Nat} (hq : IsPrime q) (hd : q ∣ order) :
    ∃ f ∈ orderFactors, q = f.1 := by
  rw [← prodPow_orderFactors] at hd
  obtain ⟨f, hf, hqf⟩ := hq.dvd_prodPow hd
  exact ⟨f, hf, hq.eq_of_dvd (orderFactors_prime f hf) hqf⟩

/-! ## The generator -/

/-- `1 + X Y`, the Rust `GENERATOR = BinExt([GF2_64(1), GF2_64(2), 0, 0, 0])`. -/
def generator : BinExt320 := BinExt320.ofWords 1 2 0 0 0

/-- Fermat: every nonzero element of the field of `2^320` elements has `x^(2^320 - 1) = 1`. -/
theorem generator_pow_order : npow generator order = one := by
  have h := npow_card_sub_one BinExt320.elems BinExt320.nodup_elems BinExt320.mem_elems
    (a := generator) (by decide)
  rw [BinExt320.length_elems] at h
  unfold order
  exact h

/-! ### The remainder tree

`pow_r…` is `generator^(5 · ∏_{p ∉ S} p)` for the node `S` reached by the path `r…` (`l`, `r`:
left, right child); a leaf's exponent is `order / q`. -/

private theorem pow_r : npow generator 5 = BinExt320.ofWords 0x21 0x2 0x20 0x0 0x10 := by
  rw [← powS_eq]
  decide +kernel

private theorem pow_rl : npow generator 507070505304361422993791928627742940523675653988384086724485 = BinExt320.ofWords 0x667fd4c259f3ad0 0x951b652f12ef4c99 0x598e624c1d7749c 0xbc437f9e703efa05 0x21daaea0ed47eb80 := by
  rw [show 507070505304361422993791928627742940523675653988384086724485 = 5 * 101414101060872284598758385725548588104735130797676817344897 by decide, ← npow_npow, pow_r, ← powS_eq]
  decide +kernel

private theorem pow_rll : npow generator 115134658937049416165533592828098839865717604737698391831770852802784464030947355 = BinExt320.ofWords 0x8f985106d1512206 0x6ed0f9b77277dd5b 0x1cc3c4e88ac0f72a 0xbbc895077428449b 0x36db925d0e4929c := by
  rw [show 115134658937049416165533592828098839865717604737698391831770852802784464030947355 = 507070505304361422993791928627742940523675653988384086724485 * 227058481478707923743 by decide, ← npow_npow, pow_rl, ← powS_eq]
  decide +kernel

private theorem pow_rlll : npow generator 492575471834338226232114156942405013093386862581137143655352261127054508967912191437520155 = BinExt320.ofWords 0x49115042fb34c328 0xf7e04bb544316e48 0xf4d2df4baaa5161c 0x49115042fb34c328 0x49115042fb34c328 := by
  rw [show 492575471834338226232114156942405013093386862581137143655352261127054508967912191437520155 = 115134658937049416165533592828098839865717604737698391831770852802784464030947355 * 4278255361 by decide, ← npow_npow, pow_rll, ← powS_eq]
  decide +kernel

private theorem pow_rllll : npow generator 3332273066959298100460252271715369913576762125361392776828458046524523753167925975074823848575 = BinExt320.ofWords 0x29dd118675c3d8a2 0x0 0x0 0x0 0x0 := by
  rw [show 3332273066959298100460252271715369913576762125361392776828458046524523753167925975074823848575 = 492575471834338226232114156942405013093386862581137143655352261127054508967912191437520155 * 6765 by decide, ← npow_npow, pow_rlll, ← powS_eq]
  decide +kernel

private theorem pow_rlllr : npow generator 315740877445810803014785174600081613392860978914508909083080799382441940248431714711450419355 = BinExt320.ofWords 0xa181e7d66f5ff794 0x19c9369f278adc02 0x5db84357ce785d08 0x1 0x1 := by
  rw [show 315740877445810803014785174600081613392860978914508909083080799382441940248431714711450419355 = 492575471834338226232114156942405013093386862581137143655352261127054508967912191437520155 * 641 by decide, ← npow_npow, pow_rlll, ← powS_eq]
  decide +kernel

private theorem pow_rlllrl : npow generator 52097244778558782497439553809013466209822061520893969998708331898102920140991232927389319193575 = BinExt320.ofWords 0x19c9369f278adc03 0xe5f0921e86ad769e 0xfc39a481a127aa9c 0x0 0xb848d14948d52b96 := by
  rw [show 52097244778558782497439553809013466209822061520893969998708331898102920140991232927389319193575 = 315740877445810803014785174600081613392860978914508909083080799382441940248431714711450419355 * 165 by decide, ← npow_npow, pow_rlllr, ← powS_eq]
  decide +kernel

private theorem pow_rlllrr : npow generator 12945375975278242923606192158603346149107300135494865272406312774680119550185700303169467193555 = BinExt320.ofWords 0xfc39a481a127aa9d 0x447175c8e9f2810a 0x447175c8e9f2810a 0x0 0xb848d14948d52b97 := by
  rw [show 12945375975278242923606192158603346149107300135494865272406312774680119550185700303169467193555 = 315740877445810803014785174600081613392860978914508909083080799382441940248431714711450419355 * 41 by decide, ← npow_npow, pow_rlllr, ← powS_eq]
  decide +kernel

private theorem pow_rlllrrl : npow generator 194180639629173643854092882379050192236609502032422979086094691620201793252785504547542007903325 = BinExt320.ofWords 0x0 0x19c9369f278adc03 0x1 0x19c9369f278adc02 0x19c9369f278adc02 := by
  rw [show 194180639629173643854092882379050192236609502032422979086094691620201793252785504547542007903325 = 12945375975278242923606192158603346149107300135494865272406312774680119550185700303169467193555 * 15 by decide, ← npow_npow, pow_rlllrr, ← powS_eq]
  decide +kernel

private theorem pow_rlllrrr : npow generator 142399135728060672159668113744636807640180301490443517996469440521481315052042703334864139129105 = BinExt320.ofWords 0xb848d14948d52b97 0x0 0x0 0x0 0x0 := by
  rw [show 142399135728060672159668113744636807640180301490443517996469440521481315052042703334864139129105 = 12945375975278242923606192158603346149107300135494865272406312774680119550185700303169467193555 * 11 by decide, ← npow_npow, pow_rlllrr, ← powS_eq]
  decide +kernel

private theorem pow_rlllrrrl : npow generator 711995678640303360798340568723184038200901507452217589982347202607406575260213516674320695645525 = BinExt320.ofWords 0x19c9369f278adc03 0x0 0x0 0x0 0x0 := by
  rw [show 711995678640303360798340568723184038200901507452217589982347202607406575260213516674320695645525 = 142399135728060672159668113744636807640180301490443517996469440521481315052042703334864139129105 * 5 by decide, ← npow_npow, pow_rlllrrr, ← powS_eq]
  decide +kernel

private theorem pow_rlllrrrr : npow generator 427197407184182016479004341233910422920540904471330553989408321564443945156128110004592417387315 = BinExt320.ofWords 0x5db84357ce785d09 0x0 0x0 0x0 0x0 := by
  rw [show 427197407184182016479004341233910422920540904471330553989408321564443945156128110004592417387315 = 142399135728060672159668113744636807640180301490443517996469440521481315052042703334864139129105 * 3 by decide, ← npow_npow, pow_rlllrrr, ← powS_eq]
  decide +kernel

private theorem pow_rllr : npow generator 499265905301558291530654078264018825734302521068389486895577014114146452367559027064575 = BinExt320.ofWords 0xaea597f6b4cdf948 0xf38c2bcfe90f4745 0xef82c7331c0ff1b2 0xac79b147e485ec28 0xa9a37dfb065b131c := by
  rw [show 499265905301558291530654078264018825734302521068389486895577014114146452367559027064575 = 115134658937049416165533592828098839865717604737698391831770852802784464030947355 * 4336365 by decide, ← npow_npow, pow_rll, ← powS_eq]
  decide +kernel

private theorem pow_rlr : npow generator 9407210961732821839372352437903814871271533654764518906895048779605915701025 = BinExt320.ofWords 0xfb74ccc177952255 0xb6aba8f77bc6c478 0xfca07cbb541ff764 0xbb59ae5d7c7e31cb 0xec2dd8df606e35d5 := by
  rw [show 9407210961732821839372352437903814871271533654764518906895048779605915701025 = 507070505304361422993791928627742940523675653988384086724485 * 18552076808502765 by decide, ← npow_npow, pow_rl, ← powS_eq]
  decide +kernel

private theorem pow_rlrl : npow generator 528397372054665166965310429542788140591034586843255170818179344914580499174876780756975 = BinExt320.ofWords 0x43a36a76293d888e 0x516ee3d9821e2ce2 0xa791e011b161c1c4 0x5b1f041abc94a403 0x16f1d90de9346825 := by
  rw [show 528397372054665166965310429542788140591034586843255170818179344914580499174876780756975 = 9407210961732821839372352437903814871271533654764518906895048779605915701025 * 56169397519 by decide, ← npow_npow, pow_rlr, ← powS_eq]
  decide +kernel

private theorem pow_rlrll : npow generator 34629578572346591047405549620945706369914633717946414129911019727666862174423899580469870575 = BinExt320.ofWords 0x14058b9868e6e784 0xf0ce1ca953576a46 0xef055b992a49dd1 0x5c8346787364a655 0xfcb50962fb8668c := by
  rw [show 34629578572346591047405549620945706369914633717946414129911019727666862174423899580469870575 = 528397372054665166965310429542788140591034586843255170818179344914580499174876780756975 * 65537 by decide, ← npow_npow, pow_rlrl, ← powS_eq]
  decide +kernel

private theorem pow_rlrlr : npow generator 32592078305703802163587312604628715299795604351078822191236120173676239769605574713870974975 = BinExt320.ofWords 0xb306924643e83ea0 0x0 0x0 0x0 0x0 := by
  rw [show 32592078305703802163587312604628715299795604351078822191236120173676239769605574713870974975 = 528397372054665166965310429542788140591034586843255170818179344914580499174876780756975 * 61681 by decide, ← npow_npow, pow_rlrl, ← powS_eq]
  decide +kernel

private theorem pow_rlrr : npow generator 38027593854792296804571707696930337704993686392341536661356433656893818138242590289425 = BinExt320.ofWords 0xb321cdfaaea5a880 0xbbbc613efe9bdaac 0xf06b77e3c93e2e9a 0xa1c6ebc609a165f4 0x139a8ae44a4e5673 := by
  rw [show 38027593854792296804571707696930337704993686392341536661356433656893818138242590289425 = 9407210961732821839372352437903814871271533654764518906895048779605915701025 * 4042387697 by decide, ← npow_npow, pow_rlr, ← powS_eq]
  decide +kernel

private theorem pow_rlrrl : npow generator 15770841751053316123088783187778646583352686614318274425734401522620661152110105287420625425 = BinExt320.ofWords 0x0 0xb6b5924b270e338b 0x0 0xb6b5924b270e338b 0xb6b5924b270e338b := by
  rw [show 15770841751053316123088783187778646583352686614318274425734401522620661152110105287420625425 = 38027593854792296804571707696930337704993686392341536661356433656893818138242590289425 * 414721 by decide, ← npow_npow, pow_rlrr, ← powS_eq]
  decide +kernel

private theorem pow_rlrrll : npow generator 8311233602805097596867788739959346749426865845745730622362029602421088427162025486470669598975 = BinExt320.ofWords 0x42c0cc4e39c70d5 0x0 0x0 0x0 0x0 := by
  rw [show 8311233602805097596867788739959346749426865845745730622362029602421088427162025486470669598975 = 15770841751053316123088783187778646583352686614318274425734401522620661152110105287420625425 * 527 by decide, ← npow_npow, pow_rlrrl, ← powS_eq]
  decide +kernel

private theorem pow_rlrrlr : npow generator 4053106330020702243633817279259112171921640459879796527413741191313509916092297058867100734225 = BinExt320.ofWords 0x0 0xbb1de2bff7c7b11a 0xbb1de2bff7c7b11a 0x0 0x0 := by
  rw [show 4053106330020702243633817279259112171921640459879796527413741191313509916092297058867100734225 = 15770841751053316123088783187778646583352686614318274425734401522620661152110105287420625425 * 257 by decide, ← npow_npow, pow_rlrrl, ← powS_eq]
  decide +kernel

private theorem pow_rlrrlrl : npow generator 125646296230641769552648335657032477329570854256273692349825976930718807398861208824880122760975 = BinExt320.ofWords 0xc9e636090aafc01 0x0 0x0 0x0 0x0 := by
  rw [show 125646296230641769552648335657032477329570854256273692349825976930718807398861208824880122760975 = 4053106330020702243633817279259112171921640459879796527413741191313509916092297058867100734225 * 31 by decide, ← npow_npow, pow_rlrrlr, ← powS_eq]
  decide +kernel

private theorem pow_rlrrlrr : npow generator 68902807610351938141774893747404906922667887817956540966033600252329668573569050000740712481825 = BinExt320.ofWords 0x0 0x0 0x1 0x1 0x1 := by
  rw [show 68902807610351938141774893747404906922667887817956540966033600252329668573569050000740712481825 = 4053106330020702243633817279259112171921640459879796527413741191313509916092297058867100734225 * 17 by decide, ← npow_npow, pow_rlrrlr, ← powS_eq]
  decide +kernel

private theorem pow_rlrrr : npow generator 5150419284099213886914387518764548008426639891292345383877454018056041834825438186209432575 = BinExt320.ofWords 0x4d86abd7efc147fd 0x1bc3b437b4127e3e 0x9b7a6831047c2ab 0xbdb9acd1979ee847 0xf60f7a31aef9e67d := by
  rw [show 5150419284099213886914387518764548008426639891292345383877454018056041834825438186209432575 = 38027593854792296804571707696930337704993686392341536661356433656893818138242590289425 * 135439 by decide, ← npow_npow, pow_rlrr, ← powS_eq]
  decide +kernel

private theorem pow_rr : npow generator 21062031942074959376594927208123246975 = BinExt320.ofWords 0x280ac0ce23e9b0b5 0x334c19f3c79e498c 0x4a75163485719ec6 0x770bfcd00712de2f 0x56466070c54bf34 := by
  rw [show 21062031942074959376594927208123246975 = 5 * 4212406388414991875318985441624649395 by decide, ← npow_npow, pow_r, ← powS_eq]
  decide +kernel

private theorem pow_rrl : npow generator 1989428653600860990549173287014664603914779651807449624894819845054975 = BinExt320.ofWords 0x744cfab6cd42f1fa 0x773f7672ea5f0dbe 0x6eb1b75f5614ad91 0xe4ccde0d4f6deaaa 0x4076a957e327efdd := by
  rw [show 1989428653600860990549173287014664603914779651807449624894819845054975 = 21062031942074959376594927208123246975 * 94455684953484563055991838558081 by decide, ← npow_npow, pow_rr, ← powS_eq]
  decide +kernel

private theorem pow_rrll : npow generator 88488215595641686133215139342601858791775895141713258074911189211286292369825854975 = BinExt320.ofWords 0x984a76e418226ff 0x54ec10fd3cfaec8a 0x7aecca0bdbc27674 0xe5ffdb802135d3a9 0x5a4ecd8ac0898a55 := by
  rw [show 88488215595641686133215139342601858791775895141713258074911189211286292369825854975 = 1989428653600860990549173287014664603914779651807449624894819845054975 * 44479210368001 by decide, ← npow_npow, pow_rrl, ← powS_eq]
  decide +kernel

private theorem pow_rrlll : npow generator 592907944076702679675658984308538318880014667997752923530522205681519265261751445714024575 = BinExt320.ofWords 0x81d0601dc40ed88f 0x8684a2ee0b97b682 0x8c50674e6a200032 0x772940e2cd50dae8 0x9dbf6348cc560f23 := by
  rw [show 592907944076702679675658984308538318880014667997752923530522205681519265261751445714024575 = 88488215595641686133215139342601858791775895141713258074911189211286292369825854975 * 6700417 by decide, ← npow_npow, pow_rrll, ← powS_eq]
  decide +kernel

private theorem pow_rrllr : npow generator 318784194464450508437761665605223095010758960577625656723610128716200756726132201924590975 = BinExt320.ofWords 0xc65dd024f8ec1d74 0x0 0x0 0x0 0x0 := by
  rw [show 318784194464450508437761665605223095010758960577625656723610128716200756726132201924590975 = 88488215595641686133215139342601858791775895141713258074911189211286292369825854975 * 3602561 by decide, ← npow_npow, pow_rrll, ← powS_eq]
  decide +kernel

private theorem pow_rrlr : npow generator 48022143789170561838586291865524547801046947709358483794010959572851959196477336575 = BinExt320.ofWords 0x754990ec16e1832 0xb0c025ce0e4f33bd 0x133be6617cf0546f 0x528412da552e948f 0x5cb551d8a77a7db3 := by
  rw [show 48022143789170561838586291865524547801046947709358483794010959572851959196477336575 = 1989428653600860990549173287014664603914779651807449624894819845054975 * 24138660967937 by decide, ← npow_npow, pow_rrl, ← powS_eq]
  decide +kernel

private theorem pow_rrr : npow generator 22613641910201524839329480328167218966295323003923019755088840575 = BinExt320.ofWords 0xcb9569e5188076bc 0xf2e374bd58d25ea1 0xe353f1adab3e24ed 0x1306ca1d5c8cf78b 0xbcf0f08994a0d56d := by
  rw [show 22613641910201524839329480328167218966295323003923019755088840575 = 21062031942074959376594927208123246975 * 1073668579194724464631783937 by decide, ← npow_npow, pow_rr, ← powS_eq]
  decide +kernel

/-- `generator^(order / q) ≠ 1` for each prime `q` of the factorization. -/
theorem generator_cofactor_ne_one : ∀ f ∈ orderFactors, npow generator (order / f.1) ≠ one := by
  intro f hf
  simp only [orderFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show order / 3 = 711995678640303360798340568723184038200901507452217589982347202607406575260213516674320695645525 by decide +kernel, pow_rlllrrrl]
    decide +kernel
  · rw [show order / 5 = 427197407184182016479004341233910422920540904471330553989408321564443945156128110004592417387315 by decide +kernel, pow_rlllrrrr]
    decide +kernel
  · rw [show order / 11 = 194180639629173643854092882379050192236609502032422979086094691620201793252785504547542007903325 by decide +kernel, pow_rlllrrl]
    decide +kernel
  · rw [show order / 17 = 125646296230641769552648335657032477329570854256273692349825976930718807398861208824880122760975 by decide +kernel, pow_rlrrlrl]
    decide +kernel
  · rw [show order / 31 = 68902807610351938141774893747404906922667887817956540966033600252329668573569050000740712481825 by decide +kernel, pow_rlrrlrr]
    decide +kernel
  · rw [show order / 41 = 52097244778558782497439553809013466209822061520893969998708331898102920140991232927389319193575 by decide +kernel, pow_rlllrl]
    decide +kernel
  · rw [show order / 257 = 8311233602805097596867788739959346749426865845745730622362029602421088427162025486470669598975 by decide +kernel, pow_rlrrll]
    decide +kernel
  · rw [show order / 641 = 3332273066959298100460252271715369913576762125361392776828458046524523753167925975074823848575 by decide +kernel, pow_rllll]
    decide +kernel
  · rw [show order / 61681 = 34629578572346591047405549620945706369914633717946414129911019727666862174423899580469870575 by decide +kernel, pow_rlrll]
    decide +kernel
  · rw [show order / 65537 = 32592078305703802163587312604628715299795604351078822191236120173676239769605574713870974975 by decide +kernel, pow_rlrlr]
    decide +kernel
  · rw [show order / 414721 = 5150419284099213886914387518764548008426639891292345383877454018056041834825438186209432575 by decide +kernel, pow_rlrrr]
    decide +kernel
  · rw [show order / 3602561 = 592907944076702679675658984308538318880014667997752923530522205681519265261751445714024575 by decide +kernel, pow_rrlll]
    decide +kernel
  · rw [show order / 6700417 = 318784194464450508437761665605223095010758960577625656723610128716200756726132201924590975 by decide +kernel, pow_rrllr]
    decide +kernel
  · rw [show order / 4278255361 = 499265905301558291530654078264018825734302521068389486895577014114146452367559027064575 by decide +kernel, pow_rllr]
    decide +kernel
  · rw [show order / 44479210368001 = 48022143789170561838586291865524547801046947709358483794010959572851959196477336575 by decide +kernel, pow_rrlr]
    decide +kernel
  · rw [show order / 94455684953484563055991838558081 = 22613641910201524839329480328167218966295323003923019755088840575 by decide +kernel, pow_rrr]
    decide +kernel

/-- **The generator has order `2^320 - 1`.** `generator^k = 1` exactly when `2^320 - 1` divides
`k`: the hypothesis `HasOrder g order` of `Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`,
`row_exact` and `wide_row_exact` for `g = generator`. -/
theorem generator_hasOrder : HasOrder generator order :=
  hasOrder_of_cofactors Dsig.Compiler.SlabSum.order_pos generator_pow_order fun q hq hd => by
    obtain ⟨f, hf, rfl⟩ := prime_dvd_order hq hd
    exact generator_cofactor_ne_one f hf

end Dsig.Spine.IntMulOrder

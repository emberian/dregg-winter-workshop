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
* `generator^(order / q) ≠ 1` for each of the sixteen primes, by kernel evaluation of the
  sixteen powers in one declaration (`cofactor_powN_ne`).

Kernel evaluation of the ring's own `mul` costs about 0.15 s and 28 MB per product (the
`List`-polynomial product and remainder of `Dsig.BinField.Quot`, over 64-step carryless
products). `mulK` (schoolbook with the reduction `Y^5 = Y^2 + 1` written out) and `sqK` (the
Frobenius map `(Σ c_i Y^i)^2 = Σ c_i^2 Y^(2i)`) are proved equal to `mul`, and `powS`,
square-and-multiply over them, equal to `npow`. The kernel evaluates `powS` on spread words
(`Dsig.BinField.GF64Spread`): `enc` spreads each coefficient word, a coefficient product is one
integer product and a mask (`mulP`), and each coefficient of a product is reduced once
(`redS`). `mulN`, `sqN` and `powN` are `mulL`, `sqL` and `powS` on spread words
(`mulN_enc`, `sqN_enc`, `powN_enc`); the sixteen powers of up to 318 bits take under two seconds.
-/
import Dsig.BinField.BinExt
import Dsig.BinField.GF64Spread
import Dsig.Spine.IntMulExponent
import Dsig.Sidecar.Prime

namespace Dsig.Spine.IntMulOrder

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent (HasOrder npow_npow npow_one)
open Dsig.Compiler.SlabSum (order)
open Dsig.Sidecar.Prime (IsPrime)
open Dsig.BinField.GF64 (spread spread_xor mulP redS redS_xor redS_mulP_spread)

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
`2 · 3 · 296370463 · 1358382719`; `6096383` and `1358382719` by Pocklington over their factors
`17029` and `78059` (`6096382 = 2 · 179 · 17029`, `1358382718 = 2 · 7 · 11 · 113 · 78059`),
where trial division would take `√1358382719 ≈ 36857` kernel steps. Found with PARI/GP. -/
def orderChain : List Dsig.Sidecar.Prime.Entry :=
  [.trial 2, .trial 3, .trial 5, .trial 11, .trial 17, .trial 31, .trial 41, .trial 257,
    .trial 641, .trial 61681, .trial 65537, .trial 414721, .trial 3602561, .trial 6700417,
    .pock 4278255361 11 [(65537, 1), (2, 8)],
    .trial 17029,
    .pock 6096383 2 [(17029, 1)],
    .pock 44479210368001 7 [(6096383, 1), (2, 10)],
    .trial 78059,
    .pock 1358382719 2 [(78059, 1)],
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

/-! ## Powers on spread words

The kernel evaluates `powS` one `GF2_64` product at a time, and each product one bit at a time.
On spread words (`Dsig.BinField.GF64Spread`) a coefficient product is one integer product and a
mask (`mulP`), and each coefficient of an element is reduced once (`redS`, which is
`xor`-linear). `enc a` is the list of spread coefficient words of `a`; `mulN` and `sqN` are
`mulL` and `sqL` on it, written with the `Nat` functions the kernel computes directly. -/

/-- The coefficient words of an element, spread. -/
def enc (a : BinExt320) : List Nat := a.1.map fun c => spread c.val

/-- `sqL` on spread words. -/
def sqN : List Nat → List Nat
  | [c0, c1, c2, c3, c4] =>
    let s4 := mulP c4 c4
    let s3 := mulP c3 c3
    [redS (Nat.xor (mulP c0 c0) s4), redS s3, redS (Nat.xor (mulP c1 c1) s4),
      redS (Nat.xor s4 s3), redS (mulP c2 c2)]
  | l => l

/-- `mulL` on spread words. -/
def mulN : List Nat → List Nat → List Nat
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4] =>
    let p0 := mulP a0 b0
    let p1 := Nat.xor (mulP a0 b1) (mulP a1 b0)
    let p2 := Nat.xor (Nat.xor (mulP a0 b2) (mulP a1 b1)) (mulP a2 b0)
    let p3 := Nat.xor (Nat.xor (Nat.xor (mulP a0 b3) (mulP a1 b2)) (mulP a2 b1)) (mulP a3 b0)
    let p4 := Nat.xor (Nat.xor (Nat.xor (Nat.xor (mulP a0 b4) (mulP a1 b3)) (mulP a2 b2))
      (mulP a3 b1)) (mulP a4 b0)
    let p5 := Nat.xor (Nat.xor (Nat.xor (mulP a1 b4) (mulP a2 b3)) (mulP a3 b2)) (mulP a4 b1)
    let p6 := Nat.xor (Nat.xor (mulP a2 b4) (mulP a3 b3)) (mulP a4 b2)
    let p7 := Nat.xor (mulP a3 b4) (mulP a4 b3)
    let p8 := mulP a4 b4
    [redS (Nat.xor (Nat.xor p0 p5) p8), redS (Nat.xor p1 p6),
      redS (Nat.xor (Nat.xor (Nat.xor p2 p5) p7) p8), redS (Nat.xor (Nat.xor p3 p6) p8),
      redS (Nat.xor p4 p7)]
  | l, _ => l

theorem nat_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl

theorem spread_add_val (x y : GF2_64) : spread (add x y).val = spread x.val ^^^ spread y.val :=
  spread_xor _ _

theorem spread_mul_val (x y : GF2_64) :
    spread (mul x y).val = redS (mulP (spread x.val) (spread y.val)) :=
  (redS_mulP_spread x.isLt y.isLt).symm

theorem sqN_enc (a : BinExt320) : sqN (enc a) = enc (sqK a) := by
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [c0, c1, c2, c3, c4], _ =>
    simp only [enc, sqK, sqL, sqN, List.map, spread_add_val, spread_mul_val, nat_xor, redS_xor]

theorem mulN_enc (a b : BinExt320) : mulN (enc a) (enc b) = enc (mulK a b) := by
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  match l, hl, l', hl' with
  | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
    simp only [enc, mulK, mulL, mulN, List.map, spread_add_val, spread_mul_val, nat_xor, redS_xor]

/-- `powGoS` on spread words. -/
def powGoN : Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => powGoN k (sqN b) (e / 2) (if e % 2 = 1 then mulN acc b else acc)

theorem powGoN_enc : ∀ (k : Nat) (b : BinExt320) (e : Nat) (acc : BinExt320),
    powGoN k (enc b) e (enc acc) = enc (powGoS k b e acc)
  | 0, _, _, _ => rfl
  | k + 1, b, e, acc => by
    rw [powGoN, powGoS, sqN_enc, ← powGoN_enc k]
    congr 1
    split
    · exact mulN_enc acc b
    · rfl

/-- `a^e` on spread words, the power the kernel evaluates. -/
def powN (a : List Nat) (e : Nat) : List Nat := powGoN (e.log2 + 1) a e (enc one)

theorem powN_enc (a : BinExt320) (e : Nat) : powN (enc a) e = enc (powS a e) := powGoN_enc _ _ _ _

/-- The sixteen cofactor powers `generator^(order / q)`, evaluated on spread words. -/
theorem cofactor_powN_ne :
    ∀ f ∈ orderFactors, powN (enc generator) (order / f.1) ≠ enc one := by
  decide +kernel

/-- `generator^(order / q) ≠ 1` for each prime `q` of the factorization. -/
theorem generator_cofactor_ne_one : ∀ f ∈ orderFactors, npow generator (order / f.1) ≠ one :=
  fun f hf h => cofactor_powN_ne f hf (by rw [powN_enc, powS_eq, h])

/-- **The generator has order `2^320 - 1`.** `generator^k = 1` exactly when `2^320 - 1` divides
`k`: the hypothesis `HasOrder g order` of `Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`,
`row_exact` and `wide_row_exact` for `g = generator`. -/
theorem generator_hasOrder : HasOrder generator order :=
  hasOrder_of_cofactors Dsig.Compiler.SlabSum.order_pos generator_pow_order fun q hq hd => by
    obtain ⟨f, hf, rfl⟩ := prime_dvd_order hq hd
    exact generator_cofactor_ne_one f hf

end Dsig.Spine.IntMulOrder

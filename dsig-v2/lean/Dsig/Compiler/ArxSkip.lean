import Dsig.BinField.BinExt
import Dsig.Piop.TwistZeroCheck
import Dsig.Piop.TwistOneBit
import Dsig.Compiler.Arx
import Dsig.Tactics.StdAxioms
/-!
# `Dsig.Compiler.ArxSkip` — the pinned low row coordinates of the ARX zerocheck

The zerocheck of the batched straight-line coprocessor `dsig_slab::arx::ArxCo` (the relation is
`Dsig.Compiler.Arx.Rel`) fixes the low eight row coordinates of its point to public constants
instead of drawing them from the transcript, after Flock (arXiv 2607.27491, §4.2–4.3) and
Binius64's deterministic zerocheck. The constants are chosen so that the 256 weights
`eq(pinPoint, b)`, `b ∈ {0,1}^8`, are `GF(2)`-multiples of the monomials `θ^i X^j Y^k`
(`b = i + 8 j + 64 k`), and the prover folds 256 rows of bits into one element of
`E = GF(2^64)[Y]/(Y^5 + Y^2 + 1)` (`BinExt320`) with byte operations. Folding with fixed
weights loses nothing exactly when the weights are linearly independent over `GF(2)`; this
module proves that for the constants the Rust loads.

## The constants

* `theta`, a root in `GF(2^64)` of the AES polynomial `x^8 + x^4 + x^3 + x + 1` (`theta_root`),
  so `1, θ, …, θ^7` span the subfield `GF(2^8)`; `thetaPow i = θ^i` (`thetaPow_eq`).
* `pinGens = [θ, θ^2, θ^4, X, X^2, X^4, Y, Y^2]`, low row variable first (`X` is the word `2`
  of `GF(2^64)`, `Y` the class of `Y` in `E`), and `pinPoint`, the eight `τ_t = g_t / (1 + g_t)`
  (`pinPoint_spec`: `τ_t (1 + g_t) = g_t`).
* `packCol t = θ^(t % 8) X^(t / 8)`, `t < 64`: the 64 words of `GF(2^64)` that the monomials
  `θ^i X^j` are. `unpackRows` is the inverse matrix: `unpack (packCol t) = 2^t`
  (`unpack_packCol`), so `pack` (the `xor`-linear map with `pack (2^t) = packCol t`) is injective
  below `2^64` (`unpack_pack`).

## The theorems

* `eqTab_eq_mono`: on any commutative ring, if `τ_t (1 + g_t) = g_t` for every `t`, then
  `eq(τ, b) = (∏ (1 - τ_t)) · ∏_{t ∈ b} g_t`, and the product is nonzero in a domain
  (`prodL_ne_zero`). So pinning `d ≤ 8` coordinates, the weights are a common nonzero factor
  times the monomials of the first `d` generators.
* `mono8_eq`: the monomial of row `b < 256` is the element of `E` whose only nonzero
  coefficient is coefficient `b / 64`, the word `packCol (b % 64)`.
* `pinned_independent` / `pinned_zero_iff`: a `GF(2)`-combination of the weights
  `eq(pinPoint[..d], b)`, `b < 2^d`, is zero only when it is empty, for every `d ≤ 8`.
* `iota v`, the `GF(2)`-linear image of a byte of the AES field in `GF(2^64)` (`iota = pack` on
  bytes), is multiplicative (`iota_mul`), and the 256 skip points `skipDomain ++ skipCoset` are
  distinct (`skipPoints_nodup`). The skip covers seven bit variables: a row is 128 bits, bit `j`
  the value at `iota j` (the `GF(2)`-span of `iota` of bits `0..6`, a subspace), and the coset
  holds bytes `128..255`.

## The artifact

`paramsBytes` is `arx_skip.params`, written by `arx-emit` and read by `dsig_slab::arx`:
`"ARXS"`, `u32 2` (the version), `u32 128` (the row width in bits, `rowBits`), `θ` as a `u64`,
then each element of `pinPoint` as its five coefficient words (coefficient 0 first), all
little-endian: 340 bytes.

Kernel evaluation is used only on finite residues: the root of `θ`, the eight pinned elements,
64 words of `wmono`, 64 rows of `unpack`, four powers of `Y`, and the 64 basis products of
`iota_mul`; everything else is proved for all indices.
-/

namespace Dsig.Compiler.ArxSkip

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.BinField Dsig.BinField.GF64

/-! ## 1. `xor` sums of words -/

/-- `f 0 ⊕ … ⊕ f (n - 1)`. -/
def xsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => xsum f n ^^^ f n

theorem xsum_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → xsum f n = xsum g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [xsum, xsum, xsum_congr n fun i hi => h i (by omega), h n (by omega)]

theorem xsum_eq_zero {f : Nat → Nat} : ∀ n, (∀ i, i < n → f i = 0) → xsum f n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [xsum, xsum_eq_zero n fun i hi => h i (by omega), h n (by omega)]; rfl

theorem xsum_xor (f g : Nat → Nat) : ∀ n, xsum (fun i => f i ^^^ g i) n = xsum f n ^^^ xsum g n
  | 0 => (Nat.zero_xor 0).symm
  | n + 1 => by
    rw [xsum, xsum, xsum, xsum_xor f g n]
    ac_rfl

theorem xsum_add (f : Nat → Nat) (m : Nat) : ∀ n,
    xsum f (m + n) = xsum f m ^^^ xsum (fun i => f (m + i)) n
  | 0 => (Nat.xor_zero _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, xsum, xsum_add f m n, xsum, Nat.xor_assoc]

theorem xsum_blocks (f : Nat → Nat) (m : Nat) : ∀ n,
    xsum f (m * n) = xsum (fun k => xsum (fun t => f (m * k + t)) m) n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, xsum_add, xsum_blocks f m n, xsum]

theorem xsum_single (Z k : Nat) : ∀ n, k < n → xsum (fun i => if i = k then Z else 0) n = Z
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [xsum]
    by_cases hk : k = n
    · subst hk
      rw [xsum_eq_zero k fun i hi => ite_eq_right (by omega), ite_eq_left rfl, Nat.zero_xor]
    · rw [xsum_single Z k n (by omega), ite_eq_right (Ne.symm hk), Nat.xor_zero]

theorem xsum_lt {f : Nat → Nat} : ∀ n, (∀ i, i < n → f i < 2 ^ 64) → xsum f n < 2 ^ 64
  | 0, _ => Nat.two_pow_pos _
  | n + 1, h => Nat.xor_lt_two_pow (xsum_lt n fun i hi => h i (by omega)) (h n (by omega))

theorem ite_xor_cond (a b : Bool) (R : Nat) :
    (if (a ^^ b) = true then R else 0) = (if a then R else 0) ^^^ (if b then R else 0) := by
  cases a <;> cases b <;> simp

theorem ite_xor_val (c : Bool) (x y : Nat) :
    (if c = true then x ^^^ y else 0) = (if c then x else 0) ^^^ (if c then y else 0) := by
  cases c <;> simp

theorem testBit_xsum_pow (p : Nat → Bool) (u : Nat) : ∀ n,
    (xsum (fun t => if p t then 2 ^ t else 0) n).testBit u = (decide (u < n) && p u)
  | 0 => by simp [xsum]
  | n + 1 => by
    rw [xsum, Nat.testBit_xor, testBit_xsum_pow p u n]
    by_cases hu : u = n
    · subst hu
      cases p u <;> simp
    · have e : (if p n = true then 2 ^ n else 0).testBit u = false := by
        split
        · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hu)
        · exact Nat.zero_testBit u
      rw [e, Bool.xor_false]
      by_cases hl : u < n
      · rw [decide_eq_true hl, decide_eq_true (by omega)]
      · rw [decide_eq_false hl, decide_eq_false (by omega)]

/-- The bits of `v` below `n`, recombined. -/
theorem xsum_bits (v : Nat) (n : Nat) :
    xsum (fun t => if v.testBit t then 2 ^ t else 0) n = v % 2 ^ n :=
  Nat.eq_of_testBit_eq fun u => by rw [testBit_xsum_pow, Nat.testBit_mod_two_pow]

/-! ## 2. `θ`, the columns `packCol`, and their inverse -/

/-- A root of `x^8 + x^4 + x^3 + x + 1` in `GF(2^64)`. -/
def theta : Nat := 233317187178767958

/-- `a^n` in `GF(2^64)`. -/
def wpow (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => rmul a (wpow a n)

/-- `θ` is a root of the AES polynomial: `θ^8 + θ^4 + θ^3 + θ + 1 = 0`. -/
theorem theta_root : wpow theta 8 ^^^ wpow theta 4 ^^^ wpow theta 3 ^^^ theta ^^^ 1 = 0 := by
  decide +kernel

/-- `θ^0, …, θ^7`. -/
def thetaPows : List Nat :=
  [1, 233317187178767958, 5847396588373319944, 909273441170553857, 13425015913296524956,
   13413663147086793287, 5077413140227349505, 4906863661133905360]

/-- `θ^i` for `i < 8` (`thetaPow_eq`), and `0` past the table. -/
def thetaPow (i : Nat) : Nat := thetaPows.getD i 0

theorem thetaPow_eq : ∀ i, i < 8 → thetaPow i = wpow theta i := by decide +kernel

theorem thetaPow_lt (i : Nat) : thetaPow i < 2 ^ 64 := by
  by_cases h : i < 8
  · exact (by decide +kernel : ∀ i, i < 8 → thetaPow i < 2 ^ 64) i h
  · rw [thetaPow, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [thetaPows]; omega)]
    decide

/-- `θ^(t % 8) X^(t / 8)`: the word of `GF(2^64)` that monomial `t < 64` of the first six
generators is. -/
def packCol (t : Nat) : Nat := rmul (thetaPow (t % 8)) (2 ^ (t / 8))

theorem packCol_lt (t : Nat) : packCol t < 2 ^ 64 := rmul_lt _ _

/-- The `xor`-linear map with `pack (2^t) = packCol t`, `t < 64`. -/
def pack (s : Nat) : Nat := xsum (fun t => if s.testBit t then packCol t else 0) 64

/-- Row `u` is the set of columns whose `xor` is `2^u`: the inverse of `packCol`. -/
def unpackRows : List Nat :=
  [1, 256, 65536, 16777216, 4294967296, 1099511627776, 281474976710656, 72057594037927936,
   288032434526958384, 18037237633270637904, 4907076358991842891, 15348718272141521780,
   7279142758038047258, 12391170160509627166, 1176344244403509986, 7160450302712151853,
   18046134755455743678, 7314569843611459659, 3301427402360683038, 11980431228330793009,
   12864816414137141641, 4915975360036610148, 17682224701367442548, 7470990421096345664,
   570867085047207806, 16567472008401184656, 16094241230410795373, 2376387648457471713,
   11118642905037003610, 17873183841967753893, 1843930409014107435, 13680553044424427142,
   531236968959194479, 6241672093530388112, 7223091067590497081, 10461799877322259246,
   9742590632898848878, 11965184019725033443, 18256678943707208585, 4626973336595746523,
   17793969537183625140, 17416612901223703824, 13592984633104636032, 8956847524287938655,
   14515424098022146968, 3583050811743712364, 16918210001271945287, 17067200096486294630,
   17690160137999781830, 9537796089748947520, 14608427170987140275, 18305166496266701372,
   1220376931128290955, 16127256494835668525, 13062665591963367137, 9446754316395008500,
   9791837918609033507, 8157960343268971235, 11898189600450774003, 16880902728208735961,
   6942065404289391206, 17818010788404930798, 4962996270415137824, 3203390819269122164]

/-- The inverse of `pack`: the `xor` of the rows at the set bits of `w`. -/
def unpack (w : Nat) : Nat := xsum (fun u => if w.testBit u then unpackRows.getD u 0 else 0) 64

theorem unpack_xor (x y : Nat) : unpack (x ^^^ y) = unpack x ^^^ unpack y := by
  unfold unpack
  rw [← xsum_xor]
  exact xsum_congr 64 fun i _ => by rw [Nat.testBit_xor, ite_xor_cond]

theorem unpack_zero : unpack 0 = 0 := xsum_eq_zero 64 fun i _ => by simp

theorem unpack_ite (c : Bool) (x : Nat) :
    unpack (if c then x else 0) = if c then unpack x else 0 := by
  cases c <;> simp [unpack_zero]

/-- The 64 columns are `GF(2)`-independent, with `unpackRows` as the inverse. -/
theorem unpack_packCol : ∀ t, t < 64 → unpack (packCol t) = 2 ^ t := by decide +kernel

theorem unpack_xsum (p : Nat → Bool) : ∀ n, n ≤ 64 →
    unpack (xsum (fun t => if p t then packCol t else 0) n) =
      xsum (fun t => if p t then 2 ^ t else 0) n
  | 0, _ => unpack_zero
  | n + 1, h => by
    rw [xsum, xsum, unpack_xor, unpack_xsum p n (by omega), unpack_ite,
      unpack_packCol n (by omega)]

/-- `pack` is injective below `2^64`. -/
theorem unpack_pack {s : Nat} (hs : s < 2 ^ 64) : unpack (pack s) = s := by
  rw [pack, unpack_xsum _ 64 (Nat.le_refl _), xsum_bits, Nat.mod_eq_of_lt hs]

/-! ## 3. Monomials and the weights `eqTab`, on any commutative ring -/

section Ring

variable {R : Type} [LawfulCommRing R]

/-- `∏_{t : bit t of x} g_t`. -/
def monoTab : List R → Nat → R
  | [], _ => one
  | g :: gs, x => mul (if x % 2 = 1 then g else one) (monoTab gs (x / 2))

/-- `∏ l`. -/
def prodL (l : List R) : R := l.foldr mul one

theorem monoTab_zero : ∀ l : List R, monoTab l 0 = one
  | [] => rfl
  | g :: gs => by
    show mul (if 0 % 2 = 1 then g else one) (monoTab gs (0 / 2)) = one
    rw [ite_eq_right (by decide), Nat.zero_div, monoTab_zero gs, one_mul]

theorem monoTab_take : ∀ (l : List R) (d x : Nat), x < 2 ^ d → monoTab (l.take d) x = monoTab l x
  | [], _, _, _ => by rw [List.take_nil]
  | g :: gs, 0, x, h => by
    rw [show x = 0 by simp at h; omega, List.take_zero]
    exact (monoTab_zero (g :: gs)).symm
  | g :: gs, d + 1, x, h => by
    rw [List.take_succ_cons]
    show mul _ (monoTab (gs.take d) (x / 2)) = mul _ (monoTab gs (x / 2))
    rw [monoTab_take gs d (x / 2) (by rw [Nat.pow_succ] at h; omega)]

theorem mul4 (a b c d : R) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

/-- `mono(l₁ ++ l₂, x + 2^|l₁| y) = mono(l₁, x) mono(l₂, y)` for `x < 2^|l₁|`. -/
theorem monoTab_append : ∀ (l₁ l₂ : List R) (x y : Nat), x < 2 ^ l₁.length →
    monoTab (l₁ ++ l₂) (x + 2 ^ l₁.length * y) = mul (monoTab l₁ x) (monoTab l₂ y)
  | [], l₂, x, y, h => by
    have : x = 0 := by simp at h; omega
    subst this
    show monoTab l₂ (0 + 1 * y) = mul one (monoTab l₂ y)
    rw [Nat.zero_add, Nat.one_mul, one_mul]
  | g :: l₁, l₂, x, y, h => by
    show mul (if (x + 2 ^ (l₁.length + 1) * y) % 2 = 1 then g else one)
        (monoTab (l₁ ++ l₂) ((x + 2 ^ (l₁.length + 1) * y) / 2))
      = mul (mul (if x % 2 = 1 then g else one) (monoTab l₁ (x / 2))) (monoTab l₂ y)
    have e1 : (x + 2 ^ (l₁.length + 1) * y) % 2 = x % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ l₁.length) 2, Nat.mul_assoc]; omega
    have e2 : (x + 2 ^ (l₁.length + 1) * y) / 2 = x / 2 + 2 ^ l₁.length * y := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ l₁.length) 2, Nat.mul_assoc]; omega
    simp only [List.length_cons] at h
    rw [e1, e2, monoTab_append l₁ l₂ (x / 2) y (by rw [Nat.pow_succ] at h; omega), mul_assoc]

theorem sub_add_one_self (g : R) : sub (add one g) g = one := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

/-- From `τ (1 + g) = g`: `(1 - τ)(1 + g) = 1`. -/
theorem pair_inv {τ g : R} (h : mul τ (add one g) = g) : mul (sub one τ) (add one g) = one := by
  rw [sub_mul, one_mul, h, sub_add_one_self]

/-- From `τ (1 + g) = g`: `(1 - τ) g = τ`. -/
theorem pair_tau {τ g : R} (h : mul τ (add one g) = g) : mul (sub one τ) g = τ := by
  rw [sub_mul, one_mul]
  conv => rhs; rw [← mul_one τ, ← sub_add_one_self g, mul_sub, h]

/-- If `τ_t (1 + g_t) = g_t` for every pair, `eq(τ, x) = ∏ (1 - τ_t) · ∏_{t ∈ x} g_t`. -/
theorem eqTab_eq_mono : ∀ (l : List (R × R)), (∀ p ∈ l, mul p.1 (add one p.2) = p.2) →
    ∀ x, eqTab (l.map Prod.fst) x =
      mul (prodL (l.map fun p => sub one p.1)) (monoTab (l.map Prod.snd) x)
  | [], _, _ => (one_mul _).symm
  | (τ, g) :: l, h, x => by
    have hp : mul τ (add one g) = g := h (τ, g) List.mem_cons_self
    have ih := eqTab_eq_mono l (fun p hp' => h p (List.mem_cons_of_mem _ hp')) (x / 2)
    simp only [List.map_cons]
    show mul (if x % 2 = 1 then τ else sub one τ) (eqTab (l.map Prod.fst) (x / 2)) =
      mul (mul (sub one τ) (prodL (l.map fun p => sub one p.1)))
        (mul (if x % 2 = 1 then g else one) (monoTab (l.map Prod.snd) (x / 2)))
    have e : (if x % 2 = 1 then τ else sub one τ) =
        mul (sub one τ) (if x % 2 = 1 then g else one) := by
      split
      · exact (pair_tau hp).symm
      · exact (mul_one _).symm
    rw [e, ih, mul4]

end Ring

section Domain

variable {R : Type} [LawfulIntegralDomain R]

theorem prodL_ne_zero : ∀ (l : List (R × R)), (∀ p ∈ l, mul p.1 (add one p.2) = p.2) →
    prodL (l.map fun p => sub one p.1) ≠ zero
  | [], _ => fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | (τ, g) :: l, h => by
    have hp : mul τ (add one g) = g := h (τ, g) List.mem_cons_self
    have hu : sub one τ ≠ zero := fun hz => by
      have := pair_inv hp
      rw [hz, zero_mul] at this
      exact LawfulIntegralDomain.zero_ne_one this
    exact LawfulIntegralDomain.mul_ne_zero hu
      (prodL_ne_zero l fun p hp' => h p (List.mem_cons_of_mem _ hp'))

end Domain

/-! ## 4. Elements of `E` with one nonzero coefficient -/

/-- `w` as a constant of `E`. -/
def cst (w : Nat) : BinExt320 := BinExt320.ofWords w 0 0 0 0

/-- `w Y^k` (zero for `k ≥ 5`). -/
def atCoeff (k w : Nat) : BinExt320 :=
  BinExt320.ofWords (if k = 0 then w else 0) (if k = 1 then w else 0) (if k = 2 then w else 0)
    (if k = 3 then w else 0) (if k = 4 then w else 0)

/-- Coefficient `k` of an element of `E`, as a word. -/
def coefW (k : Nat) (e : BinExt320) : Nat := (coeff e.1 k).val

theorem rmul_one {w : Nat} (hw : w < 2 ^ 64) : rmul w 1 = w :=
  congrArg GF2_64.val (LawfulCommRing.mul_one (⟨w, hw⟩ : GF2_64))

theorem rmul_zero (w : Nat) : rmul w 0 = 0 := by
  have h := rmul_xor_right w 0 0
  rwa [Nat.xor_self, Nat.xor_self] at h

theorem rmul_ite {w : Nat} (hw : w < 2 ^ 64) (p : Prop) [Decidable p] :
    rmul w (if p then 1 else 0) = if p then w else 0 := by
  split
  · exact rmul_one hw
  · exact rmul_zero w

theorem ofNat_mul {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mul (GF2_64.ofNat a) (GF2_64.ofNat b) = GF2_64.ofNat (rmul a b) :=
  GF2_64.ext (by
    rw [GF2_64.mul_val]
    simp only [GF2_64.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (rmul_lt a b)])

theorem cst_eq_red (a : Nat) : cst a = red mExt (Pol.C (GF2_64.ofNat a)) := by
  apply K.ext
  have h0 : mulXmod mExt.low (modg mExt.low ([] : List GF2_64)) =
      [zero, zero, zero, zero, zero] := by decide +kernel
  show [GF2_64.ofNat a, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0] =
    addHead (GF2_64.ofNat a) (mulXmod mExt.low (modg mExt.low []))
  rw [h0]
  show _ = add (GF2_64.ofNat a) zero :: _
  rw [add_zero]
  rfl

/-- A constant times an element multiplies each coefficient. -/
theorem cst_mul {a : Nat} (ha : a < 2 ^ 64) {b₀ b₁ b₂ b₃ b₄ : Nat} (h₀ : b₀ < 2 ^ 64)
    (h₁ : b₁ < 2 ^ 64) (h₂ : b₂ < 2 ^ 64) (h₃ : b₃ < 2 ^ 64) (h₄ : b₄ < 2 ^ 64) :
    mul (cst a) (BinExt320.ofWords b₀ b₁ b₂ b₃ b₄) =
      BinExt320.ofWords (rmul a b₀) (rmul a b₁) (rmul a b₂) (rmul a b₃) (rmul a b₄) := by
  rw [cst_eq_red, K.C_mul]
  apply K.ext
  show [mul _ _, mul _ _, mul _ _, mul _ _, mul _ _] = _
  rw [ofNat_mul ha h₀, ofNat_mul ha h₁, ofNat_mul ha h₂, ofNat_mul ha h₃, ofNat_mul ha h₄]
  rfl

theorem one_eq_cst : (one : BinExt320) = cst 1 := by decide +kernel

theorem cst_mul_cst {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mul (cst a) (cst b) = cst (rmul a b) := by
  have z : (0 : Nat) < 2 ^ 64 := Nat.two_pow_pos _
  show mul (cst a) (BinExt320.ofWords b 0 0 0 0) = _
  rw [cst_mul ha hb z z z z, rmul_zero]
  rfl

theorem ite_lt {w : Nat} (hw : w < 2 ^ 64) (p : Prop) [Decidable p] :
    (if p then w else 0) < 2 ^ 64 := by
  split
  · exact hw
  · exact Nat.two_pow_pos _

theorem cst_mul_atCoeff {w : Nat} (hw : w < 2 ^ 64) (k : Nat) :
    mul (cst w) (atCoeff k 1) = atCoeff k w := by
  have h1 : (1 : Nat) < 2 ^ 64 := by decide
  rw [atCoeff, cst_mul hw (ite_lt h1 _) (ite_lt h1 _) (ite_lt h1 _) (ite_lt h1 _) (ite_lt h1 _),
    rmul_ite hw, rmul_ite hw, rmul_ite hw, rmul_ite hw, rmul_ite hw]
  rfl

theorem coefW_add (k : Nat) (a b : BinExt320) : coefW k (add a b) = coefW k a ^^^ coefW k b := by
  unfold coefW
  rw [K.add_val, coeff_padd]
  rfl

theorem coefW_zero (k : Nat) : coefW k (zero : BinExt320) = 0 := by
  unfold coefW
  rw [K.zero_val, coeff_replicate_zero]
  rfl

theorem coefW_sumTo (k : Nat) (F : Nat → BinExt320) : ∀ n,
    coefW k (sumTo F n) = xsum (fun b => coefW k (F b)) n
  | 0 => coefW_zero k
  | n + 1 => by
    show coefW k (add (sumTo F n) (F n)) = _
    rw [coefW_add, coefW_sumTo k F n]
    rfl

theorem coefW_atCoeff {k : Nat} (hk : k < 5) (j : Nat) {w : Nat} (hw : w < 2 ^ 64) :
    coefW k (atCoeff j w) = if j = k then w else 0 := by
  have e : ∀ (p : Prop) [Decidable p], (GF2_64.ofNat (if p then w else 0)).val =
      if p then w else 0 := fun p _ => by
    split
    · exact Nat.mod_eq_of_lt hw
    · rfl
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · exact e _
  · exact e _
  · exact e _
  · exact e _
  · exact e _

/-! ## 5. The generators, the pinned point, and the monomials of `E` -/

/-- The words of the first six generators, `θ, θ^2, θ^4, X, X^2, X^4`. -/
def gensWords : List Nat := [thetaPow 1, thetaPow 2, thetaPow 4, 2, 4, 16]

/-- The eight monomial generators, low row variable first: `θ, θ^2, θ^4, X, X^2, X^4, Y, Y^2`. -/
def pinGens : List BinExt320 :=
  gensWords.map cst ++ [BinExt320.Y, mul BinExt320.Y BinExt320.Y]

/-- The pinned low row coordinates, `τ_t = g_t / (1 + g_t)`. -/
def pinPoint : List BinExt320 :=
  [cst 5772811086190238293, cst 18376177690117868746, cst 1537792354547671042,
   cst 18446744073709551607, cst 6148914691236517203, cst 13527612320720337845,
   BinExt320.ofWords 1 0 1 1 1, BinExt320.ofWords 0 1 1 0 1]

/-- `τ_t (1 + g_t) = g_t` for each of the eight coordinates. -/
theorem pinPoint_spec : ∀ p ∈ pinPoint.zip pinGens, mul p.1 (add one p.2) = p.2 := by
  decide +kernel

theorem pinPoint_length : pinPoint.length = 8 := rfl
theorem pinGens_length : pinGens.length = 8 := rfl

theorem pinPairs_fst (d : Nat) : ((pinPoint.zip pinGens).take d).map Prod.fst = pinPoint.take d := by
  rw [List.map_take, List.map_fst_zip (by rw [pinPoint_length, pinGens_length]; exact Nat.le_refl _)]

theorem pinPairs_snd (d : Nat) : ((pinPoint.zip pinGens).take d).map Prod.snd = pinGens.take d := by
  rw [List.map_take, List.map_snd_zip (by rw [pinPoint_length, pinGens_length]; exact Nat.le_refl _)]

/-- The monomial of row `b`: `∏_{t : bit t of b} g_t`. -/
def mono8 (b : Nat) : BinExt320 := monoTab pinGens b

/-- `∏_{t : bit t of x} w_t` in `GF(2^64)`. -/
def wmono : List Nat → Nat → Nat
  | [], _ => 1
  | w :: ws, x => rmul (if x % 2 = 1 then w else 1) (wmono ws (x / 2))

theorem wmono_lt : ∀ (ws : List Nat) (x : Nat), wmono ws x < 2 ^ 64
  | [], _ => (by decide : 1 < 2 ^ 64)
  | _ :: _, _ => rmul_lt _ _

theorem monoTab_cst : ∀ ws : List Nat, (∀ w ∈ ws, w < 2 ^ 64) →
    ∀ x, monoTab (ws.map cst) x = cst (wmono ws x)
  | [], _, _ => one_eq_cst
  | w :: ws, h, x => by
    have hw : w < 2 ^ 64 := h w List.mem_cons_self
    simp only [List.map_cons]
    show mul (if x % 2 = 1 then cst w else one) (monoTab (ws.map cst) (x / 2)) =
      cst (rmul (if x % 2 = 1 then w else 1) (wmono ws (x / 2)))
    have e : (if x % 2 = 1 then cst w else one) = cst (if x % 2 = 1 then w else 1) := by
      split
      · rfl
      · exact one_eq_cst
    rw [e, monoTab_cst ws (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) (x / 2),
      cst_mul_cst (by split; exact hw; decide) (wmono_lt _ _)]

/-- The first six generators make the 64 words `packCol`. -/
theorem wmono_gens : ∀ x, x < 64 → wmono gensWords x = packCol x := by decide +kernel

/-- The last two make `1, Y, Y^2, Y^3`. -/
theorem monoTab_Y : ∀ k, k < 4 →
    monoTab [BinExt320.Y, mul BinExt320.Y BinExt320.Y] k = atCoeff k 1 := by decide +kernel

/-- The monomial of row `b < 256` is `packCol (b % 64)` in coefficient `b / 64`. -/
theorem mono8_eq {b : Nat} (hb : b < 256) : mono8 b = atCoeff (b / 64) (packCol (b % 64)) := by
  have hgw : ∀ w ∈ gensWords, w < 2 ^ 64 := by
    intro w hw
    simp only [gensWords, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact thetaPow_lt _ | decide
  have hlen : (gensWords.map cst).length = 6 := rfl
  have hsplit : b = b % 64 + 2 ^ (gensWords.map cst).length * (b / 64) := by
    rw [hlen]; omega
  rw [mono8, pinGens, hsplit, monoTab_append _ _ _ _ (by rw [hlen]; omega),
    monoTab_cst _ hgw, ← hsplit, wmono_gens _ (Nat.mod_lt _ (by decide)),
    monoTab_Y _ (by omega), cst_mul_atCoeff (packCol_lt _)]

/-! ## 6. Independence -/

/-- A `GF(2)`-combination of the 256 monomials that vanishes is empty. -/
theorem mono8_independent (c : Nat → Bool)
    (h : sumTo (fun b => if c b then mono8 b else zero) 256 = zero) :
    ∀ b, b < 256 → c b = false := by
  have hk : ∀ k, k < 4 → xsum (fun t => if c (64 * k + t) then packCol t else 0) 64 = 0 := by
    intro k hk
    have h0 := congrArg (coefW k) h
    rw [coefW_sumTo, coefW_zero] at h0
    have e1 : ∀ b, b < 256 → coefW k (if c b then mono8 b else zero) =
        if c b then (if b / 64 = k then packCol (b % 64) else 0) else 0 := by
      intro b hb
      split
      · rw [mono8_eq hb, coefW_atCoeff (by omega) _ (packCol_lt _)]
      · exact coefW_zero k
    rw [xsum_congr 256 e1, show (256 : Nat) = 64 * 4 from rfl, xsum_blocks] at h0
    have e2 : ∀ k', k' < 4 →
        xsum (fun t => if c (64 * k' + t) = true then
          (if (64 * k' + t) / 64 = k then packCol ((64 * k' + t) % 64) else 0) else 0) 64 =
        if k' = k then xsum (fun t => if c (64 * k + t) then packCol t else 0) 64 else 0 := by
      intro k' _
      by_cases hkk : k' = k
      · subst hkk
        rw [ite_eq_left rfl]
        exact xsum_congr 64 fun t ht => by
          rw [show (64 * k' + t) / 64 = k' by omega, show (64 * k' + t) % 64 = t by omega,
            ite_eq_left rfl]
      · rw [ite_eq_right hkk]
        exact xsum_eq_zero 64 fun t ht => by
          rw [show (64 * k' + t) / 64 = k' by omega, ite_eq_right hkk]
          split <;> rfl
    rw [xsum_congr 4 e2, xsum_single _ k 4 hk] at h0
    exact h0
  intro b hb
  have hz := congrArg unpack (hk (b / 64) (by omega))
  rw [unpack_xsum _ 64 (Nat.le_refl _), unpack_zero] at hz
  have hbit := congrArg (Nat.testBit · (b % 64)) hz
  simp only [testBit_xsum_pow, Nat.zero_testBit] at hbit
  rw [show 64 * (b / 64) + b % 64 = b by omega] at hbit
  simpa [Nat.mod_lt b (show 0 < 64 by decide)] using hbit

/-- **The pinned weights are `GF(2)`-independent.** For every `d ≤ 8`, a combination with
coefficients `c b ∈ GF(2)` of the weights `eq(pinPoint[..d], b)`, `b < 2^d`, that sums to zero in
`E` has every coefficient zero. -/
theorem pinned_independent (d : Nat) (hd : d ≤ 8) (c : Nat → Bool)
    (h : sumTo (fun b => if c b then eqTab (pinPoint.take d) b else zero) (2 ^ d) = zero) :
    ∀ b, b < 2 ^ d → c b = false := by
  have hpairs : ∀ p ∈ (pinPoint.zip pinGens).take d, mul p.1 (add one p.2) = p.2 :=
    fun p hp => pinPoint_spec p (List.mem_of_mem_take hp)
  have hP := prodL_ne_zero _ hpairs
  have heq : ∀ b, b < 2 ^ d → (if c b then eqTab (pinPoint.take d) b else zero) =
      mul (prodL (((pinPoint.zip pinGens).take d).map fun p => sub one p.1))
        (if (c b && decide (b < 2 ^ d)) then mono8 b else zero) := by
    intro b hb
    rw [decide_eq_true hb, Bool.and_true]
    split
    · rw [← pinPairs_fst, eqTab_eq_mono _ hpairs, pinPairs_snd, monoTab_take _ _ _ hb]
      rfl
    · exact (mul_zero _).symm
  rw [sumTo_congr _ heq, sumTo_mul_left] at h
  have hS := (LawfulIntegralDomain.mul_eq_zero _ _ h).resolve_left hP
  have hle : 2 ^ d ≤ 256 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) hd) (by decide)
  have h256 : sumTo (fun b => if (c b && decide (b < 2 ^ d)) then mono8 b else zero) 256 =
      zero := by
    rw [show (256 : Nat) = 2 ^ d + (256 - 2 ^ d) by omega,
      sumTo_extend (2 ^ d) (fun i hi => by rw [decide_eq_false (by omega), Bool.and_false]; rfl)]
    exact hS
  intro b hb
  have := mono8_independent _ h256 b (by omega)
  rwa [decide_eq_true hb, Bool.and_true] at this

/-- The form the zerocheck uses: a selection of the weights sums to zero exactly when it selects
nothing. -/
theorem pinned_zero_iff (d : Nat) (hd : d ≤ 8) (p : Nat → Bool) :
    sumTo (fun b => if p b then eqTab (pinPoint.take d) b else zero) (2 ^ d) = zero ↔
      ∀ b, b < 2 ^ d → p b = false :=
  ⟨pinned_independent d hd p, fun h => sumTo_eq_zero _ fun b hb => by rw [h b hb]; rfl⟩

/-! ## 7. The skip domain: bytes of the AES field inside `GF(2^64)` -/

/-- `xtime` of the AES field on bytes: multiplication by `x` modulo `x^8 + x^4 + x^3 + x + 1`. -/
def aesXtime (a : Nat) : Nat := (a <<< 1) ^^^ (if a.testBit 7 then 0x11b else 0)

def aesXtimeIter : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => aesXtimeIter n (aesXtime a)

/-- The product of two bytes in `GF(2^8) = GF(2)[x]/(x^8 + x^4 + x^3 + x + 1)`. -/
def aesMul (a b : Nat) : Nat := xsum (fun i => if b.testBit i then aesXtimeIter i a else 0) 8

/-- The byte `v` as the element `Σ_{i : bit i of v} θ^i` of `GF(2^64)`. -/
def iota (v : Nat) : Nat := xsum (fun i => if v.testBit i then thetaPow i else 0) 8

theorem iota_lt (v : Nat) : iota v < 2 ^ 64 :=
  xsum_lt 8 fun i _ => ite_lt (thetaPow_lt i) _

theorem iota_xor (x y : Nat) : iota (x ^^^ y) = iota x ^^^ iota y := by
  unfold iota
  rw [← xsum_xor]
  exact xsum_congr 8 fun i _ => by rw [Nat.testBit_xor, ite_xor_cond]

theorem aesXtime_xor (x y : Nat) : aesXtime (x ^^^ y) = aesXtime x ^^^ aesXtime y := by
  unfold aesXtime
  rw [Nat.shiftLeft_xor_distrib, Nat.testBit_xor, ite_xor_cond]
  ac_rfl

theorem aesXtimeIter_xor : ∀ n x y, aesXtimeIter n (x ^^^ y) = aesXtimeIter n x ^^^ aesXtimeIter n y
  | 0, _, _ => rfl
  | n + 1, x, y => by rw [aesXtimeIter, aesXtime_xor, aesXtimeIter_xor n]; rfl

theorem aesMul_xor_left (x y b : Nat) : aesMul (x ^^^ y) b = aesMul x b ^^^ aesMul y b := by
  unfold aesMul
  rw [← xsum_xor]
  exact xsum_congr 8 fun i _ => by rw [aesXtimeIter_xor, ite_xor_val]

theorem aesMul_xor_right (a x y : Nat) : aesMul a (x ^^^ y) = aesMul a x ^^^ aesMul a y := by
  unfold aesMul
  rw [← xsum_xor]
  exact xsum_congr 8 fun i _ => by rw [Nat.testBit_xor, ite_xor_cond]

theorem lin_zero {f : Nat → Nat} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : f 0 = 0 := by
  have h := hf 0 0
  rwa [Nat.xor_self, Nat.xor_self] at h

theorem xor_mod_256 (x y : Nat) : (x ^^^ y) % 256 = x % 256 ^^^ y % 256 :=
  Nat.eq_of_testBit_eq fun i => by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_xor,
      Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    cases decide (i < 8) <;> simp

/-- Two `xor`-linear maps that agree on the bits `2^i`, `i < 8`, agree on bytes. -/
theorem lin_ext8 (f g : Nat → Nat) (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (hb : ∀ i, i < 8 → f (2 ^ i) = g (2 ^ i)) :
    ∀ a, a < 256 → f a = g a := by
  intro a ha
  have := lin_ext (fun x => f (x % 256)) (fun x => g (x % 256))
    (fun x y _ _ => by rw [xor_mod_256, hf])
    (fun x y _ _ => by rw [xor_mod_256, hg])
    (fun i hi => by
      by_cases h8 : i < 8
      · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) h8) (by decide))]
        exact hb i h8
      · rw [show 2 ^ i % 256 = 0 by
          rw [show i = 8 + (i - 8) by omega, Nat.pow_add, Nat.mul_mod_right]]
        rw [lin_zero hf, lin_zero hg])
    a (by omega)
  simpa [Nat.mod_eq_of_lt ha] using this

/-- The 64 products of basis bytes; `theta_root` is what makes them agree. -/
theorem iota_basis : ∀ i, i < 8 → ∀ j, j < 8 →
    rmul (iota (2 ^ i)) (iota (2 ^ j)) = iota (aesMul (2 ^ i) (2 ^ j)) := by decide +kernel

/-- `iota` is multiplicative from the AES field. -/
theorem iota_mul {a b : Nat} (ha : a < 256) (hb : b < 256) :
    rmul (iota a) (iota b) = iota (aesMul a b) := by
  refine lin_ext8 (fun x => rmul (iota x) (iota b)) (fun x => iota (aesMul x b))
    (fun x y => by rw [iota_xor, rmul_xor_left])
    (fun x y => by rw [aesMul_xor_left, iota_xor]) (fun i hi => ?_) a ha
  exact lin_ext8 (fun y => rmul (iota (2 ^ i)) (iota y)) (fun y => iota (aesMul (2 ^ i) y))
    (fun x y => by rw [iota_xor, rmul_xor_right])
    (fun x y => by rw [aesMul_xor_right, iota_xor]) (iota_basis i hi) b hb

theorem packCol_low : ∀ t, t < 8 → packCol t = thetaPow t := by decide +kernel

/-- On bytes, `iota` is `pack`. -/
theorem iota_eq_pack {v : Nat} (hv : v < 256) : iota v = pack v := by
  rw [pack, show (64 : Nat) = 8 + 56 from rfl, xsum_add,
    xsum_eq_zero (f := fun i => if v.testBit (8 + i) then packCol (8 + i) else 0) 56
      (fun i _ => by
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
          ((show (256 : Nat) = 2 ^ 8 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl),
    Nat.xor_zero, iota]
  exact xsum_congr 8 fun i hi => by rw [packCol_low i hi]

theorem iota_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : iota a = iota b) : a = b := by
  have hA := unpack_pack (show a < 2 ^ 64 by omega)
  have hB := unpack_pack (show b < 2 ^ 64 by omega)
  rw [← iota_eq_pack ha] at hA
  rw [← iota_eq_pack hb] at hB
  rw [← hA, ← hB, h]

/-- The skip point of byte `v`: `iota v` as a constant of `E`. -/
def skipPoint (v : Nat) : BinExt320 := cst (iota v)

/-- The bits of a row: the skip covers seven bit variables. -/
def rowBits : Nat := 128

/-- The univariate skip domain, bytes `0 .. 127`. -/
def skipDomain : List BinExt320 := (List.range rowBits).map skipPoint

/-- Its coset, bytes `128 .. 255`. -/
def skipCoset : List BinExt320 := (List.range' rowBits rowBits).map skipPoint

/-- The 256 skip points are distinct, from `iota_inj` (no list of field elements is decided). -/
theorem skipPoints_nodup : (skipDomain ++ skipCoset).Nodup := by
  have e : skipDomain ++ skipCoset = (List.range 256).map skipPoint := by
    rw [skipDomain, skipCoset, rowBits, show (256 : Nat) = 128 + 128 from rfl, List.range_add,
      List.range'_eq_map_range, List.map_append, List.map_map]
  rw [e]
  refine GF2_64.nodup_map_range skipPoint 256 fun a b ha hb h => iota_inj (by omega) (by omega) ?_
  have h0 := congrArg (coefW 0) h
  have c : ∀ v, coefW 0 (skipPoint v) = iota v := fun v => Nat.mod_eq_of_lt (iota_lt v)
  rwa [c, c] at h0

/-! ## 8. `arx_skip.params` -/

open Dsig.Compiler.Arx in
/-- `"ARXS"`, `u32 2`, `u32 rowBits`, `θ` as a `u64`, then the five coefficient words of each
pinned element, little-endian. -/
def paramsBytes : ByteArray :=
  ⟨("ARXS".toUTF8.toList ++ u32le 2 ++ u32le rowBits ++ u64le theta ++
    pinPoint.flatMap fun e => e.1.flatMap fun c => u64le c.val).toArray⟩

#guard paramsBytes.size = 340

#assert_std_axioms theta_root thetaPow_eq unpack_packCol unpack_pack eqTab_eq_mono prodL_ne_zero
  pinPoint_spec mono8_eq mono8_independent pinned_independent pinned_zero_iff iota_mul
  iota_eq_pack iota_inj skipPoints_nodup

end Dsig.Compiler.ArxSkip

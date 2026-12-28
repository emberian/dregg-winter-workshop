-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotWraps
import Init.Data.Nat.Sqrt

/-!
# Slot sender samples at the coefficient interface

An integer model of the full-roster path of `slot_encrypt/cipher.rs`, with
`libm` 0.2.16. Inputs are little-endian u64 words read from the coins XOF.
The bounds below are on the model. The correspondence of Rust operations
to round-to-nearest binary64, libm source to this transcription (including
argument reduction), correctly rounded sqrt on the target, and the Rust
cast remain external. No floating-point primitive runs in the proofs.

The counting experiment varies honest registrations with sender words and
extra tape rows fixed. Rust hashes public keys into the domain. Applying the
count to that joint experiment requires a separate distribution argument.
-/

namespace PanZk.Zkvm.SlotEncryption.Wraps.SlotSampler
open WrapTail Tail
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2200
set_option maxHeartbeats 350000

/-! Finite values are integers in units of 2⁻¹⁰⁷⁴. Signed zeros coincide.
We only need the binary64 grid far below overflow. A ratio is rounded once,
including any remainder below one unit, using the spacing of its binade. -/

def one : Nat := 2 ^ 1074

def spacing (m : Nat) : Nat := 2 ^ (m.log2 - 52)

def nearest (m d : Nat) : Nat :=
  let q := m / d
  let r := m % d
  if d < 2*r ∨ (d = 2*r ∧ q % 2 = 1) then q + 1 else q

def rounded (m d : Nat) : Nat :=
  let u := spacing (m / d)
  nearest m (d * u) * u

def signed (x : Int) (m : Nat) : Int :=
  if x < 0 then -(m : Int) else m

def plus (x y : Int) : Int := signed (x+y) (rounded (x+y).natAbs 1)
def times (x y : Int) : Int := signed (x*y) (rounded (x*y).natAbs one)
def quot (x y : Int) : Int := signed (x*y) (rounded (x.natAbs * one) y.natAbs)
def integral (x : Int) : Int := signed x (nearest x.natAbs one)

/-- Round the exact square root by comparing squares at the midpoint. -/
def root (a : Nat) : Nat :=
  let m := a * one
  let u := 2 ^ (m.log2 / 2 - 52)
  let q := (m / (u*u)).sqrt
  let mid := (2*q + 1) * u
  if mid*mid < 4*m ∨ (mid*mid = 4*m ∧ q % 2 = 1) then (q+1)*u else q*u

/-- Decode a positive normal binary64 literal, given its bits. -/
def lit (b : Nat) : Int :=
  Int.ofNat ((2^52 + b % 2^52) * 2^(b / 2^52 - 1))

def tau := lit 0x401921fb54442d18
def sender := quot (lit 0x402fcccccccccccd) (root tau.natAbs)

def factor (compact : Bool) : Nat := if compact then 327 else 1024
def floodStd (n k : Nat) (compact : Bool) : Int :=
  times (times sender (root (n * 2 * k * one))) (factor compact * one : Nat)

/-! Upper bounds in the same units. `up` charges a whole ulp even at a tie. -/

def up (a : Nat) := a + (a / 2^52 + 1)
def mulHi (a b : Nat) := up (a*b / one)
def addHi (a b : Nat) := up (a+b)

private theorem spacing_le {e m a : Nat} (he : e ≤ m.log2) (hma : m ≤ a) :
    2 ^ (e - 52) ≤ a / 2^52 + 1 := by
  by_cases h : 52 ≤ e
  · have hp : m ≠ 0 := by
      intro hm
      have : m = 0 := by omega
      subst m
      change e ≤ 0 at he
      omega
    have hpow : 2 ^ (e - 52) * 2 ^ 52 ≤ a := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h]
      exact Nat.le_trans ((Nat.le_log2 hp).mp he) hma
    exact Nat.le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 2^52)).mpr hpow)
      (Nat.le_succ _)
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

private theorem nearest_le (m d : Nat) : nearest m d ≤ m / d + 1 := by
  simp only [nearest]
  split <;> omega

private theorem rounded_le {m d a : Nat} (h : m/d ≤ a) :
    rounded m d ≤ up a := by
  let u := spacing (m/d)
  have hu : u ≤ a / 2^52 + 1 := spacing_le (Nat.le_refl _) h
  calc
    rounded m d ≤ (m / (d*u) + 1) * u := Nat.mul_le_mul_right _ (nearest_le ..)
    _ = m / d / u * u + u := by rw [Nat.add_mul, Nat.one_mul, Nat.div_div_eq_div_mul]
    _ ≤ up a := Nat.add_le_add (Nat.le_trans (Nat.div_mul_le_self _ _) h) hu

private theorem signed_abs (x : Int) (m : Nat) : (signed x m).natAbs = m := by
  unfold signed
  split <;> simp

private theorem times_le {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (times x y).natAbs ≤ mulHi a b := by
  rw [times, signed_abs, Int.natAbs_mul]
  exact rounded_le (Nat.div_le_div_right (Nat.mul_le_mul hx hy))

private theorem plus_le {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (plus x y).natAbs ≤ addHi a b := by
  rw [plus, signed_abs]
  apply rounded_le
  rw [Nat.div_one]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add hx hy)

private theorem neg_le {x : Int} {a : Nat} (hx : x.natAbs ≤ a) : (-x).natAbs ≤ a := by
  rwa [Int.natAbs_neg]

private theorem root_le {a b : Nat} (h : a * one ≤ b*b) : root a ≤ up b := by
  let m := a * one
  let u := 2 ^ (m.log2 / 2 - 52)
  let q := (m / (u*u)).sqrt
  have hq : q*u ≤ b := by
    have h1 : q*u * (q*u) ≤ b*b := calc
      _ = (q*q)*(u*u) := by ac_rfl
      _ ≤ m / (u*u) * (u*u) := Nat.mul_le_mul_right _ (Nat.sqrt_le _)
      _ ≤ m := Nat.div_mul_le_self _ _
      _ ≤ b*b := h
    exact Nat.le_of_not_gt fun hgt => Nat.not_lt_of_ge h1 (Nat.mul_lt_mul_of_lt_of_lt hgt hgt)
  have hu : u ≤ b / 2^52 + 1 := by
    by_cases hm : m = 0
    · unfold u
      rw [hm]
      change 1 ≤ _
      omega
    let p := 2 ^ (m.log2 / 2)
    have hp : p ≤ b := by
      have h1 : p*p ≤ b*b := calc
        _ = 2 ^ (m.log2 / 2 + m.log2 / 2) := (Nat.pow_add ..).symm
        _ ≤ 2 ^ m.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := Nat.log2_self_le hm
        _ ≤ b*b := h
      exact Nat.le_of_not_gt fun hgt => Nat.not_lt_of_ge h1 (Nat.mul_lt_mul_of_lt_of_lt hgt hgt)
    exact spacing_le (e := m.log2 / 2) (by unfold p; rw [Nat.log2_two_pow]; exact Nat.le_refl _) hp
  have h2 : (q+1)*u ≤ up b := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hq hu
  unfold root
  dsimp only
  split
  · exact h2
  · exact Nat.le_trans hq (Nat.le_add_right ..)

/-- The f64 conversion, addition of 1/2 and scaling by 2⁻⁵² are exact.
The numerator is odd and uses at most 53 bits. -/
def numerator (w : UInt64) := 2 * (w.toNat / 4096) + 1

def uniform (w : UInt64) : Int := ((numerator w * 2^1021 : Nat) : Int)

theorem numerator_range (w : UInt64) :
    (numerator w = 1 ∨ 3 ≤ numerator w) ∧ numerator w < 2^53 ∧ numerator w % 2 = 1 := by
  have := w.toNat_lt
  unfold numerator
  omega

theorem uniform_range (w : UInt64) :
    2^1021 ≤ uniform w ∧ uniform w < (one : Int) := by
  obtain ⟨h, hlt, _⟩ := numerator_range w
  constructor
  · change (↑(1 * 2^1021 : Nat) : Int) ≤ _
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega : 1 ≤ numerator w))
  · exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hlt (by decide : 0 < 2^1021))
      (by decide : 2^53 * 2^1021 ≤ one))

private theorem sender_le : sender.natAbs ≤ 6343182259 * one / 1000000000 := by decide +kernel

private theorem plus_error {x y : Int} (h : (x+y).natAbs ≤ 1024 * one) :
    (plus x y - (x+y)).natAbs ≤ one / 2^40 := by
  let m := (x+y).natAbs
  have hu : spacing m ≤ one / 2^40 := Nat.le_trans
    (spacing_le (Nat.le_refl _) h) (by decide)
  have hr : rounded m 1 ≤ m + spacing m ∧ m ≤ rounded m 1 + spacing m := by
    have hd := Nat.div_add_mod m (spacing m)
    have hl := Nat.mod_lt m (show 0 < spacing m from Nat.two_pow_pos _)
    rw [Nat.mul_comm] at hd
    simp only [rounded, Nat.div_one, Nat.one_mul, nearest]
    split
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · omega
  change (signed (x+y) (rounded m 1) - (x+y)).natAbs ≤ _
  have hm : m = (x+y).natAbs := rfl
  unfold signed
  split <;> omega

private theorem add_error {x y : Int} {a b : Nat}
    (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) (h : a+b ≤ 1024 * one) :
    (plus x y - (x+y)).natAbs ≤ one / 2^40 :=
  plus_error (Nat.le_trans (Int.natAbs_add_le ..) (Nat.le_trans (Nat.add_le_add hx hy) h))

private theorem self_le (x : Int) : x.natAbs ≤ x.natAbs := Nat.le_refl _

/-! Logarithm. For the least possible input we evaluate the endpoint.
For all the others the exponent has magnitude at most 52, leaving room
for a triangle inequality through the whole reduced polynomial. -/

def logBody (f dk : Int) : Int :=
  let hfsq := times (times (one / 2 : Nat) f) f
  let s := quot f (plus (2 * one : Nat) f)
  let z := times s s
  let w := times z z
  let t1 := times w (plus (lit 0x3fd999999997fa04)
    (times w (plus (lit 0x3fcc71c51d8e78af) (times w (lit 0x3fc39a09d078c69f)))))
  let t2 := times z (plus (lit 0x3fe5555555555593) (times w (plus (lit 0x3fd2492494229359)
    (times w (plus (lit 0x3fc7466496cb03de) (times w (lit 0x3fc2f112df3e5244)))))))
  let r := plus t2 t1
  plus (plus (plus (plus (times s (plus hfsq r)) (times dk (lit 0x3dea39ef35793c76)))
    (-hfsq)) f) (times dk (lit 0x3fe62e42fee00000))

/-- `log.rs` on odd numerators n / 2^53. The high-word reduction adds
0x3ff00000 - 0x3fe6a09e, carrying exactly at significand 0x16a09e… . -/
def logOdd (n : Nat) : Int :=
  let e := n.log2
  let m := n * 2^(52-e)
  let carry := 0x16a09e * 2^32 ≤ m
  let x : Nat := if carry then m * 2^1021 else m * 2^1022
  let k := if carry then 52-e else 53-e
  logBody (plus x (-(one : Int))) (-(↑(k * one) : Int))

def logMax := 36736800570 * one / 1000000000

private theorem rounded_lo (m d : Nat) : m/d ≤ rounded m d + spacing (m/d) := by
  let u := spacing (m/d)
  have hd := Nat.div_add_mod (m/d) u
  have hl := Nat.mod_lt (m/d) (show 0 < u from Nat.two_pow_pos _)
  rw [Nat.mul_comm] at hd
  have h : m/d/u ≤ nearest m (d*u) := by
    rw [Nat.div_div_eq_div_mul]
    simp only [nearest]
    split <;> omega
  exact Nat.le_trans (by omega : m/d ≤ m/d/u*u + u) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

private theorem plus_np {x y : Int} (h : x+y ≤ 0) : plus x y ≤ 0 := by
  unfold plus signed
  split
  · omega
  · rw [show x+y = 0 by omega]
    decide

private theorem times_np {x y : Int} (h : x*y ≤ 0) : times x y ≤ 0 := by
  unfold times signed
  split
  · omega
  · rw [show x*y = 0 by omega]
    decide

private theorem times_nn {x y : Int} (h : 0 ≤ x*y) : 0 ≤ times x y := by
  rw [times, signed, ite_eq_right (Int.not_lt.mpr h)]
  omega

private theorem times_pos_args {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ times x y :=
  times_nn (Int.mul_nonneg hx hy)

private theorem plus_pos_args {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ plus x y := by
  rw [plus, signed, ite_eq_right (by omega : ¬ x+y < 0)]
  omega

private theorem square_nn (x : Int) : 0 ≤ times x x :=
  times_nn (by rw [← Int.natAbs_mul_self]; omega)

private theorem quot_np {x y : Int} (hx : x ≤ 0) (hy : 0 < y) : quot x y ≤ 0 := by
  by_cases hx' : x < 0
  · rw [quot, signed, ite_eq_left (Int.mul_neg_of_neg_of_pos hx' hy)]
    omega
  rw [show x = 0 by omega]
  simp [quot, signed, rounded, nearest, spacing, Nat.zero_div, Nat.zero_mod]

private theorem lit_nn (b : Nat) : 0 ≤ lit b := Int.natCast_nonneg _

private theorem large_k {dk : Int} (hk : dk.natAbs ≤ 52 * one) (hk' : dk ≤ -(one : Int)) :
    times dk (lit 0x3fe62e42fee00000) ≤ -(↑(65 * one / 100) : Int) := by
  let a := lit 0x3fe62e42fee00000
  have hp : 0 < one := by decide
  have hsign : dk * a < 0 :=
    Int.mul_neg_of_neg_of_pos (by omega) (by unfold a; decide)
  change signed (dk*a) (rounded (dk*a).natAbs one) ≤ _
  rw [signed, ite_eq_left hsign, Int.natAbs_mul]
  have hl : a.natAbs ≤ dk.natAbs * a.natAbs / one :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  have hu : dk.natAbs * a.natAbs / one ≤ 52 * one :=
    Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hk)) (by unfold a; decide)
  have h := rounded_lo (dk.natAbs * a.natAbs) one
  have he : spacing (dk.natAbs * a.natAbs / one) ≤ one / 2^40 :=
    Nat.le_trans (spacing_le (Nat.le_refl _) hu) (by decide)
  have : 69 * one / 100 ≤ a.natAbs := by unfold a; decide
  have : 2^52 ≤ one := by decide
  omega

private theorem remainder_np {a b : Int} (ha : a.natAbs ≤ 64 * one / 100)
    (hb : b ≤ -(↑(65 * one / 100) : Int)) : plus a b ≤ 0 := by
  apply plus_np
  omega

private theorem logBody_np {f dk : Int} (h : f ≤ 0) (hn : dk ≤ 0)
    (hden : 0 < plus (2 * one : Nat) f) : logBody f dk ≤ 0 := by
  have hsq : 0 ≤ times (times (one / 2 : Nat) f) f :=
    times_nn (Int.mul_nonneg_of_nonpos_of_nonpos
      (times_np (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h)) h)
  have hz := square_nn (quot f (plus (2 * one : Nat) f))
  have hw := square_nn (times (quot f (plus (2 * one : Nat) f)) (quot f (plus (2 * one : Nat) f)))
  have hr := plus_pos_args
    (times_pos_args hz (plus_pos_args (lit_nn 0x3fe5555555555593) (times_pos_args hw
      (plus_pos_args (lit_nn 0x3fd2492494229359) (times_pos_args hw
        (plus_pos_args (lit_nn 0x3fc7466496cb03de) (times_pos_args hw (lit_nn 0x3fc2f112df3e5244))))))))
    (times_pos_args hw (plus_pos_args (lit_nn 0x3fd999999997fa04) (times_pos_args hw
      (plus_pos_args (lit_nn 0x3fcc71c51d8e78af) (times_pos_args hw (lit_nn 0x3fc39a09d078c69f))))))
  have ht := times_np (Int.mul_nonpos_of_nonpos_of_nonneg (quot_np h hden) (plus_pos_args hsq hr))
  have hm := fun b => times_np (Int.mul_nonpos_of_nonpos_of_nonneg hn (lit_nn b))
  have ha := plus_np (Int.add_nonpos ht (hm 0x3dea39ef35793c76))
  have hb := plus_np (Int.add_nonpos ha (Int.neg_nonpos_of_nonneg hsq))
  exact plus_np (Int.add_nonpos (plus_np (Int.add_nonpos hb h)) (hm 0x3fe62e42fee00000))

private theorem logBody_le {f dk : Int}
    (hf : f.natAbs ≤ 42 * one / 100) (hk : dk.natAbs ≤ 52 * one)
    (hn : dk ≤ 0) (hsign : f ≤ 0 ∨ dk ≤ -(one : Int)) :
    (logBody f dk).natAbs ≤ logMax ∧ logBody f dk ≤ 0 := by
  have he := add_error (self_le (2 * one : Nat)) hf (by decide)
  have hden : 0 < plus (2 * one : Nat) f := by
    have : 100 ≤ one := by decide
    omega
  have hd : 15 * one / 10 ≤ (plus (2 * one : Nat) f).natAbs := by
    have : 100 ≤ one := by decide
    omega
  have hs : (quot f (plus (2 * one : Nat) f)).natAbs ≤ 29 * one / 100 := by
    rw [quot, signed_abs]
    exact Nat.le_trans (rounded_le (Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hf))
      (Nat.div_le_div_left hd (by decide)))) (by decide)
  have hh := times_le (times_le (self_le (one / 2 : Nat)) hf) hf
  have hz := times_le hs hs
  have hw := times_le hz hz
  have ht1 := times_le hw (plus_le (self_le (lit 0x3fd999999997fa04)) (times_le hw (plus_le
    (self_le (lit 0x3fcc71c51d8e78af)) (times_le hw (self_le (lit 0x3fc39a09d078c69f))))))
  have ht2 := times_le hz (plus_le (self_le (lit 0x3fe5555555555593)) (times_le hw
    (plus_le (self_le (lit 0x3fd2492494229359)) (times_le hw (plus_le
      (self_le (lit 0x3fc7466496cb03de)) (times_le hw (self_le (lit 0x3fc2f112df3e5244))))))))
  have ht := plus_le (plus_le (plus_le
    (times_le hs (plus_le hh (plus_le ht2 ht1))) (times_le hk (self_le (lit 0x3dea39ef35793c76))))
    (neg_le hh)) hf
  refine ⟨Nat.le_trans (plus_le ht (times_le hk (self_le (lit 0x3fe62e42fee00000))))
    (by decide +kernel), ?_⟩
  -- Either the reduced argument is nonpositive, or the last negative
  -- multiple of ln(2) dominates the entire correction.
  rcases hsign with h | h
  · exact logBody_np h hn hden
  · exact remainder_np (Nat.le_trans ht (by decide +kernel)) (large_k hk h)

theorem log_range (w : UInt64) :
    (logOdd (numerator w)).natAbs ≤ logMax ∧ logOdd (numerator w) ≤ 0 := by
  obtain ⟨h, hlt, _⟩ := numerator_range w
  rcases h with h | h
  · rw [h]; decide +kernel
  let n := numerator w
  let e := n.log2
  let m := n * 2^(52-e)
  have hn : n ≠ 0 := by unfold n; omega
  have he : e < 53 := (Nat.log2_lt hn).mpr hlt
  have hp : 1 ≤ e := (Nat.le_log2 hn).mpr (by unfold n; omega)
  have hm : 2^52 ≤ m := calc
    _ = 2^e * 2^(52-e) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    _ ≤ m := Nat.mul_le_mul_right _ (Nat.log2_self_le hn)
  have hm' : m < 2^53 := calc
    m < 2^(e+1) * 2^(52-e) := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
    _ = 2^53 := by rw [← Nat.pow_add, show e+1+(52-e) = 53 by omega]
  have hred : ∀ x : Nat, 70 * one / 100 ≤ x → x ≤ 1415 * one / 1000 →
      (plus x (-(one : Int))).natAbs ≤ 42 * one / 100 := by
    intro x hx hx'
    have he' := add_error (show (x : Int).natAbs ≤ 1415 * one / 1000 from hx')
      (self_le (-(one : Int))) (by decide)
    have : 10000 ≤ one := by decide
    omega
  let carry := 0x16a09e * 2^32 ≤ m
  let x : Nat := if carry then m * 2^1021 else m * 2^1022
  let k := if carry then 52-e else 53-e
  apply logBody_le (f := plus x (-(one : Int))) (dk := -(↑(k * one) : Int))
  · by_cases hc : carry
    · unfold x
      rw [ite_eq_left hc]
      exact hred _ (Nat.le_trans (by decide) (Nat.mul_le_mul_right (2^1021) (show 0x16a09e * 2^32 ≤ m from hc)))
        (Nat.le_trans (Nat.mul_le_mul_right (2^1021) (Nat.le_of_lt hm')) (by decide))
    · unfold x
      rw [ite_eq_right hc]
      exact hred _ (Nat.le_trans (by decide) (Nat.mul_le_mul_right (2^1022) hm))
        (Nat.le_trans (Nat.mul_le_mul_right (2^1022) (Nat.le_of_lt (Nat.lt_of_not_ge
          (show ¬ 0x16a09e * 2^32 ≤ m from hc)))) (by decide))
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (by unfold k; split <;> omega)
  · omega
  · by_cases hc : carry
    · left
      apply plus_np
      have hx : x ≤ one := by
        unfold x
        rw [ite_eq_left hc]
        exact Nat.le_trans (Nat.mul_le_mul_right (2^1021) (Nat.le_of_lt hm')) (by decide)
      omega
    · right
      have hk : 1 ≤ k := by unfold k; rw [ite_eq_right hc]; omega
      have := Nat.mul_le_mul_right one hk
      omega

theorem radicand_nonneg (w : UInt64) :
    0 ≤ times (-(↑(2 * one) : Int)) (logOdd (numerator w)) :=
  times_nn (Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (log_range w).2)

/-! The reduced kernels from libm 0.2.16, src/math/{k_sin,k_cos}.rs,
and the reductions below follow the FreeBSD msun routines.

Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
Developed at SunPro, a Sun Microsystems, Inc. business.
Permission to use, copy, modify, and distribute this software is freely
granted, provided that this notice is preserved.
-/

def kSin (x y : Int) (direct : Bool) : Int :=
  let z := times x x
  let w := times z z
  let r := plus (plus (lit 0x3f8111111110f8a6)
    (times z (plus (-(lit 0x3f2a01a019c161d5)) (times z (lit 0x3ec71de357b1fe7d)))))
    (times (times z w) (plus (-(lit 0x3e5ae5e68a2b9ceb)) (times z (lit 0x3de5d93a5acfd57c))))
  let v := times z x
  let s1 := -(lit 0x3fc5555555555549)
  if direct then plus x (times v (plus s1 (times z r)))
  else plus x (-(plus (plus (times z (plus (times (one / 2 : Nat) y) (-(times v r)))) (-y))
      (-(times v s1))))

def cosPoly (z : Int) : Int :=
  let w := times z z
  plus (times z (plus (lit 0x3fa555555555554c)
    (times z (plus (-(lit 0x3f56c16c16c15177)) (times z (lit 0x3efa01a019cb1590))))))
    (times (times w w) (plus (-(lit 0x3e927e4f809c52ad))
      (times z (plus (lit 0x3e21ee9ebdb4b1c4) (times z (-(lit 0x3da8fae9be8838d4)))))))

def finishCos (hz zr xy : Int) : Int :=
  let w := plus one (-hz)
  plus w (plus (plus (plus one (- w)) (-hz)) (plus zr (-xy)))

def kCos (x y : Int) : Int :=
  let z := times x x
  finishCos (times (one / 2 : Nat) z) (times z (cosPoly z)) (times x y)

def xMax := 8 * one / 10
def yMax := one / 1000000000
def trigMax := one + one / 100000000

private theorem kSin_le {x y : Int} (hx : x.natAbs ≤ xMax) (hy : y.natAbs ≤ yMax)
    (direct : Bool) : (kSin x y direct).natAbs ≤ trigMax := by
  have hz := times_le hx hx
  have hw := times_le hz hz
  have hr := plus_le (plus_le (self_le (lit 0x3f8111111110f8a6))
    (times_le hz (plus_le (self_le (-(lit 0x3f2a01a019c161d5))) (times_le hz (self_le (lit 0x3ec71de357b1fe7d))))))
    (times_le (times_le hz hw) (plus_le (self_le (-(lit 0x3e5ae5e68a2b9ceb)))
      (times_le hz (self_le (lit 0x3de5d93a5acfd57c)))))
  have hv := times_le hz hx
  have h1 := self_le (-(lit 0x3fc5555555555549))
  cases direct
  · exact Nat.le_trans (plus_le hx (neg_le (plus_le (plus_le
      (times_le hz (plus_le (times_le (self_le (one / 2 : Nat)) hy) (neg_le (times_le hv hr))))
      (neg_le hy)) (neg_le (times_le hv h1))))) (by decide +kernel)
  · exact Nat.le_trans (plus_le hx (times_le hv (plus_le h1 (times_le hz hr)))) (by decide +kernel)

private theorem cosPoly_le {z : Int} (hz : z.natAbs ≤ one) : (cosPoly z).natAbs ≤ one/8 := by
  have hw := times_le hz hz
  exact Nat.le_trans (plus_le (times_le hz (plus_le (self_le (lit 0x3fa555555555554c))
    (times_le hz (plus_le (self_le (-(lit 0x3f56c16c16c15177)))
      (times_le hz (self_le (lit 0x3efa01a019cb1590)))))))
    (times_le (times_le hw hw) (plus_le (self_le (-(lit 0x3e927e4f809c52ad)))
      (times_le hz (plus_le (self_le (lit 0x3e21ee9ebdb4b1c4))
        (times_le hz (self_le (-(lit 0x3da8fae9be8838d4))))))))) (by decide +kernel)

private theorem half_le {z : Int} (hz : z.natAbs ≤ one) (hn : 0 ≤ z) :
    z.natAbs / 2 ≤ (times (one / 2 : Nat) z).toNat + one / 2^40 ∧
    0 ≤ times (one / 2 : Nat) z := by
  have hsign : 0 ≤ (↑(one / 2) : Int) * z := Int.mul_nonneg (by omega) hn
  rw [times, signed, ite_eq_right (Int.not_lt.mpr hsign), Int.natAbs_mul, Int.natAbs_natCast,
    Int.toNat_natCast]
  have eq : (one/2 * z.natAbs) / one = z.natAbs / 2 := by
    rw [show (one/2 * z.natAbs) / one = (one/2 * z.natAbs) / (one/2 * 2) from
      congrArg (fun a => (one/2 * z.natAbs) / a) (by decide), ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < one/2)]
  have h := rounded_lo (one/2 * z.natAbs) one
  rw [eq] at h
  have he : spacing (z.natAbs / 2) ≤ one / 2^40 :=
    Nat.le_trans (spacing_le (Nat.le_refl _) (Nat.le_trans (Nat.div_le_self _ _) hz)) (by decide)
  exact ⟨Nat.le_trans h (Nat.add_le_add_left he _), by omega⟩

private theorem correction_le {z : Int} (hz : z.natAbs ≤ one) :
    (times z (cosPoly z)).natAbs ≤ z.natAbs/2 + one / 2^40 := by
  have hm : z.natAbs * (cosPoly z).natAbs / one ≤ z.natAbs / 2 := by
    calc
      _ ≤ z.natAbs * (one / 2) / one := Nat.div_le_div_right (Nat.mul_le_mul_left _
        (Nat.le_trans (cosPoly_le hz) (by decide)))
      _ = z.natAbs / 2 := by
        rw [show z.natAbs * (one/2) / one = z.natAbs * (one/2) / (one/2 * 2) from
          congrArg (fun a => z.natAbs * (one/2) / a) (by decide), ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ (by decide : 0 < one/2)]
  rw [times, signed_abs, Int.natAbs_mul]
  apply Nat.le_trans (rounded_le hm)
  unfold up
  have : 2^52 ≤ one := by decide
  omega

private theorem abs_iff {x : Int} {a : Nat} :
    x.natAbs ≤ a ↔ -(a : Int) ≤ x ∧ x ≤ (a : Int) := by omega

-- Keep the compensation in the cosine kernel. Taking absolute values
-- before cancelling w here would lose the leading negative half-square.
private theorem cos_cancel {hz zr xy w a b c d f : Int}
    (hh : hz.natAbs ≤ 6 * one / 10) (hn : 0 ≤ hz) (hr : zr.natAbs ≤ hz.toNat + 2 * (one/2^40))
    (hxy : xy.natAbs ≤ 2 * yMax)
    (e1 : (a - ((one : Int) + (- w))).natAbs ≤ one/2^40)
    (e2 : (b - (a + -hz)).natAbs ≤ one/2^40)
    (e3 : (c - (zr + -xy)).natAbs ≤ one/2^40)
    (e4 : (d - (b + c)).natAbs ≤ one/2^40)
    (e5 : (f - (w + d)).natAbs ≤ one/2^40) :
    f.natAbs ≤ trigMax := by
  have he : 2 * yMax + 7 * (one / 2^40) ≤ one / 100000000 := by decide
  simp only [abs_iff] at hh hr hxy e1 e2 e3 e4 e5 ⊢
  unfold trigMax
  omega

private theorem finishCos_le {hz zr xy : Int}
    (hh : hz.natAbs ≤ 6 * one / 10) (hn : 0 ≤ hz) (hr : zr.natAbs ≤ hz.toNat + 2 * (one/2^40))
    (hxy : xy.natAbs ≤ 2 * yMax) : (finishCos hz zr xy).natAbs ≤ trigMax := by
  have hb : zr.natAbs ≤ one := by omega
  have hw := plus_le (self_le one) (neg_le hh)
  have h1 := plus_le (self_le one) (neg_le hw)
  have h2 := plus_le h1 (neg_le hh)
  have h3 := plus_le hb (neg_le hxy)
  have e1 := add_error (self_le one) (neg_le hw) (by decide)
  have e2 := add_error h1 (neg_le hh) (by decide)
  have e3 := add_error hb (neg_le hxy) (by decide)
  have e4 := add_error h2 h3 (by decide)
  have e5 := add_error hw (plus_le h2 h3) (by decide)
  exact cos_cancel hh hn hr hxy e1 e2 e3 e4 e5

private theorem kCos_le {x y : Int} (hx : x.natAbs ≤ xMax) (hy : y.natAbs ≤ yMax) :
    (kCos x y).natAbs ≤ trigMax := by
  have hz : (times x x).natAbs ≤ one := Nat.le_trans (times_le hx hx) (by decide)
  have hn := square_nn x
  have hh := half_le hz hn
  have hc := correction_le hz
  exact finishCos_le (hz := times (one / 2 : Nat) (times x x)) (zr := times (times x x) (cosPoly (times x x))) (xy := times x y)
    (Nat.le_trans (times_le (self_le (one / 2 : Nat)) hz) (by decide))
    hh.2 (by have hh1 := hh.1; omega) (Nat.le_trans (times_le hx hy) (by decide))

/-! Argument reduction for positive angles below 6.29. The thresholds are
the first excluded high words in sincos.rs and rem_pio2.rs. In the four
cancellation windows the medium path uses the same quadrant multiplier
(the rounded multiple of 2/π there). We specialize it to that multiplier
and retain both optional corrections. -/

def cut (hi : Nat) := lit (hi * 2^32)

def pio (j : Nat) (b : Nat) := times (j * one : Nat) (lit b)

def refineRem (r p t : Int) : Int × Int :=
  let s := plus r (-p)
  (s, plus t (-(plus (plus r (-s)) (-p))))

def remTail (r w : Int) : Int × Int :=
  let a := plus r (- w)
  (a, plus (plus r (-a)) (- w))

def reduce (x : Int) (j : Nat) (medium : Bool) : Int × Int :=
  let r := plus x (-(pio j 0x3ff921fb54400000))
  let first := remTail r (pio j 0x3dd0b4611a626331)
  if medium && decide (first.1.natAbs.log2 + 16 < x.natAbs.log2) then
    let b := refineRem r (pio j 0x3dd0b4611a600000) (pio j 0x3ba3198a2e037073)
    let second := remTail b.1 b.2
    if second.1.natAbs.log2 + 49 < x.natAbs.log2 then
      let c := refineRem b.1 (pio j 0x3ba3198a2e000000) (pio j 0x397b839a252049c1)
      remTail c.1 c.2
    else second
  else first

def window (x : Int) (h : Nat) : Bool := decide (cut h ≤ x ∧ x < cut (h+1))

/- In a cancellation window libm computes a rounded multiple via an
addition at spacing 1. Prove the selected multiplier before using it. -/
def bias : Nat := 6755399441055744
def inv := lit 0x3fe45f306dc9c883
def mediumMul (x : Int) :=
  plus (plus (times x inv) (bias * one : Nat)) (-(↑(bias * one) : Int))

private theorem nearest_of_close {m u k : Nat} (hu : 0 < u)
    (lo : 2*(k*u) < 2*m+u) (hi : 2*m < 2*(k*u)+u) : nearest m u = k := by
  have hd := Nat.div_add_mod m u
  rw [Nat.mul_comm] at hd
  have hr := Nat.mod_lt m hu
  have a : m/u ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have hh := Nat.mul_le_mul_right u (show k+1 ≤ m/u from h)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  have b : k ≤ m/u+1 := by
    apply Nat.le_of_not_gt
    intro h
    have hh := Nat.mul_le_mul_right u (show m/u+2 ≤ k from h)
    rw [Nat.add_mul] at hh
    omega
  simp only [nearest]
  rcases Nat.eq_or_lt_of_le a with h|h
  · subst k
    split <;> omega
  · have hk : k = m/u + 1 := by omega
    rw [hk, Nat.add_mul, Nat.one_mul] at lo
    split <;> omega

private theorem plus_bias {y : Int} {j : Nat} (hy : 0 ≤ y)
    (lo : 2*(j*one) < 2*y.natAbs + one) (hi : 2*y.natAbs < 2*(j*one) + one)
    (hm : 2^1126 ≤ bias*one) (hm' : bias*one + j*one + one < 2^1127) :
    plus y (bias * one : Nat) = (↑((bias+j)*one) : Int) := by
  let m := (y + (↑(bias * one) : Int)).natAbs
  have he : m = y.natAbs + bias*one := by unfold m; omega
  have hl : 2^1126 ≤ m := by omega
  have hu : m < 2^1127 := by omega
  have hn : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl)
  have hlog : m.log2 = 1126 := by
    have := (Nat.le_log2 hn).mpr hl
    have := (Nat.log2_lt hn).mpr hu
    omega
  have hs : spacing m = one := by rw [spacing, hlog]; decide
  have hr : rounded m 1 = (bias+j)*one := by
    simp only [rounded, Nat.div_one, hs, Nat.one_mul]
    rw [nearest_of_close (m := m) (u := one) (k := bias+j) (by decide)
      (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)]
  change signed (y + (↑(bias * one) : Int)) (rounded m 1) = _
  rw [hr, signed, ite_eq_right (by omega : ¬ y + (↑(bias*one) : Int) < 0)]

def windowCheck (h j : Nat) : Bool :=
  let l := (cut h).natAbs * inv.natAbs / one
  let u := (cut (h+1)).natAbs * inv.natAbs / one
  decide (2*(j*one) + 2*(u/2^52+1) < 2*l + one ∧ 2 * up u < 2*(j*one)+one ∧
    bias*one + j*one + one < 2^1127 ∧
    plus ((bias+j)*one : Nat) (-(↑(bias*one) : Int)) = (↑(j*one) : Int))

theorem mediumMul_eq {x : Int} {h j : Nat} (hw : window x h = true)
    (hc : windowCheck h j = true) : mediumMul x = (↑(j*one) : Int) := by
  unfold windowCheck at hc
  obtain ⟨hl,hu,hm,hs⟩ := of_decide_eq_true hc
  obtain ⟨ha,hb⟩ := of_decide_eq_true hw
  have hx : 0 ≤ x := Int.le_trans (lit_nn (h * 2^32)) ha
  have h1 : (cut h).natAbs ≤ x.natAbs := by have : 0 ≤ cut h := lit_nn (h * 2^32); omega
  have h2 : x.natAbs ≤ (cut (h+1)).natAbs := by omega
  have hy := times_pos_args hx (by decide : 0 ≤ inv)
  have hu' := times_le h2 (self_le inv)
  have hlow := Nat.div_le_div_right (c := one) (Nat.mul_le_mul_right inv.natAbs h1)
  have hup := Nat.div_le_div_right (c := one) (Nat.mul_le_mul_right inv.natAbs h2)
  have hsp := spacing_le (Nat.le_refl _) hup
  have hrd := rounded_lo (x.natAbs * inv.natAbs) one
  unfold spacing at hrd
  have he : (times x inv).natAbs = rounded (x.natAbs * inv.natAbs) one := by
    rw [times, signed_abs, Int.natAbs_mul]
  have lo : 2*(j*one) < 2*(times x inv).natAbs + one := by omega
  have hi : 2*(times x inv).natAbs < 2*(j*one)+one :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hu') hu
  rw [mediumMul, plus_bias hy lo hi (by decide) hm]
  exact hs

def rotate (x : Int) (j h : Nat) : Int × Int :=
  let (a,b) := reduce x j (window x h)
  let s := kSin a b false
  let c := kCos a b
  if j = 1 then (c, -s)
  else if j = 2 then (-s, -c)
  else if j = 3 then (-c, s)
  else (s, c)

def dispatch (x : Int) (j h : Nat) : Int × Int :=
  let n := if window x h then (mediumMul x).toNat / one else j
  rotate x n h

private theorem dispatch_eq (x : Int) (j h : Nat) (hc : windowCheck h j = true) :
    dispatch x j h = rotate x j h := by
  simp only [dispatch]
  split
  · rename_i hw
    rw [mediumMul_eq hw hc, Int.toNat_natCast, Nat.mul_div_cancel _ (by decide : 0 < one)]
  · rfl

def sincos (x : Int) : Int × Int :=
  if x < cut 0x3e46a09e then (x, one)
  else if x < cut 0x3fe921fc then (kSin x 0 true, kCos x 0)
  else if x < cut 0x4002d97d then dispatch x 1 0x3ff921fb
  else if x < cut 0x400f6a7b then dispatch x 2 0x400921fb
  else if x < cut 0x4015fdbd then dispatch x 3 0x4012d97c
  else dispatch x 4 0x401921fb

private theorem rem_cancel {r p t a b c d : Int}
    (hp : p.natAbs ≤ yMax) (ht : t.natAbs ≤ yMax)
    (e1 : (a - (r + -p)).natAbs ≤ one / 2^40)
    (e2 : (b - (r + -a)).natAbs ≤ one / 2^40)
    (e3 : (c - (b + -p)).natAbs ≤ one / 2^40)
    (e4 : (d - (t + -c)).natAbs ≤ one / 2^40) :
    a.natAbs ≤ r.natAbs + 2 * yMax ∧ d.natAbs ≤ 2 * yMax := by
  have : 4 * (one / 2^40) ≤ yMax := by decide
  simp only [abs_iff] at hp ht e1 e2 e3 e4 ⊢
  omega

private theorem refineRem_le {r p t : Int} (hr : r.natAbs ≤ one)
    (hp : p.natAbs ≤ yMax) (ht : t.natAbs ≤ yMax) :
    (refineRem r p t).1.natAbs ≤ r.natAbs + 2 * yMax ∧
    (refineRem r p t).2.natAbs ≤ 2 * yMax := by
  have hs := plus_le hr (neg_le hp)
  have hu := plus_le hr (neg_le hs)
  have hv := plus_le hu (neg_le hp)
  have e1 := add_error hr (neg_le hp) (by decide)
  have e2 := add_error hr (neg_le hs) (by decide)
  have e3 := add_error hu (neg_le hp) (by decide)
  have e4 := add_error ht (neg_le hv) (by decide)
  exact rem_cancel hp ht e1 e2 e3 e4

private theorem remTail_le {r w : Int} (hr : r.natAbs ≤ 799 * one / 1000)
    (hw : w.natAbs ≤ 2 * yMax) :
    (remTail r w).1.natAbs ≤ xMax ∧ (remTail r w).2.natAbs ≤ yMax := by
  have ha := plus_le hr (neg_le hw)
  have hu := plus_le hr (neg_le ha)
  have e1 := add_error hr (neg_le hw) (by decide)
  have e2 := add_error hr (neg_le ha) (by decide)
  have e3 := add_error hu (neg_le hw) (by decide)
  refine ⟨Nat.le_trans ha (by decide), ?_⟩
  change (plus (plus r (-(plus r (- w)))) (- w)).natAbs ≤ _
  unfold yMax
  have : 2^52 ≤ one := by decide
  omega

private theorem reduce_le {x : Int} {j : Nat} (hj : j ≤ 4)
    (hr : (plus x (-(pio j 0x3ff921fb54400000))).natAbs ≤ 79 * one / 100) (medium : Bool) :
    (reduce x j medium).1.natAbs ≤ xMax ∧ (reduce x j medium).2.natAbs ≤ yMax := by
  have hj' : (↑(j * one) : Int).natAbs ≤ 4 * one := Nat.mul_le_mul_right _ hj
  have small : ∀ b : Nat, mulHi (4 * one) (lit b).natAbs ≤ yMax →
      (pio j b).natAbs ≤ yMax := fun b hb => Nat.le_trans (times_le hj' (self_le (lit b))) hb
  have b := refineRem_le (Nat.le_trans hr (by decide : 79 * one / 100 ≤ one))
    (small 0x3dd0b4611a600000 (by decide)) (small 0x3ba3198a2e037073 (by decide))
  have hb := Nat.le_trans b.1 (Nat.add_le_add_right hr (2 * yMax))
  have c := refineRem_le (Nat.le_trans hb (by decide : 79 * one / 100 + 2 * yMax ≤ one))
    (small 0x3ba3198a2e000000 (by decide)) (small 0x397b839a252049c1 (by decide))
  have hc := Nat.le_trans c.1 (Nat.add_le_add_right hb (2 * yMax))
  have ha := remTail_le (Nat.le_trans hr (by decide))
    (Nat.le_trans (small 0x3dd0b4611a626331 (by decide)) (by omega : yMax ≤ 2 * yMax))
  have h2 := remTail_le (Nat.le_trans hb (by decide)) b.2
  have h3 := remTail_le (Nat.le_trans hc (by decide)) c.2
  simp only [reduce]
  split
  · split
    · exact h3
    · exact h2
  · exact ha

def TrigOK (p : Int × Int) := p.1.natAbs ≤ trigMax ∧ p.2.natAbs ≤ trigMax

private theorem rotate_le {x : Int} (j h : Nat) (lo hi : Int)
    (hl : lo ≤ x) (hh : x ≤ hi) (hj : j ≤ 4)
    (hlo : pio j 0x3ff921fb54400000 - lo ≤ (↑(789*one/1000) : Int))
    (hhi : hi - pio j 0x3ff921fb54400000 ≤ (↑(789*one/1000) : Int)) :
    TrigOK (rotate x j h) := by
  have e := plus_error (x := x) (y := -(pio j 0x3ff921fb54400000)) (by omega)
  have : 2^52 ≤ one := by decide
  obtain ⟨ha,hb⟩ := reduce_le (x := x) hj (by omega) (window x h)
  have hs := kSin_le ha hb false
  have hc := kCos_le ha hb
  simp only [rotate]
  split
  · exact ⟨hc, neg_le hs⟩
  split
  · exact ⟨neg_le hs, neg_le hc⟩
  split
  · exact ⟨neg_le hc, hs⟩
  · exact ⟨hs, hc⟩

theorem sincos_le {x : Int} (hx : 0 ≤ x) (hx' : x ≤ (↑(629 * one / 100) : Int)) :
    TrigOK (sincos x) := by
  unfold sincos
  split
  · have : cut 0x3e46a09e ≤ (trigMax : Int) := by decide
    exact ⟨by change x.natAbs ≤ _; omega, by change (one : Int).natAbs ≤ trigMax; decide⟩
  split
  · have : cut 0x3fe921fc ≤ (xMax : Int) := by decide
    have ha : x.natAbs ≤ xMax := by omega
    exact ⟨kSin_le ha (by decide : (0 : Int).natAbs ≤ yMax) true, kCos_le ha (by decide : (0 : Int).natAbs ≤ yMax)⟩
  split
  · rw [dispatch_eq x 1 0x3ff921fb (by decide +kernel)]
    exact rotate_le 1 _ (cut 0x3fe921fc) (cut 0x4002d97d) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  split
  · rw [dispatch_eq x 2 0x400921fb (by decide +kernel)]
    exact rotate_le 2 _ (cut 0x4002d97d) (cut 0x400f6a7b) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  split
  · rw [dispatch_eq x 3 0x4012d97c (by decide +kernel)]
    exact rotate_le 3 _ (cut 0x400f6a7b) (cut 0x4015fdbd) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  · rw [dispatch_eq x 4 0x401921fb (by decide +kernel)]
    exact rotate_le 4 _ (cut 0x4015fdbd) _ (by omega) hx' (by decide) (by decide) (by decide)

/-! Two consecutive little-endian words supply one pair, cosine first.
The square root takes a nonnegative input by radicand_nonneg. -/

def pair (std : Int) (wr wa : UInt64) : Int × Int :=
  let arg := times (-(↑(2 * one) : Int)) (logOdd (numerator wr))
  let radius := times (root arg.natAbs) std
  let sc := sincos (times tau (uniform wa))
  (integral (times radius sc.2), integral (times radius sc.1))

def radiusMax := 8571674349 * one / 1000000000
def sampleMax (s : Nat) := mulHi (mulHi (up radiusMax) s) trigMax / one + 1

private theorem angle_ok (wa : UInt64) : TrigOK (sincos (times tau (uniform wa))) := by
  obtain ⟨hl,hu⟩ := uniform_range wa
  apply sincos_le
  · have hn := Int.mul_nonneg (by decide : 0 ≤ tau) (by omega : 0 ≤ uniform wa)
    rw [times, signed, ite_eq_right (Int.not_lt.mpr hn)]
    omega
  · have hb : (times tau (uniform wa)).natAbs ≤ 629 * one / 100 :=
      Nat.le_trans (times_le (self_le tau) (by omega : (uniform wa).natAbs ≤ one)) (by decide)
    omega

theorem pair_le {std : Int} {s : Nat} (h : std.natAbs ≤ s) (wr wa : UInt64) :
    (pair std wr wa).1.natAbs ≤ sampleMax s ∧ (pair std wr wa).2.natAbs ≤ sampleMax s := by
  have ha := times_le (self_le (-(↑(2*one) : Int))) (log_range wr).1
  have hr := root_le (a := (times (-(↑(2*one) : Int)) (logOdd (numerator wr))).natAbs)
    (b := radiusMax) (Nat.le_trans (Nat.mul_le_mul_right one ha) (by decide))
  have hrad := times_le (a := up radiusMax) (x := (↑(root (times (-(↑(2*one) : Int)) (logOdd (numerator wr))).natAbs) : Int))
    (by rw [Int.natAbs_natCast]; exact hr) h
  have hout : ∀ x : Int, x.natAbs ≤ mulHi (mulHi (up radiusMax) s) trigMax →
      (integral x).natAbs ≤ sampleMax s := by
    intro x hx
    rw [integral, signed_abs]
    exact Nat.le_trans (nearest_le ..) (Nat.add_le_add_right (Nat.div_le_div_right hx) 1)
  have hsc := angle_ok wa
  exact ⟨hout _ (times_le hrad hsc.2), hout _ (times_le hrad hsc.1)⟩

def sample (rng : Nat → UInt64) (std : Int) (base idx : Nat) : Int :=
  let i := base + 2 * (idx / 2)
  let p := pair std (rng i) (rng (i+1))
  if idx % 2 = 0 then p.1 else p.2

private theorem sample_le (rng : Nat → UInt64) {std : Int} {s : Nat}
    (h : std.natAbs ≤ s) (base idx : Nat) :
    (sample rng std base idx).natAbs ≤ sampleMax s := by
  simp only [sample]
  split
  · exact (pair_le h ..).1
  · exact (pair_le h ..).2

theorem sender_sample_le (rng : Nat → UInt64) (base idx : Nat) :
    (sample rng sender base idx).natAbs ≤ 55 :=
  Nat.le_trans (sample_le rng sender_le base idx) (by decide)

/-- Upper witnesses for sqrt(2knMax), checked by squaring on each row. -/
def rootMax (hc : HonestRegCert) :=
  let a := if hc.k = 4 then 32000000000 else 35777087640
  let b := if hc.nMax = 128 then 1 else if hc.nMax = 512 then 2 else 4
  (a*b*one + 999999999) / 1000000000

def stdMax (hc : HonestRegCert) :=
  mulHi (mulHi (6343182259 * one / 1000000000) (up (rootMax hc))) (factor hc.compact * one)

def rangeCheck (hc : HonestRegCert) : Bool :=
  decide (hc.nMax * 2 * hc.k * one * one ≤ rootMax hc * rootMax hc ∧
    sampleMax (stdMax hc) ≤ hc.floodMax ∧ hc.floodMax < 2^31)

theorem rows_checked : honestRegCerts.all rangeCheck = true := by decide +kernel

variable {n t k w d : Nat}

private theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Int).natAbs ≤ b := by
  rwa [Int.natAbs_natCast]

theorem flood_sample_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (hn : n ≤ hc.nMax) (rng : Nat → UInt64) (base idx : Nat) :
    (sample rng (floodStd n hc.k hc.compact) base idx).natAbs ≤ hc.floodMax ∧
    hc.floodMax < 2^31 := by
  have hcheck := List.all_eq_true.mp rows_checked hc hmem
  unfold rangeCheck at hcheck
  obtain ⟨hroot, hmax, hfit⟩ := of_decide_eq_true hcheck
  have hb : n * 2 * hc.k * one * one ≤ rootMax hc * rootMax hc :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hn)))) hroot
  have ht : (↑(root (n * 2 * hc.k * one)) : Int).natAbs ≤ up (rootMax hc) := cast_le (root_le hb)
  have hs : (floodStd n hc.k hc.compact).natAbs ≤ stdMax hc :=
    times_le (times_le sender_le ht) (cast_le (Nat.le_refl (factor hc.compact * one)))
  exact ⟨Nat.le_trans (sample_le rng hs base idx) hmax, hfit⟩

/-! XOF layout of build_header with all seats present. Ramp and Exact128
have w = 1 and 8. Rom48 consumes two seed words after 128 draws. Compact
consumes three dither words after 64 draws and uses coefficient 4h.
Unused coefficients are zero and do not consume words. -/

def stride (mode : Encoding) (w : Nat) : Nat :=
  match mode with
  | .direct => 16*w
  | .rom48 => 128+2
  | .compact => 64+3

def coord (mode : Encoding) (w h : Nat) : Option Nat :=
  match mode with
  | .direct => if h < 16*w then some h else none
  | .rom48 => if h < 128 then some h else none
  | .compact => if h < 256 ∧ h % 4 = 0 then some (h/4) else none

def bitAt (rng : Nat → UInt64) (base i : Nat) :=
  (rng (base + i / 64)).toNat / 2^(i % 64) % 2

def coins (n k w : Nat) (mode : Encoding) (rng : Nat → UInt64) : Coins k w :=
  let seat := fun i => 2 * k * 256 + i * stride mode w
  { r := fun j l => sample rng sender 0 (256*j.val + l.val)
    e := fun j l => sample rng sender (k*256) (256*j.val + l.val)
    flood := fun i h =>
      if i < n then
        match coord mode w h with
        | some a => sample rng (floodStd n k (isCompact mode)) (seat i) a
        | none => 0
      else 0
    seed := fun i j l => decide (bitAt rng (seat i + 128) (16*j.val + l.val) = 1)
    dither := fun i h =>
      let b := bitAt rng (seat i + 64)
      let z := 3 * h.val
      ⟨b z + 2*b (z+1) + 4*b (z+2), by unfold b bitAt; omega⟩ }

def sampled (B : Block n t k w d) (rng : Tape w d → Nat → UInt64) : Block n t k w d :=
  { B with coins := fun τ => coins n k w B.setup.mode (rng τ) }

theorem coins_range (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (hn : n ≤ hc.nMax) (mode : Encoding) (hmode : isCompact mode = hc.compact)
    (rng : Nat → UInt64) (i : Nat) :
    BoxMullerRange (coins n hc.k w mode rng) i hc.floodMax := by
  refine ⟨fun j l => sender_sample_le .., fun j l => sender_sample_le .., ?_⟩
  intro h
  simp only [coins, hmode]
  split
  · split
    · exact (flood_sample_le hc hmem hn rng _ _).1
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Exact registration-space count, for each fixed sender stream and expansion. -/
theorem sampled_failure_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (B : Block n t hc.k w d) (τ : Tape w d) (rng : Tape w d → Nat → UInt64)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact) (hn : n ≤ hc.nMax) :
    (seqs (regKeySpace hc.k) n).countP
      (fun draws => !((List.range n).all fun i =>
        margin (blockOfRegDraws (sampled B rng) draws).setup ((sampled B rng).coins τ) i
          (keysOfRegDraws hc.k draws i) ((sampled B rng).shares τ i))) * 2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (seqs (regKeySpace hc.k) n).length :=
  slot_honest_block_goodForKeys_failure_le hc hmem (sampled B rng) τ ship hM hdu hmode
    (fun i _ => coins_range hc hmem hn _ hmode (rng τ) i)

/-- A passing draw supplies the actual tape to the restricted Recovers
theorem. For the original cipher it opens at any t distinct registered
seats. This derives validity from the roster, without assuming an opening. -/
theorem passing_opens [DecidableEq (Header k w × PanZk.WitnessedCall.Bytes)]
    (B : Block n t k w d) (τ : Tape w d) (rng : Tape w d → Nat → UInt64)
    (draws : List (List Int × List Int)) (hd : draws ∈ seqs (regKeySpace k) n)
    (pass : ((List.range n).all fun i =>
        margin (blockOfRegDraws (sampled B rng) draws).setup ((sampled B rng).coins τ) i
          (keysOfRegDraws k draws i) ((sampled B rng).shares τ i)) = true) :
    let C := blockOfRegDraws (sampled B rng) draws
    let keys := keysOfRegDraws k draws
    C.GoodForKeys keys τ ∧ Recovers (C.goodForKeysCipher keys) ∧
      ∀ rs : List (Release k), rs.length = t → (rs.map Prod.fst).Nodup →
        (∀ r ∈ rs, r.1 < n ∧ r.2 = keys r.1) →
        ∀ m, C.cipher.openK rs (C.cipher.encrypt τ m) = some (τ, m) := by
  intro C keys
  have good := (blockOfRegDraws_goodForKeys_iff (sampled B rng) draws τ).mp pass
  refine ⟨good, C.goodForKeysCipher_recovers keys, ?_⟩
  intro rs len nd mem m
  apply C.openK_of_goodForKeys len _ (fun r hr => (mem r hr).2) good m
  refine decide_eq_true ⟨nd, ?_⟩
  intro r hr
  obtain ⟨hi, eq⟩ := mem r hr
  refine ⟨hi, ?_⟩
  rw [eq]
  obtain ⟨hl, hm⟩ := mem_seqs hd
  have hidx : r.1 < draws.length := by omega
  have hmem : draws.getD r.1 ([], []) ∈ regKeySpace k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hm _ (List.getElem_mem hidx)
  have ha := setupWithRegKey_authentic B.setup r.1 _ hmem
  simp only [authentic, setupWithRegKey, ↓reduceIte] at ha
  exact ha

/-- The counted event has a nonempty complement for every fixed sender
stream, expansion and tape. The roster witness may depend on all three. -/
theorem exists_passing_roster (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (B : Block n t hc.k w d) (τ : Tape w d) (rng : Tape w d → Nat → UInt64)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact) (hn : n ≤ hc.nMax) :
    ∃ D ∈ seqs (regKeySpace hc.k) n,
      (blockOfRegDraws (sampled B rng) D).GoodForKeys (keysOfRegDraws hc.k D) τ := by
  have size : honestRegCerts.all (fun c => decide (c.nMax ≤ 2048 ∧ 88 ≤ c.coordBits)) = true :=
    by decide
  obtain ⟨hmax,hbits⟩ := of_decide_eq_true (List.all_eq_true.mp size hc hmem)
  have hlen : (activeCoords B.setup).length ≤ 256 := by
    unfold activeCoords
    cases B.setup.mode <;> simp only [List.length_map, List.length_finRange] <;> decide
  have hlt : n * (activeCoords B.setup).length < 2 ^ hc.coordBits :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hn hmax) hlen)
      (Nat.lt_of_lt_of_le (by decide : 2048*256 < 2^88) (Nat.pow_le_pow_right (by decide) hbits))
  have hpos : 0 < (seqs (regKeySpace hc.k) n).length := by
    unfold regKeySpace tern4
    rw [length_seqs, length_pairSpace, length_seqs, List.length_map, length_seqs]
    have hp : 0 < tern1.length := by decide
    exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hp)) (Nat.pow_pos (Nat.pow_pos hp)))
  apply Classical.byContradiction
  intro h
  have hle := sampled_failure_le hc hmem B τ rng ship hM hdu hmode hn
  apply Nat.not_lt_of_ge hle
  suffices full : (seqs (regKeySpace hc.k) n).countP
      (fun draws => !((List.range n).all fun i =>
        margin (blockOfRegDraws (sampled B rng) draws).setup ((sampled B rng).coins τ) i
          (keysOfRegDraws hc.k draws i) ((sampled B rng).shares τ i))) =
      (seqs (regKeySpace hc.k) n).length by
    rw [full, Nat.mul_comm _ (2^hc.coordBits)]
    exact Nat.mul_lt_mul_of_pos_right hlt hpos
  apply List.countP_eq_length.mpr
  intro D hD
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun ok =>
    h ⟨D, hD, (blockOfRegDraws_goodForKeys_iff (sampled B rng) D τ).mp ok⟩

/-- Nonvacuity for the original cipher as well. For each fixed tape and
stream, some roster opens using its first t registered keys. The order of
the quantifiers is essential, since the passing roster can vary. -/
theorem exists_registered_open (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    [DecidableEq (Header hc.k w × PanZk.WitnessedCall.Bytes)]
    (B : Block n t hc.k w d) (τ : Tape w d) (rng : Tape w d → Nat → UInt64)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact) (hn : n ≤ hc.nMax) :
    ∃ D ∈ seqs (regKeySpace hc.k) n,
      let C := blockOfRegDraws (sampled B rng) D
      let keys := keysOfRegDraws hc.k D
      let rs := (List.range t).map fun i => (i, keys i)
      C.GoodForKeys keys τ ∧ Recovers (C.goodForKeysCipher keys) ∧
        ∀ m, C.cipher.openK rs (C.cipher.encrypt τ m) = some (τ, m) := by
  obtain ⟨D,hd,good⟩ := exists_passing_roster hc hmem B τ rng ship hM hdu hmode hn
  have pass := (blockOfRegDraws_goodForKeys_iff (sampled B rng) D τ).mpr good
  obtain ⟨_,recovers,opens⟩ := passing_opens B τ rng D hd pass
  refine ⟨D, hd, good, recovers, opens _ (by simp)
    (by simpa [Function.comp_def] using (List.nodup_range (n := t))) ?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact ⟨Nat.lt_of_lt_of_le (List.mem_range.mp hi) B.enough, rfl⟩

/-- Both endpoints of the 52-bit odd-numerator grid. -/
theorem endpoints : numerator 0 = 1 ∧ numerator 0xffffffffffffffff = 2^53 - 1 := by
  decide +kernel

-- A draw within two integer units of the largest direct-mode certificate.
#guard pair sender 0 0 == (54, 0)
#guard pair (floodStd 2048 5 false) 0 0 == (7967788, 0)
-- First two little-endian SHAKE256 words of "slot normal sampler" (tests.rs).
#guard pair sender 5653595794670009078 10073732019170848651 == (-9, -3)
#guard pair (floodStd 27 4 true) 5653595794670009078 10073732019170848651 == (-44930, -13390)

theorem layout_control :
    stride .compact 1 = 67 ∧ stride .rom48 8 = 130 ∧ stride .direct 8 = 128 ∧
    coord .compact 1 252 = some 63 ∧ coord .compact 1 253 = none ∧
    coord .direct 1 16 = none ∧ coord .rom48 8 128 = none ∧
    integral (↑(one/2) : Int) = 0 ∧ integral (-(↑(3*one/2) : Int)) = -2 := by
  decide +kernel

#assert_std_axioms mediumMul_eq uniform_range log_range radicand_nonneg sincos_le pair_le
  sender_sample_le rows_checked flood_sample_le coins_range sampled_failure_le passing_opens
  exists_passing_roster exists_registered_open endpoints layout_control
end PanZk.Zkvm.SlotEncryption.Wraps.SlotSampler

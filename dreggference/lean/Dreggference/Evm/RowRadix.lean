-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
Mathematical checks for the packed tower described in docs/notes/evm-convolution.md.
Each GF32 coefficient occupies the bottom bit of its own byte. The integer
product is computed at full precision, as by MULMOD. The input assumption is
important: a raw, unmasked output must not be used as a new factor.

This file proves a polynomial product formula over bits, independent of any
irreducibility assumption. The wire checks below use an explicit tower model.
No theorem here identifies an EVM program or a prover with this model.
-/
namespace Dreggference.Evm.RowRadix
set_option autoImplicit false
set_option maxRecDepth 4096

def B : Nat := 256
def M : Nat := B^32 - B^7 - B^3 - B^2 - 1
def W : Nat := (2^256 - 1)/255

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def bytes (n : Nat) (f : Nat → Nat) := total n fun i => f i * B^i
def pack := bytes 32
def bits (f : Nat → Nat) := ∀ i, i < 32 → f i ≤ 1

-- Two reductions suffice since the highest product monomial has degree 62,
-- and each substitution decreases the degree by at least 25.
def δ (k j : Nat) := if k = j then 1 else 0
def foldOnce (k j : Nat) :=
  if k < 32 then δ k j else δ (k-32) j + δ (k-30) j + δ (k-29) j + δ (k-25) j
def monomial (k j : Nat) :=
  if k < 32 then δ k j else
    foldOnce (k-32) j + foldOnce (k-30) j + foldOnce (k-29) j + foldOnce (k-25) j

-- Positive coefficient counts before reducing modulo two.
def product (a b : Nat → Nat) (d : Nat) :=
  total 32 fun i => total 32 fun j => a i * b j * monomial (i+j) d
def dense (d : Nat) := total 32 fun i => total 32 fun j => monomial (i+j) d

set_option maxHeartbeats 5000000 in
theorem dense_le : ∀ d : Fin 32, dense d ≤ 128 := by decide +kernel
theorem dense_tight : dense 7 = 128 := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem rems : ∀ d : Fin 63, pack (monomial d) = B^d.val % M := by decide +kernel

private theorem tot_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem no_carry {a b : Nat → Nat} (ha : bits a) (hb : bits b) :
    ∀ d, d < 32 → product a b d ≤ 128 := by
  intro d hd
  apply Nat.le_trans _ (dense_le ⟨d,hd⟩)
  apply tot_le
  intro i hi
  apply tot_le
  intro j hj
  simpa using Nat.mul_le_mul_right (monomial (i+j) d) (Nat.mul_le_mul (ha i hi) (hb j hj))

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_mul (f : Nat → Nat) (x n : Nat) :
    total n (fun i => x*f i) = x*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

private theorem pack_mul (f : Nat → Nat) (x : Nat) :
    pack (fun i => x*f i) = x*pack f := by
  simp only [pack,bytes,Nat.mul_assoc,total_mul]

private theorem pack_sum (f : Nat → Nat → Nat) (n : Nat) :
    pack (fun i => total n (fun j => f j i)) = total n (fun j => pack (f j)) := by
  induction n with
  | zero => change pack (fun _ => 0) = 0; decide +kernel
  | succ n ih =>
    change pack (fun i => total n (fun j => f j i) + f n i) =
      total n (fun j => pack (f j)) + pack (f n)
    rw [← ih]
    simp only [pack,bytes,Nat.add_mul,total_add]

private theorem mod_sum {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i % M = g i % M) :
    total n f % M = total n g % M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,Nat.add_mod,ih (fun i hi => h i (by omega)),h n (by omega),← Nat.add_mod]

private theorem product_mod (a b : Nat → Nat) :
    pack (product a b) % M = pack a * pack b % M := by
  have pack_expanded : pack (product a b) =
      total 32 (fun i => total 32 (fun j => a i * b j * pack (monomial (i+j)))) := by
    unfold product
    rw [pack_sum (fun i d => total 32 fun j => a i * b j * monomial (i+j) d)]
    simp only [pack_sum (fun j d => _ * monomial (_+j) d), pack_mul]
  rw [pack_expanded, Nat.mul_comm (pack a), show pack a = total 32 (fun i => a i * B^i) from rfl,
      ← total_mul]
  apply mod_sum
  intro i hi
  rw [Nat.mul_comm (pack b),show pack b = total 32 (fun j => b j * B^j) from rfl, ← total_mul]
  apply mod_sum
  intro j hj
  rw [rems ⟨i+j,by omega⟩,Nat.mul_mod_mod,Nat.pow_add]
  ac_rfl

private theorem pack_le {f : Nat → Nat} (h : ∀ d, d < 32 → f d ≤ 128) :
    pack f < M := by
  have top : pack (fun _ => 128) < M := by decide +kernel
  exact Nat.lt_of_le_of_lt (tot_le fun i hi => Nat.mul_le_mul_right _ (h i hi)) top

theorem raw_product {a b : Nat → Nat} (ha : bits a) (hb : bits b) :
    (pack a * pack b) % M = pack (product a b) := by
  rw [← product_mod,Nat.mod_eq_of_lt (pack_le (no_carry ha hb))]

private theorem byte_bound {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i < 256) :
    bytes n f < 2^(8*n) := by
  induction n with
  | zero => simp [bytes,total]
  | succ n ih =>
    have p := ih (fun i hi => h i (by omega))
    have q := Nat.mul_le_mul_right (2^(8*n)) (show f n ≤ 255 from Nat.le_of_lt_succ (h n (by omega)))
    rw [show bytes (n+1) f = bytes n f + f n * B^n from rfl, show B^n = 2^(8*n) by rw [Nat.pow_mul]; rfl,
        Nat.mul_add 8 n 1, Nat.pow_add]
    omega

private theorem byte_mask {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i < 256) :
    (bytes n f &&& bytes n (fun _ => 1)) = bytes n (fun i => f i % 2) := by
  induction n with
  | zero => simp [bytes,total]
  | succ n ih =>
    have eqn (g : Nat → Nat) : bytes (n+1) g = 2^(8*n) * g n + bytes n g := by
      change bytes n g + g n * B^n = _
      rw [Nat.pow_mul, Nat.add_comm, Nat.mul_comm (g n)]; rfl
    have hf : ∀ i, i < n → f i < 256 := fun i hi => h i (by omega)
    have ho : ∀ i, i < n → (fun _ => 1) i < 256 := by simp
    have hp : ∀ i, i < n → (fun i => f i % 2) i < 256 := by intro i _; change f i % 2 < 256; omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [eqn,eqn,eqn,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (byte_bound hf),
        Nat.testBit_two_pow_mul_add _ (byte_bound ho),Nat.testBit_two_pow_mul_add _ (byte_bound hp)]
    split
    · rw [← Nat.testBit_and,ih hf]
    · rw [← Nat.testBit_and,Nat.and_one_is_mod]

theorem mulmod_parity {a b : Nat → Nat} (ha : bits a) (hb : bits b) :
    (((pack a * pack b) % M) &&& W) = pack (fun d => product a b d % 2) := by
  rw [raw_product ha hb,show W = bytes 32 (fun _ => 1) by decide +kernel]
  exact byte_mask fun d hd => Nat.lt_of_le_of_lt (no_carry ha hb d hd) (by decide)

-- The tests used in the degree-32 Rabin criterion and in the quadratic
-- trace criterion. These are the arithmetic witness equalities themselves.
-- This file does not formalize those criteria as theorems about fields.
def spread (x : Nat) : Nat := pack fun i => x / 2^i % 2
def mul32 (a b : Nat) : Nat := ((a*b) % M) &&& W

def frob : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => frob n (mul32 a a)

def trace : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => a ^^^ trace n (mul32 a a)

theorem frob_period : frob 32 B = B := by decide +kernel
theorem frob_coprime : mul32 (frob 16 B ^^^ B) (spread 0x5d8c0476) = 1 := by decide +kernel
theorem trace_one : trace 32 (B^25) = 1 := by decide +kernel

abbrev Tower := Nat × Nat
def towerAdd (u v : Tower) : Tower := (u.1 ^^^ v.1, u.2 ^^^ v.2)
def towerMul (u v : Tower) : Tower :=
  let ac := mul32 u.1 v.1
  (ac ^^^ mul32 (mul32 u.2 v.2) (B^25), ac ^^^ mul32 (u.1 ^^^ u.2) (v.1 ^^^ v.2))

def wire : Tower := (spread 0xad3bdf55, spread 0x3bfecd82)
def wirePow : Nat → Tower
  | 0 => (1,0)
  | n+1 => towerMul (wirePow n) wire

theorem wire_root : wirePow 64 =
    towerAdd (towerAdd (wirePow 4) (wirePow 3)) (towerAdd (wirePow 1) (wirePow 0)) := by
  decide +kernel

-- Independent inverse certificate in low-half then high-half basis order.
-- These columns can be generated by tower_fold.py:matrices(). The property
-- used below is checked on every wire basis vector by the kernel.
def inverse : List Nat := [
  0x1, 0x3465d0a36becd7a, 0x562f489fc3a13e8, 0xb8ca186ea2be8aed,
  0x54fad92f07b3929b, 0x52157318070c585f, 0xf5c333f85d858f17, 0x53a2b8481babe88b,
  0xaaa244ae2cdf2a59, 0xe529808c97493c3a, 0xab791afad6370c8e, 0xefcf396d0333c7d,
  0x17fd306637250094, 0xf7cf98142df8d356, 0xaa34e82fe581f69e, 0xfc754ec4b6d29f3,
  0xaefafd38b5f2ba07, 0x4b9329bec73b15f5, 0x5cbe7a9cc556c275, 0x18d69513c83658df,
  0xfba2c4ce1dfb41a2, 0x66ce86a13895447, 0x561b05720221cf8d, 0xe387781df873b151,
  0x1fd5047a77019ccc, 0xef63da19f7cddb5e, 0x29122418cc50be5, 0xe0432ab8b81db74,
  0xfebd36b64fd42a09, 0xe1f49aa0a4c237b8, 0x17456597aef64e75, 0x30ff5eb02dbfa81,
  0x4d5d67377e5aec97, 0xbfd3c23d2892bb34, 0xba4418dfbea8ae55, 0xff64ce14af2bd24b,
  0x150d6f50fd514af4, 0x6f7b4adb5654503, 0x475c2c1924c3f035, 0xcb3a55866249cc8,
  0xa2ece8e742e0145, 0xe8c5e12e3df53cee, 0xf0af50a488a7fa45, 0xe56406e9f553c4f4,
  0x93e43ed392d82c8, 0xd5514a7c8ffaf76, 0xa4a4797053aed321, 0xd7f11fd30522383,
  0x416ed10bb2b66dd9, 0x12c4c06ba187d50e, 0x102fdd8cc457e4c9, 0x16a5c9eb0d96166,
  0xea161a1d30debce0, 0xb768381f766d8ff1, 0x64ace091aea7e74, 0x592a8eb59813211c,
  0xb4a808559583db6f, 0xca229638e6d1792d, 0x1d1aa5b40bb87023, 0x3d61459a3fe1435,
  0xb8304b5e43f09088, 0xcc3cdcd94609662f, 0x1b5a34d132946ff1, 0xa6d6d79be469591d]

def limbBit (u : Tower) (i : Nat) :=
  (if i < 32 then u.1 else u.2).testBit (8 * (i % 32))

def decode : Nat → Tower → Nat
  | 0, _ => 0
  | n+1, u => decode n u ^^^ (if limbBit u n then inverse[n]?.getD 0 else 0)

def encode : Nat → Nat → Tower
  | 0, _ => (0,0)
  | n+1, x =>
    if x.testBit n then towerAdd (encode n x) (wirePow n) else encode n x

set_option maxHeartbeats 5000000 in
theorem decode_basis : ∀ i : Fin 64, decode 64 (wirePow i) = 2^i.val := by decide +kernel

theorem decode_add (n : Nat) (u v : Tower) :
    decode n (towerAdd u v) = decode n u ^^^ decode n v := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have dist : limbBit (towerAdd u v) n = (limbBit u n ^^ limbBit v n) := by
      unfold limbBit towerAdd
      split <;> simp
    simp only [decode,ih,dist]
    cases h : limbBit u n <;> cases g : limbBit v n <;> simp
    all_goals try ac_rfl
    all_goals
      have move (x y z : Nat) : x ^^^ z ^^^ (y ^^^ z) = x ^^^ y ^^^ (z ^^^ z) := by ac_rfl
      simp [move]

theorem decode_zero (n : Nat) : decode n (0,0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [decode,ih,limbBit]

theorem bit_roundtrip (n x : Nat) (hn : n ≤ 64) (i : Nat) :
    (decode 64 (encode n x)).testBit i = (x % 2^n).testBit i := by
  induction n with
  | zero => simp [encode,decode_zero,Nat.mod_one]
  | succ n ih =>
    have basis : decode 64 (wirePow n) = 2^n := decode_basis ⟨n,by omega⟩
    rw [encode]
    split
    · rw [decode_add,basis,Nat.testBit_xor,ih (by omega)]
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      by_cases h : i = n
      · subst i; simp_all
      · have h' : (i < n+1) ↔ (i < n) := by omega
        simp [Ne.symm h,h']
    · rw [ih (by omega)]
      simp only [Nat.testBit_mod_two_pow]
      by_cases h : i = n
      · subst i; simp_all
      · have h' : (i < n+1) ↔ (i < n) := by omega
        simp [h']

theorem wire_roundtrip (x : Nat) (hx : x < 2^64) : decode 64 (encode 64 x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_roundtrip 64 x (by decide), Nat.mod_eq_of_lt hx]

-- The product of two wire monomials has degree at most 126. Two explicit
-- substitutions using X^64 = X^4 + X^3 + X + 1 suffice.
def wireOnce (k : Nat) : Tower :=
  if k < 64 then wirePow k else
    towerAdd (towerAdd (wirePow (k-60)) (wirePow (k-61)))
      (towerAdd (wirePow (k-63)) (wirePow (k-64)))

def wireReduced (k : Nat) : Tower :=
  if k < 64 then wirePow k else
    towerAdd (towerAdd (wireOnce (k-60)) (wireOnce (k-61)))
      (towerAdd (wireOnce (k-63)) (wireOnce (k-64)))

set_option maxHeartbeats 5000000 in
theorem basis_products : ∀ i j : Fin 64,
    towerMul (wirePow i) (wirePow j) = wireReduced (i.val+j.val) := by
  decide +kernel

#print axioms mulmod_parity
#print axioms wire_root
#print axioms wire_roundtrip
#print axioms basis_products

end Dreggference.Evm.RowRadix

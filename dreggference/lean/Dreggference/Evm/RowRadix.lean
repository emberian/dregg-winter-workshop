-- SPDX-License-Identifier: AGPL-3.0-or-later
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
-- These columns are Gaussian elimination of `wirePow` over GF(2). The property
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

-- Linearity extends the finite tower certificate to arbitrary encoded inputs.
private theorem xor_bytes {n : Nat} {a b : Nat → Nat}
    (ha : ∀ i, i < n → a i ≤ 1) (hb : ∀ i, i < n → b i ≤ 1) :
    bytes n a ^^^ bytes n b = bytes n (fun i => (a i + b i) % 2) := by
  induction n with
  | zero => simp [bytes,total]
  | succ n ih =>
    have eqn (g : Nat → Nat) : bytes (n+1) g = 2^(8*n) * g n + bytes n g := by
      change bytes n g + g n * B^n = _
      rw [Nat.pow_mul, Nat.add_comm, Nat.mul_comm (g n)]; rfl
    have hA : ∀ i, i < n → a i < 256 := fun i hi => Nat.lt_of_le_of_lt (ha i (by omega)) (by decide)
    have hB : ∀ i, i < n → b i < 256 := fun i hi => Nat.lt_of_le_of_lt (hb i (by omega)) (by decide)
    have hp : ∀ i, i < n → (a i + b i) % 2 < 256 := by intros; omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [eqn,eqn,eqn,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (byte_bound hA),
        Nat.testBit_two_pow_mul_add _ (byte_bound hB),Nat.testBit_two_pow_mul_add _ (byte_bound hp)]
    split
    · rw [← Nat.testBit_xor,ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega))]
    · have ab : a n ^^^ b n = (a n + b n) % 2 := by
        have h := ha n (by omega)
        have g := hb n (by omega)
        rcases (show a n = 0 ∨ a n = 1 by omega) with x|x <;>
          rcases (show b n = 0 ∨ b n = 1 by omega) with y|y <;> rw [x,y] <;> decide
      rw [← Nat.testBit_xor,ab]

def Packed (x : Nat) := ∃ a : Nat → Nat, bits a ∧ x = pack a

private theorem parity_bits (a : Nat → Nat) : bits fun i => a i % 2 := by
  intro i _
  change a i % 2 ≤ 1
  omega

theorem Packed.xor {x y : Nat} (hx : Packed x) (hy : Packed y) : Packed (x ^^^ y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,parity_bits (fun i => a i + b i),xor_bytes ha hb⟩

theorem Packed.mul {x y : Nat} (hx : Packed x) (hy : Packed y) : Packed (mul32 x y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,parity_bits _,mulmod_parity ha hb⟩

private theorem parity_sum (n : Nat) {f g : Nat → Nat} (h : ∀ i, f i % 2 = g i % 2) :
    total n f % 2 = total n g % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,Nat.add_mod,ih,h,← Nat.add_mod]

theorem mul32_xor {x y z : Nat} (hx : Packed x) (hy : Packed y) (hz : Packed z) :
    mul32 (x ^^^ y) z = (mul32 x z ^^^ mul32 y z) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨c,hc,rfl⟩ := hz
  unfold mul32
  rw [show pack a ^^^ pack b = pack (fun i => (a i + b i) % 2) from xor_bytes ha hb]
  rw [mulmod_parity (parity_bits (fun i => a i + b i)) hc, mulmod_parity ha hc, mulmod_parity hb hc]
  rw [show pack _ ^^^ pack _ = _ from xor_bytes (parity_bits (product a c)) (parity_bits (product b c))]
  congr 1
  funext i
  rw [← Nat.add_mod]
  unfold product
  rw [← total_add]
  apply parity_sum
  intro j
  rw [← total_add]
  apply parity_sum
  intro k
  rw [← Nat.add_mul,← Nat.add_mul,Nat.mul_assoc,Nat.mod_mul_mod,Nat.mul_assoc]

theorem mul32_comm (x y : Nat) : mul32 x y = mul32 y x := by
  unfold mul32; rw [Nat.mul_comm]

theorem mul32_xor_right {x y z : Nat} (hx : Packed x) (hy : Packed y) (hz : Packed z) :
    mul32 x (y ^^^ z) = (mul32 x y ^^^ mul32 x z) := by
  rw [mul32_comm, mul32_xor hy hz hx, mul32_comm y, mul32_comm z]

def Valid (u : Tower) := Packed u.1 ∧ Packed u.2

theorem packed_spread (x : Nat) : Packed (spread x) := ⟨_,parity_bits _,rfl⟩

private theorem packed_coeff : Packed (B^25) := by
  rw [show B^25 = spread (2^25) by decide +kernel]
  exact packed_spread _

theorem Valid.add {a b : Tower} (ha : Valid a) (hb : Valid b) : Valid (towerAdd a b) :=
  ⟨ha.1.xor hb.1, ha.2.xor hb.2⟩

theorem Valid.mul {a b : Tower} (ha : Valid a) (hb : Valid b) : Valid (towerMul a b) :=
  ⟨(ha.1.mul hb.1).xor ((ha.2.mul hb.2).mul packed_coeff),
    (ha.1.mul hb.1).xor ((ha.1.xor ha.2).mul (hb.1.xor hb.2))⟩

private theorem add_swap (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl

theorem tower_mul_add {u v z : Tower} (hu : Valid u) (hv : Valid v) (hz : Valid z) :
    towerMul (towerAdd u v) z = towerAdd (towerMul u z) (towerMul v z) := by
  simp only [towerMul, towerAdd]
  rw [mul32_xor hu.1 hv.1 hz.1, mul32_xor hu.2 hv.2 hz.2,
    mul32_xor (hu.2.mul hz.2) (hv.2.mul hz.2) packed_coeff,
    add_swap u.1 v.1 u.2 v.2, mul32_xor (hu.1.xor hu.2) (hv.1.xor hv.2) (hz.1.xor hz.2)]
  exact Prod.ext (add_swap ..) (add_swap ..)

theorem tower_comm (u v : Tower) : towerMul u v = towerMul v u := by
  unfold towerMul
  rw [mul32_comm u.1 v.1,mul32_comm u.2 v.2,mul32_comm (u.1 ^^^ u.2)]

theorem tower_add_mul {u v z : Tower} (hu : Valid u) (hv : Valid v) (hz : Valid z) :
    towerMul z (towerAdd u v) = towerAdd (towerMul z u) (towerMul z v) := by
  rw [tower_comm, tower_mul_add hu hv hz, tower_comm u, tower_comm v]

private theorem zero_valid : Valid (0,0) := by
  have p : Packed 0 := by rw [show 0 = spread 0 by decide +kernel]; exact packed_spread _
  exact ⟨p,p⟩

theorem wire_valid (i : Nat) : Valid (wirePow i) := by
  induction i with
  | zero =>
    have p : Packed 1 := by rw [show 1 = spread 1 by decide +kernel]; exact packed_spread _
    exact ⟨p,zero_valid.2⟩
  | succ i ih => exact ih.mul ⟨packed_spread _,packed_spread _⟩

theorem encode_valid (n a : Nat) : Valid (encode n a) := by
  induction n with
  | zero => exact zero_valid
  | succ n ih =>
    rw [encode]; split
    · exact ih.add (wire_valid _)
    · exact ih

-- Explicit carryless polynomial product on the wire. Rows and columns
-- correspond to the set bits of the first and second inputs.
def row : Nat → Nat → Nat → Tower
  | 0, _, _ => (0,0)
  | n+1, i, b =>
    if b.testBit n then towerAdd (row n i b) (wireReduced (i+n)) else row n i b

def matrix : Nat → Nat → Nat → Tower
  | 0, _, _ => (0,0)
  | n+1, a, b =>
    if a.testBit n then towerAdd (matrix n a b) (row 64 n b) else matrix n a b

private theorem row_eq (n i b : Nat) (hn : n ≤ 64) (hi : i < 64) :
    towerMul (wirePow i) (encode n b) = row n i b := by
  induction n with
  | zero => simp [encode,towerMul,mul32,row]
  | succ n ih =>
    rw [encode,row]
    split
    · rw [tower_add_mul (encode_valid ..) (wire_valid n) (wire_valid i),ih (by omega)]
      exact congrArg _ (basis_products ⟨i,hi⟩ ⟨n,by omega⟩)
    · exact ih (by omega)

theorem wire_product (n a b : Nat) (hn : n ≤ 64) :
    towerMul (encode n a) (encode 64 b) = matrix n a b := by
  induction n with
  | zero => simp [encode,towerMul,mul32,matrix]
  | succ n ih =>
    rw [encode,matrix]
    split
    · rw [tower_mul_add (encode_valid ..) (wire_valid n) (encode_valid ..),
         ih (by omega),row_eq 64 n b (by omega) (by omega)]
    · exact ih (by omega)

/-! Quintic product at the arithmetic boundary of RowTower.plane.
The implementation may delay masking across XORs. Compare its 15 MULMODs
per plane with all 25 ordered products, then recombine three planes. -/

abbrev Quint (α : Type) := Fin 5 → α

def five {α : Type} (c0 c1 c2 c3 c4 : α) : Quint α := fun i =>
  match i.val with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | _ => c4

private theorem five0 {α : Type} (a b c d e : α) : five a b c d e 0 = a := rfl
private theorem five1 {α : Type} (a b c d e : α) : five a b c d e 1 = b := rfl
private theorem five2 {α : Type} (a b c d e : α) : five a b c d e 2 = c := rfl
private theorem five3 {α : Type} (a b c d e : α) : five a b c d e 3 = d := rfl
private theorem five4 {α : Type} (a b c d e : α) : five a b c d e 4 = e := rfl

-- Reduce the nine coefficients of a product with Y^5 = Y^2 + 1.
def quintic {α β : Type} (add : α → α → α) (mul : β → β → α) (a b : Quint β) : Quint α :=
  let p := fun i j => mul (a i) (b j)
  let h0 := p 0 0
  let h1 := add (p 0 1) (p 1 0)
  let h2 := add (add (p 0 2) (p 1 1)) (p 2 0)
  let h3 := add (add (p 0 3) (p 1 2)) (add (p 2 1) (p 3 0))
  let h4 := add (add (p 0 4) (p 1 3)) (add (p 2 2) (add (p 3 1) (p 4 0)))
  let h5 := add (add (p 1 4) (p 2 3)) (add (p 3 2) (p 4 1))
  let h6 := add (p 2 4) (add (p 3 3) (p 4 2))
  let h7 := add (p 3 4) (p 4 3)
  let h8 := p 4 4
  five (add h0 (add h5 h8)) (add h1 h6) (add (add h2 h5) (add h7 h8))
    (add h3 (add h6 h8)) (add h4 h7)

def raw (x y : Nat) := x * y % M

def plane (a b : Quint Nat) : Quint Nat :=
  let d := fun i => raw (a i) (b i)
  let c := fun i j => raw (a i ^^^ a j) (b i ^^^ b j)
  let s5 := d 0 ^^^ d 1
  let s6 := s5 ^^^ d 2
  let s7 := s6 ^^^ d 3
  let s8 := c 1 4 ^^^ c 2 3
  let s9 := c 2 4
  let s10 := c 3 4
  let s11 := c 0 3
  let s12 := c 0 4
  five (s7 ^^^ s8)
    ((s7 ^^^ d 4) ^^^ (s9 ^^^ c 0 1))
    ((d 0 ^^^ d 4) ^^^ ((s8 ^^^ s10) ^^^ c 0 2))
    ((s5 ^^^ s9) ^^^ (s11 ^^^ c 1 2))
    ((s6 ^^^ s10) ^^^ (s12 ^^^ c 1 3))

private theorem masked_raw (x y : Nat) : (raw x y &&& W) = mul32 x y := rfl

private theorem xor_swap (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by ac_rfl
private theorem xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem five_cases {P : Fin 5 → Prop}
    (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (i : Fin 5) : P i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with h|h|h|h|h <;> subst i <;> assumption

set_option maxHeartbeats 1000000 in
theorem plane_correct {a b : Quint Nat} (ha : ∀ i, Packed (a i)) (hb : ∀ i, Packed (b i)) :
    (fun i => plane a b i &&& W) = quintic (· ^^^ ·) mul32 a b := by
  have cross (i j : Fin 5) : mul32 (a i ^^^ a j) (b i ^^^ b j) =
      ((mul32 (a i) (b i) ^^^ mul32 (a i) (b j)) ^^^
       (mul32 (a j) (b i) ^^^ mul32 (a j) (b j))) := by
    rw [mul32_xor (ha i) (ha j) ((hb i).xor (hb j)),mul32_xor_right (ha i) (hb i) (hb j),
      mul32_xor_right (ha j) (hb i) (hb j)]
  funext i
  apply five_cases (P := fun i => (plane a b i &&& W) = quintic (· ^^^ ·) mul32 a b i) _ _ _ _ _ i
  all_goals
    simp only [plane,quintic,five0,five1,five2,five3,five4,Nat.and_xor_distrib_right,masked_raw,cross]
    simp only [Nat.xor_assoc,Nat.xor_comm,xor_swap,xor_cancel,Nat.xor_self,Nat.zero_xor]

def low (a : Quint Tower) : Quint Nat := fun i => (a i).1
def high (a : Quint Tower) : Quint Nat := fun i => (a i).2
def mix (a : Quint Tower) : Quint Nat := fun i => (a i).1 ^^^ (a i).2

def maskedPlane (a b : Quint Nat) : Quint Nat := fun i => plane a b i &&& W
def combine (l h m : Nat) : Tower := (l ^^^ mul32 h (B^25),l ^^^ m)

def times (a b : Quint Tower) : Quint Tower := fun i =>
  combine (maskedPlane (low a) (low b) i)
    (maskedPlane (high a) (high b) i) (maskedPlane (mix a) (mix b) i)

private theorem combine_add {h1 h2 : Nat} (l1 l2 m1 m2 : Nat) (x : Packed h1) (y : Packed h2) :
    combine (l1 ^^^ l2) (h1 ^^^ h2) (m1 ^^^ m2) =
      towerAdd (combine l1 h1 m1) (combine l2 h2 m2) := by
  unfold combine towerAdd
  rw [mul32_xor x y packed_coeff]
  exact Prod.ext (add_swap ..) (add_swap ..)

private theorem masked_eq {a b : Quint Nat} (ha : ∀ i, Packed (a i)) (hb : ∀ i, Packed (b i)) :
    maskedPlane a b = quintic (· ^^^ ·) mul32 a b := plane_correct ha hb

set_option maxHeartbeats 1000000 in
theorem three_plane_product {a b : Quint Tower} (ha : ∀ i, Valid (a i)) (hb : ∀ i, Valid (b i)) :
    times a b = quintic towerAdd towerMul a b := by
  have ah (i) : Packed (high a i) := (ha i).2
  have bh (i) : Packed (high b i) := (hb i).2
  have al (i) : Packed (low a i) := (ha i).1
  have bl (i) : Packed (low b i) := (hb i).1
  have am (i) : Packed (mix a i) := (al i).xor (ah i)
  have bm (i) : Packed (mix b i) := (bl i).xor (bh i)
  unfold times
  rw [masked_eq al bl,masked_eq ah bh,masked_eq am bm]
  funext i
  induction i using five_cases
  all_goals
    simp only [quintic,five0,five1,five2,five3,five4]
    simp (disch := repeat first | apply ah | apply bh | apply Packed.mul | apply Packed.xor) only [combine_add]
    rfl

-- Join the two planes into one EVM word and recover the operands for
-- the following product. This is the in-memory, byte-spaced tower format.
def join (u : Tower) := u.1 ||| (u.2 <<< 1)

def splitWord (x : Nat) : Tower := (x &&& W,(x >>> 1) &&& W)

theorem Packed.mask {x : Nat} (hx : Packed x) : x &&& W = x := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [show W = bytes 32 (fun _ => 1) by decide +kernel,pack]
  rw [byte_mask (f := a) (fun i hi => Nat.lt_of_le_of_lt (ha i hi) (by decide))]
  unfold bytes
  have aux : ∀ n, n ≤ 32 → total n (fun i => a i % 2 * B^i) = total n (fun i => a i * B^i) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro hn
      rw [total,total,ih (by omega),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ha n (by omega)))]
  exact aux _ (by decide)

theorem split_join {u : Tower} (h : Valid u) : splitWord (join u) = u := by
  have sh : u.2 <<< 1 &&& W = 0 := by
    rw [← h.2.mask,Nat.shiftLeft_and_distrib,Nat.and_assoc,
      show W <<< 1 &&& W = 0 by decide +kernel,Nat.and_zero]
  have sr : u.1 >>> 1 &&& W = 0 := by
    rw [← h.1.mask,Nat.shiftRight_and_distrib,Nat.and_assoc,
      show W >>> 1 &&& W = 0 by decide +kernel,Nat.and_zero]
  have cancel : u.2 <<< 1 >>> 1 = u.2 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide)]
  unfold splitWord join
  rw [Nat.and_or_distrib_right,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right,
    sh,sr,cancel,h.1.mask,h.2.mask,Nat.or_zero,Nat.zero_or]

def rawTimes (a b : Quint Nat) : Quint Nat :=
  let z := fun x i => x i &&& W
  let o := fun x i => (x i >>> 1) &&& W
  let m := fun x i => (x i ^^^ (x i >>> 1)) &&& W
  let d := plane (z a) (z b)
  let e := plane (o a) (o b)
  let f := plane (m a) (m b)
  fun i =>
    let lo := d i ^^^ raw (e i &&& W) (B^25)
    let hi := d i ^^^ f i
    (lo &&& W) ||| ((hi &&& W) <<< 1)

theorem raw_times_eq (a b : Quint Nat) :
    rawTimes a b = fun i => join (times (splitWord ∘ a) (splitWord ∘ b) i) := by
  funext i
  simp only [rawTimes,join,times,combine,maskedPlane,Nat.and_xor_distrib_right,masked_raw]
  rfl

theorem packed_product {a b : Quint Tower} (ha : ∀ i, Valid (a i)) (hb : ∀ i, Valid (b i)) :
    rawTimes (join ∘ a) (join ∘ b) = join ∘ quintic towerAdd towerMul a b := by
  have undo {x : Quint Tower} (h : ∀ i, Valid (x i)) :
      splitWord ∘ (join ∘ x) = x := funext (fun i => split_join (h i))
  rw [raw_times_eq,undo ha,undo hb,three_plane_product ha hb]
  rfl

-- Specialize to the five little-endian 64-bit words of the native input.
-- Every coefficient multiplication on the right is the binary polynomial
-- product checked in wire_product.
theorem from_wire (a b : Quint Nat) :
    rawTimes (join ∘ encode 64 ∘ a) (join ∘ encode 64 ∘ b) =
      join ∘ quintic towerAdd towerMul (encode 64 ∘ a) (encode 64 ∘ b) :=
  packed_product (fun _ => encode_valid ..) (fun _ => encode_valid ..)

-- Replace all 25 tower products by sums of wire monomials. This reference
-- computation has no MULMOD or compiler arithmetic on either input.
theorem from_wire_expanded (a b : Quint Nat) :
    rawTimes (join ∘ encode 64 ∘ a) (join ∘ encode 64 ∘ b) =
      join ∘ quintic towerAdd (fun u v => matrix 64 u v) a b := by
  rw [from_wire]
  simp only [quintic,Function.comp_apply,wire_product 64 _ _ (by decide)]

#print axioms tower_mul_add
#print axioms wire_product
#print axioms from_wire_expanded

end Dreggference.Evm.RowRadix

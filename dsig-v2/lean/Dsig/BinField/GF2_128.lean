/-
# `Dsig.BinField.GF2_128` — `GF(2^128) = GF(2)[z] / (z^128 + z^7 + z^2 + z + 1)` as a field

The field of the sidecar's MACs (`dsig-v2/crates/dsig-sidecar/src/mac_link.rs`, `gf128_mul`;
`linear_form.rs`, `gf128_mul_z`): an element is the list of its 128 coefficients over `GF2`
(`K m128`), coefficient `i` the bit `i` of the Rust `u128`.

* `irreducible_m128`: `z^128 + z^7 + z^2 + z + 1` is irreducible over `GF(2)`, by Ben-Or's
  criterion. The certificates are the inverses of `z^(2^i) - z` for `1 ≤ i ≤ 64`, checked by one
  kernel evaluation of the shift-and-add product on words (`Words.gmul`, carried to the quotient
  by `Words.toKN_gmul`) along the chain of squarings (`certChain_eq`).
* Hence `GF2_128` is an integral domain, and with its `2^128` elements (`elems`) a field
  (`LawfulField`, inverse `a^(2^128 - 2)`), and a `Lean.Grind.Field` of characteristic `2`.

The Rust's `gf128_mul` computes this product (by reading: carryless products, then the
reduction `z^128 = z^7 + z^2 + z + 1`); `gmul_kat` gives its value on two words, which
`parity_link`'s test `gf128_mul_matches_the_lean_product` compares.
-/
import Dsig.BinField.Words

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- The modulus `z^128 + z^7 + z^2 + z + 1`: low coefficients the bits of `0x87`. -/
def m128 : Modulus GF2 := Words.modulus 128 0x87 (by decide)

/-- An element of `GF(2^128)`: its 128 coefficients. -/
abbrev GF2_128 : Type := K m128

namespace GF2_128

/-- The element with the bits of `n` as coefficients. -/
def ofNat (n : Nat) : GF2_128 := Words.toKN 0x87 (by decide) n

theorem ofNat_gmul (a b : Nat) : ofNat (Words.gmul 128 0x87 a b) = mul (ofNat a) (ofNat b) :=
  Words.toKN_gmul 0x87 _ a b

theorem ofNat_xor (a b : Nat) : ofNat (a ^^^ b) = sub (ofNat a) (ofNat b) := Words.toKN_sub 0x87 _ a b

theorem ofNat_two : ofNat 2 = K.X m128 := K.ext (by decide +kernel)

theorem ofNat_one : ofNat 1 = one := K.ext (by decide +kernel)

/-! ## Irreducibility of `z^128 + z^7 + z^2 + z + 1` -/

/-- `(z^(2^i) - z)⁻¹` for `i = 1, …, 64`, as words. -/
def benOrInv : List Nat :=
  [0x7fffffffffffffffffffffffffffffc1, 0x1249249249249249249249249249249b,
   0xc08102040810204081020408102040e3, 0x96be2d7c5af8b5f16be2d7c5af8b5f5e,
   0xe837f19ad06fe335a0dfc66b41bf8ca0, 0xf020c28f22cea7d0e041851e459d4fdb,
   0xdd502148d71699fc18f65e4eea810a2a, 0x066dd7714d08ceda169c205b90eff1c0,
   0x90e90d156a6d30375546479ede92f94a, 0xca4caba0022b56b9de5ec97b929c4a92,
   0x8beccec2ec82fa24c6990e05b133be33, 0xe1619f35b62a5f90a13215226e7f88d3,
   0x37da40605f56c7f6c9b24b2fe80f3207, 0xe303edd2dd2bc98eb787902f01bc5555,
   0x800d8695ae6d15d3e53bede8b786c43e, 0xbfcd6ed23bb5879e4d5695f66d7bfeed,
   0x98c05daea022fe181f05df6e39cbd9b5, 0x4ed2e219297addd690b79737e3bba3ba,
   0xa0304b5f6adc77880004af95ab19e440, 0xffcaf3b90a575a85ee89af8a7c37b1fa,
   0xfbbf8ebff4d72ffe51769f1a595ee7e5, 0x4772f7a21f8ffb0165123de93705e3a2,
   0x48888afac79626c93aa2e77c88a5d383, 0xe27c332d2a01ca4d8607788a877486f0,
   0x4888330c0fc4ff1052bf72b6939d021d, 0x4a1ebed5b393693c561aa08f9b089374,
   0xb7d6c84cf65dbc3e28da6ef6327c1b0c, 0x2436b7577ae19a559f3c662ba63bcbfb,
   0x4539b1eea372951735258e771f257bf6, 0x7d2dd48e3e0ff768a879cb4dbf6e1c9f,
   0xf58672036deb8ea02153f11d2cb995c1, 0x76910f3242dc4d5ba17d8da77513d42d,
   0x37cf0672590fa251b07ba80c324a2583, 0x4c1c4aee0ace4d2fda34731b7c64996c,
   0x550a20a08add22a6c885ccd1c211440f, 0x8f00bfcfbe8fc22f54f07ff905deec98,
   0x38a1a4b5e0013c1593180d2f2f4f57ab, 0x276b8a558de6e068680167f4723ecf42,
   0x64c623abe803298f0d4d8f0534a5c777, 0xa6bb388bcd9e0822f7042cbd773cce18,
   0xce7edaa9a6134c626ec063a661dc9578, 0x3ae076ad033cf53f7a7ee7cbf3d9f214,
   0x63c0360b8b9343fb54613b7ca3866eed, 0xeda660d6911f461eac736d6abc47ad4b,
   0x4563381f7ba2e2a055ce31155c47422f, 0xb42e433cc1eedf956fe04128c6a86801,
   0xa04d10079b136eeb370152f20217f6ca, 0xe2723e51b67c3259c095a66c859ddbbe,
   0x43d734be4d758d7ff8bffa3bea28767b, 0x4a7ff3b3ece7cad2ceaec6ec80641329,
   0xad81b9cd80601b413e8e9bda6faf77a0, 0xbc2f27619581b656e81f6c980546995a,
   0x17d1c79219b27e0448b0319b602b27c4, 0x3cc0046daf59c4b5bcc00b799303daa6,
   0x2cc22232fdf05ef91b7c29788785ad1a, 0xecb0cd4aee2e05fa09fa3788a3692404,
   0x3f4b953eb9feb93487b8294bd645b2f5, 0x31c39ce39bc477ba04c8feecaf31c04e,
   0xb410afb93d3a60fcafe6828e7929e1b6, 0xbc20d2bc6914ff8aa6ff65a8295699ef,
   0x7d102035dfa5af706544ca4cd22e45b8, 0xe32d4eff9c43ec72d92a6e82e9e30272,
   0xd6b85a1d4d09f2c5cce82ee4c86f1f19, 0x9e4af928ddbc838a41a8cafd2c95b018]

/-- Along the squarings `x, x^2, x^4, …` of a word: each certificate times `x^(2^(j+1)) - z` is
`1`. -/
def certChain : Nat → List Nat → Bool
  | _, [] => true
  | x, c :: cs =>
    let x2 := Words.gmul 128 0x87 x x
    Words.gmul 128 0x87 c (x2 ^^^ 2) == 1 && certChain x2 cs

/-- The chain from `z`: 64 squarings and 64 products on words. -/
theorem certChain_eq : certChain 2 benOrInv = true := by decide +kernel

theorem cert_of_chain : ∀ (l : List Nat) (x : Nat), certChain x l = true → ∀ j, j < l.length →
    mul (ofNat (l.getD j 0)) (sub (sqIter (ofNat x) (j + 1)) (K.X m128)) = one
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c :: cs, x, h, j, hj => by
    simp only [certChain, Bool.and_eq_true, beq_iff_eq] at h
    have hsq : mul (ofNat x) (ofNat x) = ofNat (Words.gmul 128 0x87 x x) := (ofNat_gmul x x).symm
    cases j with
    | zero =>
      rw [List.getD_cons_zero, sqIter, hsq, show sqIter (ofNat (Words.gmul 128 0x87 x x)) 0 =
        ofNat (Words.gmul 128 0x87 x x) from rfl, ← ofNat_two, ← ofNat_xor, ← ofNat_gmul, h.1, ofNat_one]
    | succ j =>
      rw [List.getD_cons_succ, sqIter, hsq]
      exact cert_of_chain cs _ h.2 j (by simp at hj; omega)

theorem m128_length : m128.low.length = 128 := Words.modulus_length 128 0x87 _

/-- **`z^128 + z^7 + z^2 + z + 1` is irreducible over `GF(2)`.** -/
theorem irreducible_m128 : Irreducible m128.low :=
  irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems m128
    fun i h1 h2 => ⟨ofNat (benOrInv.getD (i - 1) 0), by
      rw [m128_length] at h2
      rw [Nat.one_mul]
      have := cert_of_chain benOrInv 2 certChain_eq (i - 1) (by simp [benOrInv]; omega)
      rwa [show i - 1 + 1 = i by omega, ofNat_two] at this⟩

attribute [irreducible] m128

instance instLawfulIntegralDomain : LawfulIntegralDomain GF2_128 := K.domain m128 irreducible_m128

/-! ## The field -/

/-- All `2^128` elements (never evaluated). -/
noncomputable def elems : List GF2_128 := K.elems m128 GF2.elems

theorem length_elems : elems.length = 2 ^ 128 := by
  rw [elems, K.length_elems, GF2.length_elems, ← Nat.pow_mul, m128_length]

theorem nodup_elems : elems.Nodup := K.nodup_elems m128 GF2.nodup_elems

theorem mem_elems (a : GF2_128) : a ∈ elems := K.mem_elems m128 GF2.mem_elems a

/-- `a^(2^128 - 2)`, and `0⁻¹ = 0`. -/
def inv (a : GF2_128) : GF2_128 := if a = zero then zero else powBin a (2 ^ 128 - 2)

instance instLawfulField : LawfulField GF2_128 where
  inv := inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite elems nodup_elems mem_elems inv (by rw [inv, ite_eq_left rfl])
    (fun a ha => by rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

/-! ## Characteristic `2` -/

theorem padd_self : ∀ l : List GF2, padd l l = List.replicate l.length zero
  | [] => rfl
  | a :: l => by
    simp only [padd, padd_self l, List.length_cons, List.replicate_succ]
    cases a <;> rfl

theorem add_self (a : GF2_128) : add a a = zero := K.ext (by rw [K.add_val, padd_self, a.2, K.zero_val])

theorem neg_eq (a : GF2_128) : neg a = a := K.ext (by rw [K.neg_val, Words.pneg_gf2])

/-! ## `GF2_128` as a `Lean.Grind.Field` -/

private def natCastE (n : Nat) : GF2_128 := if n % 2 = 0 then zero else one

private def intCastE (i : Int) : GF2_128 := if i % 2 = 0 then zero else one

private def zpowE (a : GF2_128) : Int → GF2_128
  | .ofNat n => npow a n
  | .negSucc n => LawfulField.inv (npow a (n + 1))

private theorem inv_one : LawfulField.inv (one : GF2_128) = one := by
  have h := LawfulField.mul_inv_cancel (F := GF2_128) one (fun e => LawfulIntegralDomain.zero_ne_one e.symm)
  rwa [LawfulCommRing.one_mul] at h

private theorem inv_inv (a : GF2_128) : LawfulField.inv (LawfulField.inv a) = a := by
  by_cases ha : a = zero
  · subst ha; rw [LawfulField.inv_zero, LawfulField.inv_zero]
  · have hia : LawfulField.inv a ≠ zero := by
      intro h
      have hm := LawfulField.mul_inv_cancel a ha
      rw [h, LawfulCommRing.mul_zero] at hm
      exact LawfulIntegralDomain.zero_ne_one hm
    have h1 := LawfulField.mul_inv_cancel a ha
    have h2 := LawfulField.mul_inv_cancel (LawfulField.inv a) hia
    have h3 : mul (LawfulField.inv a) a = mul (LawfulField.inv a) (LawfulField.inv (LawfulField.inv a)) := by
      rw [LawfulCommRing.mul_comm (LawfulField.inv a) a, h1, h2]
    exact (LawfulIntegralDomain.mul_left_cancel hia h3).symm

instance instAdd : Add GF2_128 := ⟨add⟩
instance instMul : Mul GF2_128 := ⟨mul⟩
instance instNeg : Neg GF2_128 := ⟨neg⟩
instance instSub : Sub GF2_128 := ⟨sub⟩
instance instInv : Inv GF2_128 := ⟨LawfulField.inv⟩
instance instDiv : Div GF2_128 := ⟨fun a b => mul a (LawfulField.inv b)⟩
instance instNatCast : NatCast GF2_128 := ⟨natCastE⟩
instance instIntCast : IntCast GF2_128 := ⟨intCastE⟩
instance instOfNat (n : Nat) : OfNat GF2_128 n := ⟨natCastE n⟩
instance instNSMul : SMul Nat GF2_128 := ⟨fun n a => mul (natCastE n) a⟩
instance instZSMul : SMul Int GF2_128 := ⟨fun i a => mul (intCastE i) a⟩
instance instNPow : HPow GF2_128 Nat GF2_128 := ⟨npow⟩
instance instZPow : HPow GF2_128 Int GF2_128 := ⟨zpowE⟩

instance instGrindSemiring : Lean.Grind.Semiring GF2_128 where
  add_zero := LawfulCommRing.add_zero
  add_comm := LawfulCommRing.add_comm
  add_assoc := LawfulCommRing.add_assoc
  mul_assoc := LawfulCommRing.mul_assoc
  mul_one := LawfulCommRing.mul_one
  one_mul := LawfulCommRing.one_mul
  left_distrib := LawfulCommRing.left_distrib
  right_distrib := LawfulCommRing.right_distrib
  zero_mul := LawfulCommRing.zero_mul
  mul_zero := LawfulCommRing.mul_zero
  pow_zero a := by
    show npow a 0 = natCastE 1
    unfold natCastE
    exact (ite_eq_right (by decide)).symm
  pow_succ a n := LawfulCommRing.mul_comm a (npow a n)
  ofNat_succ n := by
    show natCastE (n + 1) = add (natCastE n) one
    unfold natCastE
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, LawfulCommRing.zero_add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, add_self]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl

instance instGrindCommSemiring : Lean.Grind.CommSemiring GF2_128 where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindRing : Lean.Grind.Ring GF2_128 where
  neg_add_cancel := LawfulCommRing.add_left_neg
  sub_eq_add_neg := LawfulCommRing.sub_eq_add_neg
  neg_zsmul i a := by
    show mul (intCastE (-i)) a = neg (mul (intCastE i) a)
    rw [neg_eq]
    unfold intCastE
    by_cases h : i % 2 = 0 <;> simp [h]
  zsmul_natCast_eq_nsmul n a := by
    show mul (intCastE (n : Int)) a = mul (natCastE n) a
    unfold intCastE natCastE
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_ofNat n := by
    show intCastE (n : Int) = natCastE n
    unfold intCastE natCastE
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_neg i := by
    show intCastE (-i) = neg (intCastE i)
    rw [neg_eq]
    unfold intCastE
    by_cases h : i % 2 = 0 <;> simp [h]

instance instGrindCommRing : Lean.Grind.CommRing GF2_128 where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindField : Lean.Grind.Field GF2_128 where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := LawfulIntegralDomain.zero_ne_one
  inv_zero := LawfulField.inv_zero
  mul_inv_cancel := @LawfulField.mul_inv_cancel GF2_128 _
  zpow_zero _ := rfl
  zpow_succ a n := by
    show zpowE a ((n : Int) + 1) = mul (zpowE a (n : Int)) a
    exact LawfulCommRing.mul_comm a (npow a n)
  zpow_neg a i := by
    show zpowE a (-i) = LawfulField.inv (zpowE a i)
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact inv_one.symm
      | succ n => rfl
    | negSucc n =>
      exact (inv_inv (npow a (n + 1))).symm

theorem zero_def : (0 : GF2_128) = zero := by
  show natCastE 0 = zero
  unfold natCastE
  exact ite_eq_left rfl

theorem add_def (x y : GF2_128) : x + y = add x y := rfl

instance instIsCharP : Lean.Grind.IsCharP GF2_128 2 where
  ofNat_ext_iff {x y} := by
    show natCastE x = natCastE y ↔ x % 2 = y % 2
    unfold natCastE
    have hne : (zero : GF2_128) ≠ one := LawfulIntegralDomain.zero_ne_one
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx, hy, hne, Ne.symm hne] <;> omega

/-- `gmul` on two words, for comparison with the Rust's `gf128_mul`. -/
theorem gmul_kat : Words.gmul 128 0x87 0x0123456789abcdef0fedcba987654321 0xdeadbeefcafebabe1122334455667788 =
    111154965883873792892834604977040492515 := by decide +kernel

end GF2_128

end Dsig.BinField

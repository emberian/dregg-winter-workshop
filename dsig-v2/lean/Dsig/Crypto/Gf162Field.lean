/-
# `Dsig.Crypto.Gf162Field` — `GF(2^162) = GF(2)[X] / (X^162 + X^81 + 1)` as a lawful field

The mod-2 image of the `LaBinius71` Tier-0 ring `R_243 = Z[X] / Φ_243(X)`,
`Φ_243(X) = X^162 + X^81 + 1` (`crates/dsig-compress/src/labinius71.rs`, `Gf162`).

* `ord243_two`: the multiplicative order of `2` modulo `243` is `162 = φ(243)`, checked by kernel
  evaluation (`two_pow_162_mod_243`, `two_pow_ne_one_below_162`, `totient_243`).
* Words: an element is a natural number below `2^162` (bit `i` is the coefficient of `X^i`), with
  shift-and-add multiplication `gmul` reducing through `X^162 ≡ X^81 + 1`. `toKN` carries `xor` to
  addition and `gmul` to the product of `K m243` (`toKN_gmul`), as in `Dsig.BinField.GF64Words`.
* `irreducible_m243`: `X^162 + X^81 + 1` is irreducible over `GF(2)` by Ben-Or's criterion; the
  certificates are the inverses of `X^(2^i) - X` modulo `Φ̄_243` for `1 ≤ i ≤ 81`, checked by
  kernel evaluation (`certOK_eq`).
* Hence `Gf162 := K m243` is a `LawfulIntegralDomain` (and, with its `2^162` elements, a field).
-/
import Dsig.BinField.GF2_64
import Dsig.BinField.Irred
import Dsig.Tactics.AxiomAudit

namespace Dsig.Crypto.Gf162Field

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField

set_option maxRecDepth 20000

/-! ## `ord_243(2) = 162 = φ(243)` -/

theorem two_pow_162_mod_243 : 2 ^ 162 % 243 = 1 := by decide +kernel

theorem two_pow_ne_one_below_162 : ∀ k, 0 < k → k < 162 → 2 ^ k % 243 ≠ 1 := by
  have h : (List.range 162).all (fun k => k == 0 || 2 ^ k % 243 != 1) = true := by decide +kernel
  intro k hk0 hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h0 | h1
  · omega
  · exact h1

/-- Euler's totient of `243 = 3^5` by direct count: `φ(243) = 162`. -/
theorem totient_243 : ((List.range 243).filter (fun k => Nat.gcd k 243 == 1)).length = 162 := by
  decide +kernel

/-- `ord_243(2) = 162 = φ(243)`: `2` generates `(Z/243)^×`, the condition making `Φ_243` inert
(irreducible) modulo `2`. -/
theorem ord243_two :
    2 ^ 162 % 243 = 1 ∧ (∀ k, 0 < k → k < 162 → 2 ^ k % 243 ≠ 1) ∧
      ((List.range 243).filter (fun k => Nat.gcd k 243 == 1)).length = 162 :=
  ⟨two_pow_162_mod_243, two_pow_ne_one_below_162, totient_243⟩

/-! ## Words -/

namespace W

/-- `2^162 - 1`. -/
def mask : Nat := 2 ^ 162 - 1

/-- Low coefficients of `X^162 + X^81 + 1`: the bits of `2^81 + 1`. -/
def lowWord : Nat := 2 ^ 81 + 1

/-- Multiplication by `X` modulo `X^162 + X^81 + 1`. -/
def mulX (r : Nat) : Nat := ((r <<< 1) &&& mask) ^^^ (if r.testBit 161 then lowWord else 0)

/-- Shift-and-add over bits `n-1, …, 0` of `a`, reducing at every step. -/
def hmul (b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n + 1, a, r => hmul b n a (mulX r ^^^ (if a.testBit n then b else 0))

/-- Shift-and-add product in `GF(2^162)`. -/
def gmul (a b : Nat) : Nat := hmul b 162 a 0

theorem mask_lt : mask < 2 ^ 162 := by decide

theorem mulX_lt (r : Nat) : mulX r < 2 ^ 162 :=
  Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ mask_lt) (by split <;> decide)

theorem hmul_lt {b : Nat} (hb : b < 2 ^ 162) : ∀ (n a r : Nat), r < 2 ^ 162 → hmul b n a r < 2 ^ 162
  | 0, _, _, hr => hr
  | n + 1, a, r, _ => hmul_lt hb n a _ (Nat.xor_lt_two_pow (mulX_lt r)
      (by split; exact hb; exact Nat.two_pow_pos _))

theorem gmul_lt {a b : Nat} (hb : b < 2 ^ 162) : gmul a b < 2 ^ 162 :=
  hmul_lt hb 162 a 0 (Nat.two_pow_pos _)

/-- Bits `0..161` of `n`. -/
def toVec (n : Nat) : List GF2 := (List.range 162).map fun i => GF2.ofBool (n.testBit i)

theorem length_toVec (n : Nat) : (toVec n).length = 162 := by
  rw [toVec, List.length_map, List.length_range]

/-- The low coefficients of `X^162 + X^81 + 1`. -/
def low243 : List GF2 := toVec lowWord

end W

/-- The modulus `Φ̄_243 = X^162 + X^81 + 1` over `GF(2)`. -/
def m243 : Modulus GF2 := ⟨W.low243, by rw [W.low243, W.length_toVec]; decide⟩

/-- `GF(2^162) = GF(2)[X] / (X^162 + X^81 + 1)`, the mod-2 image of `R_243`. -/
abbrev Gf162 : Type := K m243

namespace W

/-- Bits `0..161` as a remainder modulo `m243`. -/
def toKN (n : Nat) : K m243 := ⟨toVec n, length_toVec n⟩

theorem coeff_toVec (n i : Nat) :
    coeff (toVec n) i = GF2.ofBool (decide (i < 162) && n.testBit i) := by
  rw [GF64.coeff_eq_getD, List.getD_eq_getElem?_getD]
  rw [toVec, List.getElem?_map]
  by_cases h : i < 162
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; simp [h]; rfl

theorem vec_ext {p q : List GF2} (hp : p.length = 162) (hq : q.length = 162)
    (h : ∀ i, i < 162 → coeff p i = coeff q i) : p = q :=
  eq_of_peq_of_length_eq (hp.trans hq.symm) fun i => by
    by_cases hi : i < 162
    · exact h i hi
    · rw [coeff_of_length_le p i (by omega), coeff_of_length_le q i (by omega)]

theorem toVec_xor (x y : Nat) : toVec (x ^^^ y) = padd (toVec x) (toVec y) :=
  vec_ext (length_toVec _) (by rw [length_padd, length_toVec, length_toVec]; rfl) fun i hi => by
    rw [coeff_padd, coeff_toVec, coeff_toVec, coeff_toVec, GF2.add_ofBool, Nat.testBit_xor]
    simp [hi]

theorem toVec_ite (c : Bool) (b : Nat) :
    toVec (if c then b else 0) = psmul (GF2.ofBool c) (toVec b) :=
  vec_ext (length_toVec _) (by rw [length_psmul, length_toVec]) fun i hi => by
    rw [coeff_psmul, coeff_toVec, coeff_toVec, GF2.mul_ofBool]
    cases c <;> simp [hi]

theorem toVec_zero : toVec 0 = List.replicate 162 zero :=
  vec_ext (length_toVec _) List.length_replicate fun i hi => by
    rw [coeff_toVec, coeff_replicate_zero]; simp; rfl

theorem getLastD_toVec (r : Nat) : (toVec r).getLastD zero = GF2.ofBool (r.testBit 161) := by
  rw [toVec, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]

theorem toVec_mulX (r : Nat) : toVec (mulX r) = mulXmod low243 (toVec r) :=
  vec_ext (length_toVec _) (length_mulXmod _ _ (by rw [length_toVec, low243, length_toVec]))
    fun i hi => by
      rw [mulXmod, coeff_padd, coeff_psmul, getLastD_toVec, GF64.coeff_dropLast, low243,
        coeff_toVec, coeff_toVec, GF2.neg_ofBool, GF2.mul_ofBool]
      simp only [List.length_cons, length_toVec, show i + 1 < 162 + 1 by omega, ↓reduceIte]
      rw [mulX, mask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      cases i with
      | zero =>
        rw [coeff_cons_zero, GF2.zero_eq, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases r.testBit 161 <;> simp
      | succ j =>
        rw [coeff_cons_succ, coeff_toVec, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases r.testBit 161 <;> simp [hi, show j < 162 by omega]

theorem toKN_xor (x y : Nat) : toKN (x ^^^ y) = add (toKN x) (toKN y) := K.ext (toVec_xor x y)
theorem toKN_mulX (r : Nat) : toKN (mulX r) = K.mulX m243 (toKN r) := K.ext (toVec_mulX r)
theorem toKN_ite (c : Bool) (b : Nat) :
    toKN (if c then b else 0) = K.smul m243 (GF2.ofBool c) (toKN b) := K.ext (toVec_ite c b)
theorem toKN_zero : toKN 0 = zero := K.ext toVec_zero

theorem toKN_hmul (a b : Nat) : ∀ n r, toKN (hmul b n a r) =
    ((List.range n).map fun i => GF2.ofBool (a.testBit i)).foldr
      (fun c acc => add (K.mulX m243 acc) (K.smul m243 c (toKN b))) (toKN r)
  | 0, _ => rfl
  | n + 1, r => by
    rw [hmul, toKN_hmul a b n, List.range_succ, List.map_append, List.foldr_append,
      List.map_singleton, List.foldr_cons, List.foldr_nil, toKN_xor, toKN_mulX, toKN_ite]

/-- The shift-and-add product is the product of `GF(2)[X] / (X^162 + X^81 + 1)`. -/
theorem toKN_gmul (a b : Nat) : toKN (gmul a b) = mul (toKN a) (toKN b) := by
  rw [gmul, toKN_hmul, toKN_zero, ← K.mul_horner]
  exact congrArg (mul · (toKN b)) (red_mk_val m243 (toKN a))

theorem toKN_inj {x y : Nat} (hx : x < 2 ^ 162) (hy : y < 2 ^ 162) (h : toKN x = toKN y) :
    x = y := by
  have hv : toVec x = toVec y := congrArg Subtype.val h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 162
  · have := congrArg (coeff · i) hv
    simp only [coeff_toVec, hi, decide_true, Bool.true_and] at this
    exact this
  · have h162 : 2 ^ 162 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h162),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy h162)]

end W

/-! ## Words as a ring, for kernel-evaluated certificates -/

/-- An element of `GF(2^162)` as a word `val < 2^162`. -/
structure Word where
  val : Nat
  isLt : val < 2 ^ 162

namespace Word

theorem ext {a b : Word} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance instDecidableEq : DecidableEq Word := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨ext, fun h => h ▸ rfl⟩

def ofNat (n : Nat) : Word := ⟨n % 2 ^ 162, Nat.mod_lt _ (Nat.two_pow_pos 162)⟩

instance instCommRingOps : CommRingOps Word where
  zero := ⟨0, Nat.two_pow_pos 162⟩
  one := ⟨1, by decide⟩
  add a b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  mul a b := ⟨W.gmul a.val b.val, W.gmul_lt b.isLt⟩
  neg a := a
  sub a b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

def toK (a : Word) : Gf162 := W.toKN a.val

theorem toK_mul (a b : Word) : toK (mul a b) = mul (toK a) (toK b) := W.toKN_gmul _ _

theorem toK_sub (a b : Word) : toK (sub a b) = sub (toK a) (toK b) :=
  (W.toKN_xor _ _).trans (K.ext (by rw [K.sub_val, K.add_val, GF2_64.pneg_gf2]; rfl))

theorem toK_one : toK one = one := K.ext (by decide +kernel)

theorem toK_inj (a b : Word) (h : toK a = toK b) : a = b := ext (W.toKN_inj a.isLt b.isLt h)
theorem toK_add (a b : Word) : toK (add a b) = add (toK a) (toK b) := W.toKN_xor _ _
theorem toK_neg (a : Word) : toK (neg a) = neg (toK a) := K.ext (GF2_64.pneg_gf2 _).symm
theorem toK_zero : toK zero = zero := W.toKN_zero

instance instLawfulCommRing : LawfulCommRing Word :=
  lawfulOfInj toK toK_inj toK_add toK_mul toK_neg toK_sub toK_zero toK_one

/-- The class of `X`. -/
def X : Word := ⟨2, by decide⟩

theorem toK_X : toK X = K.X m243 := K.ext (by decide +kernel)

end Word

/-! ## Irreducibility of `X^162 + X^81 + 1` (Ben-Or) -/

/-- `(X^(2^i) - X)⁻¹ mod (X^162 + X^81 + 1)` for `i = 1, …, 81`. -/
def benOrInv : List Nat := [
   0x1ffffffffffffffffffff00000000000000000000,
   0x4924924924924924924900000000000000000000,
   0x1af5ebd7af5ebd7af5ebdad5ab56ad5ab56ad5ab5,
   0x24900920124024804900804920924124824904920,
   0xf79ce73def39ce7bde73e739cf79ce739ef39ce7,
   0x100804020000004020100000020100804000000,
   0xf3de7bcf79e73ce79cf3e79cf39e73ce79cf39e7,
   0x920920920920920920924024024024024024024,
   0xddbb376edd9bb76ecddbd9bb766cddbb366edd9b,
   0x24804904904900900920804904904900920920920,
   0x1b5b5b5bdadadadeded6db7b5b5b5bdbdadadaded,
   0x20100800020100800020000004020000004020000,
   0x1b6b6d6dedadb5b7b6b6db6f6d6dadbdb5b6b6f6d,
   0x4120824120824124824124120824124824104824,
   0x7c7cf8f9f1f1f3e3e7c7f9f1f3e3e7e7c7cf8f9f,
   0x24920124804920124804800924024900924024900,
   0x15ead5ebd5ebd5abd7abdd5ebd5ebd5abd7abd7ab,
   0x4000000000000100000020000004000000,
   0x157abd5fabd5eabd5eaf5f57abd57abd5eabd5eaf,
   0x24924800924920024924924000924900024924,
   0x1fffffffffe00001fffff00000ffffffffff00000,
   0x20000000000924924924824924924924924924924,
   0x1bbbbbbbbbbbbbbbbbbbb66666666666666666666,
   0x100804020100804020100000000000000000000,
   0x1bbb377766eeecdddd9bb66eeccddd99bbb337766,
   0x4824120904904824120904824120900904824120,
   0x1e79e79e79e79e79e79e73cf3cf3cf3cf3cf3cf3c,
   0x20904824120904824120824120904824120904824,
   0x1ff83ff07fe0ffc1ff83f07fe0ffc1ff83ff07fe0,
   0x20000804000100800020000804000100800020100,
   0x1fe1ff0ff87f83fc3fe1f0ff07f87fc3fe1fe0ff0,
   0x4824904920904120824120904120824104820904,
   0x1b6dbb6dbb6dbb6dbb6db6db66db66db66db66db6,
   0x24824824024124120120804824824824124124120,
   0x7e3e3f3f1f1f8f8fcfc7f8f8fc7c7e7e3e3f1f1f,
   0x20000000000000800000000000020000004000000,
   0x3f1f8fe3f1f8fe3f1f8ffc7e3f0fc7e3f0fc7e3f,
   0x920124024824904900924824804900920124124,
   0x155eaaf557aafd57eabf5f55faafd57eabf55faaf,
   0x20920920920920920920824024024024024024024,
   0xdb76d9b6edb36ddb66dbdb76dbb6edb76ddb6edb,
   0x100800020000804000100800020100804000100,
   0xdbb76cdbb76cdbb76cdbdbb66ddbb66ddbb66ddb,
   0x124900924800924804924900124900924800924,
   0x1bdad6f7b5aded6b5bdadb5aded6b5bdad6b7b5ad,
   0x24924004924004924004800924900924900924900,
   0x1fffeaaaaaaabffff5555aaaaaaaaffff55555555,
   0x20000804020100000020000804020000004020100,
   0x1feaaaff5555feaaaff55aaabfd555ffaaabfd555,
   0x924024900924024900924804920124804920124,
   0xeeeeee66777777333bbbccceeeeee66777777333,
   0x24120824120824124824024120824124824104824,
   0x1b6db6db6dbb6db6db6db6db6db6db66db6db6db6,
   0x100000000000000000000,
   0x16db6db6db6db6db6db6ddb6db6db6db6db6db6db,
   0x904824120904824120924120904824120904824,
   0x3f87f1fc3f8fe1fc7f0ffe3f87f1fc3f8fe1fc7f,
   0x24924820820824924104020820820924904104104,
   0x1e3c7cf9f3e7c78f1f3e73e7cf9f3e3c7cf9f3e7c,
   0x804020100000020100804020000004020100,
   0x1e78f3e79f3cf9e3cf9e73cf9e7cf1e78f3e79f3c,
   0x4104820924104820924124104920824104920824,
   0x1ffe07ffc0fff01ffe07f03ffc0fff81fff03ffc0,
   0x24820824104124820924020824904124820924104,
   0x3fff80fffe03fff80fffffc03fff00fffc03fff,
   0x20100800020000804000000800020100804000100,
   0x7ffff801ffffe007fffffff003ffffc00fffff,
   0x4924924924000004924900000924924924900000,
   0x1def7bdef7b9ce739ce73739ce739ce739ce739ce,
   0x24104104104104104104024924924924924924924,
   0xee7773bb9ddceee7773bcee67733b99dccee6773,
   0x4000000800000100000000000000000000,
   0xe773b9cee773bdcee773ee773b9cee7739dcee77,
   0x4820824104124820924120824904124820924104,
   0x16db6d6db6d6db6d6db6ddb6dbdb6dbdb6dbdb6db,
   0x24824120904904824120804824120900904824120,
   0x1ad7ad7ad7ad7ad7ad7adbd6bd6bd6bd6bd6bd6bd,
   0x804000100800020100804000100800020100,
   0x1ad6b5ad6b5ef7bd6b5adbdef7ad6b5ad6b5ef7bd,
   0x924924924924924924924924924924,
   0x155555555555555555555ffffffffffffffffffff
]

/-- Every certificate inverts `X^(2^i) - X`. -/
def certOK : Bool :=
  (List.range 81).all fun j =>
    mul (Word.ofNat (benOrInv.getD j 0)) (sub (sqIter Word.X (j + 1)) Word.X) == (one : Word)

theorem certOK_eq : certOK = true := by decide +kernel

theorem cert (i : Nat) (h1 : 1 ≤ i) (h2 : 2 * i ≤ 162) :
    mul (Word.ofNat (benOrInv.getD (i - 1) 0)) (sub (sqIter Word.X i) Word.X) = (one : Word) := by
  have h := certOK_eq
  simp only [certOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h (i - 1) (by omega)
  rwa [show i - 1 + 1 = i by omega] at this

/-- **`X^162 + X^81 + 1` is irreducible over `GF(2)`.** -/
theorem irreducible_m243 : Irreducible m243.low :=
  irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems m243
    fun i h1 h2 => ⟨Word.toK (Word.ofNat (benOrInv.getD (i - 1) 0)), by
      have h := congrArg Word.toK (cert i h1 (by
        simp [m243, W.low243, W.length_toVec] at h2; omega))
      rw [Word.toK_mul, Word.toK_sub, map_sqIter Word.toK Word.toK_mul, Word.toK_X,
        Word.toK_one] at h
      rwa [Nat.one_mul]⟩

/-- `GF(2^162)` is an integral domain. -/
instance instLawfulIntegralDomain : LawfulIntegralDomain Gf162 := K.domain m243 irreducible_m243

/-- `GF(2^162)` is a field (`a⁻¹ = a^(2^162 - 2)`). -/
instance instLawfulField : LawfulField Gf162 :=
  K.field m243 irreducible_m243 GF2.elems GF2.nodup_elems GF2.mem_elems

/--
info: [IACR-AUDIT PASS] Dsig.Crypto.Gf162Field.ord243_two | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Gf162Field.irreducible_m243 | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  ord243_two,
  irreducible_m243
]

end Dsig.Crypto.Gf162Field

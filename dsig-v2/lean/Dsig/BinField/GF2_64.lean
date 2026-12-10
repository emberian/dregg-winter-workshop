/-
# `Dsig.BinField.GF2_64` — `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` as a lawful field

The model of `GF2_64` in `crates/dsig-binfield/src/gf64.rs`.  An element is a natural number
`val < 2^64`, the Rust `u64` (`GF2_64(pub u64)`): bit `i` of `val` is the coefficient of `X^i`.
Addition and subtraction are `xor`, negation is the identity, multiplication is
`reduce128 (clmul a b)` (`Dsig.BinField.GF64Words`), and the inverse is `a^(2^64 - 2)` with
`0⁻¹ = 0` (the Rust computes the same power with an Itoh–Tsujii addition chain).

* `toK : GF2_64 → K m64` is injective and preserves the operations, so the ring laws transport
  from `GF(2)[X]/(m64)`.
* `irreducible_m64`: `X^64 + X^4 + X^3 + X + 1` is irreducible over `GF(2)`, by Ben-Or's
  criterion; the certificates are the inverses of `X^(2^i) - X` for `1 ≤ i ≤ 32`, checked by
  kernel evaluation (`certOK_eq`).
* Hence `GF2_64` is an integral domain, and with its `2^64` elements (`elems`) a field.
-/
import Dsig.BinField.GF64Words

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing GF64

/-- An element of `GF(2^64)`: the Rust `u64`. -/
structure GF2_64 where
  val : Nat
  isLt : val < 2 ^ 64

namespace GF2_64

theorem ext {a b : GF2_64} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance instDecidableEq : DecidableEq GF2_64 := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨ext, fun h => h ▸ rfl⟩

/-- `GF2_64::new(bits)` for `bits < 2^64`; larger numbers are reduced modulo `2^64`. -/
def ofNat (n : Nat) : GF2_64 := ⟨n % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩

instance instCommRingOps : CommRingOps GF2_64 where
  zero := ⟨0, Nat.two_pow_pos 64⟩
  one := ⟨1, by decide⟩
  add a b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  mul a b := ⟨rmul a.val b.val, rmul_lt _ _⟩
  neg a := a
  sub a b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem add_val (a b : GF2_64) : (add a b).val = a.val ^^^ b.val := rfl
theorem mul_val (a b : GF2_64) : (mul a b).val = rmul a.val b.val := rfl

/-- The representation map into `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
def toK (a : GF2_64) : K m64 := toKN a.val

theorem toK_inj (a b : GF2_64) (h : toK a = toK b) : a = b := ext (toKN_inj a.isLt b.isLt h)

theorem pneg_gf2 : ∀ l : List GF2, pneg l = l
  | [] => rfl
  | a :: l => by rw [pneg, pneg_gf2 l]; rfl

theorem toK_add (a b : GF2_64) : toK (add a b) = add (toK a) (toK b) := toKN_xor _ _
theorem toK_sub (a b : GF2_64) : toK (sub a b) = sub (toK a) (toK b) :=
  (toKN_xor _ _).trans (K.ext (by rw [K.sub_val, K.add_val, pneg_gf2]; rfl))
theorem toK_neg (a : GF2_64) : toK (neg a) = neg (toK a) := K.ext (pneg_gf2 _).symm
theorem toK_mul (a b : GF2_64) : toK (mul a b) = mul (toK a) (toK b) := by
  show toKN (rmul a.val b.val) = _
  rw [rmul_eq_gmul a.isLt b.isLt, toKN_gmul]; rfl
theorem toK_zero : toK zero = zero := toKN_zero
theorem toK_one : toK one = one := K.ext (by decide +kernel)

instance instLawfulCommRing : LawfulCommRing GF2_64 :=
  lawfulOfInj toK toK_inj toK_add toK_mul toK_neg toK_sub toK_zero toK_one

/-! ## Irreducibility of `X^64 + X^4 + X^3 + X + 1` -/

/-- The class of `X`, `GF2_64::X`. -/
def X : GF2_64 := ⟨2, by decide⟩

theorem toK_X : toK X = K.X m64 := K.ext (by decide +kernel)

/-- `(X^(2^i) - X)⁻¹` for `i = 1, …, 32`. -/
def benOrInv : List Nat :=
  [0x7ffffffffffffffb, 0xc92492492492492f, 0x3d7af5ebd7af5ebf, 0x72e5e5cbcb97972b,
   0x7bdef7bdf7bdef7f, 0xc8f591eb23d647a7, 0x8b6abbd681fb2b19, 0x6c58fe8e0bce44fc,
   0x606e17d816b35328, 0x5ccfe54eb14fcfc8, 0x1682d202ef234ad4, 0x8368758e7b0cccea,
   0x13f45f979475411b, 0x6815a89c2ab96e10, 0xda6ceb0500fb5056, 0x21cf62363d6dc93e,
   0x07a2979ad37ff217, 0xf540df9eaa1b2a91, 0x86090b6b15417699, 0x2289f602dffc7a85,
   0x3806090597f6d898, 0x3a0a6c4123d11393, 0x0a3391e30e3372be, 0x4e1f70273bcef46f,
   0x47cee6ea224b3dad, 0xd0d686e7af904663, 0x4eb5db98977069b7, 0x7c556a7fbf36f647,
   0x136804760b12c78a, 0x8320bbc5855b106b, 0xf0963ea21cf64f34, 0x53cad161bf5a89c7]

/-- Every certificate inverts `X^(2^i) - X`. -/
def certOK : Bool :=
  (List.range 32).all fun j =>
    mul (ofNat (benOrInv.getD j 0)) (sub (sqIter X (j + 1)) X) == (one : GF2_64)

theorem certOK_eq : certOK = true := by decide +kernel

theorem cert (i : Nat) (h1 : 1 ≤ i) (h2 : 2 * i ≤ 64) :
    mul (ofNat (benOrInv.getD (i - 1) 0)) (sub (sqIter X i) X) = (one : GF2_64) := by
  have h := certOK_eq
  simp only [certOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h (i - 1) (by omega)
  rwa [show i - 1 + 1 = i by omega] at this

/-- `X^64 + X^4 + X^3 + X + 1` is irreducible over `GF(2)`. -/
theorem irreducible_m64 : Irreducible m64.low :=
  irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems m64
    fun i h1 h2 => ⟨toK (ofNat (benOrInv.getD (i - 1) 0)), by
      have h := congrArg toK (cert i h1 (by simp [m64, low64, length_toVec] at h2; omega))
      rw [toK_mul, toK_sub, map_sqIter toK toK_mul, toK_X, toK_one] at h
      rwa [Nat.one_mul]⟩

instance instLawfulIntegralDomain : LawfulIntegralDomain GF2_64 :=
  @domainOfInj GF2_64 (K m64) instLawfulCommRing (K.domain m64 irreducible_m64) toK toK_inj
    toK_mul toK_zero toK_one

/-! ## The field -/

/-- All `2^64` elements (never evaluated). `noncomputable`, with the field instance built from it:
compiled code would build them when any program importing this module starts. -/
noncomputable def elems : List GF2_64 := (List.range (2 ^ 64)).map ofNat

theorem length_elems : elems.length = 2 ^ 64 := by rw [elems, List.length_map, List.length_range]

theorem ofNat_val (a : GF2_64) : ofNat a.val = a := ext (Nat.mod_eq_of_lt a.isLt)

theorem mem_elems (a : GF2_64) : a ∈ elems :=
  List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, ofNat_val a⟩

theorem nodup_map_range {α : Type} (f : Nat → α) (N : Nat)
    (hf : ∀ a b, a < N → b < N → f a = f b → a = b) : ((List.range N).map f).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih fun a b ha hb => hf a b (by omega) (by omega), by simp, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    have := hf a N (by simp at ha; omega) (by omega) hxy
    simp at ha; omega

theorem nodup_elems : elems.Nodup :=
  nodup_map_range ofNat _ fun a b ha hb h => by
    have := congrArg GF2_64.val h
    simp only [ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

/-- `GF2_64::inverse`: `a^(2^64 - 2)`, and `0⁻¹ = 0`. -/
def inv (a : GF2_64) : GF2_64 := if a = zero then zero else powBin a (2 ^ 64 - 2)

/-- `inv` is the data; `elems` (a finite field has `a^(N-2) = a⁻¹`) enters only the proof, so no
compiled code mentions it. -/
instance instLawfulField : LawfulField GF2_64 where
  inv := inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite elems nodup_elems mem_elems inv (by rw [inv, ite_eq_left rfl])
    (fun a ha => by rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

end GF2_64

end Dsig.BinField

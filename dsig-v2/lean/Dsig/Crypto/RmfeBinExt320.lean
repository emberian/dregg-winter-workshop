import Dsig.BinField.BinExt
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.RmfeBinExt320` — Native `(3, 5)_2` & Concatenated `(96, 320)_2`-RMFE in `BinExt320`

Mechanizes the binary Reverse Multiplication-Friendly Embedding (RMFE) architecture of
`crates/dsig-binfield/src/rmfe.rs` directly over `BinExt320 = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`:

1. **`F2_5 = GF(2)[Y] / (Y^5 + Y^2 + 1)` (`LawfulField` of `32` elements):**
   Proves irreducibility of `Y^5 + Y^2 + 1` (`0x25`) over `GF2` via Ben-Or's criterion, equipping
   `F2_5` with a lawful field structure and its complete 32-element enumeration `F2_5.elems`.
2. **Minimal `(3, 5)_2`-RMFE `(phi_3_5, psi_3_5)` over `F2_5`:**
   Constructs `phi_3_5 : (Fin 3 → Bool) → F2_5` with Pullagurla's (2026) witness
   `u = [1, Y, Y^4 + Y^3 + Y^2 + 1]` and `psi_3_5 : F2_5 → (Fin 3 → Bool)` with masks
   `[0x09, 0x14, 0x18]`, proves `F_2`-linearity of both maps, exact componentwise multiplication
   `psi_3_5 (mul (phi_3_5 a) (phi_3_5 b)) = fun i => a i && b i`, injectivity of `phi_3_5`, and
   exact characterization of the `3`-dimensional subspace `Im(phi_3_5)` (`isValidEncoding_3_5_iff`).
3. **General RMFE Concatenation & Transport (`Rmfe.concat`, `Rmfe.transport`):**
   Proves that composing an `(n₁, F₁)`-RMFE over `F₀` with an `(n₂, F₂)`-RMFE over `F₁` yields an
   `(n₁ * n₂, F₂)`-RMFE over `F₀` preserving `F₀`-linearity and exact componentwise products, and
   transports RMFEs across ring isomorphisms.
4. **General Lagrange Interpolation RMFE (`lagrangeRmfe`) & `(32, 64)_{F2_5}` Instantiation:**
   Proves over any `LawfulField F` and monic modulus `m : Modulus F` with `2 * n - 1 ≤ deg(m)`
   that degree-`< n` Lagrange interpolation on `n` distinct points yields an `(n, K m)_F`-RMFE
   with zero wrap-around modulo `m`. Instantiating at `F = F2_5`, `n = 32 = |F2_5|`, and
   `m64_F2_5 = X^64 + X^4 + X^3 + X + 1` (`2 * 32 - 1 = 63 ≤ 64`) yields the `(32, 64)_{2^5}`-RMFE.
5. **Verified Ring Isomorphism `K m64_F2_5 ≃+* BinExt320` & Native `(96, 320)_2`-RMFE:**
   Constructs the bidirectional ring isomorphism between `F2_5[X] / (X^64 + X^4 + X^3 + X + 1)`
   and `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)` and transports the concatenated RMFE directly
   into `BinExt320` (`3 * 32 = 96`, `5 * 64 = 320`).
6. **Falsifiers & Standard-Axiom Audit:**
   Includes non-vacuity falsifiers (malformed element outside `Im(phi_3_5)` and pigeonhole
   impossibility of 33 distinct nodes in `F2_5`) and `#assert_std_axioms` on every exported
   theorem (standard kernel axioms only).
-/

namespace Dsig.Crypto.RmfeBinExt320

set_option autoImplicit false

open Dsig.Piop Dsig.BinField
open CommRingOps LawfulCommRing

/-! ## 1. `F2_5 = GF(2)[Y] / (Y^5 + Y^2 + 1)` as a `LawfulField` of 32 Elements -/

/-- Low coefficients of `Y^5 + Y^2 + 1` (`0x25`) over `GF2`. -/
def m5Low : List GF2 := [true, false, true, false, false]

/-- The monic quintic modulus `Y^5 + Y^2 + 1` over `GF2`. -/
def m5 : Modulus GF2 := ⟨m5Low, by decide⟩

/-- The 32-element field `GF(2^5) = GF(2)[Y] / (Y^5 + Y^2 + 1)`. -/
abbrev F2_5 : Type := K m5

namespace F2_5

/-- Construct an element `b0 + b1 Y + b2 Y^2 + b3 Y^3 + b4 Y^4` of `F2_5`. -/
def ofBits (b0 b1 b2 b3 b4 : Bool) : F2_5 :=
  ⟨[GF2.ofBool b0, GF2.ofBool b1, GF2.ofBool b2, GF2.ofBool b3, GF2.ofBool b4], rfl⟩

/-- Extract bit `k` (`0..4`) of an element of `F2_5`. -/
def bit (x : F2_5) (k : Nat) : Bool := GF2.toBool (x.1.getD k zero)

/-- The generator `Y` of `F2_5`. -/
def Y : F2_5 := K.X m5

/-- Certificate `(Y^2 - Y)⁻¹ = Y^3 + Y^2 + Y`. -/
def V1 : F2_5 := ofBits false true true true false

/-- Certificate `(Y^4 - Y)⁻¹ = Y`. -/
def V2 : F2_5 := ofBits false true false false false

theorem cert1 : mul V1 (sub (sqIter Y 1) Y) = one := by decide
theorem cert2 : mul V2 (sub (sqIter Y 2) Y) = one := by decide

/-- `Y^5 + Y^2 + 1` is irreducible over `GF(2)` (Ben-Or's criterion). -/
theorem irreducible_m5 : Irreducible m5.low :=
  irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems m5
    fun i h1 h2 => by
      have h2' : 2 * i ≤ 5 := h2
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact ⟨V1, cert1⟩
      · exact ⟨V2, cert2⟩

instance instLawfulIntegralDomain : LawfulIntegralDomain F2_5 :=
  K.domain m5 irreducible_m5

/-- Complete enumeration of all `2^5 = 32` elements of `F2_5`. -/
def elems : List F2_5 := K.elems m5 GF2.elems

theorem length_elems : elems.length = 32 := by
  rw [elems, K.length_elems, GF2.length_elems]
  decide

theorem nodup_elems : elems.Nodup := K.nodup_elems m5 GF2.nodup_elems

theorem mem_elems (a : F2_5) : a ∈ elems := K.mem_elems m5 GF2.mem_elems a

/-- Multiplicative inverse `a^30` (`0⁻¹ = 0`) in `F2_5`. -/
def inv (a : F2_5) : F2_5 := if a = zero then zero else powBin a (2 ^ 5 - 2)

instance instLawfulField : LawfulField F2_5 where
  inv := inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel :=
    (fieldOfFinite elems nodup_elems mem_elems inv (by rw [inv, ite_eq_left rfl])
      (fun a ha => by
        rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

theorem destruct5 (x : F2_5) :
    ∃ b0 b1 b2 b3 b4 : Bool, x = ofBits b0 b1 b2 b3 b4 := by
  rcases x with ⟨l, hl⟩
  match l, hl with
  | [b0, b1, b2, b3, b4], _ => exact ⟨b0, b1, b2, b3, b4, rfl⟩

/-- The coefficients of a product: schoolbook, then `Y^5 = Y^2 + 1`, `Y^6 = Y^3 + Y`,
`Y^7 = Y^4 + Y^2`, `Y^8 = Y^3 + Y^2 + 1`. The kernel evaluates `mul` through `modg` and `pmul`
on lists; this is the same product in `25` coefficient products (`mul_val_eq_mulL`). -/
def mulL : List GF2 → List GF2 → List GF2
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

private instance : Std.Associative (α := GF2) add := ⟨add_assoc⟩
private instance : Std.Commutative (α := GF2) add := ⟨add_comm⟩

theorem mul_val_eq_mulL (a b : F2_5) : (mul a b).1 = mulL a.1 b.1 := by
  rw [K.mul_val]
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  match l, hl, l', hl' with
  | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
    have n1 : ∀ x : GF2, neg x = x := fun _ => rfl
    have t1 : @Eq GF2 true one := rfl
    have f0 : @Eq GF2 false zero := rfl
    simp [modg, mulXmod, addHead, mulL, m5, m5Low, padd, psmul, pmul, List.dropLast,
      List.getLastD, t1, f0, n1, zero_add, add_zero, mul_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

end F2_5

/-! ## 2. Pullagurla's Optimal `(3, 5)_2`-RMFE Over `F2_5 = GF(2)[Y] / (Y^5 + Y^2 + 1)` -/

/-- `phi_3_5 : (Fin 3 → Bool) → F2_5` with basis `u = [1, Y, Y^4 + Y^3 + Y^2 + 1]`:
    `a ↦ (a₀ ⊕ a₂) + a₁ Y + a₂ Y² + a₂ Y³ + a₂ Y⁴`. -/
def phi_3_5 (a : Fin 3 → Bool) : F2_5 :=
  F2_5.ofBits (a ⟨0, by decide⟩ ^^ a ⟨2, by decide⟩)
              (a ⟨1, by decide⟩)
              (a ⟨2, by decide⟩)
              (a ⟨2, by decide⟩)
              (a ⟨2, by decide⟩)

/-- `psi_3_5 : F2_5 → (Fin 3 → Bool)` with masks `[0x09, 0x14, 0x18]`:
    `z ↦ (z₀ ⊕ z₃, z₂ ⊕ z₄, z₃ ⊕ z₄)`. -/
def psi_3_5 (z : F2_5) : Fin 3 → Bool := fun i =>
  match i.val with
  | 0 => F2_5.bit z 0 ^^ F2_5.bit z 3
  | 1 => F2_5.bit z 2 ^^ F2_5.bit z 4
  | _ => F2_5.bit z 3 ^^ F2_5.bit z 4

/-- Subspace well-formedness check for `Im(phi_3_5) ⊂ F2_5` (codimension `2`: `z₂ = z₃ = z₄`). -/
def isValidEncoding_3_5 (x : F2_5) : Bool :=
  (F2_5.bit x 2 == F2_5.bit x 3) && (F2_5.bit x 3 == F2_5.bit x 4)

/-- Linear left inverse of `phi_3_5` on `Im(phi_3_5)`. -/
def decodeLinear_3_5 (x : F2_5) : Fin 3 → Bool := fun i =>
  match i.val with
  | 0 => F2_5.bit x 0 ^^ F2_5.bit x 2
  | 1 => F2_5.bit x 1
  | _ => F2_5.bit x 2

private theorem xor_four (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem phi_3_5_zero : phi_3_5 (fun _ => false) = (zero : F2_5) := rfl

/-- `phi_3_5` is `F_2`-additive. -/
theorem phi_3_5_add (a b : Fin 3 → Bool) :
    phi_3_5 (fun i => a i ^^ b i) = add (phi_3_5 a) (phi_3_5 b) := by
  apply K.ext
  change [GF2.ofBool ((a ⟨0, by decide⟩ ^^ b ⟨0, by decide⟩) ^^ (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩)),
          GF2.ofBool (a ⟨1, by decide⟩ ^^ b ⟨1, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩)] =
         [GF2.ofBool ((a ⟨0, by decide⟩ ^^ a ⟨2, by decide⟩) ^^ (b ⟨0, by decide⟩ ^^ b ⟨2, by decide⟩)),
          GF2.ofBool (a ⟨1, by decide⟩ ^^ b ⟨1, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩),
          GF2.ofBool (a ⟨2, by decide⟩ ^^ b ⟨2, by decide⟩)]
  rw [xor_four]

/-- `phi_3_5` preserves `F_2` scalar multiplication. -/
theorem phi_3_5_smul (c : Bool) (a : Fin 3 → Bool) :
    phi_3_5 (fun i => c && a i) = K.smul m5 (GF2.ofBool c) (phi_3_5 a) := by
  apply K.ext
  cases c <;> simp [phi_3_5, F2_5.ofBits, K.smul, psmul, GF2.ofBool, CommRingOps.mul]

theorem psi_3_5_zero : psi_3_5 (zero : F2_5) = fun _ => false := by
  funext ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- `psi_3_5` is `F_2`-additive. -/
theorem psi_3_5_add (x y : F2_5) :
    psi_3_5 (add x y) = fun i => psi_3_5 x i ^^ psi_3_5 y i := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := F2_5.destruct5 x
  obtain ⟨y0, y1, y2, y3, y4, rfl⟩ := F2_5.destruct5 y
  funext ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact xor_four x0 y0 x3 y3
  · exact xor_four x2 y2 x4 y4
  · exact xor_four x3 y3 x4 y4

/-- `psi_3_5` preserves `F_2` scalar multiplication. -/
theorem psi_3_5_smul (c : Bool) (x : F2_5) :
    psi_3_5 (K.smul m5 (GF2.ofBool c) x) = fun i => c && psi_3_5 x i := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := F2_5.destruct5 x
  funext ⟨i, hi⟩
  cases c <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

private def phi35Tuple (a0 a1 a2 : Bool) : F2_5 :=
  F2_5.ofBits (a0 ^^ a2) a1 a2 a2 a2

private theorem psi_3_5_mul_tuple_ok :
    ∀ a0 a1 a2 b0 b1 b2 : Bool,
      let z := mul (phi35Tuple a0 a1 a2) (phi35Tuple b0 b1 b2)
      ((F2_5.bit z 0 ^^ F2_5.bit z 3) = (a0 && b0)) ∧
      ((F2_5.bit z 2 ^^ F2_5.bit z 4) = (a1 && b1)) ∧
      ((F2_5.bit z 3 ^^ F2_5.bit z 4) = (a2 && b2)) := by
  decide +kernel

/-- **Exact `(3, 5)_2`-RMFE Multiplication Theorem (`psi_3_5_mul_phi_3_5`)**:
    For ALL `a, b : Fin 3 → Bool`, `psi_3_5 (phi_3_5 a * phi_3_5 b) = fun i => a i && b i`. -/
theorem psi_3_5_mul_phi_3_5 (a b : Fin 3 → Bool) :
    psi_3_5 (mul (phi_3_5 a) (phi_3_5 b)) = fun i => a i && b i := by
  have h := psi_3_5_mul_tuple_ok
    (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) (a ⟨2, by decide⟩)
    (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (b ⟨2, by decide⟩)
  funext ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem isValidEncoding_3_5_ofBits (x0 x1 x2 x3 x4 : Bool) :
    isValidEncoding_3_5 (F2_5.ofBits x0 x1 x2 x3 x4) = ((x2 == x3) && (x3 == x4)) := rfl

/-- Exact subspace membership criterion for `Im(phi_3_5) ⊂ F2_5`. -/
theorem isValidEncoding_3_5_iff (x : F2_5) :
    isValidEncoding_3_5 x = true ↔ ∃ a : Fin 3 → Bool, phi_3_5 a = x := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := F2_5.destruct5 x
  constructor
  · intro h
    rw [isValidEncoding_3_5_ofBits, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨decodeLinear_3_5 (F2_5.ofBits x0 x1 x2 x2 x2), ?_⟩
    apply K.ext
    cases x0 <;> cases x1 <;> cases x2 <;> rfl
  · rintro ⟨a, ha⟩
    rw [← ha, phi_3_5, isValidEncoding_3_5_ofBits]
    cases a ⟨2, by decide⟩ <;> rfl

theorem decodeLinear_3_5_phi_3_5 (a : Fin 3 → Bool) :
    decodeLinear_3_5 (phi_3_5 a) = a := by
  funext ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · change ((a ⟨0, by decide⟩ ^^ a ⟨2, by decide⟩) ^^ a ⟨2, by decide⟩) = a ⟨0, by decide⟩
    cases a ⟨0, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> rfl
  · rfl
  · rfl

theorem phi_3_5_injective {a b : Fin 3 → Bool} (h : phi_3_5 a = phi_3_5 b) : a = b := by
  rw [← decodeLinear_3_5_phi_3_5 a, ← decodeLinear_3_5_phi_3_5 b, h]

/-! ## 3. Ring Homomorphisms, Equivalences, General `Rmfe`, Concatenation & Transport -/

/-- A unital ring homomorphism between commutative rings (`CommRingOps`). -/
structure RingHom (R S : Type) [CommRingOps R] [CommRingOps S] where
  toFun : R → S
  map_zero : toFun zero = zero
  map_one : toFun one = one
  map_add : ∀ x y, toFun (add x y) = add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (mul x y) = mul (toFun x) (toFun y)

namespace RingHom

def id (R : Type) [CommRingOps R] : RingHom R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def comp {R S T : Type} [CommRingOps R] [CommRingOps S] [CommRingOps T]
    (g : RingHom S T) (f : RingHom R S) : RingHom R T where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

end RingHom

/-- A ring isomorphism `R ≃+* S`. -/
structure RingEquiv (R S : Type) [CommRingOps R] [CommRingOps S] where
  toHom : RingHom R S
  invHom : RingHom S R
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- A general `(n, E)_F`-RMFE over a ring embedding `ι : F →+* E`:
    a pair of `F`-linear maps `φ : (Fin n → F) → E` and `ψ : E → (Fin n → F)` satisfying
    exact componentwise multiplication `ψ (φ a * φ b) = fun i => a i * b i`. -/
structure Rmfe (F E : Type) [CommRingOps F] [CommRingOps E] (ι : RingHom F E) (n : Nat) where
  phi : (Fin n → F) → E
  psi : E → (Fin n → F)
  phi_zero : phi (fun _ => zero) = zero
  phi_add : ∀ a b, phi (fun i => add (a i) (b i)) = add (phi a) (phi b)
  phi_smul : ∀ c a, phi (fun i => mul c (a i)) = mul (ι.toFun c) (phi a)
  psi_zero : psi zero = fun _ => zero
  psi_add : ∀ x y, psi (add x y) = fun i => add (psi x i) (psi y i)
  psi_smul : ∀ c x, psi (mul (ι.toFun c) x) = fun i => mul c (psi x i)
  mul_hom : ∀ a b, psi (mul (phi a) (phi b)) = fun i => mul (a i) (b i)

namespace Rmfe

private def concatIdx {n1 n2 : Nat} (j : Fin n2) (i : Fin n1) : Fin (n1 * n2) :=
  ⟨j.val * n1 + i.val, by
    have hj : j.val + 1 ≤ n2 := j.isLt
    have hi : i.val < n1 := i.isLt
    have h1 : j.val * n1 + n1 = (j.val + 1) * n1 := by rw [Nat.succ_mul]
    have h2 : (j.val + 1) * n1 ≤ n2 * n1 := Nat.mul_le_mul_right n1 hj
    have h3 : n2 * n1 = n1 * n2 := Nat.mul_comm n2 n1
    omega⟩

/-- **General RMFE Concatenation Theorem (`Rmfe.concat`)**:
    Composing an `(n₁, F₁)_{F₀}`-RMFE `r₁` with an `(n₂, F₂)_{F₁}`-RMFE `r₂` yields an
    `(n₁ * n₂, F₂)_{F₀}`-RMFE preserving `F₀`-linearity and exact componentwise products. -/
def concat {F0 F1 F2 : Type} [CommRingOps F0] [CommRingOps F1] [CommRingOps F2]
    {ι1 : RingHom F0 F1} {ι2 : RingHom F1 F2} {n1 n2 : Nat}
    (r1 : Rmfe F0 F1 ι1 n1) (r2 : Rmfe F1 F2 ι2 n2) :
    Rmfe F0 F2 (ι2.comp ι1) (n1 * n2) where
  phi a := r2.phi fun j => r1.phi fun i => a (concatIdx j i)
  psi z := fun k =>
    if hn1 : 0 < n1 then
      r1.psi (r2.psi z ⟨k.val / n1, (Nat.div_lt_iff_lt_mul hn1).mpr (Nat.mul_comm n1 n2 ▸ k.isLt)⟩)
             ⟨k.val % n1, Nat.mod_lt k.val hn1⟩
    else
      Fin.elim0 (Nat.zero_mul n2 ▸ (show n1 = 0 by omega) ▸ k)
  phi_zero := by
    have h1 : (fun _ : Fin n2 => r1.phi fun _ : Fin n1 => (zero : F0)) = fun _ => zero := by
      funext _; exact r1.phi_zero
    rw [h1, r2.phi_zero]
  phi_add a b := by
    have h1 : (fun j : Fin n2 => r1.phi fun i : Fin n1 =>
        add (a (concatIdx j i)) (b (concatIdx j i))) =
        fun j : Fin n2 => add (r1.phi fun i => a (concatIdx j i))
                              (r1.phi fun i => b (concatIdx j i)) := by
      funext j; exact r1.phi_add _ _
    rw [h1, r2.phi_add]
  phi_smul c a := by
    have h1 : (fun j : Fin n2 => r1.phi fun i : Fin n1 =>
        mul c (a (concatIdx j i))) =
        fun j : Fin n2 => mul (ι1.toFun c) (r1.phi fun i => a (concatIdx j i)) := by
      funext j; exact r1.phi_smul c _
    rw [h1, r2.phi_smul]
    rfl
  psi_zero := by
    funext k
    by_cases hn1 : 0 < n1
    · simp only [hn1, ↓reduceDIte, r2.psi_zero, r1.psi_zero]
    · exact Fin.elim0 (Nat.zero_mul n2 ▸ (show n1 = 0 by omega) ▸ k)
  psi_add x y := by
    funext k
    by_cases hn1 : 0 < n1
    · simp only [hn1, ↓reduceDIte, r2.psi_add, r1.psi_add]
    · exact Fin.elim0 (Nat.zero_mul n2 ▸ (show n1 = 0 by omega) ▸ k)
  psi_smul c x := by
    funext k
    by_cases hn1 : 0 < n1
    · simp only [hn1, ↓reduceDIte, RingHom.comp, r2.psi_smul, r1.psi_smul]
    · exact Fin.elim0 (Nat.zero_mul n2 ▸ (show n1 = 0 by omega) ▸ k)
  mul_hom a b := by
    funext k
    by_cases hn1 : 0 < n1
    · simp only [hn1, ↓reduceDIte, r2.mul_hom, r1.mul_hom]
      have hidx : (concatIdx
          (⟨k.val / n1, (Nat.div_lt_iff_lt_mul hn1).mpr (Nat.mul_comm n1 n2 ▸ k.isLt)⟩ : Fin n2)
          (⟨k.val % n1, Nat.mod_lt k.val hn1⟩ : Fin n1)) = k := by
        apply Fin.ext
        show k.val / n1 * n1 + k.val % n1 = k.val
        rw [Nat.mul_comm]; exact Nat.div_add_mod k.val n1
      rw [hidx]
    · exact Fin.elim0 (Nat.zero_mul n2 ▸ (show n1 = 0 by omega) ▸ k)

/-- Transport an `(n, E)_F`-RMFE along a ring isomorphism `e : E ≃+* E'`. -/
def transport {F E E' : Type} [CommRingOps F] [CommRingOps E] [CommRingOps E']
    {ι : RingHom F E} {n : Nat} (r : Rmfe F E ι n) (e : RingEquiv E E') :
    Rmfe F E' (e.toHom.comp ι) n where
  phi a := e.toHom.toFun (r.phi a)
  psi z := r.psi (e.invHom.toFun z)
  phi_zero := by rw [r.phi_zero, e.toHom.map_zero]
  phi_add a b := by rw [r.phi_add, e.toHom.map_add]
  phi_smul c a := by rw [r.phi_smul, e.toHom.map_mul]; rfl
  psi_zero := by rw [e.invHom.map_zero, r.psi_zero]
  psi_add x y := by rw [e.invHom.map_add, r.psi_add]
  psi_smul c x := by
    show r.psi (e.invHom.toFun (mul (e.toHom.toFun (ι.toFun c)) x)) = _
    rw [e.invHom.map_mul, e.left_inv, r.psi_smul]
  mul_hom a b := by
    rw [← e.toHom.map_mul, e.left_inv, r.mul_hom]

end Rmfe

/-- Canonical constant embedding `c ↦ red m (Pol.C c) : F →+* K m`. -/
def constHom {F : Type} [LawfulCommRing F] (m : Modulus F) : RingHom F (K m) where
  toFun c := red m (Pol.C c)
  map_zero := by rw [Pol.C_zero, red_zero]
  map_one := by rw [Pol.C_one, red_one]
  map_add x y := by rw [Pol.C_add, red_add]
  map_mul x y := by rw [Pol.C_mul, red_mul]

/-- The `(3, 5)_2`-RMFE packaged as `Rmfe GF2 F2_5 (constHom m5) 3`. -/
def rmfe_3_5 : Rmfe GF2 F2_5 (constHom m5) 3 where
  phi a := phi_3_5 (fun i => GF2.toBool (a i))
  psi x := fun i => GF2.ofBool (psi_3_5 x i)
  phi_zero := phi_3_5_zero
  phi_add a b := phi_3_5_add (fun i => GF2.toBool (a i)) (fun i => GF2.toBool (b i))
  phi_smul c a := by
    change phi_3_5 (fun i => GF2.toBool c && GF2.toBool (a i)) =
           mul (red m5 (Pol.C c)) (phi_3_5 (fun i => GF2.toBool (a i)))
    rw [K.C_mul]
    exact phi_3_5_smul (GF2.toBool c) (fun i => GF2.toBool (a i))
  psi_zero := psi_3_5_zero
  psi_add x y := psi_3_5_add x y
  psi_smul c x := by
    show (fun i => GF2.ofBool (psi_3_5 (mul (red m5 (Pol.C c)) x) i)) = _
    rw [K.C_mul]
    exact psi_3_5_smul (GF2.toBool c) x
  mul_hom a b := psi_3_5_mul_phi_3_5 (fun i => GF2.toBool (a i)) (fun i => GF2.toBool (b i))

/-! ## 4. General Lagrange Interpolation RMFE `(n, K m)_F` (`2 * n - 1 ≤ deg m`) -/

section LagrangeRmfe

variable {F : Type} [LawfulField F]

/-- Horner evaluation of a coefficient list `p = [c₀, c₁, …]` at `t : F`. -/
def peval : List F → F → F
  | [], _ => zero
  | c :: cs, t => add c (mul t (peval cs t))

theorem peval_padd : ∀ (p q : List F) (t : F),
    peval (padd p q) t = add (peval p t) (peval q t)
  | [], q, t => by simp [padd, peval, zero_add]
  | a :: p, [], t => by simp [padd, peval, add_zero]
  | a :: p, b :: q, t => by
    simp only [padd, peval, peval_padd p q t, left_distrib]
    rw [← add_assoc, add_assoc a b, add_comm b (mul t (peval p t)), ← add_assoc, add_assoc]

theorem peval_psmul (c : F) : ∀ (p : List F) (t : F),
    peval (psmul c p) t = mul c (peval p t)
  | [], _ => by simp [psmul, peval, mul_zero]
  | a :: p, t => by
    simp only [psmul, peval, peval_psmul c p t, left_distrib]
    rw [mul_left_comm' t c (peval p t)]

theorem peval_pmul : ∀ (p q : List F) (t : F),
    peval (pmul p q) t = mul (peval p t) (peval q t)
  | [], q, t => by simp [pmul, peval, zero_mul]
  | a :: p, q, t => by
    simp only [pmul, peval_padd, peval_psmul, peval, zero_add, peval_pmul p q t, right_distrib]
    rw [mul_assoc]

theorem peval_replicate_zero : ∀ (k : Nat) (t : F), peval (List.replicate k (zero : F)) t = zero
  | 0, _ => rfl
  | k + 1, t => by simp [List.replicate_succ, peval, peval_replicate_zero k t, mul_zero, add_zero]

theorem peval_append_zeros : ∀ (p : List F) (k : Nat) (t : F),
    peval (p ++ List.replicate k (zero : F)) t = peval p t
  | [], k, t => peval_replicate_zero k t
  | a :: p, k, t => by simp [peval, peval_append_zeros p k t]

/-- Pad a coefficient list with trailing zeros to length `d` (assuming `p.length ≤ d`). -/
def padZero (d : Nat) (p : List F) : List F :=
  p ++ List.replicate (d - p.length) zero

theorem length_padZero (d : Nat) (p : List F) (h : p.length ≤ d) :
    (padZero d p).length = d := by
  simp only [padZero, List.length_append, List.length_replicate]; omega

private theorem coeff_append_replicate_zero : ∀ (p : List F) (k n : Nat),
    coeff (p ++ List.replicate k (zero : F)) n = coeff p n
  | [], k, n => coeff_replicate_zero k n
  | _ :: _, _, 0 => rfl
  | _ :: p, k, n + 1 => coeff_append_replicate_zero p k n

theorem peq_padZero (d : Nat) (p : List F) : PEq (padZero d p) p := fun n =>
  coeff_append_replicate_zero p (d - p.length) n

/-- When `p.length ≤ deg(m)`, reducing `p` modulo `m` produces zero wrap-around. -/
theorem modg_of_length_le (m : Modulus F) (p : List F) (hp : p.length ≤ m.low.length) :
    modg m.low p = padZero m.low.length p := by
  have h1 : modg m.low p = modg m.low (padZero m.low.length p) :=
    modg_congr m (peq_padZero m.low.length p).symm
  rw [h1, modg_self m _ (length_padZero m.low.length p hp)]

theorem peval_modg_of_length_le (m : Modulus F) (p : List F) (hp : p.length ≤ m.low.length) (t : F) :
    peval (modg m.low p) t = peval p t := by
  rw [modg_of_length_le m p hp, padZero, peval_append_zeros]

private theorem length_pmul_nil_right : ∀ p : List F, (pmul p ([] : List F)).length ≤ p.length
  | [] => Nat.le_refl 0
  | _ :: xs => by
    simp only [pmul, psmul, padd, List.length_cons]
    have ih := length_pmul_nil_right xs
    omega

theorem length_pmul_le (p q : List F) (a b : Nat)
    (ha : p.length ≤ a) (hb : q.length ≤ b) (hb1 : 1 ≤ b) :
    (pmul p q).length ≤ a + b - 1 := by
  cases p with
  | nil => simp [pmul]
  | cons x xs =>
    cases q with
    | nil =>
      have h0 := length_pmul_nil_right (x :: xs)
      omega
    | cons y ys =>
      have hlen := (pmul_length_top (x :: xs) (y :: ys) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).1
      omega

/-- Single-pass linear-factor step `prev + (X - a) * p` referencing `cs` strictly once so Lean
    kernel call-by-name WHNF runs in `O(|p|)` per root instead of `O(2^|l|)`. -/
def mulLinearStep (a : F) : List F → F → List F
  | [], prev => [prev]
  | c :: cs, prev => add prev (mul (neg a) c) :: mulLinearStep a cs c

private theorem length_mulLinearStep (a : F) : ∀ (p : List F) (prev : F),
    (mulLinearStep a p prev).length = p.length + 1
  | [], _ => rfl
  | _ :: cs, _ => by simp [mulLinearStep, length_mulLinearStep a cs]

private theorem peval_mulLinearStep (a : F) : ∀ (p : List F) (prev t : F),
    peval (mulLinearStep a p prev) t = add prev (mul (sub t a) (peval p t))
  | [], prev, t => by simp [mulLinearStep, peval, mul_zero]
  | c :: cs, prev, t => by
    simp only [mulLinearStep, peval, peval_mulLinearStep a cs c t, left_distrib]
    have hlin : mul (sub t a) c = add (mul t c) (mul (neg a) c) := by
      rw [sub_eq_add_neg, right_distrib]
    have hmid : mul t (mul (sub t a) (peval cs t)) = mul (sub t a) (mul t (peval cs t)) :=
      mul_left_comm' t (sub t a) (peval cs t)
    rw [hlin, hmid, add_assoc prev (mul (neg a) c),
        ← add_assoc (mul (neg a) c) (mul t c), add_comm (mul (neg a) c) (mul t c),
        ← add_assoc prev]

/-- Monic vanishing polynomial `∏_{a ∈ l} (X - a)`. -/
def vanishPoly : List F → List F
  | [] => [one]
  | a :: rest => mulLinearStep a (vanishPoly rest) zero

theorem length_vanishPoly : ∀ l : List F, (vanishPoly l).length ≤ l.length + 1
  | [] => Nat.le_refl 1
  | a :: rest => by
    simp only [vanishPoly, length_mulLinearStep, List.length_cons]
    exact Nat.succ_le_succ (length_vanishPoly rest)

theorem peval_vanishPoly : ∀ (l : List F) (t : F),
    peval (vanishPoly l) t = l.foldr (fun a acc => mul (sub t a) acc) one
  | [], t => by simp [vanishPoly, peval, mul_zero, add_zero]
  | a :: rest, t => by
    simp only [vanishPoly, peval_mulLinearStep, zero_add, peval_vanishPoly rest t, List.foldr_cons]

theorem peval_vanishPoly_eq_zero_of_mem : ∀ {l : List F} {a : F},
    a ∈ l → peval (vanishPoly l) a = zero
  | [], _, h => absurd h List.not_mem_nil
  | b :: rest, a, h => by
    rw [peval_vanishPoly, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · rw [sub_self, zero_mul]
    · have ih := peval_vanishPoly_eq_zero_of_mem hmem
      rw [peval_vanishPoly] at ih
      rw [ih, mul_zero]

theorem peval_vanishPoly_ne_zero : ∀ {l : List F} {t : F},
    (∀ a ∈ l, t ≠ a) → peval (vanishPoly l) t ≠ zero
  | [], t, _ => by
    rw [peval_vanishPoly]; exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | b :: rest, t, hne => by
    rw [peval_vanishPoly, List.foldr_cons]
    have htb : sub t b ≠ zero := fun h => hne b List.mem_cons_self (eq_of_sub_eq_zero h)
    have hrest : rest.foldr (fun a acc => mul (sub t a) acc) one ≠ zero := by
      rw [← peval_vanishPoly]
      exact peval_vanishPoly_ne_zero fun a ha => hne a (List.mem_cons_of_mem b ha)
    intro hprod
    rcases LawfulIntegralDomain.mul_eq_zero _ _ hprod with h1 | h2
    · exact htb h1
    · exact hrest h2

/-- Nodes other than `j` among `pts : Fin n → F`. -/
def otherNodes {n : Nat} (pts : Fin n → F) (j : Fin n) : List F :=
  ((List.finRange n).filter (fun k => decide (k ≠ j))).map pts

omit [LawfulField F] in
theorem length_otherNodes_lt {n : Nat} (pts : Fin n → F) (j : Fin n) :
    (otherNodes pts j).length < n := by
  unfold otherNodes
  rw [List.length_map]
  have hmem : j ∈ List.finRange n := List.mem_finRange j
  have hnot : j ∉ (List.finRange n).filter (fun k => decide (k ≠ j)) := by
    intro hm
    exact (of_decide_eq_true (List.mem_filter.mp hm).2) rfl
  have hsub : ((List.finRange n).filter (fun k => decide (k ≠ j))).length < (List.finRange n).length := by
    have hsplit : ∀ (l : List (Fin n)) (p : Fin n → Bool),
        (∃ x ∈ l, p x = false) → (l.filter p).length < l.length := by
      intro l p
      induction l with
      | nil => rintro ⟨_, hx, _⟩; exact absurd hx List.not_mem_nil
      | cons a rest ih =>
        rintro ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hle := List.length_filter_le p rest
          omega
        · have ih' := ih ⟨x, hxr, hpx⟩
          cases hp : p a
          · rw [List.filter_cons_of_neg (by simp [hp])]
            simp only [List.length_cons]; omega
          · rw [List.filter_cons_of_pos hp]
            simp only [List.length_cons]; omega
    exact hsplit (List.finRange n) (fun k => decide (k ≠ j)) ⟨j, hmem, by simp⟩
  rwa [List.length_finRange] at hsub

/-- `j`-th normalized Lagrange basis polynomial `L_j(X)` of degree `< n`. -/
def lagPoly {n : Nat} (pts : Fin n → F) (j : Fin n) : List F :=
  let v := vanishPoly (otherNodes pts j)
  psmul (LawfulField.inv (peval v (pts j))) v

theorem length_lagPoly_le {n : Nat} (pts : Fin n → F) (j : Fin n) :
    (lagPoly pts j).length ≤ n := by
  unfold lagPoly
  rw [length_psmul]
  have h1 := length_vanishPoly (otherNodes pts j)
  have h2 := length_otherNodes_lt pts j
  omega

theorem peval_lagPoly_self {n : Nat} (pts : Fin n → F)
    (hinj : ∀ j k : Fin n, pts j = pts k → j = k) (j : Fin n) :
    peval (lagPoly pts j) (pts j) = one := by
  unfold lagPoly
  rw [peval_psmul]
  have hne : peval (vanishPoly (otherNodes pts j)) (pts j) ≠ zero := by
    apply peval_vanishPoly_ne_zero
    intro a ha
    unfold otherNodes at ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hkj : k ≠ j := by simpa using (List.mem_filter.mp hk).2
    intro heq
    exact hkj (hinj j k heq).symm
  rw [mul_comm]
  exact LawfulField.mul_inv_cancel _ hne

theorem peval_lagPoly_other {n : Nat} (pts : Fin n → F) {j k : Fin n} (hne : k ≠ j) :
    peval (lagPoly pts j) (pts k) = zero := by
  unfold lagPoly
  rw [peval_psmul]
  have hmem : pts k ∈ otherNodes pts j := by
    unfold otherNodes
    exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hne]⟩, rfl⟩
  rw [peval_vanishPoly_eq_zero_of_mem hmem, mul_zero]

/-- Lagrange interpolant `∑_{j : Fin n} v j · L_j(X)` of length `≤ n`. -/
def interpPoly {n : Nat} (pts : Fin n → F) (v : Fin n → F) : List F :=
  (List.finRange n).foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) []

theorem length_interpPoly_le {n : Nat} (pts : Fin n → F) (v : Fin n → F) :
    (interpPoly pts v).length ≤ n := by
  unfold interpPoly
  suffices h : ∀ (l : List (Fin n)),
      (l.foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) []).length ≤ n from
    h (List.finRange n)
  intro l
  induction l with
  | nil => exact Nat.zero_le n
  | cons j rest ih =>
    simp only [List.foldr_cons, length_padd, length_psmul]
    exact Nat.max_le.mpr ⟨length_lagPoly_le pts j, ih⟩

theorem peval_interpPoly_foldr {n : Nat} (pts : Fin n → F) (v : Fin n → F)
    (hinj : ∀ j k : Fin n, pts j = pts k → j = k) (k : Fin n) :
    ∀ l : List (Fin n), l.Nodup →
      peval (l.foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) []) (pts k) =
        if k ∈ l then v k else zero
  | [], _ => rfl
  | j :: rest, hnd => by
    obtain ⟨hjnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons, peval_padd, peval_psmul, peval_interpPoly_foldr pts v hinj k rest hnd']
    by_cases hkj : k = j
    · subst hkj
      simp only [List.mem_cons_self, ↓reduceIte, peval_lagPoly_self pts hinj k, mul_one,
        hjnot, add_zero]
    · simp only [List.mem_cons, hkj, false_or, peval_lagPoly_other pts hkj, mul_zero, zero_add]

theorem peval_interpPoly {n : Nat} (pts : Fin n → F)
    (hinj : ∀ j k : Fin n, pts j = pts k → j = k) (v : Fin n → F) (k : Fin n) :
    peval (interpPoly pts v) (pts k) = v k := by
  unfold interpPoly
  rw [peval_interpPoly_foldr pts v hinj k (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem peq_interpPoly_zero {n : Nat} (pts : Fin n → F) :
    PEq (interpPoly pts (fun _ => zero)) [] := by
  unfold interpPoly
  suffices h : ∀ l : List (Fin n),
      PEq (l.foldr (fun j acc => padd (psmul (zero : F) (lagPoly pts j)) acc) []) [] from
    h (List.finRange n)
  intro l
  induction l with
  | nil => exact PEq.refl []
  | cons j rest ih =>
    intro idx
    simp only [List.foldr_cons, coeff_padd, coeff_psmul, zero_mul, zero_add, ih idx]

theorem peq_interpPoly_add {n : Nat} (pts : Fin n → F) (v w : Fin n → F) :
    PEq (interpPoly pts (fun j => add (v j) (w j)))
        (padd (interpPoly pts v) (interpPoly pts w)) := by
  unfold interpPoly
  suffices h : ∀ l : List (Fin n),
      PEq (l.foldr (fun j acc => padd (psmul (add (v j) (w j)) (lagPoly pts j)) acc) [])
          (padd (l.foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) [])
                (l.foldr (fun j acc => padd (psmul (w j) (lagPoly pts j)) acc) [])) from
    h (List.finRange n)
  intro l
  induction l with
  | nil => exact PEq.refl []
  | cons j rest ih =>
    intro idx
    simp only [List.foldr_cons, coeff_padd, coeff_psmul, right_distrib, ih idx]
    rw [← add_assoc, add_assoc (mul (v j) _), add_comm (mul (w j) _), ← add_assoc, add_assoc]

theorem peq_interpPoly_smul {n : Nat} (pts : Fin n → F) (c : F) (v : Fin n → F) :
    PEq (interpPoly pts (fun j => mul c (v j)))
        (psmul c (interpPoly pts v)) := by
  unfold interpPoly
  suffices h : ∀ l : List (Fin n),
      PEq (l.foldr (fun j acc => padd (psmul (mul c (v j)) (lagPoly pts j)) acc) [])
          (psmul c (l.foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) [])) from
    h (List.finRange n)
  intro l
  induction l with
  | nil => exact PEq.refl []
  | cons j rest ih =>
    intro idx
    simp only [List.foldr_cons, coeff_padd, coeff_psmul, left_distrib, mul_assoc, ih idx]

theorem peq_interpPoly_single {n : Nat} (pts : Fin n → F) (j₀ : Fin n) (v : Fin n → F)
    (h0 : ∀ j, j ≠ j₀ → v j = zero) :
    PEq (interpPoly pts v) (psmul (v j₀) (lagPoly pts j₀)) := by
  unfold interpPoly
  suffices h : ∀ l : List (Fin n), l.Nodup →
      PEq (l.foldr (fun j acc => padd (psmul (v j) (lagPoly pts j)) acc) [])
          (if j₀ ∈ l then psmul (v j₀) (lagPoly pts j₀) else []) by
    have hfull := h (List.finRange n) (List.nodup_finRange n)
    simpa [List.mem_finRange] using hfull
  intro l
  induction l with
  | nil => intro _; exact PEq.refl []
  | cons j rest ih =>
    intro hnd
    obtain ⟨hjnot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hjj : j = j₀
    · subst hjj
      intro idx
      simp only [List.foldr_cons, List.mem_cons_self, ↓reduceIte, coeff_padd,
        (ih hnd') idx, hjnot, coeff_nil, add_zero]
    · intro idx
      simp only [List.foldr_cons, List.mem_cons, Ne.symm hjj, false_or, h0 j hjj,
        coeff_padd, coeff_psmul, zero_mul, zero_add, (ih hnd') idx]

private theorem peval_eq_zero_of_all_zero : ∀ (p : List F) (t : F),
    (∀ n, coeff p n = zero) → peval p t = zero
  | [], _, _ => rfl
  | a :: p, t, h => by
    have ha : a = zero := h 0
    have hp : ∀ n, coeff p n = zero := fun n => h (n + 1)
    simp only [peval, ha, peval_eq_zero_of_all_zero p t hp, mul_zero, add_zero]

private theorem peval_congr : ∀ {p q : List F} (t : F), PEq p q → peval p t = peval q t
  | [], q, t, h => (peval_eq_zero_of_all_zero q t (fun n => (h n).symm)).symm
  | p, [], t, h => peval_eq_zero_of_all_zero p t h
  | a :: p, b :: q, t, h => by
    have hab : a = b := h 0
    have hpq : PEq p q := fun n => h (n + 1)
    simp only [peval, hab, peval_congr t hpq]

/-- Synthetic division of `p` by `(X - a)`: returns `(q, peval p a)` with `q.length ≤ p.length - 1`. -/
private def divLinear (a : F) : List F → List F × F
  | [] => ([], zero)
  | [c] => ([], c)
  | c :: d :: ds =>
    let qr := divLinear a (d :: ds)
    (qr.2 :: qr.1, add c (mul a qr.2))

private theorem divLinear_length_le (a : F) : ∀ p : List F, (divLinear a p).1.length ≤ p.length - 1
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 0
  | _ :: d :: ds => by
    have ih := divLinear_length_le a (d :: ds)
    simp only [divLinear, List.length_cons] at ih ⊢
    omega

private theorem divLinear_snd (a : F) : ∀ p : List F, (divLinear a p).2 = peval p a
  | [] => rfl
  | [c] => by simp [divLinear, peval, mul_zero, add_zero]
  | c :: d :: ds => by simp only [divLinear, peval, divLinear_snd a (d :: ds)]

private theorem coeff_pmul_linear_zero (a : F) (q : List F) :
    coeff (pmul [neg a, one] q) 0 = mul (neg a) (coeff q 0) := by
  simp only [pmul, coeff_padd, coeff_psmul, coeff_cons_zero, add_zero]

private theorem coeff_pmul_linear_succ (a : F) (q : List F) (n : Nat) :
    coeff (pmul [neg a, one] q) (n + 1) = add (mul (neg a) (coeff q (n + 1))) (coeff q n) := by
  simp only [pmul, coeff_padd, coeff_psmul, coeff_cons_succ, one_mul]
  cases n with
  | zero => simp only [coeff_cons_zero, add_zero]
  | succ k => simp only [coeff_cons_succ, coeff_nil, add_zero]

private theorem divLinear_peq (a : F) : ∀ p : List F,
    PEq p (padd (pmul [neg a, one] (divLinear a p).1) [(divLinear a p).2])
  | [] => fun n => by
    cases n with
    | zero => simp only [divLinear, coeff_padd, coeff_pmul_linear_zero, coeff_nil, coeff_cons_zero, mul_zero, add_zero]
    | succ k => simp only [divLinear, coeff_padd, coeff_pmul_linear_succ, coeff_nil, coeff_cons_succ, mul_zero, add_zero]
  | [c] => fun n => by
    cases n with
    | zero => simp only [divLinear, coeff_padd, coeff_pmul_linear_zero, coeff_nil, coeff_cons_zero, mul_zero, zero_add]
    | succ k => simp only [divLinear, coeff_padd, coeff_pmul_linear_succ, coeff_nil, coeff_cons_succ, mul_zero, add_zero]
  | c :: d :: ds => by
    have ih := divLinear_peq a (d :: ds)
    let qr := divLinear a (d :: ds)
    intro n
    cases n with
    | zero =>
      simp only [divLinear, coeff_cons_zero, coeff_padd, coeff_pmul_linear_zero]
      change c = add (mul (neg a) qr.2) (add c (mul a qr.2))
      rw [add_comm c (mul a qr.2), ← add_assoc, ← right_distrib, add_left_neg, zero_mul, zero_add]
    | succ k =>
      have ihk := ih k
      simp only [divLinear, coeff_cons_succ, coeff_padd, coeff_pmul_linear_succ]
      change coeff (d :: ds) k = add (add (mul (neg a) (coeff qr.1 k)) (coeff (qr.2 :: qr.1) k)) zero
      rw [add_zero, ihk, coeff_padd]
      cases k with
      | zero =>
        rw [coeff_pmul_linear_zero]
        rfl
      | succ m =>
        rw [coeff_pmul_linear_succ]
        simp only [coeff_cons_succ, coeff_nil, add_zero]
        rfl

private theorem peq_zero_of_roots : ∀ (l : List F) (p : List F),
    l.Nodup → p.length ≤ l.length → (∀ a ∈ l, peval p a = zero) → PEq p []
  | [], p, _, hlen, _ => by
    cases p with
    | nil => exact PEq.refl []
    | cons _ _ => simp at hlen
  | a :: rest, p, hnd, hlen, hroots => by
    obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
    have ha0 : peval p a = zero := hroots a List.mem_cons_self
    have hdiv := divLinear_peq a p
    have hr0 : (divLinear a p).2 = zero := (divLinear_snd a p).trans ha0
    have hmul : PEq p (pmul [neg a, one] (divLinear a p).1) := by
      intro n
      have hn := hdiv n
      rw [hr0, coeff_padd] at hn
      cases n with
      | zero => simpa [add_zero] using hn
      | succ k => simpa [coeff_nil, add_zero] using hn
    have hq_roots : ∀ b ∈ rest, peval (divLinear a p).1 b = zero := by
      intro b hb
      have hba : b ≠ a := fun heq => hanot (heq ▸ hb)
      have hsub_ne : sub b a ≠ zero := fun hz => hba (eq_of_sub_eq_zero hz)
      have hpb : peval p b = zero := hroots b (List.mem_cons_of_mem a hb)
      rw [peval_congr b hmul, peval_pmul] at hpb
      have hlin : peval [neg a, one] b = sub b a := by
        simp only [peval, mul_zero, add_zero, mul_one, add_comm (neg a) b, ← sub_eq_add_neg]
      rw [hlin] at hpb
      rcases LawfulIntegralDomain.mul_eq_zero _ _ hpb with h1 | h2
      · exact absurd h1 hsub_ne
      · exact h2
    have hq_len : (divLinear a p).1.length ≤ rest.length := by
      have h1 := divLinear_length_le a p
      simp only [List.length_cons] at hlen
      omega
    have hq0 : PEq (divLinear a p).1 [] := peq_zero_of_roots rest (divLinear a p).1 hnd' hq_len hq_roots
    intro n
    rw [hmul n]
    cases n with
    | zero => rw [coeff_pmul_linear_zero, hq0 0, coeff_nil, mul_zero]
    | succ k => rw [coeff_pmul_linear_succ, hq0 (k + 1), hq0 k, coeff_nil, coeff_nil, mul_zero, zero_add]

/-- Uniqueness of degree-`< n` Lagrange interpolation: any list `p` of length `≤ n` matching `v`
    on all `n` distinct nodes `pts` has the exact same coefficients as `interpPoly pts v`. -/
theorem peq_interpPoly_of_peval {n : Nat} (pts : Fin n → F)
    (hinj : ∀ j k : Fin n, pts j = pts k → j = k)
    (v : Fin n → F) (p : List F) (hlen : p.length ≤ n)
    (hval : ∀ k : Fin n, peval p (pts k) = v k) :
    PEq (interpPoly pts v) p := by
  let d := padd (interpPoly pts v) (pneg p)
  have hd_len : d.length ≤ ((List.finRange n).map pts).length := by
    rw [List.length_map, List.length_finRange, length_padd, length_pneg]
    exact Nat.max_le.mpr ⟨length_interpPoly_le pts v, hlen⟩
  have hnd : ((List.finRange n).map pts).Nodup := by
    have hmap : ∀ (xs : List (Fin n)), xs.Nodup → (xs.map pts).Nodup := by
      intro xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons x rest ih =>
        intro hxs
        obtain ⟨hx, hr⟩ := List.nodup_cons.mp hxs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hr⟩
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        exact hx (hinj y x hyx ▸ hy)
    exact hmap (List.finRange n) (List.nodup_finRange n)
  have hroots : ∀ a ∈ (List.finRange n).map pts, peval d a = zero := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    have hpneg : peval (pneg p) (pts k) = neg (peval p (pts k)) := by
      clear hd_len hnd hval hlen d
      induction p with
      | nil => exact (neg_zero F).symm
      | cons c cs ih =>
        simp only [pneg, peval, ih]
        rw [mul_comm (pts k) (neg (peval cs (pts k))), neg_mul, mul_comm (peval cs (pts k)) (pts k), ← neg_add]
    show peval (padd (interpPoly pts v) (pneg p)) (pts k) = zero
    rw [peval_padd, peval_interpPoly pts hinj v k, hpneg, hval k, add_right_neg]
  have hd0 : PEq d [] := peq_zero_of_roots ((List.finRange n).map pts) d hnd hd_len hroots
  intro idx
  have hidx := hd0 idx
  rw [coeff_padd, coeff_pneg, coeff_nil] at hidx
  have hsub : sub (coeff (interpPoly pts v) idx) (coeff p idx) = zero := by
    rw [sub_eq_add_neg]; exact hidx
  exact eq_of_sub_eq_zero hsub

private def phiLag (m : Modulus F) {n : Nat} (pts : Fin n → F)
    (hn : n ≤ m.low.length) (v : Fin n → F) : K m :=
  ⟨padZero m.low.length (interpPoly pts v),
   length_padZero m.low.length _ (Nat.le_trans (length_interpPoly_le pts v) hn)⟩

/-- **General Lagrange Interpolation RMFE (`lagrangeRmfe`)**:
    Over ANY `LawfulField F`, ANY monic modulus `m : Modulus F`, and ANY `n` distinct points
    `pts : Fin n → F` satisfying `2 * n - 1 ≤ deg(m)` (`n ≤ deg(m)`), degree-`< n` Lagrange
    interpolation yields a lawful `(n, K m)_F`-RMFE with zero wrap-around modulo `m`. -/
def lagrangeRmfe (m : Modulus F) {n : Nat} (pts : Fin n → F)
    (hinj : ∀ j k : Fin n, pts j = pts k → j = k)
    (hdeg : 2 * n - 1 ≤ m.low.length) :
    Rmfe F (K m) (constHom m) n :=
  have hn : n ≤ m.low.length := by have := m.pos; omega
  { phi := phiLag m pts hn
    psi := fun z k => peval z.1 (pts k)
    phi_zero := by
      apply K.ext
      apply eq_of_peq_of_length_eq
        (by rw [phiLag, length_padZero, K.zero_val, List.length_replicate]
            exact Nat.le_trans (length_interpPoly_le pts _) hn)
      intro idx
      rw [phiLag, peq_padZero m.low.length _ idx, peq_interpPoly_zero pts idx,
          K.zero_val, coeff_replicate_zero, coeff_nil]
    phi_add := fun v w => by
      apply K.ext
      apply eq_of_peq_of_length_eq
      · rw [phiLag, length_padZero _ _ (Nat.le_trans (length_interpPoly_le pts _) hn),
            K.add_val, length_padd, (phiLag m pts hn v).2, (phiLag m pts hn w).2, Nat.max_self]
      · intro idx
        rw [phiLag, peq_padZero, peq_interpPoly_add, K.add_val, coeff_padd, coeff_padd,
            phiLag, phiLag, peq_padZero, peq_padZero]
    phi_smul := fun c v => by
      apply K.ext
      change (phiLag m pts hn (fun j => mul c (v j))).1 = (mul (red m (Pol.C c)) (phiLag m pts hn v)).1
      rw [K.C_mul]
      apply eq_of_peq_of_length_eq
      · rw [phiLag, length_padZero _ _ (Nat.le_trans (length_interpPoly_le pts _) hn),
            K.smul, length_psmul, (phiLag m pts hn v).2]
      · intro idx
        rw [phiLag, peq_padZero, peq_interpPoly_smul, K.smul, coeff_psmul, coeff_psmul,
            phiLag, peq_padZero]
    psi_zero := by
      funext k
      exact peval_replicate_zero m.low.length (pts k)
    psi_add := fun x y => by
      funext k
      exact peval_padd x.1 y.1 (pts k)
    psi_smul := fun c x => by
      funext k
      change peval (mul (red m (Pol.C c)) x).1 (pts k) = mul c (peval x.1 (pts k))
      rw [K.C_mul]
      exact peval_psmul c x.1 (pts k)
    mul_hom := fun v w => by
      funext k
      have hpeq : PEq (pmul (padZero m.low.length (interpPoly pts v))
                            (padZero m.low.length (interpPoly pts w)))
                      (pmul (interpPoly pts v) (interpPoly pts w)) :=
        (PEq.pmul_left _ (peq_padZero m.low.length _)).trans
          (PEq.pmul_right _ (peq_padZero m.low.length _))
      have hmod : modg m.low (pmul (padZero m.low.length (interpPoly pts v))
                                   (padZero m.low.length (interpPoly pts w))) =
                  modg m.low (pmul (interpPoly pts v) (interpPoly pts w)) :=
        modg_congr m hpeq
      have hlen : (pmul (interpPoly pts v) (interpPoly pts w)).length ≤ m.low.length := by
        cases n with
        | zero => exact Fin.elim0 k
        | succ n' =>
          exact Nat.le_trans
            (length_pmul_le (interpPoly pts v) (interpPoly pts w) (n' + 1) (n' + 1)
              (length_interpPoly_le pts v) (length_interpPoly_le pts w) (Nat.succ_pos n'))
            (by omega)
      show peval (modg m.low (pmul (padZero m.low.length (interpPoly pts v))
                                   (padZero m.low.length (interpPoly pts w)))) (pts k) =
           mul (v k) (w k)
      rw [hmod, peval_modg_of_length_le m _ hlen, peval_pmul,
          peval_interpPoly pts hinj v k, peval_interpPoly pts hinj w k] }

end LagrangeRmfe

/-! ## 5. Instantiating `(32, 64)_{F2_5}` & Concatenating to `(96, 320)_2` -/

/-- Lift `X^64 + X^4 + X^3 + X + 1` (`m64.low`) from `GF2` to `F2_5`. -/
def m64LowF2_5 : List F2_5 := GF64.low64.map (constHom m5).toFun

theorem length_m64LowF2_5 : m64LowF2_5.length = 64 := by
  rw [m64LowF2_5, List.length_map, GF64.low64, GF64.length_toVec]

/-- The monic degree-64 modulus `X^64 + X^4 + X^3 + X + 1` over `F2_5`. -/
def m64_F2_5 : Modulus F2_5 := ⟨m64LowF2_5, by rw [length_m64LowF2_5]; decide⟩

/-- Little-endian 5-bit interpolation nodes `alpha_j` (`j ∈ 0..31`) in `F2_5`:
`pts32 j = b_0 + b_1 Y + b_2 Y^2 + b_3 Y^3 + b_4 Y^4` where `b_d = (j.val >> d) & 1`
(so `j = 1 ↦ 1 = 0x01`, matching `rmfe.rs` bit-for-bit). -/
def pts32 (j : Fin 32) : F2_5 :=
  F2_5.ofBits
    (decide (j.val % 2 = 1))
    (decide ((j.val / 2) % 2 = 1))
    (decide ((j.val / 4) % 2 = 1))
    (decide ((j.val / 8) % 2 = 1))
    (decide ((j.val / 16) % 2 = 1))

/-- Reconstruct the little-endian 5-bit integer in `0..31` from an element of `F2_5`. -/
def toLittleEndian5 (x : F2_5) : Nat :=
  (if F2_5.bit x 0 then 1 else 0) +
  2 * (if F2_5.bit x 1 then 1 else 0) +
  4 * (if F2_5.bit x 2 then 1 else 0) +
  8 * (if F2_5.bit x 3 then 1 else 0) +
  16 * (if F2_5.bit x 4 then 1 else 0)

private theorem bit_reconstruct_5 (n : Nat) (hn : n < 32) :
    (if decide (n % 2 = 1) then 1 else 0) +
    2 * (if decide ((n / 2) % 2 = 1) then 1 else 0) +
    4 * (if decide ((n / 4) % 2 = 1) then 1 else 0) +
    8 * (if decide ((n / 8) % 2 = 1) then 1 else 0) +
    16 * (if decide ((n / 16) % 2 = 1) then 1 else 0) = n := by
  have h0 : (if decide (n % 2 = 1) then 1 else 0) = n % 2 := by
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  have h1 : (if decide ((n / 2) % 2 = 1) then 1 else 0) = (n / 2) % 2 := by
    by_cases h : (n / 2) % 2 = 1 <;> simp [h] <;> omega
  have h2 : (if decide ((n / 4) % 2 = 1) then 1 else 0) = (n / 4) % 2 := by
    by_cases h : (n / 4) % 2 = 1 <;> simp [h] <;> omega
  have h3 : (if decide ((n / 8) % 2 = 1) then 1 else 0) = (n / 8) % 2 := by
    by_cases h : (n / 8) % 2 = 1 <;> simp [h] <;> omega
  have h4 : (if decide ((n / 16) % 2 = 1) then 1 else 0) = (n / 16) % 2 := by
    by_cases h : (n / 16) % 2 = 1 <;> simp [h] <;> omega
  rw [h0, h1, h2, h3, h4]
  omega

theorem toLittleEndian5_pts32 (j : Fin 32) : toLittleEndian5 (pts32 j) = j.val :=
  bit_reconstruct_5 j.val j.isLt

theorem pts32_one_eq_one : pts32 ⟨1, by decide⟩ = (one : F2_5) := by decide

theorem pts32_injective (j k : Fin 32) (h : pts32 j = pts32 k) : j = k := by
  apply Fin.ext
  rw [← toLittleEndian5_pts32 j, ← toLittleEndian5_pts32 k, h]

/-- Concrete `(32, 64)_{F2_5}` Lagrange interpolation RMFE (`n₂ = 32 = |F2_5|`, `2*32 - 1 = 63 ≤ 64`). -/
def rmfe_32_64_F2_5 : Rmfe F2_5 (K m64_F2_5) (constHom m64_F2_5) 32 :=
  lagrangeRmfe m64_F2_5 pts32 pts32_injective (by rw [m64_F2_5, length_m64LowF2_5]; decide)

/-- Concatenated `(96, 320)_2`-RMFE into `K m64_F2_5 = F2_5[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
def rmfe_96_320_quot :
    Rmfe GF2 (K m64_F2_5) ((constHom m64_F2_5).comp (constHom m5)) 96 :=
  Rmfe.concat rmfe_3_5 rmfe_32_64_F2_5

/-! ## 6. Verified Ring Isomorphism `K m64_F2_5 ≃+* BinExt320` & Native `BinExt320` RMFE -/

section UniversalEval

variable {F S : Type} [LawfulCommRing F] [LawfulCommRing S]

/-- Evaluate a coefficient list over `F` in `S` via a base ring hom `f : F →+* S` at `α : S`. -/
def evalList (f : RingHom F S) (α : S) : List F → S
  | [] => zero
  | c :: cs => add (f.toFun c) (mul α (evalList f α cs))

theorem evalList_padd (f : RingHom F S) (α : S) : ∀ p q : List F,
    evalList f α (padd p q) = add (evalList f α p) (evalList f α q)
  | [], q => by simp [padd, evalList, zero_add]
  | a :: p, [] => by simp [padd, evalList, add_zero]
  | a :: p, b :: q => by
    simp only [padd, evalList, f.map_add, evalList_padd f α p q, left_distrib]
    rw [← add_assoc, add_assoc (f.toFun a) (f.toFun b),
        add_comm (f.toFun b) (mul α (evalList f α p)), ← add_assoc, add_assoc]

theorem evalList_psmul (f : RingHom F S) (α : S) (c : F) : ∀ p : List F,
    evalList f α (psmul c p) = mul (f.toFun c) (evalList f α p)
  | [] => by simp [psmul, evalList, mul_zero]
  | a :: p => by
    simp only [psmul, evalList, f.map_mul, evalList_psmul f α c p, left_distrib]
    rw [mul_left_comm' α (f.toFun c) (evalList f α p)]

theorem evalList_pmul (f : RingHom F S) (α : S) : ∀ p q : List F,
    evalList f α (pmul p q) = mul (evalList f α p) (evalList f α q)
  | [], q => by simp [pmul, evalList, zero_mul]
  | a :: p, q => by
    simp only [pmul, evalList_padd, evalList_psmul, evalList, f.map_zero, zero_add,
      evalList_pmul f α p q, right_distrib, mul_assoc]

theorem evalList_eq_zero_of_all_zero (f : RingHom F S) (α : S) : ∀ p : List F,
    (∀ n, coeff p n = zero) → evalList f α p = zero
  | [], _ => rfl
  | a :: p, h => by
    have ha : a = zero := h 0
    have hp : ∀ n, coeff p n = zero := fun n => h (n + 1)
    simp only [evalList, ha, f.map_zero, evalList_eq_zero_of_all_zero f α p hp, mul_zero, add_zero]

theorem evalList_congr (f : RingHom F S) (α : S) : ∀ p q : List F,
    PEq p q → evalList f α p = evalList f α q
  | [], q, h => (evalList_eq_zero_of_all_zero f α q (fun n => (h n).symm)).symm
  | p, [], h => evalList_eq_zero_of_all_zero f α p h
  | a :: p, b :: q, h => by
    have hab : a = b := h 0
    have hpq : PEq p q := fun n => h (n + 1)
    simp only [evalList, hab, evalList_congr f α p q hpq]

theorem evalList_modg (f : RingHom F S) (m : Modulus F) (α : S)
    (hroot : evalList f α m.full = zero) (p : List F) :
    evalList f α (modg m.low p) = evalList f α p := by
  have hdiv : PEq p (padd (pmul m.full (quotg m.low p)) (modg m.low p)) :=
    Pol.exact (div_mod m p)
  rw [evalList_congr f α _ _ hdiv, evalList_padd, evalList_pmul, hroot, zero_mul, zero_add]

/-- Universal property of `K m = F[X]/(m)`: any `f : F →+* S` and root `α` of `m` define a ring
    homomorphism `K m →+* S`. -/
def evalHom (f : RingHom F S) (m : Modulus F) (α : S)
    (hroot : evalList f α m.full = zero) : RingHom (K m) S where
  toFun x := evalList f α x.1
  map_zero := by
    rw [K.zero_val]
    exact evalList_eq_zero_of_all_zero f α _ (coeff_replicate_zero _)
  map_one := by
    rw [K.one_val, evalList_modg f m α hroot]
    simp [evalList, f.map_one, mul_zero, add_zero]
  map_add x y := by rw [K.add_val, evalList_padd]
  map_mul x y := by rw [K.mul_val, evalList_modg f m α hroot, evalList_pmul]

theorem evalHom_const (f : RingHom F S) (m : Modulus F) (α : S)
    (hroot : evalList f α m.full = zero) (c : F) :
    (evalHom f m α hroot).toFun (constHom m |>.toFun c) = f.toFun c := by
  show evalList f α (modg m.low [c]) = f.toFun c
  rw [evalList_modg f m α hroot]
  simp [evalList, mul_zero, add_zero]

theorem evalHom_X (f : RingHom F S) (m : Modulus F) (α : S)
    (hroot : evalList f α m.full = zero) :
    (evalHom f m α hroot).toFun (K.X m) = α := by
  show evalList f α (modg m.low [zero, one]) = α
  rw [evalList_modg f m α hroot]
  simp [evalList, f.map_zero, f.map_one, zero_add, mul_zero, add_zero, mul_one]

/-- Uniqueness of ring homomorphisms out of `K m`: two homomorphisms that agree on constants
    `constHom m` and on `K.X m` agree on all of `K m`. -/
theorem ringHom_K_ext {m : Modulus F} (g1 g2 : RingHom (K m) S)
    (hc : ∀ c : F, g1.toFun ((constHom m).toFun c) = g2.toFun ((constHom m).toFun c))
    (hx : g1.toFun (K.X m) = g2.toFun (K.X m)) :
    ∀ x : K m, g1.toFun x = g2.toFun x := by
  intro x
  rw [← red_mk_val m x]
  induction x.1 with
  | nil =>
    show g1.toFun (red m zero) = g2.toFun (red m zero)
    rw [red_zero, g1.map_zero, g2.map_zero]
  | cons a rest ih =>
    rw [Pol.mk_cons, red_add, red_mul, g1.map_add, g2.map_add, g1.map_mul, g2.map_mul]
    rw [show red m (Pol.C a) = (constHom m).toFun a from rfl, hc a,
        show red m Pol.X = K.X m from rfl, hx, ih]

end UniversalEval

/-- `GF2 →+* GF2_64` (`false ↦ 0`, `true ↦ 1`). -/
def gf2ToGF64 : RingHom GF2 GF2_64 where
  toFun b := if GF2.toBool b then one else zero
  map_zero := rfl
  map_one := rfl
  map_add x y := by cases x <;> cases y <;> decide
  map_mul x y := by cases x <;> cases y <;> decide

/-- `GF2 →+* BinExt320` (`false ↦ 0`, `true ↦ 1`). -/
def gf2ToBinExt : RingHom GF2 BinExt320 := (constHom mExt).comp gf2ToGF64

/-- `GF2_64.toK` packaged as a `RingHom GF2_64 (K GF64.m64)`. -/
def gf64ToK64 : RingHom GF2_64 (K GF64.m64) where
  toFun := GF2_64.toK
  map_zero := GF2_64.toK_zero
  map_one := GF2_64.toK_one
  map_add := GF2_64.toK_add
  map_mul := GF2_64.toK_mul

/-- `F2_5 →+* BinExt320` sending `Y ↦ BinExt320.Y` (constant-in-`X` subfield of `BinExt320`). -/
theorem evalList_m5_binExt : evalList gf2ToBinExt BinExt320.Y m5.full = (zero : BinExt320) := by
  decide +kernel

def f2_5ToBinExt : RingHom F2_5 BinExt320 :=
  evalHom gf2ToBinExt m5 BinExt320.Y evalList_m5_binExt

/-- The indeterminate `X` embedded inside `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)`. -/
def binExtX : BinExt320 := (constHom mExt).toFun GF2_64.X

private def f2_5ToBinExtFast (c : F2_5) : BinExt320 :=
  BinExt320.ofWords
    (if F2_5.bit c 0 then 1 else 0)
    (if F2_5.bit c 1 then 1 else 0)
    (if F2_5.bit c 2 then 1 else 0)
    (if F2_5.bit c 3 then 1 else 0)
    (if F2_5.bit c 4 then 1 else 0)

private theorem f2_5ToBinExt_eq_fast : ∀ c : F2_5, f2_5ToBinExt.toFun c = f2_5ToBinExtFast c := by
  have hall : ∀ c ∈ F2_5.elems, f2_5ToBinExt.toFun c = f2_5ToBinExtFast c := by decide +kernel
  exact fun c => hall c (F2_5.mem_elems c)

/-- Linear-time `O(|p|)` evaluation of `evalList f2_5ToBinExt binExtX p` using `K.smul mExt GF2_64.X`
    instead of `K.mul` (`pmul`), eliminating the `5^|p|` call-by-name WHNF thunk blowup in `decide +kernel`. -/
private def evalBinExtXFast : List F2_5 → BinExt320
  | [] => zero
  | c :: cs => add (f2_5ToBinExtFast c) (K.smul mExt GF2_64.X (evalBinExtXFast cs))

private theorem evalList_binExtX_eq_fast : ∀ p : List F2_5,
    evalList f2_5ToBinExt binExtX p = evalBinExtXFast p
  | [] => rfl
  | c :: cs => by
    simp only [evalList, evalBinExtXFast, evalList_binExtX_eq_fast cs, f2_5ToBinExt_eq_fast c]
    congr 1
    exact K.C_mul mExt GF2_64.X (evalBinExtXFast cs)

theorem evalList_m64F2_5_binExt :
    evalList f2_5ToBinExt binExtX m64_F2_5.full = (zero : BinExt320) := by
  rw [evalList_binExtX_eq_fast]
  decide +kernel

/-- Forward ring homomorphism `K m64_F2_5 →+* BinExt320`. -/
def k64F2_5ToBinExt : RingHom (K m64_F2_5) BinExt320 :=
  evalHom f2_5ToBinExt m64_F2_5 binExtX evalList_m64F2_5_binExt

/-- `GF2 →+* K m64_F2_5`. -/
def gf2ToK64F2_5 : RingHom GF2 (K m64_F2_5) :=
  (constHom m64_F2_5).comp (constHom m5)

theorem evalList_map_hom {F1 F2 S : Type} [LawfulCommRing F1] [LawfulCommRing F2] [LawfulCommRing S]
    (h : RingHom F1 F2) (f : RingHom F2 S) (α : S) : ∀ p : List F1,
    evalList f α (p.map h.toFun) = evalList (f.comp h) α p
  | [] => rfl
  | c :: cs => by simp [evalList, RingHom.comp, evalList_map_hom h f α cs]

theorem evalList_self_K {F : Type} [LawfulCommRing F] (m : Modulus F) : ∀ p : List F,
    evalList (constHom m) (K.X m) p = red m (Pol.mk p)
  | [] => by show (zero : K m) = red m zero; rw [red_zero]
  | c :: cs => by
    rw [evalList, evalList_self_K m cs, Pol.mk_cons, red_add, red_mul]; rfl

theorem evalList_m64_k64F2_5 :
    evalList gf2ToK64F2_5 (K.X m64_F2_5) GF64.m64.full = (zero : K m64_F2_5) := by
  have hfull : GF64.m64.full.map (constHom m5).toFun = m64_F2_5.full := by
    simp only [Modulus.full, List.map_append, List.map_cons, List.map_nil, (constHom m5).map_one]
    rfl
  rw [gf2ToK64F2_5, ← evalList_map_hom (constHom m5) (constHom m64_F2_5) (K.X m64_F2_5) GF64.m64.full,
      hfull, evalList_self_K m64_F2_5 m64_F2_5.full, red_full]

/-- `K GF64.m64 →+* K m64_F2_5` lifting `GF2`-polynomials mod `m64` into `F2_5`-polynomials mod `m64`. -/
def k64ToK64F2_5 : RingHom (K GF64.m64) (K m64_F2_5) :=
  evalHom gf2ToK64F2_5 GF64.m64 (K.X m64_F2_5) evalList_m64_k64F2_5

/-- `GF2_64 →+* K m64_F2_5` via `GF2_64.toK`. -/
def gf64ToK64F2_5 : RingHom GF2_64 (K m64_F2_5) := k64ToK64F2_5.comp gf64ToK64

/-- The indeterminate `Y` embedded inside `K m64_F2_5` as the constant `F2_5.Y`. -/
def k64F2_5Y : K m64_F2_5 := (constHom m64_F2_5).toFun F2_5.Y

theorem evalList_mExt_k64F2_5 :
    evalList gf64ToK64F2_5 k64F2_5Y mExt.full = (zero : K m64_F2_5) := by
  have h0 : gf64ToK64F2_5.toFun zero = zero := gf64ToK64F2_5.map_zero
  have h1 : gf64ToK64F2_5.toFun one = one := gf64ToK64F2_5.map_one
  have hm5 : evalList (constHom m5) (K.X m5) m5.full = (zero : F2_5) := by
    rw [evalList_self_K m5 m5.full, red_full]
  have hcomp : ∀ p : List GF2,
      evalList gf2ToK64F2_5 k64F2_5Y p =
        (constHom m64_F2_5).toFun (evalList (constHom m5) (K.X m5) p) := by
    intro p
    induction p with
    | nil => exact (constHom m64_F2_5).map_zero.symm
    | cons c cs ih =>
      simp only [evalList, ih, (constHom m64_F2_5).map_add, (constHom m64_F2_5).map_mul]
      rfl
  have hmap : evalList gf2ToK64F2_5 k64F2_5Y m5.full = (zero : K m64_F2_5) := by
    rw [hcomp, hm5, (constHom m64_F2_5).map_zero]
  have h0' : gf2ToK64F2_5.toFun (false : GF2) = zero := gf2ToK64F2_5.map_zero
  have h1' : gf2ToK64F2_5.toFun (true : GF2) = one := gf2ToK64F2_5.map_one
  change add (gf64ToK64F2_5.toFun one) (mul k64F2_5Y (add (gf64ToK64F2_5.toFun zero)
    (mul k64F2_5Y (add (gf64ToK64F2_5.toFun one) (mul k64F2_5Y (add (gf64ToK64F2_5.toFun zero)
    (mul k64F2_5Y (add (gf64ToK64F2_5.toFun zero) (mul k64F2_5Y (add (gf64ToK64F2_5.toFun one)
    (mul k64F2_5Y zero))))))))))) = zero
  change add (gf2ToK64F2_5.toFun (true : GF2)) (mul k64F2_5Y (add (gf2ToK64F2_5.toFun (false : GF2))
    (mul k64F2_5Y (add (gf2ToK64F2_5.toFun (true : GF2)) (mul k64F2_5Y (add (gf2ToK64F2_5.toFun (false : GF2))
    (mul k64F2_5Y (add (gf2ToK64F2_5.toFun (false : GF2)) (mul k64F2_5Y (add (gf2ToK64F2_5.toFun (true : GF2))
    (mul k64F2_5Y zero))))))))))) = zero at hmap
  rw [h0, h1]; rw [h0', h1'] at hmap; exact hmap

/-- Backward ring homomorphism `BinExt320 →+* K m64_F2_5`. -/
def binExtToK64F2_5 : RingHom BinExt320 (K m64_F2_5) :=
  evalHom gf64ToK64F2_5 mExt k64F2_5Y evalList_mExt_k64F2_5

theorem f2_5ToBinExt_X : f2_5ToBinExt.toFun (K.X m5) = BinExt320.Y :=
  evalHom_X gf2ToBinExt m5 BinExt320.Y evalList_m5_binExt

theorem k64F2_5ToBinExt_const (c : F2_5) :
    k64F2_5ToBinExt.toFun ((constHom m64_F2_5).toFun c) = f2_5ToBinExt.toFun c :=
  evalHom_const f2_5ToBinExt m64_F2_5 binExtX evalList_m64F2_5_binExt c

theorem k64F2_5ToBinExt_X : k64F2_5ToBinExt.toFun (K.X m64_F2_5) = binExtX :=
  evalHom_X f2_5ToBinExt m64_F2_5 binExtX evalList_m64F2_5_binExt

theorem k64ToK64F2_5_X : k64ToK64F2_5.toFun (K.X GF64.m64) = K.X m64_F2_5 :=
  evalHom_X gf2ToK64F2_5 GF64.m64 (K.X m64_F2_5) evalList_m64_k64F2_5

theorem binExtToK64F2_5_const (a : GF2_64) :
    binExtToK64F2_5.toFun ((constHom mExt).toFun a) = gf64ToK64F2_5.toFun a :=
  evalHom_const gf64ToK64F2_5 mExt k64F2_5Y evalList_mExt_k64F2_5 a

theorem binExtToK64F2_5_X : binExtToK64F2_5.toFun (K.X mExt) = k64F2_5Y :=
  evalHom_X gf64ToK64F2_5 mExt k64F2_5Y evalList_mExt_k64F2_5

private theorem k64F2_5ToBinExt_left_inv_const (c : F2_5) :
    ((binExtToK64F2_5.comp k64F2_5ToBinExt).comp (constHom m64_F2_5)).toFun c =
    (constHom m64_F2_5).toFun c := by
  refine ringHom_K_ext
    ((binExtToK64F2_5.comp k64F2_5ToBinExt).comp (constHom m64_F2_5))
    (constHom m64_F2_5) ?_ ?_ c
  · intro b
    cases (b : Bool)
    · dsimp only [RingHom.comp]
      change binExtToK64F2_5.toFun (k64F2_5ToBinExt.toFun ((constHom m64_F2_5).toFun ((constHom m5).toFun zero))) =
             (constHom m64_F2_5).toFun ((constHom m5).toFun zero)
      rw [(constHom m5).map_zero, (constHom m64_F2_5).map_zero,
          k64F2_5ToBinExt.map_zero, binExtToK64F2_5.map_zero]
    · dsimp only [RingHom.comp]
      change binExtToK64F2_5.toFun (k64F2_5ToBinExt.toFun ((constHom m64_F2_5).toFun ((constHom m5).toFun one))) =
             (constHom m64_F2_5).toFun ((constHom m5).toFun one)
      rw [(constHom m5).map_one, (constHom m64_F2_5).map_one,
          k64F2_5ToBinExt.map_one, binExtToK64F2_5.map_one]
  · dsimp only [RingHom.comp]
    rw [k64F2_5ToBinExt_const, f2_5ToBinExt_X]
    exact binExtToK64F2_5_X

theorem k64F2_5ToBinExt_left_inv (x : K m64_F2_5) :
    binExtToK64F2_5.toFun (k64F2_5ToBinExt.toFun x) = x := by
  refine ringHom_K_ext (binExtToK64F2_5.comp k64F2_5ToBinExt) (RingHom.id (K m64_F2_5)) ?_ ?_ x
  · exact k64F2_5ToBinExt_left_inv_const
  · dsimp only [RingHom.comp, RingHom.id]
    rw [k64F2_5ToBinExt_X]
    change binExtToK64F2_5.toFun ((constHom mExt).toFun GF2_64.X) = K.X m64_F2_5
    rw [binExtToK64F2_5_const]
    change k64ToK64F2_5.toFun (GF2_64.toK GF2_64.X) = K.X m64_F2_5
    rw [GF2_64.toK_X, k64ToK64F2_5_X]

private theorem evalList_m64_gf64 :
    evalList gf2ToGF64 GF2_64.X GF64.m64.full = (zero : GF2_64) := by decide +kernel

private def k64ToGF64 : RingHom (K GF64.m64) GF2_64 :=
  evalHom gf2ToGF64 GF64.m64 GF2_64.X evalList_m64_gf64

private theorem k64ToGF64_X : k64ToGF64.toFun (K.X GF64.m64) = GF2_64.X :=
  evalHom_X gf2ToGF64 GF64.m64 GF2_64.X evalList_m64_gf64

private theorem k64ToGF64_toK (u : GF2_64) : k64ToGF64.toFun (GF2_64.toK u) = u := by
  apply GF2_64.toK_inj
  refine ringHom_K_ext (gf64ToK64.comp k64ToGF64) (RingHom.id (K GF64.m64)) ?_ ?_ (GF2_64.toK u)
  · intro b
    cases (b : Bool)
    · dsimp only [RingHom.comp, RingHom.id]
      change gf64ToK64.toFun (k64ToGF64.toFun ((constHom GF64.m64).toFun zero)) =
             (constHom GF64.m64).toFun zero
      rw [(constHom GF64.m64).map_zero, k64ToGF64.map_zero, gf64ToK64.map_zero]
    · dsimp only [RingHom.comp, RingHom.id]
      change gf64ToK64.toFun (k64ToGF64.toFun ((constHom GF64.m64).toFun one)) =
             (constHom GF64.m64).toFun one
      rw [(constHom GF64.m64).map_one, k64ToGF64.map_one, gf64ToK64.map_one]
  · dsimp only [RingHom.comp, RingHom.id]
    rw [k64ToGF64_X]
    exact GF2_64.toK_X

private theorem k64F2_5ToBinExt_comp_k64 (y : K GF64.m64) :
    (k64F2_5ToBinExt.comp k64ToK64F2_5).toFun y = ((constHom mExt).comp k64ToGF64).toFun y := by
  refine ringHom_K_ext (k64F2_5ToBinExt.comp k64ToK64F2_5) ((constHom mExt).comp k64ToGF64) ?_ ?_ y
  · intro b
    cases (b : Bool)
    · dsimp only [RingHom.comp]
      change k64F2_5ToBinExt.toFun (k64ToK64F2_5.toFun ((constHom GF64.m64).toFun zero)) =
             (constHom mExt).toFun (k64ToGF64.toFun ((constHom GF64.m64).toFun zero))
      rw [(constHom GF64.m64).map_zero, k64ToK64F2_5.map_zero, k64F2_5ToBinExt.map_zero,
          k64ToGF64.map_zero, (constHom mExt).map_zero]
    · dsimp only [RingHom.comp]
      change k64F2_5ToBinExt.toFun (k64ToK64F2_5.toFun ((constHom GF64.m64).toFun one)) =
             (constHom mExt).toFun (k64ToGF64.toFun ((constHom GF64.m64).toFun one))
      rw [(constHom GF64.m64).map_one, k64ToK64F2_5.map_one, k64F2_5ToBinExt.map_one,
          k64ToGF64.map_one, (constHom mExt).map_one]
  · dsimp only [RingHom.comp]
    rw [k64ToK64F2_5_X, k64F2_5ToBinExt_X, k64ToGF64_X]
    rfl

theorem k64F2_5ToBinExt_right_inv (z : BinExt320) :
    k64F2_5ToBinExt.toFun (binExtToK64F2_5.toFun z) = z := by
  refine ringHom_K_ext (k64F2_5ToBinExt.comp binExtToK64F2_5) (RingHom.id BinExt320) ?_ ?_ z
  · intro a
    dsimp only [RingHom.comp, RingHom.id]
    rw [binExtToK64F2_5_const]
    have hc := k64F2_5ToBinExt_comp_k64 (GF2_64.toK a)
    dsimp only [RingHom.comp] at hc
    change k64F2_5ToBinExt.toFun (k64ToK64F2_5.toFun (GF2_64.toK a)) = (constHom mExt).toFun a
    rw [hc, k64ToGF64_toK a]
  · dsimp only [RingHom.comp, RingHom.id]
    rw [binExtToK64F2_5_X]
    change k64F2_5ToBinExt.toFun ((constHom m64_F2_5).toFun (K.X m5)) = K.X mExt
    rw [k64F2_5ToBinExt_const, f2_5ToBinExt_X]
    rfl

/-- Verified ring isomorphism `F2_5[X] / (X^64 + X^4 + X^3 + X + 1) ≃+* BinExt320`. -/
def k64F2_5EquivBinExt : RingEquiv (K m64_F2_5) BinExt320 where
  toHom := k64F2_5ToBinExt
  invHom := binExtToK64F2_5
  left_inv := k64F2_5ToBinExt_left_inv
  right_inv := k64F2_5ToBinExt_right_inv

/-- **Native `(96, 320)_2`-RMFE Directly Inside `BinExt320 = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`**:
    Concatenation of `(3, 5)_2` with `(32, 64)_{2^5}` transported along `k64F2_5EquivBinExt`. -/
def rmfe_96_320_binExt :
    Rmfe GF2 BinExt320 (k64F2_5ToBinExt.comp ((constHom m64_F2_5).comp (constHom m5))) 96 :=
  Rmfe.transport rmfe_96_320_quot k64F2_5EquivBinExt

/-- `phi_96_320 : (Fin 96 → Bool) → BinExt320`. -/
def phi_96_320 (a : Fin 96 → Bool) : BinExt320 :=
  rmfe_96_320_binExt.phi (fun k => GF2.ofBool (a k))

/-- `psi_96_320 : BinExt320 → (Fin 96 → Bool)`. -/
def psi_96_320 (z : BinExt320) : Fin 96 → Bool :=
  fun k => GF2.toBool (rmfe_96_320_binExt.psi z k)

theorem phi_96_320_zero : phi_96_320 (fun _ => false) = (zero : BinExt320) :=
  rmfe_96_320_binExt.phi_zero

theorem phi_96_320_add (a b : Fin 96 → Bool) :
    phi_96_320 (fun k => a k ^^ b k) = add (phi_96_320 a) (phi_96_320 b) :=
  rmfe_96_320_binExt.phi_add (fun k => GF2.ofBool (a k)) (fun k => GF2.ofBool (b k))

theorem psi_96_320_zero : psi_96_320 (zero : BinExt320) = fun _ => false :=
  rmfe_96_320_binExt.psi_zero

theorem psi_96_320_add (x y : BinExt320) :
    psi_96_320 (add x y) = fun k => psi_96_320 x k ^^ psi_96_320 y k :=
  rmfe_96_320_binExt.psi_add x y

/-- **Main `(96, 320)_2`-RMFE Homomorphism Theorem in `BinExt320`**:
    One single `BinExt320` field multiplication computes all `96` parallel boolean `AND`s! -/
theorem psi_96_320_mul_phi_96_320 (a b : Fin 96 → Bool) :
    psi_96_320 (mul (phi_96_320 a) (phi_96_320 b)) = fun k => a k && b k :=
  rmfe_96_320_binExt.mul_hom (fun k => GF2.ofBool (a k)) (fun k => GF2.ofBool (b k))

/-- Exact concatenation parameter accounting: `3 * 32 = 96`, `5 * 64 = 320`, `n₂ = 32 = |F2_5|`. -/
theorem rmfe_96_320_dimensions :
    3 * 32 = 96 ∧ 5 * 64 = 320 ∧ F2_5.elems.length = 32 ∧ m64_F2_5.low.length = 64 := by
  exact ⟨rfl, rfl, F2_5.length_elems, length_m64LowF2_5⟩

/-- Canonical basis indicator `e_idx : Fin 96 → Bool`. -/
def basisVec96 (idx : Nat) : Fin 96 → Bool :=
  fun k => decide (k.val = idx)

/-- Packed 96-bit boolean vector `(lo : BitVec 64, hi : BitVec 32)` matching `Rmfe96_320::encode96(lo, hi)`. -/
def packedBits96 (lo : BitVec 64) (hi : BitVec 32) : Fin 96 → Bool :=
  fun k => if k.val < 64 then lo.getLsbD k.val else hi.getLsbD (k.val - 64)

private theorem phi_96_320_eq_of_witness (a : Fin 96 → Bool) (p : List F2_5)
    (hlen : p.length ≤ 32)
    (hval : ∀ k : Fin 32, peval p (pts32 k) = phi_3_5 (fun r : Fin 3 => a ⟨k.val * 3 + r.val, by omega⟩)) :
    phi_96_320 a = evalBinExtXFast p := by
  unfold phi_96_320
  dsimp only [rmfe_96_320_binExt, Rmfe.transport, rmfe_96_320_quot, Rmfe.concat,
    rmfe_32_64_F2_5, lagrangeRmfe, k64F2_5EquivBinExt]
  change evalList f2_5ToBinExt binExtX
    (padZero m64_F2_5.low.length
      (interpPoly pts32 fun j =>
        rmfe_3_5.phi fun r => GF2.ofBool (a ⟨j.val * 3 + r.val, by omega⟩))) = evalBinExtXFast p
  rw [← evalList_binExtX_eq_fast]
  apply evalList_congr f2_5ToBinExt binExtX
  refine (peq_padZero m64_F2_5.low.length _).trans ?_
  exact peq_interpPoly_of_peval pts32 pts32_injective
    (fun j => phi_3_5 (fun r : Fin 3 => a ⟨j.val * 3 + r.val, by omega⟩)) p hlen hval

private def ofNat5 (x : Nat) : F2_5 :=
  F2_5.ofBits
    (decide (x % 2 = 1))
    (decide ((x / 2) % 2 = 1))
    (decide ((x / 4) % 2 = 1))
    (decide ((x / 8) % 2 = 1))
    (decide ((x / 16) % 2 = 1))

/-- The coefficients of `peval p t` with every product taken by `F2_5.mulL`. -/
private def pevalL : List F2_5 → F2_5 → List GF2
  | [], _ => (zero : F2_5).1
  | c :: cs, t => padd c.1 (F2_5.mulL t.1 (pevalL cs t))

private theorem peval_val (t : F2_5) : ∀ p : List F2_5, (peval p t).1 = pevalL p t
  | [] => rfl
  | c :: cs => by
    show (add c (mul t (peval cs t))).1 = padd c.1 (F2_5.mulL t.1 (pevalL cs t))
    rw [K.add_val, F2_5.mul_val_eq_mulL, peval_val t cs]

/-- The interpolation check of a known answer, evaluated on coefficient lists (`pevalL`). -/
private theorem phi_96_320_kat_check (a : Fin 96 → Bool) (p : List F2_5) (expected : BinExt320)
    (hlen : p.length ≤ 32)
    (hval : (List.finRange 32).all (fun k =>
      pevalL p (pts32 k) == (phi_3_5 (fun r : Fin 3 => a ⟨k.val * 3 + r.val, by omega⟩)).1) = true)
    (heval : evalBinExtXFast p = expected) :
    phi_96_320 a = expected := by
  have hall : ∀ k : Fin 32,
      peval p (pts32 k) =
        phi_3_5 (fun r : Fin 3 => a ⟨k.val * 3 + r.val, by omega⟩) := by
    intro k
    have hmem : k ∈ List.finRange 32 := List.mem_finRange k
    apply K.ext
    rw [peval_val]
    exact beq_iff_eq.mp (List.all_eq_true.mp hval k hmem)
  exact (phi_96_320_eq_of_witness a p hlen hall).trans heval

private def katPoly_e0 : List F2_5 :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1].map ofNat5
private def katPoly_e1 : List F2_5 :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2].map ofNat5
private def katPoly_e2 : List F2_5 :=
  [29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29].map ofNat5
private def katPoly_e3 : List F2_5 :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1].map ofNat5
private def katPoly_e4 : List F2_5 :=
  [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].map ofNat5
private def katPoly_e5 : List F2_5 :=
  [0, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29].map ofNat5
private def katPoly_e63 : List F2_5 :=
  [0, 26, 3, 11, 5, 29, 15, 2, 17, 6, 22, 10, 31, 30, 4, 7, 12, 9, 20, 27, 25, 8, 14, 24, 18, 13, 19, 23, 16, 28, 21, 1].map ofNat5
private def katPoly_e64 : List F2_5 :=
  [0, 17, 6, 22, 10, 31, 30, 4, 7, 12, 9, 20, 27, 25, 8, 14, 24, 18, 13, 19, 23, 16, 28, 21, 1, 26, 3, 11, 5, 29, 15, 2].map ofNat5
private def katPoly_e95 : List F2_5 :=
  [0, 18, 31, 1, 27, 2, 19, 4, 3, 8, 6, 16, 12, 5, 24, 10, 21, 20, 15, 13, 30, 26, 25, 17, 23, 7, 11, 14, 22, 28, 9, 29].map ofNat5
private def katPoly_packed : List F2_5 :=
  [31, 26, 19, 17, 12, 12, 19, 17, 25, 11, 9, 17, 9, 26, 18, 14, 2, 7, 12, 17, 28, 4, 8, 28, 16, 10, 27, 20, 6, 1, 26, 2].map ofNat5

private theorem kat_e0 : phi_96_320 (basisVec96 0) = BinExt320.ofWords 0x80000001 0x0 0x0 0x0 0x0 :=
  phi_96_320_kat_check _ katPoly_e0 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e1 : phi_96_320 (basisVec96 1) = BinExt320.ofWords 0x0 0x80000001 0x0 0x0 0x0 :=
  phi_96_320_kat_check _ katPoly_e1 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e2 : phi_96_320 (basisVec96 2) = BinExt320.ofWords 0x80000001 0x0 0x80000001 0x80000001 0x80000001 :=
  phi_96_320_kat_check _ katPoly_e2 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e3 : phi_96_320 (basisVec96 3) = BinExt320.ofWords 0xfffffffe 0x0 0x0 0x0 0x0 :=
  phi_96_320_kat_check _ katPoly_e3 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e4 : phi_96_320 (basisVec96 4) = BinExt320.ofWords 0x0 0xfffffffe 0x0 0x0 0x0 :=
  phi_96_320_kat_check _ katPoly_e4 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e5 : phi_96_320 (basisVec96 5) = BinExt320.ofWords 0xfffffffe 0x0 0xfffffffe 0xfffffffe 0xfffffffe :=
  phi_96_320_kat_check _ katPoly_e5 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e63 : phi_96_320 (basisVec96 63) =
    BinExt320.ofWords 0xce1a917c 0x0d48bece 0x6a45f670 0x22fb386a 0x7d9c3522 :=
  phi_96_320_kat_check _ katPoly_e63 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e64 : phi_96_320 (basisVec96 64) =
    BinExt320.ofWords 0x7d9c3522 0xce1a917c 0x70d48bec 0x6a45f670 0x22fb386a :=
  phi_96_320_kat_check _ katPoly_e64 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_e95 : phi_96_320 (basisVec96 95) =
    BinExt320.ofWords 0xc7cd215c 0x1f348576 0xbb1f3484 0xec7cd214 0xb1f34856 :=
  phi_96_320_kat_check _ katPoly_e95 _ (by decide) (by decide +kernel) (by decide +kernel)
private theorem kat_packed : phi_96_320 (packedBits96 0xdeadbeefcafebabe#64 0x12345678#32) =
    BinExt320.ofWords 0x240a1fcd 0xd603e247 0x18b68031 0x46d4b733 0x4d9869cf :=
  phi_96_320_kat_check _ katPoly_packed _ (by decide) (by decide +kernel) (by decide +kernel)

/-- **Cross-Language Rust ↔ Lean `Rmfe96_320` Known-Answer Parity Theorem (`rmfe_96_320_rust_lean_kat`).**
Locks little-endian node order (`pts32 1 = 0x01`, `pts32 19 = 0x13`), canonical basis images
`e_0..e_5`, `(lo, hi)` word-boundary lanes `e_63, e_64, e_95`, and full 96-lane packed
`(0xdeadbeefcafebabe, 0x12345678)` encoding across all 32 nodes bit-for-bit to `rmfe.rs`. -/
theorem rmfe_96_320_rust_lean_kat :
    pts32 ⟨0, by decide⟩ = F2_5.ofBits false false false false false ∧
    pts32 ⟨1, by decide⟩ = F2_5.ofBits true false false false false ∧
    pts32 ⟨19, by decide⟩ = F2_5.ofBits true true false false true ∧
    phi_96_320 (basisVec96 0) = BinExt320.ofWords 0x80000001 0x0 0x0 0x0 0x0 ∧
    phi_96_320 (basisVec96 1) = BinExt320.ofWords 0x0 0x80000001 0x0 0x0 0x0 ∧
    phi_96_320 (basisVec96 2) = BinExt320.ofWords 0x80000001 0x0 0x80000001 0x80000001 0x80000001 ∧
    phi_96_320 (basisVec96 3) = BinExt320.ofWords 0xfffffffe 0x0 0x0 0x0 0x0 ∧
    phi_96_320 (basisVec96 4) = BinExt320.ofWords 0x0 0xfffffffe 0x0 0x0 0x0 ∧
    phi_96_320 (basisVec96 5) = BinExt320.ofWords 0xfffffffe 0x0 0xfffffffe 0xfffffffe 0xfffffffe ∧
    phi_96_320 (basisVec96 63) =
      BinExt320.ofWords 0xce1a917c 0x0d48bece 0x6a45f670 0x22fb386a 0x7d9c3522 ∧
    phi_96_320 (basisVec96 64) =
      BinExt320.ofWords 0x7d9c3522 0xce1a917c 0x70d48bec 0x6a45f670 0x22fb386a ∧
    phi_96_320 (basisVec96 95) =
      BinExt320.ofWords 0xc7cd215c 0x1f348576 0xbb1f3484 0xec7cd214 0xb1f34856 ∧
    phi_96_320 (packedBits96 0xdeadbeefcafebabe#64 0x12345678#32) =
      BinExt320.ofWords 0x240a1fcd 0xd603e247 0x18b68031 0x46d4b733 0x4d9869cf :=
  ⟨by decide, by decide, by decide,
   kat_e0, kat_e1, kat_e2, kat_e3, kat_e4, kat_e5, kat_e63, kat_e64, kat_e95, kat_packed⟩

/-! ## 7. Falsifiers & `#assert_std_axioms` Verification -/

/-- Falsifier 1: `Y^2` lies outside `Im(phi_3_5)` and is rejected by `isValidEncoding_3_5`. -/
theorem falsifier_y2_outside_im_phi_3_5 :
    let y2 : F2_5 := F2_5.ofBits false false true false false
    isValidEncoding_3_5 y2 = false ∧ ¬ (∃ a : Fin 3 → Bool, phi_3_5 a = y2) := by
  constructor
  · decide
  · intro h
    have hv := (isValidEncoding_3_5_iff (F2_5.ofBits false false true false false)).mpr h
    have hf : isValidEncoding_3_5 (F2_5.ofBits false false true false false) = false := by decide
    rw [hf] at hv
    exact Bool.noConfusion hv

/-- Falsifier 2: `n₂ = 33` distinct interpolation points cannot exist in `F2_5` (`|F2_5| = 32`,
    pigeonhole barrier capping the outer Lagrange RMFE at `n₂ ≤ 32`). -/
theorem falsifier_33_nodes_impossible_in_f2_5 :
    ¬ (∃ pts : Fin 33 → F2_5, ∀ j k : Fin 33, pts j = pts k → j = k) := by
  rintro ⟨pts, hinj⟩
  let l := (List.finRange 33).map pts
  have hnd : l.Nodup := by
    have hmap : ∀ {α β : Type} {xs : List α} {f : α → β},
        xs.Nodup → (∀ a b, f a = f b → a = b) → (xs.map f).Nodup := by
      intro α β xs f hxs hf
      induction xs with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
        obtain ⟨ha, hr⟩ := List.nodup_cons.mp hxs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hr⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
        exact ha (hf _ _ hfb ▸ hb)
    exact hmap (List.nodup_finRange 33) hinj
  have hsub : ∀ x ∈ l, x ∈ F2_5.elems := fun x _ => F2_5.mem_elems x
  have hle : ∀ {α : Type} [DecidableEq α] (a b : List α),
      a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro α _ a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hndab hsubab
      obtain ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hndab
      have hxb : x ∈ b := hsubab x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ b.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => hxnot (by rw [← heq]; exact hy))).mpr
          (hsubab y (List.mem_cons_of_mem x hy))
      have hrec := ih (b.erase x) hndxs hxs
      have herase : (b.erase x).length + 1 = b.length := by
        rw [List.length_erase_of_mem hxb]
        have hpos : 0 < b.length := List.length_pos_of_mem hxb
        omega
      simp only [List.length_cons]
      omega
  have h33 : l.length ≤ F2_5.elems.length := hle l F2_5.elems hnd hsub
  have hl33 : l.length = 33 := by simp [l]
  rw [hl33, F2_5.length_elems] at h33
  omega

#assert_std_axioms
  F2_5.irreducible_m5
  F2_5.length_elems
  F2_5.nodup_elems
  F2_5.mem_elems
  phi_3_5_zero
  phi_3_5_add
  phi_3_5_smul
  psi_3_5_zero
  psi_3_5_add
  psi_3_5_smul
  psi_3_5_mul_phi_3_5
  isValidEncoding_3_5_iff
  decodeLinear_3_5_phi_3_5
  phi_3_5_injective
  Rmfe.concat
  Rmfe.transport
  rmfe_3_5
  lagrangeRmfe
  toLittleEndian5_pts32
  pts32_one_eq_one
  pts32_injective
  rmfe_32_64_F2_5
  rmfe_96_320_quot
  k64F2_5ToBinExt_left_inv
  k64F2_5ToBinExt_right_inv
  k64F2_5EquivBinExt
  rmfe_96_320_binExt
  phi_96_320_zero
  phi_96_320_add
  psi_96_320_zero
  psi_96_320_add
  psi_96_320_mul_phi_96_320
  rmfe_96_320_dimensions
  rmfe_96_320_rust_lean_kat
  falsifier_y2_outside_im_phi_3_5
  falsifier_33_nodes_impossible_in_f2_5

end Dsig.Crypto.RmfeBinExt320

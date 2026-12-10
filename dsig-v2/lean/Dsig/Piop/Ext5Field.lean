import Dsig.BinField.Irred
import Dsig.BinField.GF2_64
import Dsig.Piop.SparseMvIntPoly

/-!
# `Dsig.Piop.Ext5Field` — `Ext5 = Fp61[X] / (X^5 - X - 5)` is an integral domain

`Ext5` (`Dsig.Piop.SparseMvIntPoly`, the model of `crates/dsig-field/src/ext5.rs`) carries a
`LawfulCommRing` instance. This file proves `X^5 - X - 5` irreducible over `Fp61` and transfers
the domain property of the quotient `K m5` (`Dsig.BinField.Quot`) to `Ext5`.

* `irreducible_of_benOr_card`: Ben-Or's criterion over a field with `q` elements, for any `q`
  (`Dsig.BinField.irreducible_of_benOr` is the case `q = 2^k`). For `deg m = 5` it needs inverses
  of `X^q - X` and `X^(q^2) - X` in `F[X]/(m)`.
* `irreducible_m5`: the certificates for `q = p61` (`X^q`, `X^(q^2)` by square-and-multiply, and
  the two inverses), checked by kernel evaluation.
* `toK`: the coefficient map `Ext5 → K m5` is injective and multiplicative (`toK_mul`), so
  `Ext5Field.instLawfulIntegralDomain` follows from `K.domain`.
* `falsifier_reducible_quintic_has_no_benOr_certificate`: for the reducible `X^5 - 1` there is no
  `v` with `v (X^p61 - X) = 1`, the certificate the criterion asks for at `i = 1`.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

section BenOrCard

variable {F : Type} [LawfulField F]

theorem npow_mul_exp {R : Type} [LawfulCommRing R] (a : R) (m : Nat) :
    ∀ n, npow a (m * n) = npow (npow a m) n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, npow_add, npow_mul_exp a m n, npow_succ']

/-- Ben-Or's irreducibility criterion over a field with `q` elements, with the coprimality of
`X^(q^i) - X` and `m` certified by an inverse in `F[X]/(m)` for `1 ≤ i ≤ deg m / 2`. -/
theorem irreducible_of_benOr_card [DecidableEq F] (els : List F) (hnd : els.Nodup)
    (hall : ∀ x : F, x ∈ els) (q : Nat) (hq : els.length = q) (m : Modulus F)
    (hcert : ∀ i, 1 ≤ i → 2 * i ≤ m.low.length →
      ∃ v : K m, mul v (sub (npow (K.X m) (q ^ i)) (K.X m)) = one) :
    Irreducible m.low := by
  refine ⟨m.pos, fun a b hab => Classical.byContradiction fun hne => ?_⟩
  have ha : a ≠ [] := fun h => hne (Or.inl h)
  have hb : b ≠ [] := fun h => hne (Or.inr h)
  have hlen := monic_mul_length hab
  obtain ⟨s, hs, hsd, hsdvd⟩ : ∃ s : List F,
      0 < s.length ∧ 2 * s.length ≤ m.low.length ∧ PDvd (monic s) (monic m.low) := by
    by_cases h : 2 * a.length ≤ m.low.length
    · exact ⟨a, List.length_pos_iff.mpr ha, h, ⟨monic b, hab.symm⟩⟩
    · exact ⟨b, List.length_pos_iff.mpr hb, by omega, ⟨monic a, by rw [← hab, mul_comm]⟩⟩
  obtain ⟨hl, hirr, hle, hdvd⟩ := exists_irreducible_factor s hs
  let mh : Modulus F := ⟨hl, hirr.1⟩
  have hdvd' : PDvd (Pol.mk mh.full) (Pol.mk m.full) := hdvd.trans hsdvd
  obtain ⟨v, hv⟩ := hcert hl.length hirr.1 (by omega)
  have h1 := congrArg (Kmap m mh) hv
  rw [Kmap_mul hdvd', Kmap_sub hdvd', map_npow (Kmap m mh) (Kmap_mul hdvd') (Kmap_one hdvd'),
    Kmap_X hdvd', Kmap_one hdvd'] at h1
  letI := K.domain mh hirr
  have hferm : npow (K.X mh) (q ^ hl.length) = K.X mh := by
    rw [← hq, show els.length ^ hl.length = (K.elems mh els).length from (K.length_elems mh els).symm]
    exact fermat (K.elems mh els) (K.nodup_elems mh hnd) (K.mem_elems mh hall) _
  rw [hferm, sub_self, LawfulCommRing.mul_zero] at h1
  exact LawfulIntegralDomain.zero_ne_one h1

end BenOrCard

/-! ## The elements of `Fp61` -/

namespace Fp61Elems

/-- All `p61` elements. Proofs use its shape; nothing evaluates it. `noncomputable`: compiled code
would build all `2^61 - 1` of them when a program that imports this module starts. -/
noncomputable def elems : List Fp61 := (List.range p61).map Fp61.ofNat

theorem length_elems : elems.length = p61 := by simp [elems]

theorem nodup_elems : elems.Nodup :=
  GF2_64.nodup_map_range Fp61.ofNat _ fun a b ha hb h => by
    have := congrArg Fp61.val h
    simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

theorem mem_elems (x : Fp61) : x ∈ elems :=
  List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, Fp61.ext (Nat.mod_eq_of_lt x.isLt)⟩

end Fp61Elems

/-! ## `X^5 - X - 5` over `Fp61` -/

/-- The low coefficients of `X^5 - X - 5`: `X^5 + (p - 1) X + (p - 5)`. -/
def low5 : List Fp61 := [Fp61.ofNat (p61 - 5), Fp61.ofNat (p61 - 1), zero, zero, zero]

/-- The modulus `X^5 - X - 5` of `Ext5`. -/
def m5 : Modulus Fp61 := ⟨low5, by decide⟩

namespace M5

def ofNats (c₀ c₁ c₂ c₃ c₄ : Nat) : K m5 :=
  ⟨[Fp61.ofNat c₀, Fp61.ofNat c₁, Fp61.ofNat c₂, Fp61.ofNat c₃, Fp61.ofNat c₄], rfl⟩

/-- `X^p61`. -/
def W₁ : K m5 := ofNats 358849933776054606 1957677310554157243 464174903907991454
  325348485005159850 695351888132037727
/-- `X^(p61^2)`. -/
def W₂ : K m5 := ofNats 1514291266516021554 831613607293503207 1747876190208594593
  581595478051413336 1538878832911291011
/-- `(X^p61 - X)⁻¹`. -/
def V₁ : K m5 := ofNats 977949927657700850 2220218272062610995 2236016714340817885
  54704341363293433 1133493649781400949
/-- `(X^(p61^2) - X)⁻¹`. -/
def V₂ : K m5 := ofNats 34162010435610811 1115431243783758237 862534848418195575
  860337772297091169 2060366687929298443

theorem X_pow_q : powBin (K.X m5) p61 = W₁ := by decide +kernel
theorem W₁_pow_q : powBin W₁ p61 = W₂ := by decide +kernel
theorem cert₁ : mul V₁ (sub W₁ (K.X m5)) = one := by decide +kernel
theorem cert₂ : mul V₂ (sub W₂ (K.X m5)) = one := by decide +kernel

end M5

/-- `X^5 - X - 5` is irreducible over `Fp61`. -/
theorem irreducible_m5 : Irreducible m5.low :=
  irreducible_of_benOr_card Fp61Elems.elems Fp61Elems.nodup_elems Fp61Elems.mem_elems p61
    Fp61Elems.length_elems m5 fun i h1 h2 => by
      have h2' : 2 * i ≤ 5 := h2
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · refine ⟨M5.V₁, ?_⟩
        rw [Nat.pow_one, ← powBin_eq, M5.X_pow_q]
        exact M5.cert₁
      · refine ⟨M5.V₂, ?_⟩
        rw [Nat.pow_two, npow_mul_exp, ← powBin_eq (K.X m5) p61, M5.X_pow_q, ← powBin_eq M5.W₁ p61,
          M5.W₁_pow_q]
        exact M5.cert₂

/-- The reducible `X^5 - 1 = (X - 1)(X^4 + X^3 + X^2 + X + 1)`, and `w = 1 + X + ⋯ + X^4`. -/
def m5red : Modulus Fp61 := ⟨[Fp61.ofNat (p61 - 1), zero, zero, zero, zero], by decide⟩

def w5red : K m5red := ⟨[one, one, one, one, one], rfl⟩

theorem w5red_kills : w5red ≠ zero ∧ mul w5red (sub (powBin (K.X m5red) p61) (K.X m5red)) = zero := by
  decide +kernel

/-- The criterion's hypothesis has falsifiers: for the reducible `X^5 - 1` the certificate
`irreducible_of_benOr_card` asks for at `i = 1` does not exist. `X^p61 - X` is killed by
`w ≠ 0`, so `v (X^p61 - X) = 1` would give `w = w v (X^p61 - X) = 0`. -/
theorem falsifier_reducible_quintic_has_no_benOr_certificate :
    ¬ ∃ v : K m5red, mul v (sub (npow (K.X m5red) (p61 ^ 1)) (K.X m5red)) = one := by
  rintro ⟨v, hv⟩
  obtain ⟨hw, hz⟩ := w5red_kills
  rw [Nat.pow_one, ← powBin_eq] at hv
  apply hw
  calc w5red = mul w5red (mul v (sub (powBin (K.X m5red) p61) (K.X m5red))) := by rw [hv, mul_one]
    _ = mul v (mul w5red (sub (powBin (K.X m5red) p61) (K.X m5red))) := mul_left_comm' _ _ _
    _ = zero := by rw [hz, mul_zero]

end Dsig.BinField

namespace Dsig.Piop.Ext5Field

open Dsig.BinField CommRingOps LawfulCommRing

set_option autoImplicit false

/-- The coefficients of an `Ext5` element as an element of `Fp61[X]/(X^5 - X - 5)`. -/
def toK (a : Ext5) : K m5 := ⟨[a.c0, a.c1, a.c2, a.c3, a.c4], rfl⟩

theorem toK_inj {a b : Ext5} (h : toK a = toK b) : a = b := by
  have h' := congrArg Subtype.val h
  simp only [toK, List.cons.injEq] at h'
  exact Ext5.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1

theorem toK_zero : toK Ext5.zero = (zero : K m5) := by decide

theorem toK_one : toK Ext5.one = (one : K m5) := by decide

theorem toK_add (a b : Ext5) : toK (Ext5.add a b) = add (toK a) (toK b) := rfl

theorem toK_scale (s : Fp61) (v : Ext5) : toK (Ext5.scale s v) = K.smul m5 s (toK v) := rfl

private theorem neg5 : Fp61.ofNat (p61 - 5) = neg (Fp61.ofNat 5) := by decide
private theorem neg1 : Fp61.ofNat (p61 - 1) = neg (one : Fp61) := by decide

/-- Multiplication by `X` agrees: `shiftX` is `K.mulX` on coefficients. -/
theorem toK_shiftX (v : Ext5) : toK (Ext5.shiftX v) = K.mulX m5 (toK v) := by
  apply K.ext
  show [mul (Fp61.ofNat 5) v.c4, add v.c0 v.c4, v.c1, v.c2, v.c3] =
    padd [zero, v.c0, v.c1, v.c2, v.c3] (psmul (neg v.c4) low5)
  simp only [low5, psmul, padd, neg5, neg1, mul_neg, neg_mul, neg_neg, mul_one, mul_zero,
    zero_add, add_zero, mul_comm v.c4]

/-- `actCoeffs cs v` is `(Σ cs_i X^i) · v`. -/
theorem toK_actCoeffs : ∀ (cs : List Fp61) (v : Ext5),
    toK (Ext5.actCoeffs cs v) = mul (red m5 (Pol.mk cs)) (toK v)
  | [], v => by
    show toK Ext5.zero = mul (red m5 (Pol.mk [])) (toK v)
    rw [← Pol.zero_def, red_zero, zero_mul]
    exact toK_zero
  | c :: cs, v => by
    show toK (Ext5.add (Ext5.scale c v) (Ext5.actCoeffs cs (Ext5.shiftX v))) = _
    rw [toK_add, toK_scale, toK_actCoeffs cs, toK_shiftX, Pol.mk_cons, red_add, red_mul, right_distrib,
      K.C_mul, mul_assoc, ← K.X_mul, mul_comm (K.X m5), ← mul_assoc]
    exact congrArg (add _) (mul_comm _ _)

theorem toK_mul (a b : Ext5) : toK (Ext5.mul a b) = mul (toK a) (toK b) := by
  have ha : toK a = red m5 (Pol.mk (Ext5.toCoeffs a)) := by
    have h := toK_actCoeffs (Ext5.toCoeffs a) Ext5.one
    rw [show Ext5.actCoeffs (Ext5.toCoeffs a) Ext5.one = Ext5.mul a Ext5.one from rfl,
      show Ext5.mul a Ext5.one = a from LawfulCommRing.mul_one a, toK_one, LawfulCommRing.mul_one] at h
    exact h
  rw [ha]
  exact toK_actCoeffs (Ext5.toCoeffs a) b

/-- `Ext5` is an integral domain: `X^5 - X - 5` is irreducible over `Fp61`. -/
instance instLawfulIntegralDomain : LawfulIntegralDomain Ext5 where
  zero_ne_one := by decide
  mul_eq_zero a b h := by
    letI := K.domain m5 irreducible_m5
    have h' := congrArg toK h
    rw [show (CommRingOps.mul a b : Ext5) = Ext5.mul a b from rfl, toK_mul,
      show (CommRingOps.zero : Ext5) = Ext5.zero from rfl, toK_zero] at h'
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h' with h0 | h0
    · exact Or.inl (toK_inj (h0.trans toK_zero.symm))
    · exact Or.inr (toK_inj (h0.trans toK_zero.symm))

end Dsig.Piop.Ext5Field

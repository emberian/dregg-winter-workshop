import DsigReal.Weierstrass
import DsigReal.Complete

/-!
# `DsigReal.WeierstrassMsm` — `MsmSound` from a complete law

`Dsig.Curves.Weierstrass.msm3 F g Q R e r s` runs the formulas `F` (projective, over `Fin q`) along
a joint double-and-add from `O = (0 : 1 : 0)` with the table of the eight `{0, 1}`-combinations of
`g`, `Q` and `-R`. Read over `ZMod p` (`pt C`, coordinatewise `Fin.val` cast, a ring map when
`q = p`), the formulas are a law `f`, `g` of `DsigReal.Complete`; when that law is complete
(`Law` on the curve, `x³ + a x + b` without root, `p ≠ 2`), every intermediate value represents a
point (`rep_ladder`), the output represents `e G + r Q - s R` (`lv_eq`, `num_range`), and a
representative with `Z = 0` is the identity. `msmSound_of_law` concludes `MsmSound C F`.
-/

namespace DsigReal.Weierstrass

open Dsig.Emit.P256 WeierstrassCurve WeierstrassCurve.Affine DsigReal.Complete

set_option autoImplicit false

section Msm

variable (C : Curve) [Fact (Nat.Prime C.p)] {q : ℕ} [NeZero q]

/-- A residue of `Fin q` as an element of `ZMod p`. -/
def fc (x : Fin q) : ZMod C.p := (x.val : ZMod C.p)

/-- A projective point over `Fin q` as a triple over `ZMod p`. -/
def pt (A : Dsig.Curves.Weierstrass.P3 q) : Pt (ZMod C.p) := ⟨fc C A.X, fc C A.Y, fc C A.Z⟩

variable {C}

section Ring

variable (hq : q = C.p)
include hq

theorem fc_add (x y : Fin q) : fc C (x + y) = fc C x + fc C y := by
  subst hq; simp only [fc, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

theorem fc_mul (x y : Fin q) : fc C (x * y) = fc C x * fc C y := by
  subst hq; simp only [fc, Fin.val_mul, ZMod.natCast_mod, Nat.cast_mul]

theorem fc_sub (x y : Fin q) : fc C (x - y) = fc C x - fc C y := by
  subst hq
  simp only [fc, Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub y.isLt.le,
    ZMod.natCast_self]
  ring

theorem fc_ofNat (n : ℕ) : fc C (Fin.ofNat q n) = n := by
  subst hq; simp only [fc, Fin.val_ofNat, ZMod.natCast_mod]

omit hq in
theorem fc_zero : fc C (0 : Fin q) = 0 := by simp [fc]

theorem fc_one : fc C (1 : Fin q) = 1 := by
  rw [show (1 : Fin q) = Fin.ofNat q 1 from rfl, fc_ofNat hq, Nat.cast_one]

end Ring

/-! ## Scalars of a bit list -/

/-- The number a list of bits spells, most significant first. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + num bs

theorem num_range (u : ℕ) : ∀ n, num (((List.range n).reverse).map u.testBit) = u % 2 ^ n
  | 0 => by simp [num, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, num, num_range u n, List.length_map, List.length_reverse, List.length_range,
      Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ n) with h | h
    · simp [h]
    · simp [h, Nat.add_comm]

/-! ## The ladder -/

variable (G Q N : (W C).Point)

/-- The table entry the bits `(eb, rb, sb)` select. -/
def sel (eb rb sb : Bool) : (W C).Point := eb.toNat • G + rb.toNat • Q + sb.toNat • N

/-- The point the ladder holds after the bits `bs`, from `X`. -/
def lv : List (Bool × Bool × Bool) → (W C).Point → (W C).Point
  | [], X => X
  | (eb, rb, sb) :: bs, X => lv bs (X + X + sel G Q N eb rb sb)

theorem lv_eq : ∀ (bs : List (Bool × Bool × Bool)) (X : (W C).Point),
    lv G Q N bs X = 2 ^ bs.length • X + num (bs.map (·.1)) • G + num (bs.map (·.2.1)) • Q +
      num (bs.map (·.2.2)) • N
  | [], X => by simp [lv, num]
  | (eb, rb, sb) :: bs, X => by
    rw [lv, lv_eq bs]
    simp only [sel, List.map_cons, num, List.length_map, List.length_cons, pow_succ]
    module

end Msm

section Sound

variable {C : Curve} [Fact (Nat.Prime C.p)] {q : ℕ} [NeZero q]

/-- **`MsmSound` from a complete law.** If the formulas `F`, read over `ZMod p`, are a law
`f`, `g` satisfying `DsigReal.Complete.Law` on `W C` (`hadd`, `hdbl`: proved per curve by unfolding
the formulas), `p ≠ 2` and `x³ + a x + b` has no root, then `F`'s 3-MSM is sound. -/
theorem msmSound_of_law (hq : q = C.p) (hp2 : C.p ≠ 2)
    (hroot : ∀ x : ZMod C.p, x ^ 3 + C.a * x + C.b ≠ 0) (F : Dsig.Curves.Weierstrass.Formulas q)
    {f : Pt (ZMod C.p) → Pt (ZMod C.p) → Pt (ZMod C.p)} {g : Pt (ZMod C.p) → Pt (ZMod C.p)}
    (hL : Law (W C).a₄ (W C).a₆ f g) (hadd : ∀ A B, pt C (F.add A B) = f (pt C A) (pt C B))
    (hdbl : ∀ A, pt C (F.dbl A) = g (pt C A)) : MsmSound (C := C) F := by
  intro G Q R g' q' r' e r s he hr hs hG hQ hR hZ
  have h2 := two_ne_zero_of_odd hp2
  have ra : ∀ {A B : Dsig.Curves.Weierstrass.P3 q} {P P' : (W C).Point}, Rep (W C) (pt C A) P →
      Rep (W C) (pt C B) P' → Rep (W C) (pt C (F.add A B)) (P + P') := fun hA hB => by
    rw [hadd]; exact rep_add rfl rfl rfl hL h2 hroot hA hB
  have rd : ∀ {A : Dsig.Curves.Weierstrass.P3 q} {P : (W C).Point}, Rep (W C) (pt C A) P →
      Rep (W C) (pt C (F.dbl A)) (P + P) := fun hA => by
    rw [hdbl]; exact rep_dbl rfl rfl rfl hL h2 hroot hA
  have raff : ∀ {P : (W C).Point} {u : ℕ × ℕ}, toPt C P = some u →
      Rep (W C) (pt C (Dsig.Curves.Weierstrass.aff u : Dsig.Curves.Weierstrass.P3 q)) P := by
    rintro (_ | ⟨x, y, h⟩) u hu
    · cases hu
    · simp only [toPt, Option.some.injEq] at hu
      subst hu
      refine ⟨1, one_ne_zero, ?_⟩
      ext <;> simp only [pt, Dsig.Curves.Weierstrass.aff, fc_ofNat hq, fc_one hq, aff,
        ZMod.natCast_zmod_val, smul_X, smul_Y, smul_Z, std_some, one_mul]
  have rneg : ∀ {P : (W C).Point} {u : ℕ × ℕ}, toPt C P = some u →
      Rep (W C) (pt C (Dsig.Curves.Weierstrass.neg
        (Dsig.Curves.Weierstrass.aff u : Dsig.Curves.Weierstrass.P3 q))) (-P) := by
    rintro (_ | ⟨x, y, h⟩) u hu
    · cases hu
    · simp only [toPt, Option.some.injEq] at hu
      subst hu
      refine ⟨1, one_ne_zero, ?_⟩
      rw [Point.neg_some, std_some, negY_eq rfl rfl]
      ext
      all_goals simp only [pt, Dsig.Curves.Weierstrass.neg, Dsig.Curves.Weierstrass.aff,
        fc_ofNat hq, fc_one hq, fc_sub hq, fc_zero, aff, ZMod.natCast_zmod_val, smul_X, smul_Y,
        smul_Z, one_mul]
      ring
  have hO : Rep (W C) (pt C (Dsig.Curves.Weierstrass.O : Dsig.Curves.Weierstrass.P3 q)) 0 :=
    ⟨1, one_ne_zero, by ext <;> simp [pt, Dsig.Curves.Weierstrass.O, fc_zero, fc_one hq, O]⟩
  have h1 := raff hG
  have h2' := raff hQ
  have h4 := rneg hR
  set T := Dsig.Curves.Weierstrass.tableOf F (Dsig.Curves.Weierstrass.aff g')
    (Dsig.Curves.Weierstrass.aff q') (Dsig.Curves.Weierstrass.neg (Dsig.Curves.Weierstrass.aff r'))
    with hT
  have hpick : ∀ eb rb sb, Rep (W C) (pt C (Dsig.Curves.Weierstrass.pick T eb rb sb))
      (sel G Q (-R) eb rb sb) := by
    intro eb rb sb
    cases eb <;> cases rb <;> cases sb <;>
      simp only [Dsig.Curves.Weierstrass.pick, hT, Dsig.Curves.Weierstrass.tableOf, sel,
        Bool.toNat_true, Bool.toNat_false, one_nsmul, zero_nsmul, add_zero, zero_add, ↓reduceIte,
        Bool.false_eq_true]
    · exact hO
    · exact h4
    · exact h2'
    · exact ra h2' h4
    · exact h1
    · exact ra h1 h4
    · exact ra h1 h2'
    · exact ra (ra h1 h2') h4
  have hlad : ∀ (bs : List (Bool × Bool × Bool)) (A : Dsig.Curves.Weierstrass.P3 q)
      (X : (W C).Point), Rep (W C) (pt C A) X →
      Rep (W C) (pt C (Dsig.Curves.Weierstrass.ladder F T A bs)) (lv G Q (-R) bs X) := by
    intro bs
    induction bs with
    | nil => intro A X h; exact h
    | cons b bs ih =>
      obtain ⟨eb, rb, sb⟩ := b
      intro A X h
      exact ih _ _ (ra (rd h) (hpick eb rb sb))
  have hM := hlad (Dsig.Curves.Weierstrass.msbBits e r s) _ 0 hO
  have hz : lv G Q (-R) (Dsig.Curves.Weierstrass.msbBits e r s) 0 = 0 :=
    hM.eq_zero_of_Z (by
      show fc C (Dsig.Curves.Weierstrass.msm3 F g' q' r' e r s).Z = 0
      rw [hZ, fc_zero])
  have hb : ∀ u : ℕ, u < 2 ^ 256 → ∀ k : Bool × Bool × Bool → Bool,
      (∀ i, k (e.testBit i, r.testBit i, s.testBit i) = u.testBit i) →
      num ((Dsig.Curves.Weierstrass.msbBits e r s).map k) = u := by
    intro u hu k hk
    simp only [Dsig.Curves.Weierstrass.msbBits, Dsig.Curves.Weierstrass.positions, List.map_map]
    rw [show k ∘ (fun i => (e.testBit i, r.testBit i, s.testBit i)) = u.testBit from funext hk,
      num_range, Nat.mod_eq_of_lt hu]
  rw [lv_eq, hb e he (·.1) (fun _ => rfl), hb r hr (·.2.1) (fun _ => rfl), hb s hs (·.2.2) (fun _ => rfl),
    nsmul_zero, zero_add, neg_nsmul, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz

end Sound

end DsigReal.Weierstrass

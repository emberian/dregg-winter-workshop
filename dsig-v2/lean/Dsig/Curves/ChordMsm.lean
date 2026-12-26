import Dsig.Curves.ChordProjective

/-! # Reading the eight-entry table and the 256-bit projective ladder -/
namespace Dsig.Curves.Chord.Projective
open Dsig.Bls12381 Dsig.Curves.Weierstrass Model
set_option autoImplicit false
attribute [local instance] finInv
variable {p : Nat} [NeZero p] {E : Model (Fin p)} {F : Formulas p}

theorem aff_rep {P : E.Point} {q : Nat × Nat} (h : toPt P.val = some q) :
    Rep (aff q) P ∧ Rep (neg (aff q)) (-P) := by
  obtain ⟨P,hp⟩ := P
  cases P with
  | inf => cases h
  | aff x y =>
    obtain rfl : (x.val,y.val) = q := Option.some.inj h
    constructor
    · simp only [aff, Fin.ofNat_val_eq_self]; exact standard (⟨.aff x y,hp⟩ : E.Point)
    · refine ⟨1, Ne.symm E.field.zero_ne_one, ?_⟩
      change neg (aff (x.val,y.val)) = scale 1 (xy x (-y))
      apply eq3 <;> simp only [neg, aff, scale, xy, Fin.ofNat_val_eq_self] <;> grind

def bits (j e r s : Nat) : List (Bool × Bool × Bool) :=
  (List.range j).reverse.map (fun i => (e.testBit i,r.testBit i,s.testBit i))

theorem bits_succ (j e r s : Nat) :
    bits (j+1) e r s = bits j (e/2) (r/2) (s/2) ++ [(e.testBit 0,r.testBit 0,s.testBit 0)] := by
  simp [bits, List.range_succ_eq_map, List.map_reverse, List.map_map, Function.comp_def,
    Nat.testBit_div_two]

theorem step (x y z : Nat) (P Q N : E.Point) :
    let A := mul (x/2) P + mul (y/2) Q + mul (z/2) N
    A + A + (mul (x.testBit 0).toNat P + mul (y.testBit 0).toNat Q + mul (z.testBit 0).toNat N)
      = mul x P + mul y Q + mul z N := by
  have h : ∀ k (X : E.Point), mul (k/2) X + mul (k/2) X + mul (k.testBit 0).toNat X = mul k X := by
    intro k X
    conv => rhs; rw [bit_mul]
    rw [Nat.testBit_zero]
    by_cases e : k%2 = 1 <;> simp [e]
  dsimp only
  rw [pair (_+_) (mul _ N) (_+_) (mul _ N), pair (_+_) (mul _ N + mul _ N) (_+_) (mul _ N),
    pair (mul _ P) (mul _ Q) (mul _ P) (mul _ Q),
    pair (mul _ P + mul _ P) (mul _ Q + mul _ Q) (mul _ P) (mul _ Q), h, h, h]

theorem ladder_rep (L : Law E F) {T : Tbl p} (P Q N : E.Point)
    (ht : ∀ a b c : Bool, Rep (pick T a b c) (mul a.toNat P + mul b.toNat Q + mul c.toNat N))
    (j e r s : Nat) (he : e < 2^j) (hr : r < 2^j) (hs : s < 2^j) :
    Rep (ladder F T O (bits j e r s)) (mul e P + mul r Q + mul s N) := by
  induction j generalizing e r s with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at he hr hs
    subst e; subst r; subst s
    exact standard (0 : E.Point)
  | succ j ih =>
    rw [Nat.pow_succ] at he hr hs
    have h := ih (e/2) (r/2) (s/2) (by omega) (by omega) (by omega)
    rw [bits_succ, ladder_append, ladder, ladder, ← step e r s P Q N]
    exact add L (dbl L h) (ht _ _ _)

theorem msm_sound (L : Law E F) (P Q R : E.Point) {g q t : Nat × Nat}
    (hg : toPt P.val = some g) (hq : toPt Q.val = some q) (ht : toPt R.val = some t)
    {e r s : Nat} (he : e < 2^256) (hr : r < 2^256) (hs : s < 2^256)
    (hz : (msm3 F g q t e r s).Z = 0) :
    mul e P + mul r Q = mul s R := by
  have h1 := (aff_rep hg).1
  have h2 := (aff_rep hq).1
  have h4 := (aff_rep ht).2
  let T := tableOf F (aff g) (aff q) (neg (aff t))
  have hpick : ∀ a b c : Bool, Rep (pick T a b c) (mul a.toNat P + mul b.toNat Q + mul c.toNat (-R)) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [T, pick, tableOf]
    · exact standard (0 : E.Point)
    · exact h4
    · exact h2
    · exact add L h2 h4
    · exact h1
    · exact add L h1 h4
    · exact add L h1 h2
    · exact add L (add L h1 h2) h4
  have h := (ladder_rep L P Q (-R) hpick 256 e r s he hr hs).zero hz
  rw [mul_neg] at h
  exact cancel_right (h.trans (add_neg _).symm)

end Dsig.Curves.Chord.Projective

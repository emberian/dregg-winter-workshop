import Dsig.Curves.ChordAffine
import Dsig.Curves.Weierstrass

/-!
# Complete projective addition with no point of order two

Both RCB implementations expand to the same homogeneous expression. Over
affine inputs the two line equations eliminate v, a and b, leaving ring
identities even for tangents. Nonvanishing is separate. For a chord the
scale is a nonzero cube times the ordinate of P-Q. For opposite inputs
the ordinate of 2P gives the scale at infinity.
-/
namespace Dsig.Curves.Chord.Projective

open Dsig.Bls12381 Dsig.Curves.Weierstrass Model Lean.Grind
set_option autoImplicit false
attribute [local instance] finInv
variable {p : Nat} [NeZero p]

def scale (k : Fin p) (A : P3 p) : P3 p := ⟨k*A.X, k*A.Y, k*A.Z⟩
def xy (x y : Fin p) : P3 p := ⟨x,y,1⟩

omit [NeZero p] in
theorem eq3 {A B : P3 p} (x : A.X = B.X) (y : A.Y = B.Y) (z : A.Z = B.Z) : A = B := by
  cases A; cases B; congr

def rcb (a b : Fin p) (P Q : P3 p) : P3 p :=
  let xx := P.X*Q.X
  let yy := P.Y*Q.Y
  let zz := P.Z*Q.Z
  let h := P.X*Q.Y+P.Y*Q.X
  let k := P.Y*Q.Z+P.Z*Q.Y
  let l := P.X*Q.Z+P.Z*Q.X
  let t := a*l+3*b*zz
  let s := 3*xx+a*zz
  let w := 3*b*l+a*(xx-a*zz)
  ⟨h*(yy-t)-k*w, (yy-t)*(yy+t)+s*w, k*(yy+t)+h*s⟩

theorem homogeneous (a b c d : Fin p) (P Q : P3 p) :
    rcb a b (scale c P) (scale d Q) = scale (c*c*d*d) (rcb a b P Q) := by
  apply eq3 <;> simp only [rcb, scale] <;> grind

theorem chord (a b x y u v m : Fin p)
    (h : y*y = x*x*x+a*x+b) (l : m*(u-x) = v-y) (s : m*(v+y) = x*x+x*u+u*u+a) :
    let A := rcb a b (xy x y) (xy u v)
    A = scale A.Z (xy (m*m-x-u) (m*(x-(m*m-x-u))-y)) := by
  have e : b = y*y-x*x*x-a*x := by grind
  subst b
  have e : a = m*(v+y)-x*x-x*u-u*u := by grind
  subst a
  have e : v = y+m*(u-x) := by grind
  subst v
  clear h l s
  apply eq3 <;> simp only [rcb, xy, scale] <;> grind

theorem chord_scale (a b x y u v m : Fin p)
    (h : y*y = x*x*x+a*x+b) (l : m*(u-x) = -v-y) (s : m*(-v+y) = x*x+x*u+u*u+a) :
    (rcb a b (xy x y) (xy u v)).Z = (u-x)*(u-x)*(u-x)*(m*(x-(m*m-x-u))-y) := by
  have e : b = y*y-x*x*x-a*x := by grind
  subst b
  have e : a = m*(-v+y)-x*x-x*u-u*u := by grind
  subst a
  have e : v = -y-m*(u-x) := by grind
  subst v
  clear h l s
  simp only [rcb, xy]
  grind

theorem tangent_scale (a b x y : Fin p) (h : y*y = x*x*x+a*x+b) :
    (rcb a b (xy x y) (xy x y)).Z = (2*y)*(2*y)*(2*y) := by
  simp only [rcb, xy]
  grind

theorem opposite (a b x y m : Fin p)
    (h : y*y = x*x*x+a*x+b) (s : m*(y+y) = x*x+x*x+x*x+a) :
    rcb a b (xy x y) (xy x (-y)) = scale ((2*y)*(2*y)*(2*y)*(m*(x-(m*m-x-x))-y)) O := by
  have e : b = y*y-x*x*x-a*x := by grind
  subst b
  have e : a = m*(y+y)-3*x*x := by grind
  subst a
  clear h s
  apply eq3 <;> simp only [rcb, xy, scale, O] <;> grind

structure Law (E : Model (Fin p)) (F : Formulas p) : Prop where
  add_eq : ∀ P Q, F.add P Q = rcb E.a E.b P Q
  dbl_scale : ∀ k P, F.dbl (scale k P) = scale (k*k*k*k) (F.dbl P)
  dbl_inf : F.dbl O = O
  dbl_xy : ∀ x y, y*y = x*x*x+E.a*x+E.b → F.dbl (xy x y) = rcb E.a E.b (xy x y) (xy x y)

variable {E : Model (Fin p)} {F : Formulas p}

def std : Pt (Fin p) → P3 p
  | .inf => O
  | .aff x y => xy x y

def Rep (A : P3 p) (P : E.Point) : Prop := ∃ c, c ≠ 0 ∧ A = scale c (std P.val)

theorem standard (P : E.Point) : Rep (std P.val) P :=
  ⟨1, Ne.symm E.field.zero_ne_one, by apply eq3 <;> simp only [scale] <;> grind⟩

theorem Rep.times {A : P3 p} {P : E.Point} (h : Rep A P) {k : Fin p} (hk : k ≠ 0) :
    Rep (scale k A) P := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨k*c, E.nz hk hc, by apply eq3 <;> simp only [scale] <;> grind⟩

theorem Rep.zero {A : P3 p} {P : E.Point} (h : Rep A P) (hz : A.Z = 0) : P = 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  cases e : P.val with
  | inf => exact Model.ext e
  | aff x y =>
    simp only [scale, e, std, xy, Semiring.mul_one] at hz
    exact absurd hz hc

theorem std_add (P Q : E.Point) : Rep (rcb E.a E.b (std P.val) (std Q.val)) (P+Q) := by
  obtain ⟨P,h⟩ := P
  obtain ⟨Q,g⟩ := Q
  change ∃ c, c ≠ 0 ∧ rcb E.a E.b (std P) (std Q) = scale c (std (E.plus P Q))
  cases P <;> cases Q
  · exact ⟨1, Ne.symm E.field.zero_ne_one, by
      apply eq3 <;> simp only [inf_plus, std, O, rcb, scale] <;> grind⟩
  · exact ⟨_, E.y_ne g, by apply eq3 <;> simp only [inf_plus, std, O, xy, rcb, scale] <;> grind⟩
  · exact ⟨_, E.y_ne h, by apply eq3 <;> simp only [plus_inf, std, O, xy, rcb, scale] <;> grind⟩
  rename_i x y u v
  have hd := E.nz E.two (E.y_ne h)
  have hd3 := E.nz (E.nz hd hd) hd
  by_cases o : x = u ∧ y+v = 0
  · have e : v = -y := by grind
    subst v
    have ex := o.1
    subst u
    obtain ⟨m,l⟩ := E.getLine h h (by intro he; exact hd (by grind))
    have hy := E.y_ne (E.third_on h l)
    rw [plus, ite_eq_left rfl, ite_eq_left (by grind), std, std, std]
    exact ⟨_, E.nz hd3 hy, opposite _ _ _ _ _ h l.2⟩
  obtain ⟨m,l⟩ := E.getLine h g o
  rw [E.plus_line h l]
  refine ⟨_, ?_, chord _ _ _ _ _ _ _ h l.1 l.2⟩
  by_cases ex : x = u
  · subst u
    have ev := E.same_x h g (fun he => o ⟨rfl,he⟩)
    subst v
    rw [tangent_scale _ _ _ _ h]
    exact hd3
  · have hg : E.On (.aff u (-v)) := E.neg_on g
    obtain ⟨n,ln⟩ := E.getLine h hg (fun e => ex e.1)
    have hu : u-x ≠ 0 := by grind
    rw [chord_scale _ _ _ _ _ _ _ h ln.1 ln.2]
    exact E.nz (E.nz (E.nz hu hu) hu) (E.y_ne (E.third_on h ln))

theorem add (L : Law E F) {P Q : E.Point} {A B : P3 p} (h : Rep A P) (g : Rep B Q) :
    Rep (F.add A B) (P+Q) := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := g
  rw [L.add_eq, homogeneous]
  exact (std_add P Q).times (E.nz (E.nz (E.nz hc hc) hd) hd)

theorem dbl (L : Law E F) {P : E.Point} {A : P3 p} (h : Rep A P) :
    Rep (F.dbl A) (P+P) := by
  obtain ⟨c,hc,rfl⟩ := h
  have he : F.dbl (std P.val) = rcb E.a E.b (std P.val) (std P.val) := by
    have hp := P.onCurve
    cases e : P.val with
    | inf =>
      rw [std, L.dbl_inf]
      apply eq3 <;> simp only [O, rcb] <;> grind
    | aff x y => rw [e] at hp; exact L.dbl_xy x y hp
  rw [L.dbl_scale, he]
  exact (std_add P P).times (E.nz (E.nz (E.nz hc hc) hc) hc)

end Dsig.Curves.Chord.Projective

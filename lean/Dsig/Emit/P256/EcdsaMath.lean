import Dsig.Emit.P256.Spec

/-! # The group law on representatives

The circuit carries a point as a flag and two integers known modulo `p`. `Rep C inf x y A` says
that `(inf, x, y)` stands for the point `A` of the specification: `inf = 1` and `A = O`, or
`inf = 0` and `A = (a, b)` with `a ≡ x`, `b ≡ y (mod p)`.

`add_rep` is the content of one `ec` row: whichever case of the group law the prover selects,
if its congruences hold then the output stands for `C.pointAdd A B`. The explicit inverse makes
the slope unique without using that `p` is prime (`slope_cg`).
-/

namespace Dsig.Emit.P256

set_option autoImplicit false

/-! ## Congruences over `ℤ` -/

/-- `a ≡ b (mod m)`. -/
def Cg (m : Nat) (a b : Int) : Prop := (m : Int) ∣ a - b

namespace Cg

variable {m : Nat}

theorem refl (a : Int) : Cg m a a := by simp [Cg]

theorem of_eq {a b : Int} (h : a = b) : Cg m a b := h ▸ refl a

theorem symm {a b : Int} (h : Cg m a b) : Cg m b a := by
  have : b - a = -(a - b) := by omega
  unfold Cg; rw [this]; exact Int.dvd_neg.mpr h

theorem trans {a b c : Int} (h1 : Cg m a b) (h2 : Cg m b c) : Cg m a c := by
  have : a - c = (a - b) + (b - c) := by omega
  unfold Cg; rw [this]; exact Int.dvd_add h1 h2

theorem add {a b c d : Int} (h1 : Cg m a b) (h2 : Cg m c d) : Cg m (a + c) (b + d) := by
  have : a + c - (b + d) = (a - b) + (c - d) := by omega
  unfold Cg; rw [this]; exact Int.dvd_add h1 h2

theorem sub {a b c d : Int} (h1 : Cg m a b) (h2 : Cg m c d) : Cg m (a - c) (b - d) := by
  have : a - c - (b - d) = (a - b) - (c - d) := by omega
  unfold Cg; rw [this]; exact Int.dvd_sub h1 h2

theorem mul {a b c d : Int} (h1 : Cg m a b) (h2 : Cg m c d) : Cg m (a * c) (b * d) := by
  have : a * c - b * d = a * (c - d) + (a - b) * d := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  unfold Cg; rw [this]
  exact Int.dvd_add (Int.dvd_trans h2 (Int.dvd_mul_left _ _)) (Int.dvd_trans h1 (Int.dvd_mul_right _ _))

theorem mul_left (k : Int) {a b : Int} (h : Cg m a b) : Cg m (k * a) (k * b) := (refl k).mul h

/-- `a + k m ≡ a`. -/
theorem add_mul_self (a k : Int) : Cg m (a + k * m) a := by
  have : a + k * m - a = (m : Int) * k := by rw [Int.mul_comm]; omega
  unfold Cg; rw [this]; exact Int.dvd_mul_right _ _

/-- The identity `l + u m = r + v m` of a slot is the congruence `l ≡ r`. -/
theorem of_slot {l r u v : Int} (h : l + u * m = r + v * m) : Cg m l r :=
  ((add_mul_self l u).symm.trans (of_eq h)).trans (add_mul_self r v)

theorem emod (a : Int) : Cg m (a % m) a := by
  unfold Cg
  have h := Int.emod_add_mul_ediv a (m : Int)
  have : a % m - a = (m : Int) * (-(a / m)) := by rw [Int.mul_neg]; omega
  rw [this]; exact Int.dvd_mul_right _ _

/-- Canonical residues that are congruent are equal. -/
theorem canon {a b : Nat} (ha : a < m) (hb : b < m) (h : Cg m a b) : a = b := by
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

end Cg

theorem cg_iff_emod {m : Nat} {a b : Int} : Cg m a b ↔ a % m = b % m := by
  unfold Cg
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
  constructor
  · intro h
    have h1 := Int.emod_emod_of_dvd (a % m - b % m) (Int.dvd_refl (m : Int))
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at h ⊢; omega
    have hm' : (0 : Int) < m := by omega
    have := Int.emod_lt_of_pos a hm'
    have := Int.emod_lt_of_pos b hm'
    have := Int.emod_nonneg a (b := m) (by omega)
    have := Int.emod_nonneg b (b := m) (by omega)
    have h2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_iff_emod_eq_zero.mpr h) (by omega)
    omega
  · intro h; rw [h]; simp

/-! ## Field operations of the specification -/

namespace Curve

variable (C : Curve)

theorem subP_cg (hp : 0 < C.p) (a b : Nat) : Cg C.p (C.subP a b) ((a : Int) - b) := by
  unfold subP
  have hb : b % C.p < C.p := Nat.mod_lt _ hp
  have h1 : (((a + C.p - b % C.p) % C.p : Nat) : Int) = ((a + C.p - b % C.p : Nat) : Int) % C.p :=
    Int.natCast_emod _ _
  have h2 : ((a + C.p - b % C.p : Nat) : Int) = (a : Int) + C.p - ((b % C.p : Nat) : Int) := by omega
  have h3 : ((b % C.p : Nat) : Int) = (b : Int) % C.p := Int.natCast_emod _ _
  rw [h1]
  refine (Cg.emod _).trans ?_
  rw [h2, h3]
  have : (a : Int) + C.p - (b : Int) % C.p = ((a : Int) - b) + (1 * C.p + ((b : Int) - (b : Int) % C.p)) := by
    omega
  rw [this]
  have hb' : Cg C.p ((b : Int) - (b : Int) % C.p) 0 := by
    have := (Cg.emod (m := C.p) (b : Int)).symm
    unfold Cg at this ⊢; simpa using this
  have := (Cg.refl ((a : Int) - b)).add ((Cg.add_mul_self (m := C.p) 0 1).add hb')
  simpa using this

theorem subP_lt (hp : 0 < C.p) (a b : Nat) : C.subP a b < C.p := Nat.mod_lt _ hp

theorem mulP_cg (a b : Nat) : Cg C.p (C.mulP a b) ((a : Int) * b) := by
  unfold mulP
  rw [Int.natCast_emod, Int.natCast_mul]
  exact Cg.emod _

theorem mulP_lt (hp : 0 < C.p) (a b : Nat) : C.mulP a b < C.p := Nat.mod_lt _ hp

end Curve

/-! ## Slopes -/

/-- With `d · inv ≡ 1` and `lam · d ≡ num`, `lam` is the specification's slope
`num · invMod d p`. -/
theorem slope_cg {p : Nat} (hp : 1 < p) {dN numN : Nat} {d num lam inv : Int}
    (hd : Cg p dN d) (hnum : Cg p numN num) (hinv : Cg p (d * inv) 1) (hlam : Cg p (lam * d) num)
    (hinv0 : 0 ≤ inv) :
    Cg p lam ((numN * invMod dN p % p : Nat) : Int) := by
  have hi : dN * (inv.toNat % p) % p = 1 := by
    have e : ((dN * (inv.toNat % p) % p : Nat) : Int) = ((1 : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_emod, Int.toNat_of_nonneg hinv0]
      have h1 : Cg p ((dN : Int) * (inv % p)) 1 := (hd.mul (Cg.emod inv)).trans hinv
      have h2 := cg_iff_emod.mp h1
      rw [h2]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    exact_mod_cast e
  have hJ := invMod_spec hp hi
  have hJ' : Cg p ((dN : Int) * (invMod dN p : Nat)) 1 := by
    have e : (((dN * invMod dN p % p : Nat)) : Int) = 1 := by rw [hJ]; rfl
    rw [Int.natCast_emod, Int.natCast_mul] at e
    have := Cg.emod (m := p) ((dN : Int) * (invMod dN p : Nat))
    rw [e] at this
    exact this.symm
  have hJd : Cg p (d * (invMod dN p : Nat)) 1 := (hd.symm.mul (Cg.refl _)).trans hJ'
  -- `lam ≡ lam · (d · J) = (lam · d) · J ≡ num · J`
  have e1 : Cg p lam (lam * (d * (invMod dN p : Nat))) := by
    have := (Cg.refl lam).mul hJd.symm
    simpa using this
  have e2 : lam * (d * (invMod dN p : Nat)) = (lam * d) * (invMod dN p : Nat) := by
    rw [Int.mul_assoc]
  have e3 : Cg p ((lam * d) * (invMod dN p : Nat)) (num * (invMod dN p : Nat)) := hlam.mul (Cg.refl _)
  have e4 : Cg p (num * (invMod dN p : Nat)) ((numN : Int) * (invMod dN p : Nat)) :=
    hnum.symm.mul (Cg.refl _)
  have e5 : Cg p (((numN * invMod dN p % p : Nat)) : Int) ((numN : Int) * (invMod dN p : Nat)) := by
    rw [Int.natCast_emod, Int.natCast_mul]; exact Cg.emod _
  exact ((e1.trans (Cg.of_eq e2)).trans e3).trans (e4.trans e5.symm)

/-! ## Representatives of points -/

/-- `(inf, x, y)` stands for `A`. -/
def Rep (C : Curve) (inf x y : Int) (A : Point) : Prop :=
  (inf = 1 ∧ A = none) ∨
  (inf = 0 ∧ ∃ a b : Nat, A = some (a, b) ∧ a < C.p ∧ b < C.p ∧ Cg C.p a x ∧ Cg C.p b y)

theorem Rep.congr {C : Curve} {inf x y inf' x' y' : Int} {A : Point} (h : Rep C inf x y A)
    (hi : inf = inf') (hx : x = x') (hy : y = y') : Rep C inf' x' y' A := hi ▸ hx ▸ hy ▸ h

/-- A canonical finite point stands for itself. -/
theorem Rep.some_canon {C : Curve} {a b : Nat} (ha : a < C.p) (hb : b < C.p) :
    Rep C 0 a b (some (a, b)) := .inr ⟨rfl, a, b, rfl, ha, hb, Cg.refl _, Cg.refl _⟩

/-- The third point of the line through `(a1, b1)` with slope `l ≡ lam`. -/
theorem lineThird_rep (C : Curve) (hp : 0 < C.p) {a1 b1 a2 l : Nat} {x1 y1 x2 x3 y3 lam : Int}
    (ha1 : Cg C.p a1 x1) (hb1 : Cg C.p b1 y1) (ha2 : Cg C.p a2 x2) (hl : Cg C.p l lam)
    (h2 : Cg C.p (lam * lam) (x1 + x2 + x3)) (h3 : Cg C.p (lam * x1) (lam * x3 + y1 + y3)) :
    Rep C 0 x3 y3 (some (C.lineThird l a1 b1 a2)) := by
  refine .inr ⟨rfl, _, _, rfl, C.subP_lt hp _ _, C.subP_lt hp _ _, ?_, ?_⟩
  · -- `x3' = l² - a1 - a2 ≡ lam² - x1 - x2 ≡ x3`
    have hx : Cg C.p (C.subP (C.subP (C.mulP l l) a1) a2) (lam * lam - x1 - x2) :=
      (C.subP_cg hp _ _).trans (((C.subP_cg hp _ _).trans (((C.mulP_cg _ _).trans (hl.mul hl)).sub ha1)).sub ha2)
    refine hx.trans ?_
    have := h2.sub (Cg.refl (x1 + x2))
    have e1 : x1 + x2 + x3 - (x1 + x2) = x3 := by omega
    have e2 : lam * lam - (x1 + x2) = lam * lam - x1 - x2 := by omega
    rw [e1, e2] at this; exact this
  · have hx3 : Cg C.p (C.subP (C.subP (C.mulP l l) a1) a2) x3 := by
      have hx : Cg C.p (C.subP (C.subP (C.mulP l l) a1) a2) (lam * lam - x1 - x2) :=
        (C.subP_cg hp _ _).trans (((C.subP_cg hp _ _).trans (((C.mulP_cg _ _).trans (hl.mul hl)).sub ha1)).sub ha2)
      refine hx.trans ?_
      have := h2.sub (Cg.refl (x1 + x2))
      have e1 : x1 + x2 + x3 - (x1 + x2) = x3 := by omega
      have e2 : lam * lam - (x1 + x2) = lam * lam - x1 - x2 := by omega
      rw [e1, e2] at this; exact this
    -- `y3' = l (a1 - x3') - b1 ≡ lam x1 - lam x3 - y1 ≡ y3`
    have hy : Cg C.p (C.subP (C.mulP l (C.subP a1 (C.subP (C.subP (C.mulP l l) a1) a2))) b1)
        (lam * (x1 - x3) - y1) :=
      (C.subP_cg hp _ _).trans (((C.mulP_cg _ _).trans (hl.mul ((C.subP_cg hp _ _).trans (ha1.sub hx3)))).sub hb1)
    refine hy.trans ?_
    have := h3.sub (Cg.refl (lam * x3 + y1))
    have e1 : lam * x3 + y1 + y3 - (lam * x3 + y1) = y3 := by omega
    have e2 : lam * x1 - (lam * x3 + y1) = lam * (x1 - x3) - y1 := by rw [Int.mul_sub]; omega
    rw [e1, e2] at this; exact this

/-- **One row of the ladder.** The integer facts a satisfied `ec` row gives about its case flags
`fa .. fe`, point flags and coordinates, against the group law. -/
theorem add_rep (C : Curve) (hp : 1 < C.p) {A B : Point}
    {inf1 x1 y1 inf2 x2 y2 inf3 x3 y3 fa fb fc fd fe lam inv : Int}
    (hA : Rep C inf1 x1 y1 A) (hB : Rep C inf2 x2 y2 B)
    (hfa : fa = 0 ∨ fa = 1) (hfb : fb = 0 ∨ fb = 1) (hfc : fc = 0 ∨ fc = 1) (hfd : fd = 0 ∨ fd = 1)
    (hfe : fe = 0 ∨ fe = 1) (hone : fa + fb + fc + fd + fe = 1) (hinv0 : 0 ≤ inv)
    (h_a : fa = fa * inf1) (h_b1 : fb * inf1 = 0) (h_b2 : fb = fb * inf2)
    (h_c1 : (fc + fd + fe) * inf1 = 0) (h_c2 : (fc + fd + fe) * inf2 = 0)
    (h3 : inf3 = fa * inf2 + fc)
    (hcx : (fa + fb) * x3 = fa * x2 + fb * x1) (hcy : (fa + fb) * y3 = fa * y2 + fb * y1)
    (hlx : fc + fd = 1 → Cg C.p x1 x2) (hlyc : fc = 1 → Cg C.p (y1 + y2) 0)
    (hlyd : fd = 1 → Cg C.p y1 y2)
    (hs0e : fe = 1 → Cg C.p (inv * x2) (inv * x1 + 1)) (hs0d : fd = 1 → Cg C.p (2 * (inv * y1)) 1)
    (hs1e : fe = 1 → Cg C.p (lam * x2 + y1) (lam * x1 + y2))
    (hs1d : fd = 1 → Cg C.p (2 * (lam * y1)) (3 * (x1 * x1) + C.a))
    (hs2 : fd + fe = 1 → Cg C.p (lam * lam) (x1 + x2 + x3))
    (hs3 : fd + fe = 1 → Cg C.p (lam * x1) (lam * x3 + y1 + y3)) :
    Rep C inf3 x3 y3 (C.pointAdd A B) := by
  have hp0 : 0 < C.p := by omega
  have one_ne : ¬ Cg C.p 0 1 := by
    intro h
    have := Int.le_of_dvd (by decide) (show (C.p : Int) ∣ 1 by
      have := h.symm; unfold Cg at this; simpa using this)
    omega
  rcases hfa with hfa | hfa <;> rcases hfb with hfb | hfb <;> rcases hfc with hfc | hfc <;>
    rcases hfd with hfd | hfd <;> rcases hfe with hfe | hfe <;> subst hfa hfb hfc hfd hfe <;>
    simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero] at hone h_a h_b1 h_b2 h_c1 h_c2 h3 hcx hcy <;>
    try omega
  · -- `fe`: the chord
    rcases hA with ⟨h1, _⟩ | ⟨_, a1, b1, rfl, ha1, hb1, hxa, hya⟩
    · omega
    rcases hB with ⟨h1, _⟩ | ⟨_, a2, b2, rfl, ha2, hb2, hxb, hyb⟩
    · omega
    have hne : a1 ≠ a2 := by
      rintro rfl
      have h : Cg C.p (inv * x1) (inv * x1 + 1) :=
        ((Cg.refl inv).mul (hxa.symm.trans hxb)).trans (hs0e rfl)
      have := h.sub (Cg.refl (inv * x1))
      have e1 : inv * x1 - inv * x1 = 0 := by omega
      have e2 : inv * x1 + 1 - inv * x1 = 1 := by omega
      rw [e1, e2] at this
      exact one_ne this
    simp only [Curve.pointAdd, hne, ite_false]
    rw [h3]
    have hd : Cg C.p (C.subP a2 a1) (x2 - x1) := (C.subP_cg hp0 _ _).trans (hxb.sub hxa)
    have hn : Cg C.p (C.subP b2 b1) (y2 - y1) := (C.subP_cg hp0 _ _).trans (hyb.sub hya)
    have hinv : Cg C.p ((x2 - x1) * inv) 1 := by
      have := (hs0e rfl).sub (Cg.refl (inv * x1))
      have e1 : inv * x1 + 1 - inv * x1 = 1 := by omega
      have e2 : inv * x2 - inv * x1 = (x2 - x1) * inv := by rw [Int.sub_mul, Int.mul_comm x2, Int.mul_comm x1]
      rw [e1, e2] at this; exact this
    have hlam : Cg C.p (lam * (x2 - x1)) (y2 - y1) := by
      have := (hs1e rfl).sub (Cg.refl (lam * x1 + y1))
      have e1 : lam * x2 + y1 - (lam * x1 + y1) = lam * (x2 - x1) := by rw [Int.mul_sub]; omega
      have e2 : lam * x1 + y2 - (lam * x1 + y1) = y2 - y1 := by omega
      rw [e1, e2] at this; exact this
    have hl := slope_cg hp hd hn hinv hlam hinv0
    exact lineThird_rep C hp0 hxa hya hxb hl.symm (hs2 (by omega)) (hs3 (by omega))
  · -- `fd`: the tangent
    rcases hA with ⟨h1, _⟩ | ⟨_, a1, b1, rfl, ha1, hb1, hxa, hya⟩
    · omega
    rcases hB with ⟨h1, _⟩ | ⟨_, a2, b2, rfl, ha2, hb2, hxb, hyb⟩
    · omega
    have he : a1 = a2 := Cg.canon ha1 ha2 ((hxa.trans (hlx (by omega))).trans hxb.symm)
    subst he
    have hinv : Cg C.p ((2 * y1) * inv) 1 := by
      have e : 2 * (inv * y1) = (2 * y1) * inv := by rw [Int.mul_comm inv, Int.mul_assoc]
      rw [← e]; exact hs0d rfl
    have hsum : ¬ (b1 + b2) % C.p = 0 := by
      intro h0
      have hz : Cg C.p ((b1 + b2 : Nat) : Int) 0 := by
        have := cg_iff_emod.mpr (show (((b1 + b2 : Nat) : Int)) % C.p = (0 : Int) % C.p by
          rw [← Int.natCast_emod, h0]; rfl)
        exact this
      have h2y : Cg C.p (2 * y1) 0 := by
        have e : (2 * y1) = y1 + y1 := by omega
        rw [e]
        have := (hya.symm.add ((hlyd rfl).trans hyb.symm))
        exact this.trans (by rw [← Int.natCast_add]; exact hz)
      exact one_ne ((Cg.of_eq (by omega : (0 : Int) = 0 * inv)).trans ((h2y.symm.mul (Cg.refl inv)).trans hinv))
    simp only [Curve.pointAdd, ite_true, hsum, ite_false]
    rw [h3]
    have hd : Cg C.p (C.mulP 2 b1) (2 * y1) := (C.mulP_cg _ _).trans ((Cg.refl 2).mul hya)
    have hn : Cg C.p ((3 * C.mulP a1 a1 + C.a) % C.p : Nat) (3 * (x1 * x1) + C.a) := by
      rw [Int.natCast_emod]
      refine (Cg.emod _).trans ?_
      rw [Int.natCast_add, Int.natCast_mul]
      exact ((Cg.refl 3).mul ((C.mulP_cg _ _).trans (hxa.mul hxa))).add (Cg.refl _)
    have hlam : Cg C.p (lam * (2 * y1)) (3 * (x1 * x1) + C.a) := by
      have e : lam * (2 * y1) = 2 * (lam * y1) := by
        rw [← Int.mul_assoc, Int.mul_comm lam 2, Int.mul_assoc]
      rw [e]; exact hs1d rfl
    have hl := slope_cg hp hd hn hinv hlam hinv0
    exact lineThird_rep C hp0 hxa hya hxb hl.symm (hs2 (by omega)) (hs3 (by omega))
  · -- `fc`: opposite points
    rcases hA with ⟨h1, _⟩ | ⟨_, a1, b1, rfl, ha1, hb1, hxa, hya⟩
    · omega
    rcases hB with ⟨h1, _⟩ | ⟨_, a2, b2, rfl, ha2, hb2, hxb, hyb⟩
    · omega
    have he : a1 = a2 := Cg.canon ha1 ha2 ((hxa.trans (hlx (by omega))).trans hxb.symm)
    subst he
    have hsum : (b1 + b2) % C.p = 0 := by
      have h := cg_iff_emod.mp ((hya.add hyb).trans (hlyc rfl))
      rw [← Int.natCast_add, ← Int.natCast_emod] at h
      exact_mod_cast h
    simp only [Curve.pointAdd, ite_true, hsum]
    exact .inl ⟨h3, rfl⟩
  · -- `fb`: `B = O`
    rcases hB with ⟨_, rfl⟩ | ⟨h1, _⟩
    · rcases hA with ⟨h1, _⟩ | ⟨_, a1, b1, rfl, ha1, hb1, hxa, hya⟩
      · omega
      exact .inr ⟨h3, a1, b1, rfl, ha1, hb1, hcx ▸ hxa, hcy ▸ hya⟩
    · omega
  · -- `fa`: `A = O`
    rcases hA with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact Rep.congr hB h3.symm hcx.symm hcy.symm
    · omega

end Dsig.Emit.P256

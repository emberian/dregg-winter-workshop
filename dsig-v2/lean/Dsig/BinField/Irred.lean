/-
# `Dsig.BinField.Irred` — irreducible moduli give fields, and Ben-Or's criterion

Over a field `F`:

* `bezout_or_common`: a monic `a` and any `p` either have a common monic divisor of degree
  `≥ 1`, or `u a + v p = 1` (Euclid's algorithm, by strong induction on `deg a`).
* `K.domain`: if the modulus is irreducible, `F[X]/(m)` is an integral domain (Euclid's lemma).
* `irreducible_of_benOr`: Ben-Or's criterion with certificates.  If `|F| = 2^k` and for every
  `1 ≤ i ≤ deg m / 2` the element `x^(q^i) - x` of `F[X]/(m)` (with `x` the class of `X` and
  `q = |F|`) has an inverse, then `m` is irreducible.  A reducible `m` has an irreducible
  factor `h` of degree `e ≤ deg m / 2`; in the field `F[X]/(h)` of `q^e` elements
  `x^(q^e) = x` (Fermat), so the image of `x^(q^e) - x` is zero and cannot be invertible.

The hypotheses of the criterion are equalities in `K m`, decided by kernel evaluation.
-/
import Dsig.BinField.Quot

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

section Monic

variable {F : Type} [LawfulField F]

/-- The monic polynomial `X^n + Σ l_i X^i` with `n = l.length`. -/
def monic (l : List F) : Pol F := Pol.mk (l ++ [one])

/-- Divisibility in `F[X]`. -/
def PDvd (a b : Pol F) : Prop := ∃ c, b = mul a c

/-- A monic polynomial of degree `≥ 1` that is not a product of two monic polynomials of
degree `≥ 1`. -/
def Irreducible (l : List F) : Prop :=
  0 < l.length ∧ ∀ a b : List F, mul (monic a) (monic b) = monic l → a = [] ∨ b = []

theorem PDvd.refl (a : Pol F) : PDvd a a := ⟨one, (mul_one a).symm⟩

theorem PDvd.trans {a b c : Pol F} (h₁ : PDvd a b) (h₂ : PDvd b c) : PDvd a c := by
  obtain ⟨x, rfl⟩ := h₁; obtain ⟨y, rfl⟩ := h₂; exact ⟨mul x y, mul_assoc _ _ _⟩

theorem PDvd.add {a b c : Pol F} (h₁ : PDvd a b) (h₂ : PDvd a c) :
    PDvd a (CommRingOps.add b c) := by
  obtain ⟨x, rfl⟩ := h₁; obtain ⟨y, rfl⟩ := h₂
  exact ⟨CommRingOps.add x y, (left_distrib _ _ _).symm⟩

theorem PDvd.mul_right {a b : Pol F} (h : PDvd a b) (c : Pol F) : PDvd a (mul b c) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨mul x c, mul_assoc _ _ _⟩

theorem PDvd.mul_left {a b : Pol F} (h : PDvd a b) (c : Pol F) : PDvd a (mul c b) := by
  rw [mul_comm]; exact h.mul_right c

theorem one_ne_zero' : (one : F) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm

theorem isTrim_monic_list (l : List F) : IsTrim (l ++ [one]) := isTrim_concat l one_ne_zero'

theorem monic_ne_zero (l : List F) : monic l ≠ zero := fun h => by
  have := (Pol.exact h) l.length
  rw [coeff_append_length] at this
  exact one_ne_zero' this

theorem monic_inj {a b : List F} (h : monic a = monic b) : a = b := by
  have := eq_of_peq_of_isTrim (Pol.exact h) (isTrim_monic_list a) (isTrim_monic_list b)
  exact List.append_cancel_right this

/-- If a monic `h` times `c` is monic `g`, then `c` is monic of degree `deg g - deg h`. -/
theorem monic_cofactor (hl gl : List F) (c : Pol F) (h : mul (monic hl) c = monic gl) :
    ∃ cl, c = monic cl ∧ hl.length + cl.length = gl.length := by
  haveI : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  obtain ⟨x, rfl⟩ := Pol.exists_rep c
  have hx : Pol.mk (trim x) = Pol.mk x := Pol.sound (trim_peq x)
  by_cases ht : trim x = []
  · exfalso
    rw [← hx, ht, show Pol.mk ([] : List F) = zero from rfl, mul_zero] at h
    exact monic_ne_zero gl h.symm
  obtain ⟨t, l, htl, hl0⟩ := eq_concat_of_isTrim (isTrim_trim x) ht
  obtain ⟨hlen, htop⟩ := pmul_length_top (hl ++ [one]) (trim x) (by simp) ht
  have htrim : IsTrim (pmul (hl ++ [one]) (trim x)) := fun k hk => by
    rw [show k = (hl ++ [one]).length + (trim x).length - 2 by omega, htop]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    rw [coeff_append_length, one_mul, htl]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    rw [coeff_append_length]; exact hl0
  have heq : pmul (hl ++ [one]) (trim x) = gl ++ [one] :=
    eq_of_peq_of_isTrim (Pol.exact (by rw [← Pol.mk_mul, hx]; exact h)) htrim
      (isTrim_monic_list gl)
  have hl1 : l = one := by
    have h1 := congrArg (fun z => coeff z gl.length) heq
    simp only [coeff_append_length] at h1
    have hlen' := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen' hlen
    rw [show gl.length = (hl ++ [one]).length + (trim x).length - 2 by simp; omega, htop] at h1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel] at h1
    rw [coeff_append_length, one_mul, htl] at h1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel] at h1
    rw [coeff_append_length] at h1; exact h1
  refine ⟨t, ?_, ?_⟩
  · rw [← hx, htl, hl1]; rfl
  · have hlen' := congrArg List.length heq
    rw [hlen, htl] at hlen'
    simp at hlen'; omega

theorem monic_mul_length {a b g : List F} (h : mul (monic a) (monic b) = monic g) :
    a.length + b.length = g.length := by
  obtain ⟨cl, hc, hlen⟩ := monic_cofactor a g _ h
  rw [monic_inj hc]; exact hlen

theorem psmul_append (c : F) : ∀ a b : List F, psmul c (a ++ b) = psmul c a ++ psmul c b
  | [], _ => rfl
  | _ :: a, b => by simp [psmul, psmul_append c a b]

end Monic

section Bezout

variable {F : Type} [LawfulField F]

theorem bez_alg {P : Type} [LawfulCommRing P] (u v M Q il p r : P) (hr : r = sub p (mul M Q))
    (h : add (mul u (mul il r)) (mul v M) = one) :
    add (mul (sub v (mul (mul u il) Q)) M) (mul (mul u il) p) = one := by
  rw [hr, ← mul_assoc, mul_sub] at h
  rw [sub_mul, mul_assoc (mul u il) Q M, mul_comm Q M]
  rw [← h, sub_eq_add_neg, sub_eq_add_neg, add_comm (mul v M), add_assoc, add_assoc,
    add_comm (mul (mul u il) p), add_assoc]

theorem sub_of_add_eq {P : Type} [LawfulCommRing P] {p a r : P} (h : p = add a r) :
    r = sub p a := by
  rw [h]; exact (add_left_cancel (a := a) (by rw [add_sub_cancel_left])).symm

/-- Euclid: a monic `a` and any `p` have a common monic divisor of degree `≥ 1`, or are
coprime with explicit Bezout coefficients. -/
theorem bezout_or_common (al p : List F) :
    (∃ hl : List F, 0 < hl.length ∧ PDvd (monic hl) (monic al) ∧ PDvd (monic hl) (Pol.mk p)) ∨
    (∃ u v : Pol F, add (mul u (monic al)) (mul v (Pol.mk p)) = one) := by
  haveI : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  by_cases hal : al = []
  · subst hal; exact Or.inr ⟨one, zero, by rw [one_mul, zero_mul, add_zero]; rfl⟩
  let m : Modulus F := ⟨al, List.length_pos_iff.mpr hal⟩
  have hdiv := div_mod m p
  change Pol.mk p = add (mul (monic al) (Pol.mk (quotg al p))) (Pol.mk (modg al p)) at hdiv
  have hr : Pol.mk (trim (modg al p)) = Pol.mk (modg al p) := Pol.sound (trim_peq _)
  by_cases ht : trim (modg al p) = []
  · refine Or.inl ⟨al, m.pos, PDvd.refl _, ⟨Pol.mk (quotg al p), ?_⟩⟩
    rw [hdiv, ← hr, ht, show Pol.mk ([] : List F) = zero from rfl, add_zero]
  obtain ⟨t, l, htl, hl0⟩ := eq_concat_of_isTrim (isTrim_trim _) ht
  let il := LawfulField.inv l
  have hil : mul il l = one := by rw [mul_comm]; exact LawfulField.mul_inv_cancel l hl0
  let rl := psmul il t
  have hrl : monic rl = mul (Pol.C il) (Pol.mk (modg al p)) := by
    rw [← hr, htl, ← Pol.mk_psmul, psmul_append]
    show Pol.mk (psmul il t ++ [one]) = Pol.mk (psmul il t ++ [mul il l])
    rw [hil]
  have hlt : rl.length < al.length := by
    have h1 := length_trim_le (modg al p)
    rw [htl, length_modg] at h1
    simp only [rl, length_psmul]; simp at h1; omega
  have hrinv : Pol.mk (modg al p) = mul (Pol.C l) (monic rl) := by
    rw [hrl, ← mul_assoc, ← Pol.C_mul, mul_comm l il, hil, Pol.C_one, one_mul]
  rcases bezout_or_common rl (al ++ [one]) with ⟨hl, hpos, h1, h2⟩ | ⟨u, v, huv⟩
  · refine Or.inl ⟨hl, hpos, h2, ?_⟩
    rw [hdiv, hrinv]
    exact (h2.mul_right _).add (h1.mul_left _)
  · refine Or.inr ⟨sub v (mul (mul u (Pol.C il)) (Pol.mk (quotg al p))), mul u (Pol.C il), ?_⟩
    refine bez_alg u v (monic al) _ (Pol.C il) _ _ (sub_of_add_eq hdiv) ?_
    rw [← hrl]; exact huv
termination_by al.length

end Bezout

section Domain

variable {F : Type} [LawfulField F] (m : Modulus F)

theorem K.zero_ne_one : (zero : K m) ≠ one := fun h => by
  have h1 : red m one = zero := h.symm
  obtain ⟨c, hc⟩ := (red_eq_zero_iff m one).mp h1
  obtain ⟨cl, _, hlen⟩ := monic_cofactor m.low [] c hc.symm
  have := m.pos
  simp only [List.length_nil] at hlen; omega

/-- `F[X]/(m)` is an integral domain when `m` is irreducible. -/
abbrev K.domain (hirr : Irreducible m.low) : LawfulIntegralDomain (K m) where
  toLawfulCommRing := K.instLawfulCommRing m
  zero_ne_one := K.zero_ne_one m
  mul_eq_zero a b hab := by
    haveI : DecidableEq (K m) := fun a b => Classical.propDecidable (a = b)
    by_cases ha : a = zero
    · exact Or.inl ha
    right
    rcases bezout_or_common m.low a.1 with ⟨hl, hpos, ⟨c, hc⟩, h2⟩ | ⟨u, v, huv⟩
    · exfalso
      obtain ⟨cl, rfl, _⟩ := monic_cofactor hl m.low c hc.symm
      rcases hirr.2 hl cl hc.symm with h | h
      · subst h; simp at hpos
      · subst h
        rw [show monic ([] : List F) = one from rfl, mul_one] at hc
        rw [← hc] at h2
        obtain ⟨d, hd⟩ := h2
        exact ha ((red_mk_val m a).symm.trans ((red_eq_zero_iff m _).mpr ⟨d, hd⟩))
    · have h1 := congrArg (red m) huv
      rw [red_add, red_mul, red_mul, show monic m.low = Pol.mk m.full from rfl, red_full,
        red_mk_val, LawfulCommRing.mul_zero,
        LawfulCommRing.zero_add, red_one] at h1
      calc b = mul one b := (one_mul b).symm
        _ = mul (mul (red m v) a) b := by rw [h1]
        _ = zero := by rw [mul_assoc, hab, LawfulCommRing.mul_zero]

end Domain

section BenOr

variable {F : Type} [LawfulField F]

theorem exists_irreducible_factor (a : List F) (ha : 0 < a.length) :
    ∃ hl, Irreducible hl ∧ hl.length ≤ a.length ∧ PDvd (monic hl) (monic a) := by
  by_cases hirr : Irreducible a
  · exact ⟨a, hirr, Nat.le_refl _, PDvd.refl _⟩
  · have : ∃ b c : List F, mul (monic b) (monic c) = monic a ∧ b ≠ [] ∧ c ≠ [] :=
      Classical.byContradiction fun hne => hirr ⟨ha, fun b c h =>
        if hb : b = [] then Or.inl hb else
          if hc : c = [] then Or.inr hc else absurd ⟨b, c, h, hb, hc⟩ hne⟩
    obtain ⟨b, c, h, hb, hc⟩ := this
    have hlen := monic_mul_length h
    have hb' : 0 < b.length := List.length_pos_iff.mpr hb
    have hc' : 0 < c.length := List.length_pos_iff.mpr hc
    obtain ⟨hl, h1, h2, h3⟩ := exists_irreducible_factor b hb'
    exact ⟨hl, h1, by omega, h3.trans ⟨monic c, h.symm⟩⟩
termination_by a.length
decreasing_by omega

variable (m mh : Modulus F)

/-- `F[X]/(m) → F[X]/(h)`, a ring map when `h` divides `m`. -/
def Kmap (a : K m) : K mh := red mh (Pol.mk a.1)

variable {m mh} (hdvd : PDvd (Pol.mk mh.full) (Pol.mk m.full))
include hdvd

theorem Kmap_red (y : Pol F) : Kmap m mh (red m y) = red mh y := by
  induction y using Pol.ind with
  | h p =>
    show red mh (Pol.mk (modg m.low p)) = red mh (Pol.mk p)
    obtain ⟨c, hc⟩ := hdvd
    conv => rhs; rw [div_mod m p, hc]
    rw [red_add, red_mul, red_mul, red_full, LawfulCommRing.zero_mul, LawfulCommRing.zero_mul,
      LawfulCommRing.zero_add]

theorem Kmap_mul (a b : K m) : Kmap m mh (mul a b) = mul (Kmap m mh a) (Kmap m mh b) := by
  rw [← red_mk_val m a, ← red_mk_val m b, ← red_mul, Kmap_red hdvd, Kmap_red hdvd,
    Kmap_red hdvd, red_mul]

theorem Kmap_sub (a b : K m) : Kmap m mh (sub a b) = sub (Kmap m mh a) (Kmap m mh b) := by
  rw [← red_mk_val m a, ← red_mk_val m b, ← red_sub, Kmap_red hdvd, Kmap_red hdvd,
    Kmap_red hdvd, red_sub]

theorem Kmap_one : Kmap m mh one = one := by
  rw [← red_one m, Kmap_red hdvd, red_one]

theorem Kmap_X : Kmap m mh (K.X m) = K.X mh := Kmap_red hdvd Pol.X

omit hdvd in
/-- Ben-Or's irreducibility criterion over a field with `2^k` elements, with the coprimality
of `X^(q^i) - X` and `m` certified by an inverse in `F[X]/(m)` for `1 ≤ i ≤ deg m / 2`. -/
theorem irreducible_of_benOr [DecidableEq F] (els : List F) (hnd : els.Nodup)
    (hall : ∀ x : F, x ∈ els) (k : Nat) (hq : els.length = 2 ^ k) (m : Modulus F)
    (hcert : ∀ i, 1 ≤ i → 2 * i ≤ m.low.length →
      ∃ v : K m, mul v (sub (sqIter (K.X m) (k * i)) (K.X m)) = one) :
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
  rw [Kmap_mul hdvd', Kmap_sub hdvd', map_sqIter (Kmap m mh) (Kmap_mul hdvd'), Kmap_X hdvd',
    Kmap_one hdvd'] at h1
  letI := K.domain mh hirr
  have hferm : sqIter (K.X mh) (k * hl.length) = K.X mh := by
    rw [sqIter_eq, Nat.pow_mul, ← hq, ← K.length_elems mh els]
    exact fermat (K.elems mh els) (K.nodup_elems mh hnd) (K.mem_elems mh hall) _
  rw [hferm, sub_self, LawfulCommRing.mul_zero] at h1
  exact LawfulIntegralDomain.zero_ne_one h1

/-- `F[X]/(m)` is a field when `m` is irreducible and `F` is finite, with
`a⁻¹ = a^(|F|^deg m - 2)`. -/
abbrev K.field [DecidableEq F] (m : Modulus F) (hirr : Irreducible m.low) (els : List F)
    (hnd : els.Nodup) (hall : ∀ x : F, x ∈ els) : LawfulField (K m) :=
  letI := K.domain m hirr
  fieldOfFinite (K.elems m els) (K.nodup_elems m hnd) (K.mem_elems m hall)
    (fun a => if a = zero then zero else powBin a ((K.elems m els).length - 2))
    (by simp only [↓reduceIte])
    (fun a ha => by simp only [ha, ↓reduceIte]; exact powBin_eq _ _)

end BenOr

end Dsig.BinField

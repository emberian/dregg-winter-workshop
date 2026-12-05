/-
# `Dsig.BinField.Quot` — the quotient ring `F[X] / (m)` by a monic modulus

A `Modulus F` is a monic polynomial `m = X^d + Σ_{i<d} low_i X^i` of degree `d ≥ 1`, stored
by its low coefficients.  `K m` is `F[X]/(m)` with an element stored as its remainder, a list
of exactly `d` coefficients.  This is how the Rust stores `GF2_64` (64 bits) and `BinExt`
(5 limbs).

The remainder `modg` is Horner's rule from the top coefficient, where multiplication by `X`
(`mulXmod`) shifts the `d` coefficients up and folds the coefficient that leaves through
`X^d ≡ -low`.  Product in `K m` is the polynomial product followed by `modg`.

The ring laws come from the division identity `p = m · quotg p + modg p` (`div_mod`) and the
uniqueness of a remainder of length `≤ d` (`peq_of_div`): `red : Pol F → K m` is then a
surjective map preserving the operations, and `lawfulOfSurj` transports the laws of `Pol F`.
-/
import Dsig.BinField.Poly
import Dsig.BinField.Algebra

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- A monic modulus `X^d + Σ_{i<d} low_i X^i`, `d = low.length ≥ 1`. -/
structure Modulus (F : Type) where
  low : List F
  pos : 0 < low.length

section Ops

variable {F : Type} [CommRingOps F]

/-- The full coefficient list of the modulus, `low ++ [1]`. -/
def Modulus.full (m : Modulus F) : List F := m.low ++ [one]

/-- Multiply a remainder of length `d` by `X` and reduce with `X^d ≡ -low`. -/
def mulXmod (g v : List F) : List F :=
  padd (zero :: v).dropLast (psmul (neg (v.getLastD zero)) g)

/-- Add a constant to the coefficient of `X^0`. -/
def addHead (c : F) : List F → List F
  | [] => []
  | a :: v => add c a :: v

/-- Remainder modulo `X^d + low`, a list of exactly `d = low.length` coefficients. -/
def modg (g : List F) : List F → List F
  | [] => List.replicate g.length zero
  | c :: p => addHead c (mulXmod g (modg g p))

/-- Quotient modulo `X^d + low`. -/
def quotg (g : List F) : List F → List F
  | [] => []
  | _ :: p => (modg g p).getLastD zero :: quotg g p

end Ops

/-- `F[X]/(m)`: remainders, lists of exactly `deg m` coefficients. -/
def K {F : Type} (m : Modulus F) : Type := {v : List F // v.length = m.low.length}

section KRing

variable {F : Type}

theorem K.ext {m : Modulus F} {a b : K m} (h : a.1 = b.1) : a = b := Subtype.ext h

instance K.instDecidableEq {m : Modulus F} [DecidableEq F] : DecidableEq (K m) := fun a b =>
  decidable_of_iff (a.1 = b.1) ⟨K.ext, fun h => h ▸ rfl⟩

variable [LawfulCommRing F]

theorem length_mulXmod (g v : List F) (hv : v.length = g.length) :
    (mulXmod g v).length = g.length := by
  simp only [mulXmod, length_padd, length_psmul, List.length_dropLast, List.length_cons, hv]
  omega

theorem length_addHead (c : F) : ∀ v : List F, (addHead c v).length = v.length
  | [] => rfl
  | _ :: _ => rfl

theorem length_modg (g : List F) : ∀ p, (modg g p).length = g.length
  | [] => List.length_replicate
  | c :: p => by rw [modg, length_addHead, length_mulXmod g _ (length_modg g p)]

namespace K

variable {m : Modulus F}

instance instCommRingOps : CommRingOps (K m) where
  zero := ⟨List.replicate m.low.length zero, List.length_replicate⟩
  one := ⟨modg m.low [one], length_modg _ _⟩
  add a b := ⟨padd a.1 b.1, by rw [length_padd, a.2, b.2, Nat.max_self]⟩
  neg a := ⟨pneg a.1, by rw [length_pneg, a.2]⟩
  sub a b := ⟨padd a.1 (pneg b.1), by rw [length_padd, length_pneg, a.2, b.2, Nat.max_self]⟩
  mul a b := ⟨modg m.low (pmul a.1 b.1), length_modg _ _⟩

theorem add_val (a b : K m) : (add a b).1 = padd a.1 b.1 := rfl
theorem mul_val (a b : K m) : (mul a b).1 = modg m.low (pmul a.1 b.1) := rfl
theorem neg_val (a : K m) : (neg a).1 = pneg a.1 := rfl
theorem sub_val (a b : K m) : (sub a b).1 = padd a.1 (pneg b.1) := rfl
theorem zero_val : (zero : K m).1 = List.replicate m.low.length zero := rfl
theorem one_val : (one : K m).1 = modg m.low [one] := rfl

end K

end KRing

section Division

variable {F : Type} [LawfulCommRing F]

open Pol

theorem coeff_append_single (l : List F) (x : F) (n : Nat) :
    coeff (l ++ [x]) n = if n < l.length then coeff l n else if n = l.length then x else zero := by
  induction l generalizing n with
  | nil => cases n <;> simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, coeff_cons_succ, ih, List.length_cons, Nat.add_lt_add_iff_right,
        Nat.add_right_cancel_iff]

theorem coeff_replicate_zero (d n : Nat) : coeff (List.replicate d (zero : F)) n = zero := by
  induction d generalizing n with
  | zero => simp
  | succ d ih => cases n <;> simp [List.replicate_succ, ih]

theorem mk_replicate_zero (d : Nat) : Pol.mk (List.replicate d (zero : F)) = zero :=
  sound fun n => by rw [coeff_replicate_zero]; rfl

theorem mk_addHead (c : F) (v : List F) (hv : v ≠ []) :
    Pol.mk (addHead c v) = add (C c) (mk v) := by
  obtain ⟨a, v, rfl⟩ : ∃ a w, v = a :: w := by
    cases v with
    | nil => exact absurd rfl hv
    | cons a w => exact ⟨a, w, rfl⟩
  exact sound fun n => by
    show coeff (add c a :: v) n = coeff (padd [c] (a :: v)) n
    cases n <;> simp [padd]

/-- `X · v = t · (X^d + low) + mulXmod v` for a remainder `v` with top coefficient `t`. -/
theorem mk_zero_cons_eq (g v : List F) (hv : v.length = g.length) (hg : 0 < g.length) :
    Pol.mk (zero :: v) =
      add (mul (C (v.getLastD zero)) (Pol.mk (g ++ [one]))) (Pol.mk (mulXmod g v)) := by
  obtain ⟨r, t, rfl⟩ : ∃ r t, v = r ++ [t] := by
    rcases List.eq_nil_or_concat v with h | ⟨r, t, h⟩
    · subst h; simp at hv; omega
    · exact ⟨r, t, by rw [h, List.concat_eq_append]⟩
  have hd : g.length = r.length + 1 := by simp at hv; omega
  have hlast : (r ++ [t]).getLastD zero = t := by simp
  have hdrop : (zero :: (r ++ [t])).dropLast = zero :: r := by
    rw [← List.cons_append, List.dropLast_concat]
  rw [hlast, mulXmod, hlast, hdrop, ← mk_psmul, mk_add]
  refine sound fun n => ?_
  rw [coeff_padd, coeff_psmul, coeff_padd, coeff_psmul, ← List.cons_append,
    coeff_append_single, coeff_append_single, neg_mul]
  simp only [List.length_cons]
  by_cases h1 : n < r.length + 1
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    rw [add_left_comm', add_right_neg, add_zero]
  · by_cases h2 : n = r.length + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega), mul_one,
        coeff_of_length_le (zero :: r) n (by simp; omega),
        coeff_of_length_le g n (by omega), mul_zero, neg_zero, zero_add, add_zero]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero,
        coeff_of_length_le (zero :: r) n (by simp; omega),
        coeff_of_length_le g n (by omega), mul_zero, neg_zero, zero_add, add_zero]

theorem rearrange {P : Type} [LawfulCommRing P] (a x M q ct w : P) :
    add a (add (mul x (mul M q)) (add (mul ct M) w)) =
      add (mul M (add ct (mul x q))) (add a w) := by
  rw [left_distrib M, mul_comm M ct, mul_left_comm' M x q,
    add_left_comm' (mul x (mul M q)) (mul ct M) w, add_left_comm' a (mul ct M),
    add_left_comm' a (mul x (mul M q)) w, add_assoc (mul ct M)]

theorem ident_mul {P : Type} [LawfulCommRing P] (M Qp q' rp Qq Qr rr : P) :
    add (mul (mul M Qp) q') (add (mul rp (mul M Qq)) (add (mul M Qr) rr)) =
      add (mul M (add (add (mul Qp q') (mul rp Qq)) Qr)) rr := by
  rw [left_distrib M, left_distrib M, mul_assoc M Qp q', mul_left_comm' rp M Qq,
    add_assoc (add (mul M (mul Qp q')) (mul M (mul rp Qq))), add_assoc (mul M (mul Qp q'))]

variable (m : Modulus F)

/-- Division with remainder by the monic modulus. -/
theorem div_mod : ∀ p : List F, Pol.mk p =
    add (mul (Pol.mk m.full) (Pol.mk (quotg m.low p))) (Pol.mk (modg m.low p))
  | [] => by
    show Pol.mk [] = add (mul (Pol.mk m.full) (Pol.mk [])) (Pol.mk (List.replicate _ zero))
    rw [mk_replicate_zero, show Pol.mk ([] : List F) = zero from rfl, mul_zero, add_zero]
  | c :: p => by
    have hr := length_modg m.low p
    have hne : mulXmod m.low (modg m.low p) ≠ [] := by
      intro h; have := length_mulXmod m.low _ hr; rw [h] at this; have := m.pos; simp at *; omega
    rw [modg, quotg, mk_cons, div_mod p, left_distrib, ← mk_zero_cons,
      mk_zero_cons_eq m.low _ hr m.pos, mk_addHead c _ hne, mk_cons _ (quotg m.low p)]
    exact rearrange _ _ _ _ _ _

theorem sub_eq_of_add_eq {P : Type} [LawfulCommRing P] {A B r r' : P}
    (h : add A r = add B r') : sub A B = sub r' r := by
  have hA : A = add B (sub r' r) := add_right_cancel (by rw [add_assoc, sub_add_cancel, h])
  exact add_left_cancel (b := sub A B) (a := B) (by rw [add_sub_cancel_left, ← hA])

/-- A remainder of length at most `deg m` is unique. -/
theorem peq_of_div (y y' : Pol F) (r r' : List F) (hr : r.length ≤ m.low.length)
    (hr' : r'.length ≤ m.low.length)
    (h : add (mul (Pol.mk m.full) y) (Pol.mk r) = add (mul (Pol.mk m.full) y') (Pol.mk r')) :
    PEq r r' := by
  haveI : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  have hz : mul (Pol.mk m.full) (sub y y') = Pol.mk (padd r' (pneg r)) := by
    rw [mul_sub]; exact sub_eq_of_add_eq h
  by_cases hz0 : sub y y' = zero
  · rw [hz0, mul_zero] at hz
    intro n
    have hn := (exact hz.symm) n
    rw [coeff_padd, coeff_pneg, coeff_nil, ← sub_eq_add_neg] at hn
    exact (eq_of_sub_eq_zero hn).symm
  · exfalso
    obtain ⟨w, hw⟩ := exists_rep (sub y y')
    have htw : Pol.mk (trim w) = sub y y' := (sound (trim_peq w)).trans hw
    have hne : trim w ≠ [] := fun h => hz0 (by rw [← htw, h]; rfl)
    have hfull : m.full ≠ [] := by simp [Modulus.full]
    obtain ⟨hlen, htop⟩ := pmul_length_top m.full (trim w) hfull hne
    have hM : m.full.length = m.low.length + 1 := by simp [Modulus.full]
    have hMtop : coeff m.full (m.full.length - 1) = one := by
      rw [hM, Nat.add_sub_cancel, Modulus.full, coeff_append_length]
    have htrim : IsTrim (pmul m.full (trim w)) := fun k hk => by
      have hk' : k = m.full.length + (trim w).length - 2 := by omega
      rw [hk', htop, hMtop, one_mul]
      have := isTrim_trim w ((trim w).length - 1)
        (by have := List.length_pos_iff.mpr hne; omega)
      exact this
    have heq : PEq (pmul m.full (trim w)) (trim (padd r' (pneg r))) :=
      (exact (show Pol.mk (pmul m.full (trim w)) = Pol.mk (padd r' (pneg r)) by
        rw [← mk_mul, htw, hz])).trans (trim_peq _).symm
    have hl := length_eq_of_peq_of_isTrim heq htrim (isTrim_trim _)
    have h1 := length_trim_le (padd r' (pneg r))
    rw [length_padd, length_pneg] at h1
    have := List.length_pos_iff.mpr hne
    omega

theorem modg_eq_of_div {p : List F} (y : Pol F) {r : List F} (hr : r.length = m.low.length)
    (h : Pol.mk p = add (mul (Pol.mk m.full) y) (Pol.mk r)) : modg m.low p = r :=
  eq_of_peq_of_length_eq ((length_modg _ _).trans hr.symm)
    (peq_of_div m _ _ _ _ (Nat.le_of_eq (length_modg _ _)) (Nat.le_of_eq hr)
      ((div_mod m p).symm.trans h))

theorem modg_congr {p q : List F} (h : PEq p q) : modg m.low p = modg m.low q :=
  modg_eq_of_div m _ (length_modg _ _) ((sound h).trans (div_mod m q))

theorem modg_padd (p q : List F) :
    modg m.low (padd p q) = padd (modg m.low p) (modg m.low q) := by
  refine modg_eq_of_div m (add (Pol.mk (quotg m.low p)) (Pol.mk (quotg m.low q)))
    (by rw [length_padd, length_modg, length_modg, Nat.max_self]) ?_
  rw [← mk_add, ← mk_add, div_mod m p, div_mod m q, left_distrib, add_add_add_comm]

theorem modg_pneg (p : List F) : modg m.low (pneg p) = pneg (modg m.low p) := by
  refine modg_eq_of_div m (neg (Pol.mk (quotg m.low p)))
    (by rw [length_pneg, length_modg]) ?_
  rw [← mk_neg, ← mk_neg, div_mod m p, neg_add, mul_neg]

theorem modg_self (v : List F) (hv : v.length = m.low.length) : modg m.low v = v :=
  modg_eq_of_div m zero hv (by rw [mul_zero, zero_add])

theorem modg_pmul (p q : List F) :
    modg m.low (pmul p q) = modg m.low (pmul (modg m.low p) (modg m.low q)) := by
  refine modg_eq_of_div m (add (add (mul (Pol.mk (quotg m.low p)) (Pol.mk q))
      (mul (Pol.mk (modg m.low p)) (Pol.mk (quotg m.low q))))
      (Pol.mk (quotg m.low (pmul (modg m.low p) (modg m.low q))))) (length_modg _ _) ?_
  have e := div_mod m (pmul (modg m.low p) (modg m.low q))
  rw [← mk_mul] at e
  have hl : Pol.mk (pmul p q) =
      add (mul (mul (Pol.mk m.full) (Pol.mk (quotg m.low p))) (Pol.mk q))
        (add (mul (Pol.mk (modg m.low p)) (mul (Pol.mk m.full) (Pol.mk (quotg m.low q))))
          (mul (Pol.mk (modg m.low p)) (Pol.mk (modg m.low q)))) := by
    show mul (Pol.mk p) (Pol.mk q) = _
    conv => lhs; rw [div_mod m p]
    rw [right_distrib]
    congr 1
    conv => lhs; rw [div_mod m q]
    rw [left_distrib]
  rw [hl, e]
  exact ident_mul _ _ _ _ _ _ _

end Division

/-! ## The ring `K m` -/

section Ring

variable {F : Type} [LawfulCommRing F] (m : Modulus F)

/-- Reduction `F[X] → F[X]/(m)`. -/
def red : Pol F → K m :=
  Quotient.lift (s := polSetoid F) (fun p => ⟨modg m.low p, length_modg _ _⟩)
    (fun _ _ (h : PEq _ _) => K.ext (modg_congr m h))

theorem red_mk (p : List F) : red m (Pol.mk p) = ⟨modg m.low p, length_modg _ _⟩ := rfl

theorem red_add (x y : Pol F) : red m (add x y) = add (red m x) (red m y) := by
  induction x using Pol.ind; induction y using Pol.ind
  exact K.ext (modg_padd m _ _)

theorem red_neg (x : Pol F) : red m (neg x) = neg (red m x) := by
  induction x using Pol.ind
  exact K.ext (modg_pneg m _)

theorem red_sub (x y : Pol F) : red m (sub x y) = sub (red m x) (red m y) := by
  induction x using Pol.ind; induction y using Pol.ind
  exact K.ext ((modg_padd m _ _).trans (by rw [modg_pneg]; rfl))

theorem red_mul (x y : Pol F) : red m (mul x y) = mul (red m x) (red m y) := by
  induction x using Pol.ind; induction y using Pol.ind
  exact K.ext (modg_pmul m _ _)

theorem red_zero : red m zero = zero := rfl
theorem red_one : red m one = one := rfl

theorem red_mk_val (a : K m) : red m (Pol.mk a.1) = a := K.ext (modg_self m a.1 a.2)

theorem red_surj (a : K m) : ∃ x, red m x = a := ⟨_, red_mk_val m a⟩

instance K.instLawfulCommRing : LawfulCommRing (K m) :=
  lawfulOfSurj (red m) (red_surj m) (red_add m) (red_mul m) (red_neg m) (red_sub m)
    (red_zero m) (red_one m)

theorem red_full : red m (Pol.mk m.full) = zero :=
  K.ext (modg_eq_of_div m one (r := List.replicate m.low.length zero) List.length_replicate (by
    rw [mul_one, mk_replicate_zero, add_zero]))

/-- `x ≡ 0 (mod m)` iff `m` divides `x`. -/
theorem red_eq_zero_iff (x : Pol F) : red m x = zero ↔ ∃ c, x = mul (Pol.mk m.full) c := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := Pol.exists_rep x
    refine ⟨Pol.mk (quotg m.low p), ?_⟩
    have hv : modg m.low p = List.replicate m.low.length zero := congrArg Subtype.val h
    rw [div_mod m p, hv, mk_replicate_zero, add_zero]
  · rintro ⟨c, rfl⟩
    rw [red_mul, red_full, LawfulCommRing.zero_mul]

/-- The class of `X`. -/
def K.X : K m := red m Pol.X

/-- Scalar multiple in `K m`. -/
def K.smul (c : F) (a : K m) : K m := ⟨psmul c a.1, by rw [length_psmul, a.2]⟩

/-- Multiplication by `X` in `K m`. -/
def K.mulX (a : K m) : K m := ⟨mulXmod m.low a.1, length_mulXmod _ _ a.2⟩

theorem addHead_zero : ∀ v : List F, addHead zero v = v
  | [] => rfl
  | a :: v => by rw [addHead, zero_add]

theorem K.C_mul (c : F) (a : K m) : mul (red m (Pol.C c)) a = K.smul m c a := by
  conv => lhs; rw [← red_mk_val m a]
  rw [← red_mul, ← Pol.mk_psmul]
  exact K.ext (modg_self m _ (by rw [length_psmul, a.2]))

theorem K.X_mul (a : K m) : mul (K.X m) a = K.mulX m a := by
  conv => lhs; rw [← red_mk_val m a]
  rw [K.X, ← red_mul, ← Pol.mk_zero_cons]
  exact K.ext (by
    show modg m.low (zero :: a.1) = mulXmod m.low a.1
    rw [modg, modg_self m a.1 a.2, addHead_zero])

/-- Product in `K m` by Horner's rule over the coefficients of the left factor. -/
theorem K.mul_horner (b : K m) : ∀ p : List F,
    mul (red m (Pol.mk p)) b = p.foldr (fun c acc => add (K.mulX m acc) (K.smul m c b)) zero
  | [] => LawfulCommRing.zero_mul b
  | c :: p => by
    rw [Pol.mk_cons, red_add, red_mul, right_distrib, mul_assoc, K.C_mul, ← K.X, K.X_mul,
      K.mul_horner b p, List.foldr_cons, add_comm]

end Ring

/-! ## The elements of `K m` -/

section Elements

variable {F : Type}

/-- All length-`n` lists over `els`. -/
def allVecs (els : List F) : (n : Nat) → List {v : List F // v.length = n}
  | 0 => [⟨[], rfl⟩]
  | n + 1 => els.flatMap fun c => (allVecs els n).map fun v => ⟨c :: v.1, by simp [v.2]⟩

theorem length_flatMap_const {α β : Type} (f : α → List β) (L : Nat) (hf : ∀ a, (f a).length = L) :
    ∀ l : List α, (l.flatMap f).length = l.length * L
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f L hf l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem nodup_flatMap {α β : Type} (f : α → List β) (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a a', a ≠ a' → ∀ b, b ∈ f a → b ∉ f a') :
    ∀ l : List α, l.Nodup → (l.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, nodup_flatMap f hf hdisj l hl, fun b hb b' hb' hbb => ?_⟩
    obtain ⟨a', ha', hb''⟩ := List.mem_flatMap.mp hb'
    exact hdisj a a' (fun h => ha (h ▸ ha')) b hb (hbb ▸ hb'')

theorem length_allVecs (els : List F) : ∀ n, (allVecs els n).length = els.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [allVecs, length_flatMap_const _ ((allVecs els n).length) (fun _ => List.length_map ..),
      length_allVecs els n, Nat.pow_succ, Nat.mul_comm]

theorem nodup_allVecs {els : List F} (h : els.Nodup) : ∀ n, (allVecs els n).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n + 1 => by
    refine nodup_flatMap _ (fun c => ?_) (fun c c' hcc v hv hv' => ?_) els h
    · exact nodup_map_injective (nodup_allVecs h n) fun v w hvw => by
        apply Subtype.ext; have := congrArg Subtype.val hvw; simp at this; exact this
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      obtain ⟨w', _, hw'⟩ := List.mem_map.mp hv'
      have := congrArg (fun v => v.1.head?) hw'
      simp at this
      exact hcc this.symm
where
  nodup_map_injective {α β : Type} {l : List α} (hl : l.Nodup) {f : α → β}
      (hf : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hl⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact ha (hf _ _ hfb ▸ hb)

theorem mem_allVecs {els : List F} (hall : ∀ x : F, x ∈ els) :
    ∀ n (v : {v : List F // v.length = n}), v ∈ allVecs els n
  | 0, ⟨[], _⟩ => List.mem_singleton.mpr rfl
  | n + 1, ⟨c :: w, hw⟩ => by
    refine List.mem_flatMap.mpr ⟨c, hall c, List.mem_map.mpr ⟨⟨w, by simpa using hw⟩, ?_, rfl⟩⟩
    exact mem_allVecs hall n _

/-- The elements of `K m`, listed from the elements of `F`. -/
def K.elems (m : Modulus F) (els : List F) : List (K m) := allVecs els m.low.length

theorem K.length_elems (m : Modulus F) (els : List F) :
    (K.elems m els).length = els.length ^ m.low.length := length_allVecs els _

theorem K.nodup_elems (m : Modulus F) {els : List F} (h : els.Nodup) : (K.elems m els).Nodup :=
  nodup_allVecs h _

theorem K.mem_elems (m : Modulus F) {els : List F} (hall : ∀ x : F, x ∈ els) (a : K m) :
    a ∈ K.elems m els := mem_allVecs hall _ a

end Elements

end Dsig.BinField

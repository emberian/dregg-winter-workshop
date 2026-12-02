/-!
# SandwichPIR / InsPIRe ring packing: automorphism homomorphism, trace projection, KS error bound

(Header filled at the end of development; see the Rust module
`crates/dark-pouw/src/sandwich_pack.rs` for the implementation this file reasons about.)
-/

namespace Hfhss.SandwichPack

/-! ## Coefficient-list polynomials over `Z` (trailing-zero-normalized) -/

/-- Coefficient at degree `i` (`0` outside the list). -/
def coeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, i + 1 => coeff t i

/-- Drop trailing zeros: the canonical representative of a coefficient function. -/
def pnorm : List Int → List Int
  | [] => []
  | a :: t => if pnorm t = [] ∧ a = 0 then [] else a :: pnorm t

theorem pnorm_cons_nil (a : Int) (t : List Int) (h : pnorm t = []) :
    pnorm (a :: t) = if a = 0 then [] else [a] := by
  simp only [pnorm, h]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

theorem pnorm_cons_cons (a : Int) (t : List Int) (r : List Int) (h : pnorm t = r) (hr : r ≠ []) :
    pnorm (a :: t) = a :: r := by
  simp only [pnorm, h]
  simp [hr]

theorem pnorm_of_zero (p : List Int) (h : ∀ i, coeff p i = 0) : pnorm p = [] := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 0 := h 0
    have ht : ∀ i, coeff t i = 0 := fun i => h (i + 1)
    subst ha
    rw [pnorm_cons_nil 0 t (ih ht)]; simp

theorem pnorm_all_zero (p : List Int) (h : pnorm p = []) : ∀ i, coeff p i = 0 := by
  induction p with
  | nil => intro i; cases i <;> rfl
  | cons a t ih =>
    by_cases h1 : pnorm t = []
    · rw [pnorm_cons_nil a t h1] at h
      by_cases ha : a = 0
      · subst ha
        intro i
        cases i with
        | zero => rfl
        | succ i => exact (ih h1 i).symm ▸ rfl
      · rw [if_neg ha] at h; exact absurd h (by simp)
    · rw [pnorm_cons_cons a t (pnorm t) rfl h1] at h; exact absurd h (by simp)

theorem coeff_pnorm (p : List Int) : ∀ i, coeff (pnorm p) i = coeff p i := by
  induction p with
  | nil => intro i; cases i <;> rfl
  | cons a t ih =>
    intro i
    by_cases h1 : pnorm t = []
    · rw [pnorm_cons_nil a t h1]
      by_cases ha : a = 0
      · subst ha
        show coeff ([] : List Int) i = coeff (0 :: t) i
        cases i with
        | zero => rfl
        | succ i =>
          simp only [coeff]
          exact (pnorm_all_zero t h1 i).symm
      · cases i with
        | zero => rw [if_neg ha]; rfl
        | succ i =>
          rw [if_neg ha]
          simp only [coeff]
          exact (pnorm_all_zero t h1 i).symm
    · rw [pnorm_cons_cons a t (pnorm t) rfl h1]
      cases i with
      | zero => rfl
      | succ i => exact ih i

/-- Canonical lists with equal coefficient functions are equal. -/
theorem pnorm_ext (p q : List Int) (h : ∀ i, coeff p i = coeff q i) : pnorm p = pnorm q := by
  induction p generalizing q with
  | nil =>
    have hq : ∀ i, coeff q i = 0 := fun i => by rw [← h i]; cases i <;> rfl
    rw [pnorm_of_zero q hq]
    rfl
  | cons a p ih =>
    cases q with
    | nil =>
      have hp : ∀ i, coeff (a :: p) i = 0 := fun i => by rw [h i]; cases i <;> rfl
      rw [pnorm_of_zero _ hp]
      rfl
    | cons b q =>
      have hab : a = b := by
        have := h 0
        simpa [coeff] using this
      subst hab
      have htp : pnorm p = pnorm q :=
        ih q fun i => by
          have := h (i + 1)
          simpa [coeff] using this
      by_cases h1 : pnorm p = []
      · rw [pnorm_cons_nil a p h1, pnorm_cons_nil a q (by rw [← htp]; exact h1)]
      · have h2 : pnorm q ≠ [] := by rw [← htp]; exact h1
        rw [pnorm_cons_cons a p (pnorm p) rfl h1, pnorm_cons_cons a q (pnorm q) rfl h2, htp]


theorem pnorm_idem (p : List Int) : pnorm (pnorm p) = pnorm p := pnorm_ext _ _ (coeff_pnorm p)

/-- Extensionality for `pnorm`-fixed (canonical) polynomial expressions. -/
theorem eq_of_coeff_of_fixed (p q : List Int) (h : ∀ i, coeff p i = coeff q i)
    (hp : pnorm p = p) (hq : pnorm q = q) : p = q := by
  rw [← hp, ← hq]
  exact pnorm_ext p q h

/-! ## Operations (normalized) -/

/-- Raw pointwise addition. -/
def paddRaw : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: paddRaw p q

def padd (p q : List Int) : List Int := pnorm (paddRaw p q)

/-- Raw multiplication: `(a + X*p) * q = a*q + X*(p*q)`. -/
def pmulRaw : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => paddRaw (q.map (fun x => a * x)) (0 :: pmulRaw p q)

def pmul (p q : List Int) : List Int := pnorm (pmulRaw p q)

/-- `X^e`. -/
def xpow (e : Nat) : List Int := List.replicate e 0 ++ [1]

/-- Substitute `X := F`. -/
def substRaw (F p : List Int) : List Int :=
  pnorm
    (match p with
    | [] => []
    | c :: t => paddRaw [c] (pmulRaw F (substRaw F t)))

/-- The automorphism `tau_l : X -> X^l` (canonical output). -/
def tau (l : Nat) (p : List Int) : List Int := substRaw (xpow l) p

/-- `X^n + 1`. -/
def xnp1 (n : Nat) : List Int := pnorm (paddRaw (xpow n) [1])

theorem coeff_paddRaw (p q : List Int) : ∀ i, coeff (paddRaw p q) i = coeff p i + coeff q i := by
  induction p generalizing q with
  | nil => intro i; cases i <;> simp [coeff, paddRaw]
  | cons a p ih =>
    cases q with
    | nil => intro i; cases i <;> simp [coeff, paddRaw]
    | cons b q =>
      intro i
      cases i with
      | zero => simp [coeff, paddRaw]
      | succ i => simp [coeff, paddRaw]; exact ih q i

theorem coeff_padd (p q : List Int) (i : Nat) : coeff (padd p q) i = coeff p i + coeff q i := by
  simp only [padd, coeff_pnorm]
  exact coeff_paddRaw p q i

theorem padd_comm (p q : List Int) : padd p q = padd q p := by
  apply pnorm_ext
  intro i
  rw [coeff_paddRaw, coeff_paddRaw]
  omega

theorem padd_assoc (p q r : List Int) : padd (padd p q) r = padd p (padd q r) := by
  apply pnorm_ext
  intro i
  rw [coeff_paddRaw, coeff_padd, coeff_paddRaw, coeff_padd]
  omega

/-- Pointwise zero mapped sums vanish. -/
theorem sum_map_zero (l : List Nat) (f : Nat → Int) (h : ∀ j ∈ l, f j = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp)]
    have ihl := ih (fun j hj => h j (List.mem_cons.mpr (Or.inr hj)))
    omega

/-- A mapped range sum where only index `k` can be nonzero (function-valued term). -/
theorem sum_map_ite_eq (f : Nat → Int) (m k : Nat) :
    ((List.range m).map (fun j => if j = k then f j else 0)).sum = if k < m then f k else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hk : k = m + 1
    · subst hk
      have hz : ((List.range m).map (fun j => if j = m + 1 then f j else 0)).sum = 0 := by
        apply sum_map_zero
        intro j hj
        have : j < m := List.mem_range.mp hj
        rw [if_neg (by omega)]
      rw [hz]
      simp
    · rw [ih]
      rcases Nat.lt_trichotomy k m with h2 | h2 | h2
      · have h3 : ¬m = k := by omega
        rw [if_pos h2, if_neg h3, if_pos (by omega : k < m + 1)]
        simp
      · rw [h2]
        rw [if_neg (Nat.lt_irrefl m), if_pos rfl, if_pos (Nat.lt_succ_self m)]
        simp
      · have h3 : ¬m = k := by omega
        rw [if_neg (by omega : ¬k < m), if_neg h3, if_neg (by omega : ¬k < m + 1)]
        simp

theorem coeff_xpow (e : Nat) : ∀ i, coeff (xpow e) i = if i = e then 1 else 0 := by
  induction e with
  | zero => intro i; cases i with | zero => rfl | succ i => simp [xpow, coeff]
  | succ e ih =>
    intro i
    have hx : xpow (e + 1) = 0 :: xpow e := by simp [xpow, List.replicate_succ]
    rw [hx]
    cases i with
    | zero => simp [coeff, ih e, Nat.succ_ne_zero]
    | succ i => simp [coeff, ih i]

theorem coeff_map_scale (a : Int) (q : List Int) : ∀ i, coeff (q.map (fun x => a * x)) i = a * coeff q i := by
  induction q with
  | nil => intro i; cases i <;> simp [coeff, Int.mul_zero]
  | cons b q ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeff_pmulRaw (p q : List Int) : ∀ i,
    coeff (pmulRaw p q) i = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum := by
  induction p generalizing q with
  | nil =>
    intro i
    have hz : ((List.range (i + 1)).map (fun j => coeff ([] : List Int) (i - j) * coeff q j)).sum = 0 := by
      apply sum_map_zero
      intro j _
      simp [coeff]
    rw [hz]
    rfl
  | cons a p ih =>
    intro i
    have hrw : pmulRaw (a :: p) q = paddRaw (q.map (fun x => a * x)) (0 :: pmulRaw p q) := rfl
    rw [hrw, coeff_paddRaw, coeff_map_scale]
    cases i with
    | zero =>
      show a * coeff q 0 + coeff (0 :: pmulRaw p q) 0 = _
      rw [List.range_one, List.map_singleton, List.sum_singleton]
      simp [coeff]
    | succ i =>
      rw [show coeff (0 :: pmulRaw p q) (i + 1) = coeff (pmulRaw p q) i from rfl, ih q i,
          List.range_succ (n := i + 1), List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      have hm : (List.range (i + 1)).map (fun j => coeff (a :: p) (i + 1 - j) * coeff q j)
          = (List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j) := by
        apply List.map_congr_left
        intro j hj
        have hjr : j < i + 1 := List.mem_range.mp hj
        have hji : i + 1 - j = (i - j) + 1 := by omega
        rw [hji]
        rfl
      rw [hm, show i + 1 - (i + 1) = 0 from Nat.sub_self (i + 1)]
      show a * coeff q (i + 1) + ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum
        = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum
          + a * coeff q (i + 1)
      omega

theorem coeff_pmul (p q : List Int) (i : Nat) :
    coeff (pmul p q) i = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum := by
  simp only [pmul, coeff_pnorm]
  exact coeff_pmulRaw p q i

/-- Multiplying by a monomial shifts coefficients. -/
theorem coeff_pmul_xpow (c : Nat) (p : List Int) (i : Nat) :
    coeff (pmul (xpow c) p) i = if c ≤ i then coeff p (i - c) else 0 := by
  rw [coeff_pmul]
  by_cases hc : c ≤ i
  · have hm : List.map (fun j => coeff (xpow c) (i - j) * coeff p j) (List.range (i + 1))
        = List.map (fun j => if j = i - c then coeff p j else 0) (List.range (i + 1)) := by
      apply List.map_congr_left
      intro j hj
      have hjr : j < i + 1 := List.mem_range.mp hj
      rw [coeff_xpow]
      by_cases h : i - j = c
      · have hjc : j = i - c := by omega
        rw [if_pos h, if_pos hjc]
        simp
      · have hjc : ¬j = i - c := by omega
        rw [if_neg h, if_neg hjc]
        simp
    rw [hm, sum_map_ite_eq, if_pos (show i - c < i + 1 by omega), if_pos hc]
  · have hz : ((List.range (i + 1)).map (fun j => coeff (xpow c) (i - j) * coeff p j)).sum = 0 := by
      apply sum_map_zero
      intro j hj
      have hjr : j < i + 1 := List.mem_range.mp hj
      rw [coeff_xpow, if_neg (show ¬(i - j = c) by omega)]
      simp
    rw [hz, if_neg hc]

theorem tau_pnorm_fixed (l : Nat) : ∀ (p : List Int), pnorm (tau l p) = tau l p := by
  intro p
  induction p with
  | nil => rfl
  | cons c t _ =>
    show pnorm (pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t))))
      = pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t)))
    exact pnorm_idem _

theorem padd_pnorm_fixed (p q : List Int) : pnorm (padd p q) = padd p q := by
  delta padd
  exact pnorm_idem _

theorem pmul_pnorm_fixed (p q : List Int) : pnorm (pmul p q) = pmul p q := by
  delta pmul
  exact pnorm_idem _

/-! ## The automorphism `tau_l` -/

theorem sum_map_add (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem coeff_pmulRaw_xpow (c : Nat) (p : List Int) (i : Nat) :
    coeff (pmulRaw (xpow c) p) i = if c ≤ i then coeff p (i - c) else 0 := by
  induction c generalizing i with
  | zero =>
    show coeff (paddRaw (p.map (fun x => (1 : Int) * x)) (0 :: pmulRaw ([] : List Int) p)) i = _
    rw [coeff_paddRaw, coeff_map_scale]
    cases i with
    | zero => simp [coeff, paddRaw]
    | succ i =>
      have h2 : coeff (0 :: pmulRaw ([] : List Int) p) (i + 1) = 0 := rfl
      show (1 : Int) * coeff p (i + 1) + coeff (0 :: pmulRaw ([] : List Int) p) (i + 1)
          = coeff p (i + 1)
      omega
  | succ c ih =>
    have hx : xpow (c + 1) = 0 :: xpow c := by simp [xpow, List.replicate_succ]
    show coeff (pmulRaw (xpow (c + 1)) p) i = _
    rw [hx]
    show coeff (paddRaw (p.map (fun x => (0 : Int) * x)) (0 :: pmulRaw (xpow c) p)) i = _
    rw [coeff_paddRaw, coeff_map_scale]
    have hz : ∀ k, (0 : Int) * coeff p k = 0 := fun k => by omega
    cases i with
    | zero =>
      show (0 : Int) * coeff p 0 + coeff (0 :: pmulRaw (xpow c) p) 0 = _
      rw [show coeff (0 :: pmulRaw (xpow c) p) 0 = 0 from rfl, hz 0]
      rfl
    | succ i =>
      rw [show coeff (0 :: pmulRaw (xpow c) p) (i + 1) = coeff (pmulRaw (xpow c) p) i from rfl, ih i,
        hz (i + 1)]
      by_cases hc : c ≤ i
      · rw [if_pos hc, if_pos (show c + 1 ≤ i + 1 by omega)]
        show (0 : Int) + coeff p (i - c) = coeff p (i + 1 - (c + 1))
        rw [show i + 1 - (c + 1) = i - c from by omega]
        omega
      · rw [if_neg hc, if_neg (show ¬c + 1 ≤ i + 1 by omega)]
        rfl

/-- The `tau_l` coefficient action: gathers coefficients whose index is a multiple of `l`. -/
theorem coeff_tau (l : Nat) (hl : 0 < l) (p : List Int) (i : Nat) :
    coeff (tau l p) i = if l ∣ i then coeff p (i / l) else 0 := by
  induction p generalizing i with
  | nil =>
    by_cases hd : l ∣ i
    · rw [if_pos hd]; cases i <;> rfl
    · rw [if_neg hd]; rfl
  | cons c t ih =>
    have key : ∀ j, coeff (substRaw (xpow l) t) j = coeff (tau l t) j := fun j => rfl
    show coeff (pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t)))) i = _
    rw [coeff_pnorm, coeff_paddRaw]
    cases i with
    | zero =>
      show coeff [c] 0 + coeff (pmulRaw (xpow l) (substRaw (xpow l) t)) 0
        = if l ∣ 0 then coeff (c :: t) (0 / l) else 0
      rw [coeff_pmulRaw_xpow l (substRaw (xpow l) t) 0, if_neg (show ¬l ≤ 0 by omega),
        if_pos (Nat.dvd_zero l), show 0 / l = 0 from Nat.zero_div l]
      show (c : Int) + 0 = c
      omega
    | succ i =>
      rw [show coeff [c] (i + 1) = 0 from rfl,
        coeff_pmulRaw_xpow l (substRaw (xpow l) t) (i + 1), key]
      by_cases hlile : l ≤ i + 1
      · rw [if_pos hlile]
        by_cases hd : l ∣ i + 1
        · have hd2 : l ∣ i + 1 - l := by
            rcases hd with ⟨w, hw⟩
            refine ⟨w - 1, ?_⟩
            rw [hw, ← Nat.mul_sub_one l w]
          rw [if_pos hd, ih (i + 1 - l), if_pos hd2]
          rcases hd with ⟨w, hw⟩
          have hw1 : 1 ≤ w := by
            rcases Nat.eq_zero_or_pos w with hw0 | hw0
            · rw [hw0, Nat.mul_zero] at hw; omega
            · omega
          have hdiv1 : (i + 1) / l = w := by rw [hw]; exact Nat.mul_div_cancel_left w hl
          have hsub : i + 1 - l = l * (w - 1) := by rw [hw, ← Nat.mul_sub_one l w]
          have hdiv2 : (i + 1 - l) / l = w - 1 := by
            rw [hsub]; exact Nat.mul_div_cancel_left (w - 1) hl
          rw [hdiv1, hdiv2, show w = (w - 1) + 1 from by omega]
          show (0 : Int) + coeff t (w - 1) = coeff t (w - 1)
          omega
        · rw [if_neg hd, ih (i + 1 - l)]
          have hd2 : ¬l ∣ i + 1 - l := by
            intro hc
            refine hd ?_
            rw [show i + 1 = (i + 1 - l) + l from by omega]
            exact Nat.dvd_add hc (Nat.dvd_refl l)
          rw [if_neg hd2]
          show (0 : Int) + 0 = 0
          omega
      · rw [if_neg hlile, if_neg (show ¬l ∣ i + 1 by
          intro hc; exact hlile (Nat.le_of_dvd (Nat.succ_pos i) hc))]
        show (0 : Int) + 0 = 0
        omega

theorem tau_add (l : Nat) (hl : 0 < l) (p q : List Int) :
    tau l (padd p q) = padd (tau l p) (tau l q) := by
  have h : ∀ i, coeff (tau l (padd p q)) i = coeff (padd (tau l p) (tau l q)) i := by
    intro i
    rw [coeff_tau l hl (padd p q), coeff_padd, coeff_padd, coeff_tau l hl p, coeff_tau l hl q]
    by_cases hd : l ∣ i <;> simp [hd]
  exact eq_of_coeff_of_fixed _ _ h (tau_pnorm_fixed l _) (padd_pnorm_fixed _ _)
end Hfhss.SandwichPack

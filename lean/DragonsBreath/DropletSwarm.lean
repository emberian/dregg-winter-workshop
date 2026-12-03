import DragonsBreath.Algebra

/-!
# Droplet-swarm ramp masking and Reed-Solomon decoding

Algebraic core of the droplet protocol, over an arbitrary field `K` (`Fld K`).

A *ramp polynomial* has `T` random low coefficients and the secret as its degree-`T` coefficient.
A droplet is its evaluation at a point of the support.

* `t_collusion_privacy`: for any `T` distinct evaluation points, any two secrets, and any ramp
  randomness for the first secret, there is exactly one ramp randomness for the second secret that
  produces the same `T` evaluations. Hence the joint distribution of any `T` droplets does not
  depend on the secret. The witness is computed by Lagrange interpolation
  (`rampRandomnessExtractor`).
* `droplet_reconstruction_exact`: multiplying a ramp polynomial by a weight-column polynomial is an
  exact polynomial product; subtracting the product with the known mask part leaves exactly `x`
  times the column coefficients.
* `codeword_eq_of_close`: two codewords (coefficient lists of the code dimension `d`, evaluated at
  `n` distinct points) that are each within `e` errors of one received word coincide whenever
  `d + 2 e <= n`.
* `slash_cert_sound`: consequence for response certificates. If the received word is within `e`
  errors of both the true codeword and the decoded one, they are the same codeword, so a response
  equal to the true codeword is never reported as a mismatch.

Scope: these are algebraic statements. The confidentiality of a published certificate, and the
uniform sampling of ramp randomness, are outside this model. Evaluation points need only be
pairwise distinct here; requiring them to be nonzero is an operational choice of the protocol.
The M31 instantiations use `Fin (2^31 - 1)` as a field.
-/

namespace DragonsBreath.DropletSwarm

open Lean.Grind DragonsBreath

universe u v w

section Poly

variable {K : Type u} [Fld K]

/-- Evaluation of a coefficient list (constant term first). -/
def eval : List K → K → K
  | [], _ => 0
  | c :: cs, z => c + z * eval cs z

/-- Coefficient `i`, zero beyond the end of the list. -/
def coef (p : List K) (i : Nat) : K := p.getD i 0

/-- Sum of polynomials, padding the shorter list with zeros. -/
def padd : List K → List K → List K
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a polynomial. -/
def scale (c : K) (p : List K) : List K := p.map (fun x => c * x)

/-- Product of polynomials. -/
def pmul : List K → List K → List K
  | [], _ => []
  | a :: p, q => padd (scale a q) (0 :: pmul p q)

/-- Difference of polynomials. -/
def psub (p q : List K) : List K := padd p (scale (-1) q)

@[simp] theorem eval_nil (z : K) : eval ([] : List K) z = 0 := rfl
@[simp] theorem eval_cons (c : K) (cs : List K) (z : K) : eval (c :: cs) z = c + z * eval cs z := rfl

theorem padd_nil_right : ∀ p : List K, padd p [] = p
  | [] => rfl
  | _ :: _ => rfl

theorem eval_padd : ∀ (p q : List K) (z : K), eval (padd p q) z = eval p z + eval q z
  | [], q, z => by simp [padd]; grind
  | a :: p, [], z => by simp [padd]; grind
  | a :: p, b :: q, z => by
    simp only [padd, eval_cons, eval_padd p q z]
    grind

theorem length_padd : ∀ (p q : List K), (padd p q).length = max p.length q.length
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, length_padd p q]

theorem coef_padd : ∀ (p q : List K) (i : Nat), coef (padd p q) i = coef p i + coef q i
  | [], q, i => by simp [padd, coef]; grind
  | a :: p, [], i => by simp [padd, coef]; grind
  | a :: p, b :: q, i => by
    cases i with
    | zero => simp [padd, coef]
    | succ i =>
      have := coef_padd p q i
      simp only [coef, padd, List.getD_cons_succ] at this ⊢
      exact this

@[simp] theorem eval_scale (c : K) : ∀ (p : List K) (z : K), eval (scale c p) z = c * eval p z
  | [], z => by simp [scale]; grind
  | a :: p, z => by
    have := eval_scale c p z
    simp only [scale, List.map_cons, eval_cons] at this ⊢
    rw [this]; grind

@[simp] theorem length_scale (c : K) (p : List K) : (scale c p).length = p.length := by
  simp [scale]

theorem coef_scale (c : K) : ∀ (p : List K) (i : Nat), coef (scale c p) i = c * coef p i
  | [], i => by simp [scale, coef]; grind
  | a :: p, i => by
    cases i with
    | zero => simp [scale, coef]
    | succ i =>
      have := coef_scale c p i
      simp only [coef, scale, List.map_cons, List.getD_cons_succ] at this ⊢
      exact this

theorem eval_pmul : ∀ (p q : List K) (z : K), eval (pmul p q) z = eval p z * eval q z
  | [], q, z => by simp [pmul]; grind
  | a :: p, q, z => by
    simp only [pmul, eval_padd, eval_scale, eval_cons, eval_pmul p q z]
    grind

theorem eval_psub (p q : List K) (z : K) : eval (psub p q) z = eval p z - eval q z := by
  rw [psub, eval_padd, eval_scale]; grind

theorem coef_psub (p q : List K) (i : Nat) : coef (psub p q) i = coef p i - coef q i := by
  rw [psub, coef_padd, coef_scale]; grind

theorem eval_append_single (p : List K) (x z : K) :
    eval (p ++ [x]) z = eval p z + z ^ p.length * x := by
  induction p with
  | nil => simp; grind
  | cons c cs ih =>
    simp only [List.cons_append, eval_cons, ih, List.length_cons]
    grind

end Poly

/-! ## Roots of polynomials -/

section Roots

variable {K : Type u} [Fld K]

theorem nodup_map_inj {α : Type v} {β : Type w} (f : α → β) (hf : Function.Injective f) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hab hfab => hab (hf hfab)) h

/-- Division by `X - a`: quotient and remainder, by synthetic division. -/
def divLin (a : K) : List K → List K × K
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: d :: cs =>
    let qr := divLin a (d :: cs)
    (qr.2 :: qr.1, c + a * qr.2)

theorem divLin_eval (a : K) : ∀ (p : List K) (z : K),
    eval p z = (z - a) * eval (divLin a p).1 z + (divLin a p).2
  | [], z => by simp [divLin]; grind
  | [c], z => by simp [divLin]; grind
  | c :: d :: cs, z => by
    have ih := divLin_eval a (d :: cs) z
    simp only [divLin, eval_cons] at ih ⊢
    rw [ih]
    grind

theorem divLin_length (a : K) : ∀ p : List K, (divLin a p).1.length = p.length - 1
  | [] => rfl
  | [c] => rfl
  | c :: d :: cs => by
    have ih := divLin_length a (d :: cs)
    simp only [divLin, List.length_cons] at ih ⊢
    omega

theorem divLin_zero (a : K) : ∀ p : List K,
    (∀ c ∈ (divLin a p).1, c = 0) → (divLin a p).2 = 0 → ∀ c ∈ p, c = 0
  | [], _, _ => by simp
  | [c], _, hr => by
    intro x hx
    simp at hx
    simp [divLin] at hr
    rw [hx]; exact hr
  | c :: d :: cs, hq, hr => by
    have hq' : (divLin a (d :: cs)).2 = 0 := hq _ (by simp [divLin])
    have ih := divLin_zero a (d :: cs) (fun x hx => hq x (by simp [divLin, hx])) hq'
    intro x hx
    simp only [divLin] at hr
    rw [hq'] at hr
    have hc : c = 0 := by grind
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact hc
    · exact ih x h

/-- A coefficient list with at least as many distinct roots as coefficients is zero. -/
theorem roots_bound : ∀ (S : List K) (p : List K), S.Nodup → (∀ s ∈ S, eval p s = 0) →
    p.length ≤ S.length → ∀ c ∈ p, c = 0
  | [], p, _, _, hl => by
    intro c hc
    have : p = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    rw [this] at hc; simp at hc
  | a :: S, p, hnd, hroot, hl => by
    have hnd' := List.nodup_cons.mp hnd
    have hr : (divLin a p).2 = 0 := by
      have := divLin_eval a p a
      rw [hroot a (by simp)] at this
      grind
    have hq : ∀ s ∈ S, eval (divLin a p).1 s = 0 := by
      intro s hs
      have h1 := divLin_eval a p s
      rw [hroot s (List.mem_cons_of_mem a hs), hr] at h1
      have h2 : (s - a) * eval (divLin a p).1 s = 0 := by grind
      rcases Fld.mul_eq_zero h2 with h | h
      · exact absurd (Fld.eq_of_sub_eq_zero h) (fun e => hnd'.1 (e ▸ hs))
      · exact h
    have hlen : (divLin a p).1.length ≤ S.length := by
      rw [divLin_length]; simp at hl; omega
    exact divLin_zero a p (roots_bound S _ hnd'.2 hq hlen) hr

theorem eq_of_psub_zero : ∀ (p q : List K), p.length = q.length →
    (∀ c ∈ psub p q, c = 0) → p = q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: p, b :: q, h, hz => by
    have h1 : p.length = q.length := by simpa using h
    have e1 : a + -1 * b = 0 := hz _ (by simp [psub, padd, scale])
    have ih := eq_of_psub_zero p q h1 (fun c hc => hz c (by simp [psub, padd, scale] at hc ⊢; exact Or.inr hc))
    have : a = b := by grind
    rw [this, ih]

/-- Two coefficient lists of equal length that agree on at least that many distinct points are
equal. -/
theorem eq_of_agree (S : List K) (hnd : S.Nodup) (p q : List K) (hlen : p.length = q.length)
    (hS : p.length ≤ S.length) (h : ∀ s ∈ S, eval p s = eval q s) : p = q := by
  apply eq_of_psub_zero p q hlen
  apply roots_bound S (psub p q) hnd
  · intro s hs; rw [eval_psub, h s hs]; grind
  · rw [psub, length_padd]; simp; omega

end Roots

/-! ## Unique decoding -/

section Decoding

variable {K : Type u} [Fld K] [DecidableEq K]

/-- Number of positions where the codeword of `p` (evaluated at the points `a`) differs from the
received word `w`. -/
def errs {n : Nat} (a : Fin n → K) (w : Fin n → K) (p : List K) : Nat :=
  (List.finRange n).countP (fun i => eval p (a i) != w i)

theorem countP_or_le {α : Type} {P Q R : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, R x = true → P x = true ∨ Q x = true) →
    l.countP R ≤ l.countP P + l.countP Q
  | [], _ => by simp
  | x :: l, h => by
    have ih := countP_or_le (P := P) (Q := Q) (R := R) (l := l) (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    cases hR : R x <;> cases hP : P x <;> cases hQ : Q x <;> simp_all <;> omega

/-- Two dimension-`d` codewords within `e` errors of one received word coincide when
`d + 2 e <= n`. -/
theorem codeword_eq_of_close {n d e : Nat} (a : Fin n → K) (ha : Function.Injective a)
    (p q : List K) (hp : p.length = d) (hq : q.length = d) (hn : d + 2 * e ≤ n) (w : Fin n → K)
    (hpErr : errs a w p ≤ e) (hqErr : errs a w q ≤ e) : p = q := by
  let agree : Fin n → Bool := fun i => eval p (a i) == eval q (a i)
  let L := (List.finRange n).filter agree
  have hcount := List.length_eq_countP_add_countP agree (l := List.finRange n)
  have hbad : (List.finRange n).countP (fun i => decide ¬ agree i = true) ≤ e + e := by
    have := countP_or_le (l := List.finRange n)
      (P := fun i => eval p (a i) != w i) (Q := fun i => eval q (a i) != w i)
      (R := fun i => decide ¬ agree i = true) (by
        intro i _ hi
        simp only [agree, decide_eq_true_eq, beq_iff_eq] at hi
        by_cases h1 : eval p (a i) = w i
        · right
          simp only [bne_iff_ne, ne_eq]
          intro h2; exact hi (h1.trans h2.symm)
        · left; simpa using h1)
    exact Nat.le_trans this (Nat.add_le_add hpErr hqErr)
  have hL : n ≤ L.length + (e + e) := by
    have h1 : L.length = (List.finRange n).countP agree := (List.countP_eq_length_filter).symm
    have h2 : (List.finRange n).length = n := List.length_finRange
    omega
  have hnd : (L.map a).Nodup :=
    nodup_map_inj a ha ((List.nodup_finRange n).filter agree)
  apply eq_of_agree (L.map a) hnd p q (by rw [hp, hq])
  · rw [List.length_map]; omega
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have := (List.mem_filter.mp hi).2
    simpa [agree] using this

/-- Agreement at `d` distinct points determines a dimension-`d` codeword. -/
theorem codeword_eq_of_eval_eq {n d : Nat} (a : Fin n → K) (ha : Function.Injective a)
    (p q : List K) (hp : p.length = d) (hq : q.length = d) (hdn : d ≤ n)
    (h : ∀ i, eval p (a i) = eval q (a i)) : p = q := by
  apply eq_of_agree ((List.finRange n).map a) (nodup_map_inj a ha (List.nodup_finRange n)) p q
    (by rw [hp, hq])
  · simp; omega
  · intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact h i

/-- **Slash-certificate soundness.** If the received word is within `e` errors of both the true
dimension-`k+T` codeword and the decoded one, with `k + T + 2e <= n`, the two codewords coincide.
Consequently a position where the decoded value differs from the received value is a position where
the received value differs from the true codeword, and a received value equal to the true codeword
is never flagged. Nothing is claimed about whether a certificate hides information. -/
theorem slash_cert_sound {n k T e : Nat} (a : Fin n → K) (ha : Function.Injective a)
    (decoded actual : List K) (hdecoded : decoded.length = k + T) (hactual : actual.length = k + T)
    (hn : k + T + 2 * e ≤ n) (w : Fin n → K)
    (hdecodedErr : errs a w decoded ≤ e) (hactualErr : errs a w actual ≤ e) :
    decoded = actual ∧ ∀ i,
      (eval decoded (a i) ≠ w i → w i ≠ eval actual (a i)) ∧
      (w i = eval actual (a i) → eval decoded (a i) = w i) := by
  have heq := codeword_eq_of_close a ha decoded actual hdecoded hactual hn w hdecodedErr hactualErr
  refine ⟨heq, fun i => ?_⟩
  rw [heq]
  exact ⟨fun hflag hw => hflag hw.symm, fun hw => hw.symm⟩

end Decoding

/-! ## Ramp polynomials -/

section Ramp

variable {K : Type u} [Fld K]

/-- `[r_0, ..., r_{T-1}, x]` as a coefficient list. -/
def rampPoly {T : Nat} (r : Fin T → K) (x : K) : List K := List.ofFn r ++ [x]

/-- The droplet value `R(a) + a^T x` at the point `a`. -/
def rampQuery {T : Nat} (r : Fin T → K) (x a : K) : K := eval (rampPoly r x) a

theorem rampQuery_eq {T : Nat} (r : Fin T → K) (x a : K) :
    rampQuery r x a = eval (List.ofFn r) a + a ^ T * x := by
  rw [rampQuery, rampPoly, eval_append_single, List.length_ofFn]

theorem coef_pmul_ramp (C : List K) (x : K) : ∀ (r : List K) (i : Nat),
    coef (pmul (r ++ [x]) C) (r.length + i) =
      coef (pmul r C) (r.length + i) + x * coef C i
  | [], i => by
    simp only [List.nil_append, List.length_nil, Nat.zero_add, pmul]
    rw [coef_padd, coef_scale]
    simp [coef]
    grind
  | b :: r, i => by
    have ih := coef_pmul_ramp C x r i
    simp only [List.cons_append, pmul, List.length_cons]
    rw [show r.length + 1 + i = (r.length + i) + 1 by omega, coef_padd, coef_padd]
    simp only [coef, List.getD_cons_succ] at ih ⊢
    rw [ih]
    grind

/-- **Exact droplet reconstruction.** Evaluating the product `ramp * C` is the product of the
evaluations, and subtracting the known product `(random part) * C` leaves `x * C_i` at coefficient
`T + i`. -/
theorem droplet_reconstruction_exact {T : Nat} (r : Fin T → K) (x : K) (C : List K) :
    (∀ a : K, eval (pmul (rampPoly r x) C) a = rampQuery r x a * eval C a) ∧
    (∀ i : Nat, coef (psub (pmul (rampPoly r x) C) (pmul (List.ofFn r) C)) (T + i) =
      x * coef C i) := by
  constructor
  · intro a; exact eval_pmul _ _ _
  · intro i
    have h := coef_pmul_ramp C x (List.ofFn r) i
    rw [List.length_ofFn] at h
    rw [coef_psub]
    unfold rampPoly
    rw [h]; grind

end Ramp

/-! ## Lagrange interpolation -/

section Lagrange

variable {K : Type u} [Fld K]

/-- Product of a list. -/
def lprod : List K → K
  | [] => 1
  | x :: xs => x * lprod xs

theorem lprod_ne_zero : ∀ l : List K, (∀ x ∈ l, x ≠ 0) → lprod l ≠ 0
  | [], _ => by simp [lprod]; exact Fld.one_ne_zero
  | x :: xs, h => Fld.mul_ne_zero (h x (by simp))
      (lprod_ne_zero xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem lprod_eq_zero_of_mem : ∀ l : List K, (0 : K) ∈ l → lprod l = 0
  | [], h => by simp at h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · simp [lprod]; grind
    · simp only [lprod, lprod_eq_zero_of_mem xs hx]; grind

/-- `prod_{s in pts} (X - s)` as a coefficient list. -/
def numer : List K → List K
  | [] => [1]
  | s :: ss => padd (scale (-s) (numer ss)) (0 :: numer ss)

theorem eval_numer : ∀ (pts : List K) (z : K),
    eval (numer pts) z = lprod (pts.map (fun s => z - s))
  | [], z => by simp [numer, lprod]; grind
  | s :: ss, z => by
    simp only [numer, eval_padd, eval_scale, eval_cons, eval_numer ss z, List.map_cons, lprod]
    grind

theorem length_numer : ∀ pts : List K, (numer pts).length ≤ pts.length + 1
  | [] => by simp [numer]
  | s :: ss => by
    have := length_numer ss
    simp only [numer, length_padd, length_scale, List.length_cons]
    omega

variable {T : Nat}

/-- The other interpolation points. -/
def others (a : Fin T → K) (j : Fin T) : List K :=
  ((List.finRange T).filter (fun l => l != j)).map a

/-- The denominator `prod_{l != j} (a_j - a_l)`. -/
def lagDen (a : Fin T → K) (j : Fin T) : K := eval (numer (others a j)) (a j)

/-- The Lagrange basis polynomial for `j`. -/
def lagBasis (a : Fin T → K) (j : Fin T) : List K :=
  scale (Fld.inv (lagDen a j)) (numer (others a j))

theorem mem_others {a : Fin T → K} {i j : Fin T} (h : i ≠ j) : a i ∈ others a j := by
  unfold others
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h⟩, rfl⟩

theorem lagDen_ne_zero {a : Fin T → K} (ha : Function.Injective a) (j : Fin T) :
    lagDen a j ≠ 0 := by
  unfold lagDen
  rw [eval_numer]
  apply lprod_ne_zero
  intro y hy
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  have hlj : l ≠ j := by simpa using (List.mem_filter.mp hl).2
  exact Fld.sub_ne_zero (fun h => hlj (ha h.symm))

theorem eval_lagBasis_self {a : Fin T → K} (ha : Function.Injective a) (j : Fin T) :
    eval (lagBasis a j) (a j) = 1 := by
  rw [lagBasis, eval_scale]
  have := Fld.mul_inv_cancel _ (lagDen_ne_zero ha j)
  change Fld.inv (lagDen a j) * lagDen a j = 1
  rw [CommSemiring.mul_comm]; exact this

theorem eval_lagBasis_other {a : Fin T → K} {i j : Fin T} (hij : i ≠ j) :
    eval (lagBasis a j) (a i) = 0 := by
  rw [lagBasis, eval_scale, eval_numer]
  have hz : (0 : K) ∈ (others a j).map (fun s => a i - s) :=
    List.mem_map.mpr ⟨a i, mem_others hij, by grind⟩
  rw [lprod_eq_zero_of_mem _ hz]; grind

theorem length_lagBasis_le (a : Fin T → K) (j : Fin T) : (lagBasis a j).length ≤ T := by
  rw [lagBasis, length_scale]
  have h1 := length_numer (others a j)
  have h2 : (others a j).length < T := by
    unfold others
    rw [List.length_map]
    have : ((List.finRange T).filter (fun l => l != j)).length < (List.finRange T).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨j, List.mem_finRange _, by simp⟩
    simpa using this
  omega

/-- Sum of a family of polynomials. -/
def pfsum : (n : Nat) → (Fin n → List K) → List K
  | 0, _ => []
  | n + 1, f => padd (f 0) (pfsum n (fun i => f i.succ))

theorem eval_pfsum : ∀ (n : Nat) (f : Fin n → List K) (z : K),
    eval (pfsum n f) z = fsum n (fun i => eval (f i) z)
  | 0, f, z => by simp [pfsum]
  | n + 1, f, z => by
    simp only [pfsum, eval_padd, fsum_succ, eval_pfsum n (fun i => f i.succ) z]

theorem length_pfsum_le (B : Nat) : ∀ (n : Nat) (f : Fin n → List K),
    (∀ i, (f i).length ≤ B) → (pfsum n f).length ≤ B
  | 0, f, _ => by simp [pfsum]
  | n + 1, f, h => by
    simp only [pfsum, length_padd]
    exact Nat.max_le.mpr ⟨h 0, length_pfsum_le B n _ (fun i => h _)⟩

/-- Interpolate the values `v` at the points `a`. -/
def interpolate (a v : Fin T → K) : List K :=
  pfsum T (fun j => scale (v j) (lagBasis a j))

theorem length_interpolate_le (a v : Fin T → K) : (interpolate a v).length ≤ T := by
  apply length_pfsum_le
  intro j
  rw [length_scale]; exact length_lagBasis_le a j

theorem eval_interpolate {a : Fin T → K} (ha : Function.Injective a) (v : Fin T → K) (i : Fin T) :
    eval (interpolate a v) (a i) = v i := by
  unfold interpolate
  rw [eval_pfsum]
  simp only [eval_scale]
  rw [fsum_single _ i (fun j hj => by rw [eval_lagBasis_other (Ne.symm hj)]; grind),
    eval_lagBasis_self ha]
  grind

/-- A list of length at most `T`, forced to exactly `T` coefficients. -/
theorem eval_ofFn_coef (z : K) : ∀ (T : Nat) (p : List K), p.length ≤ T →
    eval (List.ofFn (fun i : Fin T => coef p i.val)) z = eval p z
  | 0, p, hp => by
    have : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
    simp [this]
  | T + 1, p, hp => by
    rw [List.ofFn_succ]
    cases p with
    | nil =>
      have ih := eval_ofFn_coef z T [] (by simp)
      simp only [coef, List.getD_nil] at ih ⊢
      simp only [eval_cons, ih, eval_nil]
      grind
    | cons c cs =>
      have ih := eval_ofFn_coef z T cs (by simpa using hp)
      simp only [coef, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ] at ih ⊢
      simp only [eval_cons, ih]

end Lagrange

/-! ## Collusion privacy -/

section Collusion

variable {K : Type u} [Fld K] [DecidableEq K]

/-- Computable ramp-randomness extractor. Interpolate the original droplet values after removing
the contribution of the new secret, and read off exactly `T` coefficients. -/
def rampRandomnessExtractor {T : Nat} (a : Fin T → K) (r : Fin T → K) (x x' : K) : Fin T → K :=
  fun i => coef (interpolate a (fun j => rampQuery r x (a j) - a j ^ T * x')) i.val

theorem rampRandomnessExtractor_spec {T : Nat} (a : Fin T → K) (ha : Function.Injective a)
    (r : Fin T → K) (x x' : K) (j : Fin T) :
    rampQuery (rampRandomnessExtractor a r x x') x' (a j) = rampQuery r x (a j) := by
  rw [rampQuery_eq]
  unfold rampRandomnessExtractor
  rw [eval_ofFn_coef _ T _ (length_interpolate_le a _), eval_interpolate ha]
  grind

/-- **Perfect `T`-collusion privacy.** For `T` distinct evaluation points, any original
secret and randomness, and any replacement secret, there is exactly one replacement randomness that
produces the same `T` droplet values. -/
theorem t_collusion_privacy {T : Nat} (a : Fin T → K) (ha : Function.Injective a)
    (x x' : K) (r : Fin T → K) :
    ∃ r' : Fin T → K,
      (∀ j, rampQuery r' x' (a j) = rampQuery r x (a j)) ∧
      (∀ r'' : Fin T → K,
        (∀ j, rampQuery r'' x' (a j) = rampQuery r x (a j)) → r'' = r') := by
  refine ⟨rampRandomnessExtractor a r x x', rampRandomnessExtractor_spec a ha r x x', ?_⟩
  intro r'' hr''
  have hlist : List.ofFn r'' = List.ofFn (rampRandomnessExtractor a r x x') := by
    apply eq_of_agree ((List.finRange T).map a) (nodup_map_inj a ha (List.nodup_finRange T)) _ _
      (by simp) (by simp)
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    have h1 := hr'' j
    have h2 := rampRandomnessExtractor_spec a ha r x x' j
    rw [rampQuery_eq] at h1 h2
    grind
  funext i
  have := congrArg (fun l => l[i.val]?) hlist
  simpa [List.getElem?_ofFn] using this

end Collusion

/-! ## M31 deployment parameters -/

section M31Deployment

/-- Droplet code dimension, ramp parameter, length and error radius of the deployed code. -/
def deployedK : Nat := 32
def deployedT : Nat := 2
def deployedN : Nat := 48
def deployedE : Nat := 7

theorem deployed_counts : deployedN = deployedK + deployedT + 2 * deployedE := by decide

/-- Two-ramp privacy over M31. -/
theorem m31_deployed_collusion_privacy (a : Fin 2 → Fin m31) (ha : Function.Injective a)
    (x x' : Fin m31) (r : Fin 2 → Fin m31) :
    ∃ r' : Fin 2 → Fin m31,
      (∀ j, rampQuery r' x' (a j) = rampQuery r x (a j)) ∧
      (∀ r'' : Fin 2 → Fin m31,
        (∀ j, rampQuery r'' x' (a j) = rampQuery r x (a j)) → r'' = r') :=
  t_collusion_privacy a ha x x' r

/-- Exact reconstruction over M31 with the deployed ramp parameter `T = 2`. -/
theorem m31_deployed_reconstruction_exact (r : Fin 2 → Fin m31) (x : Fin m31)
    (C : List (Fin m31)) :
    (∀ a, eval (pmul (rampPoly r x) C) a = rampQuery r x a * eval C a) ∧
    (∀ i, coef (psub (pmul (rampPoly r x) C) (pmul (List.ofFn r) C)) (2 + i) = x * coef C i) :=
  droplet_reconstruction_exact r x C

/-- Deployed slash soundness over M31: dimension `32 + 2`, length `48`, radius `7`. -/
theorem m31_deployed_slash_cert_sound (a : Fin 48 → Fin m31) (ha : Function.Injective a)
    (decoded actual : List (Fin m31)) (hdecoded : decoded.length = 34)
    (hactual : actual.length = 34) (w : Fin 48 → Fin m31)
    (hdecodedErr : errs a w decoded ≤ 7) (hactualErr : errs a w actual ≤ 7) :
    decoded = actual ∧ ∀ i,
      (eval decoded (a i) ≠ w i → w i ≠ eval actual (a i)) ∧
      (w i = eval actual (a i) → eval decoded (a i) = w i) :=
  slash_cert_sound (k := 32) (T := 2) (e := 7) a ha decoded actual hdecoded hactual
    (by decide) w hdecodedErr hactualErr

end M31Deployment

end DragonsBreath.DropletSwarm

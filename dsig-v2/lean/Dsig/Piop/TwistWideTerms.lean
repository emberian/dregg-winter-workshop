/-
# `Dsig.Piop.TwistWideTerms` — the first Twist sum-check with one-hot digits

Addresses have `kappa = Σ cs` bits split into digits of widths `cs` (low digit first); digit `i`
occupies bits `off i .. off i + wd i`.  A digit of width 1 is represented by its address bit
column, a wider digit by a committed one-hot table on `wd i + tau` variables.  The first
sum-check of `notes/twist.md` section 4.2 runs over the index `k + 2^kappa j` with the summand

    eq(r', j) · ra(k, j) · Val(k, j) + g · eq(r', j) · wa(k, j) · Val(k, j)
      + Σ_A eq(r', j) · A(k_i, j) · Z_i(k) · (g₁ + g₂ eq(rho_i, k_i) eq(sigma_i, k_i)
                                              + Σ_t λ_t k_(off i + t))

with `ra(k, j) = Π_i ra_i(k_i, j)` and `Z_i(k) = Π_{b ∉ digit i} (1 - k_b)`.

* `mainTermsW_valid`, `mainTermsW_deg`: the dependence flags are honest and give degree 3 in
  every address round and `d + 2` in every cycle round;
* `mainTermsW_cubeSum`: the sum over the cube splits into the extension at `r'` of the read and
  write sums and, per one-hot column, the extensions at `r'` of its sum over `k_i`, of its
  `q`-weighted sum and of its bit-weighted sums;
* `mainTermsW_evalMle`: the value on the extensions at `(r_addr, r_cycle)` is the verifier's
  `eq_points(r', r_cycle) · (rw · val_eval + linear)`.
-/
import Dsig.Piop.TwistEndToEnd

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

/-! ## 1. Digit layout -/

/-- Offset of digit `i`: the widths of the digits below it. -/
def off (cs : List Nat) (i : Nat) : Nat := (cs.take i).sum

/-- Width of digit `i` (0 past the last digit). -/
def wd (cs : List Nat) (i : Nat) : Nat := cs.getD i 0

/-- Bit `b` of the address lies in digit `i`. -/
def inDig (cs : List Nat) (i b : Nat) : Bool := decide (off cs i ≤ b ∧ b < off cs i + wd cs i)

/-- Digit `i` of an index. -/
def dig (cs : List Nat) (i idx : Nat) : Nat := (idx / 2 ^ off cs i) % 2 ^ wd cs i

theorem off_cons_zero (c : Nat) (cs : List Nat) : off (c :: cs) 0 = 0 := rfl

theorem off_cons_succ (c : Nat) (cs : List Nat) (i : Nat) : off (c :: cs) (i + 1) = c + off cs i := by
  simp only [off, List.take_succ_cons, List.sum_cons]

theorem off_succ : ∀ (cs : List Nat) (i : Nat), off cs (i + 1) = off cs i + wd cs i
  | [], i => by simp [off, wd]
  | c :: cs, 0 => by simp [off, wd]
  | c :: cs, i + 1 => by
    rw [off_cons_succ, off_cons_succ, off_succ cs i]
    show c + (off cs i + wd cs i) = c + off cs i + wd cs i
    omega

theorem off_mono (cs : List Nat) (i : Nat) : ∀ n, off cs i ≤ off cs (i + n)
  | 0 => Nat.le_refl _
  | n + 1 => by
    rw [← Nat.add_assoc, off_succ]
    exact Nat.le_trans (off_mono cs i n) (Nat.le_add_right _ _)

theorem off_le_sum : ∀ (cs : List Nat) (i : Nat), off cs i ≤ cs.sum
  | [], _ => by simp [off]
  | c :: cs, 0 => Nat.zero_le _
  | c :: cs, i + 1 => by
    rw [off_cons_succ, List.sum_cons]
    exact Nat.add_le_add_left (off_le_sum cs i) c

theorem off_wd_le (cs : List Nat) (i : Nat) : off cs i + wd cs i ≤ cs.sum := by
  rw [← off_succ]; exact off_le_sum cs (i + 1)

theorem inDig_iff (cs : List Nat) (i b : Nat) :
    inDig cs i b = true ↔ off cs i ≤ b ∧ b < off cs i + wd cs i := by
  unfold inDig; exact decide_eq_true_iff

theorem inDig_lt (cs : List Nat) (i b : Nat) (h : inDig cs i b = true) : b < cs.sum := by
  have := (inDig_iff cs i b).mp h
  have := off_wd_le cs i
  omega

/-- Digits are disjoint. -/
theorem inDig_unique (cs : List Nat) (i i' b : Nat) (h : inDig cs i b = true)
    (h' : inDig cs i' b = true) : i = i' := by
  have hi := (inDig_iff cs i b).mp h
  have hi' := (inDig_iff cs i' b).mp h'
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have h1 := off_mono cs (i + 1) (i' - (i + 1))
    rw [show i + 1 + (i' - (i + 1)) = i' by omega, off_succ] at h1
    omega
  · exact heq
  · have h1 := off_mono cs (i' + 1) (i - (i' + 1))
    rw [show i' + 1 + (i - (i' + 1)) = i by omega, off_succ] at h1
    omega

/-- Every address bit lies in some digit. -/
theorem inDig_exists : ∀ (cs : List Nat) (b : Nat), b < cs.sum →
    ∃ i, i < cs.length ∧ inDig cs i b = true
  | [], b, h => by simp at h
  | c :: cs, b, h => by
    by_cases hb : b < c
    · exact ⟨0, by simp, (inDig_iff _ _ _).mpr ⟨Nat.zero_le _, by simp [off, wd]; omega⟩⟩
    · rw [List.sum_cons] at h
      obtain ⟨i, hi, hd⟩ := inDig_exists cs (b - c) (by omega)
      refine ⟨i + 1, by simp; omega, (inDig_iff _ _ _).mpr ?_⟩
      have := (inDig_iff cs i (b - c)).mp hd
      rw [off_cons_succ]
      exact ⟨by omega, by show b < c + off cs i + wd cs i; omega⟩

/-! ## 2. Index arithmetic -/

theorem dig_congr (cs : List Nat) (i x y : Nat)
    (h : ∀ m, inDig cs i m = true → x.testBit m = y.testBit m) : dig cs i x = dig cs i y := by
  unfold dig
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow]
  by_cases ht : t < wd cs i
  · rw [h (t + off cs i) ((inDig_iff _ _ _).mpr ⟨by omega, by omega⟩)]
  · simp only [ht, decide_false, Bool.false_and]

theorem div_congr (κ x y : Nat) (h : ∀ m, κ ≤ m → x.testBit m = y.testBit m) :
    x / 2 ^ κ = y / 2 ^ κ := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  exact h (t + κ) (by omega)

theorem dig_low (cs : List Nat) (i k j : Nat) (hk : k < 2 ^ cs.sum) :
    dig cs i (k + 2 ^ cs.sum * j) = dig cs i k :=
  dig_congr cs i _ _ (fun m hm => testBit_low cs.sum k j m hk (inDig_lt cs i m hm))

theorem dig_lt (cs : List Nat) (i idx : Nat) : dig cs i idx < 2 ^ wd cs i :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem dig_split (cs : List Nat) (i lo m hi : Nat) (hlo : lo < 2 ^ off cs i)
    (hm : m < 2 ^ wd cs i) : dig cs i (lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)) = m := by
  unfold dig
  rw [div_low _ _ _ hlo, mod_low _ _ _ hm]

/-! ## 3. Factors -/

section Factors

variable {R : Type} [LawfulCommRing R]

theorem valid_of_congr (f : Factor R)
    (h : ∀ i, f.dep i = false → ∀ x y, (∀ m, m ≠ i → x.testBit m = y.testBit m) →
      f.tab x = f.tab y) : f.Valid :=
  fun i hi a B hB => h i hi _ _ (fun m hm => testBit_flip i m a B hm hB)

/-- A digit table `T` on `wd i + tau` variables, on the index `k + 2^kappa j`. -/
def colFactor (cs : List Nat) (i : Nat) (T : Nat → R) : Factor R :=
  ⟨fun idx => T (dig cs i idx + 2 ^ wd cs i * (idx / 2 ^ cs.sum)),
    fun b => inDig cs i b || decide (cs.sum ≤ b)⟩

/-- `1 - k_b` for a bit outside digit `i`, the constant 1 inside it. -/
def zFactor (cs : List Nat) (i b : Nat) : Factor R :=
  ⟨fun idx => if inDig cs i b then one else sub one (bitVal (idx.testBit b)),
    fun b' => !inDig cs i b && decide (b' = b)⟩

/-- `k_b`. -/
def bitFactor (b : Nat) : Factor R := ⟨fun idx => bitVal (idx.testBit b), fun b' => decide (b' = b)⟩

/-- `eq(rs, k_i)`. -/
def eqDigFactor (cs : List Nat) (i : Nat) (rs : List R) : Factor R :=
  ⟨fun idx => eqTab rs (dig cs i idx), fun b => inDig cs i b⟩

/-- The factors of `Z_i`, one per address bit. -/
def zFactors (cs : List Nat) (i : Nat) : List (Factor R) := (List.range cs.sum).map (zFactor cs i)

theorem colFactor_valid (cs : List Nat) (i : Nat) (T : Nat → R) : (colFactor cs i T).Valid := by
  apply valid_of_congr
  intro b hb x y hxy
  simp only [colFactor, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hb
  show T (dig cs i x + 2 ^ wd cs i * (x / 2 ^ cs.sum)) = T (dig cs i y + 2 ^ wd cs i * (y / 2 ^ cs.sum))
  rw [dig_congr cs i x y (fun m hm => hxy m (by intro e; subst e; rw [hm] at hb; exact absurd hb.1 (by simp))),
    div_congr cs.sum x y (fun m hm => hxy m (by omega))]

theorem zFactor_valid (cs : List Nat) (i b : Nat) : (zFactor cs i b : Factor R).Valid := by
  apply valid_of_congr
  intro b' hb x y hxy
  show (if inDig cs i b then one else sub one (bitVal (x.testBit b)))
    = (if inDig cs i b then one else sub one (bitVal (y.testBit b)))
  by_cases hd : inDig cs i b = true
  · rw [ite_eq_left hd, ite_eq_left hd]
  · have hne : b ≠ b' := by
      intro e; subst e
      simp only [zFactor, hd, Bool.not_false, decide_true, Bool.and_true] at hb
      exact absurd hb (by simp)
    rw [hxy b hne]

theorem bitFactor_valid (b : Nat) : (bitFactor b : Factor R).Valid := by
  apply valid_of_congr
  intro b' hb x y hxy
  have hne : b ≠ b' := fun e => by subst e; simp [bitFactor] at hb
  show bitVal (x.testBit b) = bitVal (y.testBit b)
  rw [hxy b hne]

theorem eqDigFactor_valid (cs : List Nat) (i : Nat) (rs : List R) : (eqDigFactor cs i rs).Valid := by
  apply valid_of_congr
  intro b hb x y hxy
  show eqTab rs (dig cs i x) = eqTab rs (dig cs i y)
  rw [dig_congr cs i x y (fun m hm => hxy m (fun e => by subst e; simp [eqDigFactor, hm] at hb))]

/-- At most one factor of `Z_i` depends on a variable, and none on a variable of digit `i`. -/
theorem zFactors_filter (cs : List Nat) (i v : Nat) :
    ((zFactors cs i : List (Factor R)).filter (fun f => f.dep v)).length
      ≤ (if inDig cs i v then 0 else 1) := by
  unfold zFactors
  rw [List.filter_map, List.length_map]
  have hall : ∀ b, b ∈ (List.range cs.sum).filter ((fun f : Factor R => f.dep v) ∘ zFactor cs i) →
      b = v ∧ inDig cs i b = false := by
    intro b hb
    have h := (List.mem_filter.mp hb).2
    simp only [Function.comp, zFactor, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.2.symm, h.1⟩
  by_cases hv : inDig cs i v = true
  · rw [ite_eq_left hv]
    rw [List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => by
      obtain ⟨e, hd⟩ := hall b hb
      subst e
      rw [hv] at hd
      exact absurd hd (by simp)))]
    exact Nat.le_refl 0
  · rw [ite_eq_right hv]
    exact nodup_all_eq_le_one _ v (List.nodup_range.filter _) (fun b hb => (hall b hb).1)

end Factors

/-! ## 4. The summand -/

section Terms

variable {R : Type} [LawfulCommRing R]

/-- `f 0 ++ f 1 ++ ... ++ f (n - 1)`. -/
def wideAll (f : Nat → List (Term R)) : Nat → List (Term R)
  | 0 => []
  | n + 1 => wideAll f n ++ f n

theorem mem_wideAll (f : Nat → List (Term R)) : ∀ n t, t ∈ wideAll f n → ∃ p, p < n ∧ t ∈ f p
  | 0, _, h => absurd h (by simp [wideAll])
  | n + 1, t, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, hm⟩ := mem_wideAll f n t h
      exact ⟨p, by omega, hm⟩
    · exact ⟨n, by omega, h⟩

/-- The table of digit `i` on `wd i + tau` variables: for a one-bit digit `eq(k_i, a_b(j))` from
the address bit column, for a wider digit the committed one-hot table `A i`. -/
def digTab (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) : Nat → R :=
  if wd cs i = 1 then fun q => eqBit (bitVal (q.testBit 0)) (bitCol a (off cs i) (q / 2)) else A i

/-- The digit factors of an address column. -/
def digits (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) : List (Factor R) :=
  (List.range cs.length).map (fun i => colFactor cs i (digTab cs a A i))

/-- The address indicator `Π_i a_i(k_i, j)` on the index `k + 2^kappa j`. -/
def indTab (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (idx : Nat) : R :=
  prodAt (digits cs a A) idx

/-- A one-hot term `c · eq(r', j) · T(k_i, j) · Π Es · Z_i(k)`. -/
def wTerm (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (c : R) (Es : List (Factor R)) :
    Term R :=
  (c, eqFactor cs.sum rp :: colFactor cs i T :: (Es ++ zFactors cs i))

/-- The terms of one one-hot column `T` of digit `i`: sum-is-one (`g₁`), orthogonality
(`g₂ q_i`) and link (`λ_t k_(off i + t)`).  `rho`, `sigma` are the digit's coordinates. -/
def colTerms (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (g₁ g₂ : R) (lam : Nat → R)
    (rho sigma : List R) : List (Term R) :=
  [wTerm cs rp i T g₁ [], wTerm cs rp i T g₂ [eqDigFactor cs i rho, eqDigFactor cs i sigma]]
    ++ wideAll (fun t => [wTerm cs rp i T (lam t) [bitFactor (off cs i + t)]]) (wd cs i)

/-- The one-hot digits. -/
def wideIdx (cs : List Nat) : List Nat := (List.range cs.length).filter (fun i => decide (1 < wd cs i))

/-- The one-hot columns in proof order: wide read digits, then wide write digits
(`TwistParams::wide_columns`); `true` marks a write column. -/
def wcols (cs : List Nat) : List (Bool × Nat) :=
  (wideIdx cs).map (fun i => (false, i)) ++ (wideIdx cs).map (fun i => (true, i))

def nwide (cs : List Nat) : Nat := (wcols cs).length

def wcol (cs : List Nat) (p : Nat) : Bool × Nat := (wcols cs).getD p (false, 0)

/-- The batching scalars of the first sum-check: `g`, and per one-hot column `g₁`, `g₂` and
one `λ` per digit bit. -/
structure Batch (R : Type) where
  g : R
  g1 : Nat → R
  g2 : Nat → R
  lam : Nat → Nat → R

/-- The committed tables of an instance. -/
structure Cols (R : Type) where
  ra : Nat → Nat
  wa : Nat → Nat
  RA : Nat → Nat → R
  WA : Nat → Nat → R

/-- The table of one-hot column `p`. -/
def colT (cs : List Nat) (C : Cols R) (p : Nat) : Nat → R :=
  if (wcol cs p).1 then digTab cs C.wa C.WA (wcol cs p).2 else digTab cs C.ra C.RA (wcol cs p).2

/-- Digit `i`'s coordinates of a point on `kappa` variables. -/
def digPt (cs : List Nat) (i : Nat) (x : List R) : List R := seg x (off cs i) (wd cs i)

/-- **The summand of the first sum-check** (read weight 1, write weight `g`). -/
def mainTermsW (cs : List Nat) (rp rho sigma : List R) (B : Batch R) (C : Cols R) (vt : Nat → R) :
    List (Term R) :=
  [(one, eqFactor cs.sum rp :: (digits cs C.ra C.RA ++ [Factor.full vt])),
    (B.g, eqFactor cs.sum rp :: (digits cs C.wa C.WA ++ [Factor.full vt]))]
  ++ wideAll (fun p => colTerms cs rp (wcol cs p).2 (colT cs C p) (B.g1 p) (B.g2 p) (B.lam p)
      (digPt cs (wcol cs p).2 rho) (digPt cs (wcol cs p).2 sigma)) (nwide cs)

/-- Degree 3 in every address round, `d + 2` in every cycle round. -/
def mainDegW (cs : List Nat) (v : Nat) : Nat := if v < cs.sum then 3 else cs.length + 2

theorem wideIdx_lt (cs : List Nat) (i : Nat) (h : i ∈ wideIdx cs) : i < cs.length ∧ 1 < wd cs i := by
  have h' := List.mem_filter.mp h
  exact ⟨List.mem_range.mp h'.1, of_decide_eq_true h'.2⟩

theorem wcol_mem (cs : List Nat) (p : Nat) (hp : p < nwide cs) : (wcol cs p).2 ∈ wideIdx cs := by
  unfold wcol
  rw [show (wcols cs).getD p (false, 0) = (wcols cs)[p] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl]
  have hm := List.getElem_mem hp
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h; rw [← e]; exact hi
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h; rw [← e]; exact hi

/-! ### Validity -/

theorem wTerm_valid (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (c : R)
    (Es : List (Factor R)) (hEs : ∀ f, f ∈ Es → f.Valid) :
    ∀ f, f ∈ (wTerm cs rp i T c Es).2 → f.Valid := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact eqFactor_valid _ rp
  rcases List.mem_cons.mp hf with rfl | hf
  · exact colFactor_valid cs i T
  rcases List.mem_append.mp hf with hf | hf
  · exact hEs f hf
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
    exact zFactor_valid cs i b

theorem colTerms_valid (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (g₁ g₂ : R)
    (lam : Nat → R) (rho sigma : List R) : TermsValid (colTerms cs rp i T g₁ g₂ lam rho sigma) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact wTerm_valid cs rp i T g₁ [] (fun f hf => absurd hf (by simp))
    rcases List.mem_singleton.mp ht with rfl
    refine wTerm_valid cs rp i T g₂ _ (fun f hf => ?_)
    rcases List.mem_cons.mp hf with rfl | hf
    · exact eqDigFactor_valid cs i rho
    rcases List.mem_singleton.mp hf with rfl
    exact eqDigFactor_valid cs i sigma
  · obtain ⟨t', _, ht'⟩ := mem_wideAll _ _ t ht
    rcases List.mem_singleton.mp ht' with rfl
    refine wTerm_valid cs rp i T _ _ (fun f hf => ?_)
    rcases List.mem_singleton.mp hf with rfl
    exact bitFactor_valid _

theorem mainTermsW_valid (cs : List Nat) (rp rho sigma : List R) (B : Batch R) (C : Cols R)
    (vt : Nat → R) : TermsValid (mainTermsW cs rp rho sigma B C vt) := by
  intro t ht
  have hread : ∀ (c : R) (a : Nat → Nat) (A : Nat → Nat → R),
      ∀ f, f ∈ (c, eqFactor cs.sum rp :: (digits cs a A ++ [Factor.full vt])).2 → f.Valid := by
    intro c a A f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact eqFactor_valid _ rp
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact colFactor_valid cs i _
    · rcases List.mem_singleton.mp hf with rfl
      exact Factor.full_valid vt
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact hread one C.ra C.RA
    rcases List.mem_singleton.mp ht with rfl
    exact hread B.g C.wa C.WA
  · obtain ⟨p, _, hp⟩ := mem_wideAll _ _ t ht
    exact colTerms_valid cs rp _ _ _ _ _ _ _ t hp

/-! ### Degrees -/

theorem length_filter_cons_le {α : Type} (p : α → Bool) (a : α) (l : List α) :
    ((a :: l).filter p).length ≤ (l.filter p).length + 1 := by
  rw [List.filter_cons]
  split <;> simp

theorem length_filter_cons_false {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = false) :
    ((a :: l).filter p).length = (l.filter p).length := by
  rw [List.filter_cons, ite_eq_right (by rw [h]; decide)]

theorem filter_eq_nil_of {α : Type} (p : α → Bool) (l : List α) (h : ∀ a, a ∈ l → p a = false) :
    (l.filter p).length = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun a ha => by rw [h a ha]; decide)]
  rfl

theorem wTerm_deg (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (c : R)
    (Es : List (Factor R)) (hEs : ∀ f, f ∈ Es → ∀ v, f.dep v = true → inDig cs i v = true)
    (hlen : Es.length ≤ 2) (hd : 0 < cs.length) (v : Nat) :
    termDeg (wTerm cs rp i T c Es) v ≤ mainDegW cs v := by
  unfold termDeg wTerm mainDegW
  show ((eqFactor cs.sum rp :: colFactor cs i T :: (Es ++ zFactors cs i)).filter
    (fun f => f.dep v)).length ≤ _
  have hz := zFactors_filter (R := R) cs i v
  by_cases hv : v < cs.sum
  · rw [ite_eq_left hv, length_filter_cons_false (fun f : Factor R => f.dep v) _ _
      (show decide (cs.sum ≤ v) = false from decide_eq_false (by omega)),
      ← List.cons_append, List.filter_append, List.length_append]
    by_cases hdv : inDig cs i v = true
    · rw [ite_eq_left hdv] at hz
      have h2 := List.length_filter_le (fun f : Factor R => f.dep v) (colFactor cs i T :: Es)
      simp only [List.length_cons] at h2
      omega
    · rw [ite_eq_right hdv] at hz
      have h0 : ((colFactor cs i T :: Es).filter (fun f => f.dep v)).length = 0 := by
        apply filter_eq_nil_of
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · show (inDig cs i v || decide (cs.sum ≤ v)) = false
          rw [Bool.eq_false_iff.mpr hdv, decide_eq_false (by omega)]; rfl
        · cases h : f.dep v
          · rfl
          · exact absurd (hEs f hf v h) hdv
      omega
  · rw [ite_eq_right hv]
    have hdv : inDig cs i v = false := by
      cases h : inDig cs i v
      · rfl
      · exact absurd (inDig_lt cs i v h) hv
    rw [ite_eq_right (by rw [hdv]; decide)] at hz
    have hE0 : (Es.filter (fun f => f.dep v)).length = 0 :=
      filter_eq_nil_of _ _ (fun f hf => by
        cases h : f.dep v
        · rfl
        · rw [hEs f hf v h] at hdv; exact absurd hdv (by decide))
    have h1 := length_filter_cons_le (fun f : Factor R => f.dep v) (eqFactor cs.sum rp)
      (colFactor cs i T :: (Es ++ zFactors cs i))
    have h2 := length_filter_cons_le (fun f : Factor R => f.dep v) (colFactor cs i T)
      (Es ++ zFactors cs i)
    rw [List.filter_append, List.length_append] at h2
    omega

theorem nodup_pairwise_eq_le_one : ∀ (l : List Nat), l.Nodup → (∀ x y, x ∈ l → y ∈ l → x = y) →
    l.length ≤ 1
  | [], _, _ => by simp
  | x :: l, hnd, h => nodup_all_eq_le_one (x :: l) x hnd (fun y hy => h y x hy List.mem_cons_self)

theorem digits_filter_le (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (v : Nat)
    (hv : v < cs.sum) : ((digits cs a A).filter (fun f => f.dep v)).length ≤ 1 := by
  unfold digits
  rw [List.filter_map, List.length_map]
  apply nodup_pairwise_eq_le_one _ (List.nodup_range.filter _)
  intro x y hx hy
  have hx' := (List.mem_filter.mp hx).2
  have hy' := (List.mem_filter.mp hy).2
  simp only [Function.comp, colFactor, Bool.or_eq_true, decide_eq_true_eq] at hx' hy'
  rcases hx' with hx' | hx'
  · rcases hy' with hy' | hy'
    · exact inDig_unique cs x y v hx' hy'
    · omega
  · omega

theorem read_deg (cs : List Nat) (rp : List R) (c : R) (a : Nat → Nat) (A : Nat → Nat → R)
    (vt : Nat → R) (v : Nat) :
    termDeg (c, eqFactor cs.sum rp :: (digits cs a A ++ [Factor.full vt])) v ≤ mainDegW cs v := by
  unfold termDeg mainDegW
  show ((eqFactor cs.sum rp :: (digits cs a A ++ [Factor.full vt])).filter (fun f => f.dep v)).length ≤ _
  by_cases hv : v < cs.sum
  · rw [ite_eq_left hv, length_filter_cons_false (fun f : Factor R => f.dep v) _ _
      (show decide (cs.sum ≤ v) = false from decide_eq_false (by omega)),
      List.filter_append, List.length_append]
    have h1 := digits_filter_le cs a A v hv
    have h2 := List.length_filter_le (fun f : Factor R => f.dep v) [Factor.full vt]
    simp only [List.length_singleton] at h2
    omega
  · rw [ite_eq_right hv]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp only [List.length_cons, List.length_append, digits, List.length_map, List.length_range,
      List.length_nil]
    omega

theorem mainTermsW_deg (cs : List Nat) (rp rho sigma : List R) (B : Batch R) (C : Cols R)
    (vt : Nat → R) (hd : 0 < cs.length) :
    ∀ t, t ∈ mainTermsW cs rp rho sigma B C vt → ∀ v, termDeg t v ≤ mainDegW cs v := by
  intro t ht v
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact read_deg cs rp one C.ra C.RA vt v
    rcases List.mem_singleton.mp ht with rfl
    exact read_deg cs rp B.g C.wa C.WA vt v
  · obtain ⟨p, _, hp⟩ := mem_wideAll _ _ t ht
    have hdig : ∀ (rs : List R) (f : Factor R), f = eqDigFactor cs (wcol cs p).2 rs →
        ∀ v, f.dep v = true → inDig cs (wcol cs p).2 v = true := by
      intro rs f e v h; rw [e] at h; exact h
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact wTerm_deg cs rp _ _ _ [] (fun f hf => absurd hf (by simp)) (by simp) hd v
      rcases List.mem_singleton.mp hp with rfl
      refine wTerm_deg cs rp _ _ _ _ (fun f hf => ?_) (by simp) hd v
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hdig _ _ rfl
      rcases List.mem_singleton.mp hf with rfl
      exact hdig _ _ rfl
    · obtain ⟨t', ht', hm⟩ := mem_wideAll _ _ t hp
      rcases List.mem_singleton.mp hm with rfl
      refine wTerm_deg cs rp _ _ _ _ (fun f hf => ?_) (by simp) hd v
      rcases List.mem_singleton.mp hf with rfl
      intro v' h
      have e : v' = off cs (wcol cs p).2 + t' := of_decide_eq_true h
      exact (inDig_iff _ _ _).mpr ⟨by omega, by omega⟩

end Terms

/-! ## 5. The sum over the cube -/

section Cube

variable {R : Type} [LawfulCommRing R]

theorem cubeSum_append (a b : List (Term R)) (m : Nat) :
    cubeSum (a ++ b) m = add (cubeSum a m) (cubeSum b m) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ (fun x _ => evalTerms_append a b x)

theorem cubeSum_cons (t : Term R) (ts : List (Term R)) (m : Nat) :
    cubeSum (t :: ts) m = add (cubeSum [t] m) (cubeSum ts m) := cubeSum_append [t] ts m

theorem cubeSum_wideAll (f : Nat → List (Term R)) (m : Nat) : ∀ n,
    cubeSum (wideAll f n) m = sumTo (fun p => cubeSum (f p) m) n
  | 0 => sumTo_eq_zero _ (fun _ _ => rfl)
  | n + 1 => by
    rw [wideAll, cubeSum_append, cubeSum_wideAll f m n]
    rfl

theorem cubeSum_single (t : Term R) (m : Nat) :
    cubeSum [t] m = sumTo (fun x => mul t.1 (prodAt t.2 x)) (2 ^ m) :=
  sumTo_congr _ (fun _ _ => add_zero _)

theorem cube_eq_split (κ τ : Nat) (rp : List R) (hrp : rp.length = τ) (f : Nat → R)
    (X : Nat → Nat → R)
    (hf : ∀ lo hi, lo < 2 ^ κ → hi < 2 ^ τ → f (lo + 2 ^ κ * hi) = mul (eqTab rp hi) (X lo hi)) :
    sumTo f (2 ^ (κ + τ)) = mle (fun hi => sumTo (fun lo => X lo hi) (2 ^ κ)) rp := by
  rw [Nat.pow_add, sumTo_mul_split f (2 ^ κ) (2 ^ τ), ← sum_eq_mul_eq_mle rp, hrp]
  apply sumTo_congr
  intro hi hhi
  rw [sumTo_congr _ (fun lo hlo => hf lo hi hlo hhi), sumTo_mul_left]

/-- The read and write terms. -/
theorem cube_read (cs : List Nat) (τ : Nat) (rp : List R) (hrp : rp.length = τ) (c : R)
    (Fs : List (Factor R)) (vt : Nat → R) :
    cubeSum [(c, eqFactor cs.sum rp :: (Fs ++ [Factor.full vt]))] (cs.sum + τ)
      = mul c (mle (fun hi => sumTo (fun lo => mul (prodAt Fs (lo + 2 ^ cs.sum * hi))
          (vt (lo + 2 ^ cs.sum * hi))) (2 ^ cs.sum)) rp) := by
  rw [cubeSum_single, ← mle_scale]
  refine (cube_eq_split cs.sum τ rp hrp _ (fun lo hi => mul c (mul (prodAt Fs (lo + 2 ^ cs.sum * hi))
    (vt (lo + 2 ^ cs.sum * hi)))) (fun lo hi hlo _ => ?_)).trans ?_
  · show mul c (mul (eqTab rp ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum))
        (prodAt (Fs ++ [Factor.full vt]) (lo + 2 ^ cs.sum * hi))) = _
    rw [div_low _ _ _ hlo, prodAt_append]
    show mul c (mul (eqTab rp hi) (mul _ (mul (vt _) one))) = _
    rw [mul_one, mul_left_comm' c]
  · congr 1
    funext hi
    rw [sumTo_mul_left]

/-- `Z_i(k) = Π_{b ∉ digit i} (1 - k_b)` on the cube. -/
def zProd (cs : List Nat) (i k : Nat) : R :=
  prodTo (fun b => if inDig cs i b then one else sub one (bitVal (k.testBit b))) cs.sum

theorem prodTo_add (f : Nat → R) (a : Nat) : ∀ b,
    prodTo f (a + b) = mul (prodTo f a) (prodTo (fun t => f (a + t)) b)
  | 0 => (mul_one _).symm
  | b + 1 => by
    show mul (prodTo f (a + b)) (f (a + b)) = mul (prodTo f a) (mul (prodTo _ b) (f (a + b)))
    rw [prodTo_add f a b, mul_assoc]

theorem prodTo_const_one : ∀ n, prodTo (fun _ => (one : R)) n = one
  | 0 => rfl
  | n + 1 => by
    show mul (prodTo _ n) one = one
    rw [prodTo_const_one n, mul_one]

theorem prodTo_zeroBits (n x : Nat) (hx : x < 2 ^ n) :
    prodTo (fun b => sub one (bitVal (x.testBit b)) : Nat → R) n = bitVal (decide (x = 0)) := by
  rw [← prodTo_onehot n x 0 hx (Nat.pow_pos (by decide))]
  apply prodTo_congr
  intro b _
  rw [Nat.zero_testBit]
  show sub one _ = add (mul _ zero) (mul (sub one _) (sub one zero))
  rw [LawfulCommRing.mul_zero, zero_add, LawfulCommRing.sub_zero, mul_one]

theorem testBit_high (o lo q s : Nat) (hlo : lo < 2 ^ o) :
    (lo + 2 ^ o * q).testBit (o + s) = q.testBit s := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo, ite_eq_right (by omega)]
  congr 1
  omega

theorem zProd_split (cs : List Nat) (i r lo m hi : Nat) (hsum : cs.sum = off cs i + (wd cs i + r))
    (hlo : lo < 2 ^ off cs i) (hm : m < 2 ^ wd cs i) (hhi : hi < 2 ^ r) :
    (zProd cs i (lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)) : R)
      = mul (bitVal (decide (lo = 0))) (bitVal (decide (hi = 0))) := by
  unfold zProd
  rw [hsum, prodTo_add, prodTo_add]
  have e1 : prodTo (fun b => if inDig cs i b then one
        else sub one (bitVal ((lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)).testBit b))) (off cs i)
      = (bitVal (decide (lo = 0)) : R) := by
    rw [← prodTo_zeroBits _ lo hlo]
    apply prodTo_congr
    intro b hb
    rw [ite_eq_right (by rw [inDig_iff]; omega), testBit_low _ _ _ b hlo hb]
  have e2 : prodTo (fun t => if inDig cs i (off cs i + t) then one
        else sub one (bitVal ((lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)).testBit (off cs i + t))))
        (wd cs i) = (one : R) := by
    refine (prodTo_congr _ (fun t ht => ?_)).trans (prodTo_const_one (wd cs i))
    rw [ite_eq_left ((inDig_iff _ _ _).mpr ⟨by omega, by omega⟩)]
  have e3 : prodTo (fun t => if inDig cs i (off cs i + (wd cs i + t)) then one
        else sub one (bitVal ((lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)).testBit
          (off cs i + (wd cs i + t))))) r = (bitVal (decide (hi = 0)) : R) := by
    rw [← prodTo_zeroBits _ hi hhi]
    apply prodTo_congr
    intro t _
    rw [ite_eq_right (by rw [inDig_iff]; omega), testBit_high _ _ _ _ hlo,
      testBit_high _ _ _ _ hm]
  rw [e1, e2, e3, one_mul]

/-- **`Z_i` collapses the address sum onto digit `i`.** -/
theorem z_collapse (cs : List Nat) (i : Nat) (F : Nat → R) :
    sumTo (fun k => mul (zProd cs i k) (F (dig cs i k))) (2 ^ cs.sum) = sumTo F (2 ^ wd cs i) := by
  have hle := off_wd_le cs i
  have hsum : cs.sum = off cs i + (wd cs i + (cs.sum - off cs i - wd cs i)) := by omega
  have inner : ∀ hi, hi < 2 ^ (cs.sum - off cs i - wd cs i) → ∀ m, m < 2 ^ wd cs i →
      sumTo (fun lo => mul (zProd cs i (lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi)))
        (F (dig cs i (lo + 2 ^ off cs i * (m + 2 ^ wd cs i * hi))))) (2 ^ off cs i)
        = mul (bitVal (decide (hi = 0))) (F m) := by
    intro hi hhi m hm
    rw [sumTo_congr _ (fun lo hlo => by
      rw [zProd_split cs i _ lo m hi hsum hlo hm hhi, dig_split cs i lo m hi hlo hm, mul_assoc])]
    exact sumTo_ind_mul (fun _ => mul (bitVal (decide (hi = 0))) (F m)) 0 _ (Nat.pow_pos (by decide))
  rw [hsum, Nat.pow_add, Nat.pow_add, sumTo_mul_split _ (2 ^ off cs i),
    sumTo_mul_split _ (2 ^ wd cs i)]
  refine (sumTo_congr _ (fun hi hhi => (sumTo_congr _ (fun m hm => inner hi hhi m hm)).trans
    (sumTo_mul_left _ _ _))).trans ?_
  exact sumTo_ind_mul (fun _ => sumTo F (2 ^ wd cs i)) 0 _ (Nat.pow_pos (by decide))

theorem alg_wide (c E A B Z : R) :
    mul c (mul E (mul A (mul B Z))) = mul E (mul c (mul Z (mul B A))) := by
  rw [mul_left_comm' c E, ← mul_assoc A B Z, mul_comm (mul A B) Z, mul_comm A B]

/-- A one-hot term. -/
theorem cube_wTerm (cs : List Nat) (τ : Nat) (rp : List R) (hrp : rp.length = τ) (i : Nat)
    (T : Nat → R) (c : R) (Es : List (Factor R)) (e : Nat → R)
    (hEs : ∀ idx, prodAt Es idx = e (dig cs i idx)) :
    cubeSum [wTerm cs rp i T c Es] (cs.sum + τ)
      = mul c (mle (fun hi => sumTo (fun m => mul (e m) (T (m + 2 ^ wd cs i * hi)))
          (2 ^ wd cs i)) rp) := by
  rw [cubeSum_single, ← mle_scale]
  refine (cube_eq_split cs.sum τ rp hrp _ (fun lo hi => mul c (mul (zProd cs i lo)
    (mul (e (dig cs i lo)) (T (dig cs i lo + 2 ^ wd cs i * hi))))) (fun lo hi hlo _ => ?_)).trans ?_
  · show mul c (mul (eqTab rp ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum))
        (mul (T (dig cs i (lo + 2 ^ cs.sum * hi) + 2 ^ wd cs i * ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum)))
          (prodAt (Es ++ zFactors cs i) (lo + 2 ^ cs.sum * hi)))) = _
    have hz : prodAt (zFactors cs i) (lo + 2 ^ cs.sum * hi) = (zProd cs i lo : R) := by
      unfold zFactors zProd
      rw [prodAt_range]
      apply prodTo_congr
      intro b hb
      show (if inDig cs i b then one else sub one (bitVal ((lo + 2 ^ cs.sum * hi).testBit b))) = _
      rw [testBit_low _ _ _ b hlo hb]
    rw [div_low _ _ _ hlo, dig_low _ _ _ _ hlo, prodAt_append, hEs, dig_low _ _ _ _ hlo, hz,
      alg_wide]
  · congr 1
    funext hi
    rw [sumTo_mul_left]
    congr 1
    exact z_collapse cs i (fun m => mul (e m) (T (m + 2 ^ wd cs i * hi)))

/-- Column `T`'s sum over its digit at cycle `hi`: the left side of (S). -/
def sW (cs : List Nat) (i : Nat) (T : Nat → R) (hi : Nat) : R :=
  sumTo (fun m => T (m + 2 ^ wd cs i * hi)) (2 ^ wd cs i)

/-- `Σ_m eq(rho, m) eq(sigma, m) T(m, hi)`: the right side of (O) at `(rho, sigma)`. -/
def qW (cs : List Nat) (i : Nat) (T : Nat → R) (rho sigma : List R) (hi : Nat) : R :=
  sumTo (fun m => mul (mul (eqTab rho m) (eqTab sigma m)) (T (m + 2 ^ wd cs i * hi))) (2 ^ wd cs i)

/-- `Σ_m m_t T(m, hi)`: the right side of (L) for bit `t` of the digit. -/
def lW (cs : List Nat) (i : Nat) (T : Nat → R) (t hi : Nat) : R :=
  sumTo (fun m => mul (bitVal (m.testBit t)) (T (m + 2 ^ wd cs i * hi))) (2 ^ wd cs i)

theorem testBit_dig (cs : List Nat) (i idx t : Nat) (ht : t < wd cs i) :
    (dig cs i idx).testBit t = idx.testBit (off cs i + t) := by
  unfold dig
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true ht, Bool.true_and,
    Nat.add_comm]

theorem cube_colTerms (cs : List Nat) (τ : Nat) (rp : List R) (hrp : rp.length = τ) (i : Nat)
    (T : Nat → R) (g₁ g₂ : R) (lam : Nat → R) (rho sigma : List R) :
    cubeSum (colTerms cs rp i T g₁ g₂ lam rho sigma) (cs.sum + τ)
      = add (mul g₁ (mle (sW cs i T) rp))
          (add (mul g₂ (mle (qW cs i T rho sigma) rp))
            (sumTo (fun t => mul (lam t) (mle (lW cs i T t) rp)) (wd cs i))) := by
  unfold colTerms
  rw [cubeSum_append, cubeSum_cons,
    cube_wTerm cs τ rp hrp i T g₁ [] (fun _ => (one : R)) (fun _ => rfl),
    cube_wTerm cs τ rp hrp i T g₂ _ (fun m => mul (eqTab rho m) (mul (eqTab sigma m) one))
      (fun _ => rfl),
    cubeSum_wideAll, add_assoc]
  unfold sW qW lW
  simp only [one_mul, mul_one]
  refine congrArg (add _) (congrArg (add _) ?_)
  apply sumTo_congr
  intro t ht
  rw [cube_wTerm cs τ rp hrp i T (lam t) _ (fun m => mul (bitVal (m.testBit t)) one)
      (fun idx => by
        show mul (bitVal (idx.testBit (off cs i + t))) one = mul (bitVal ((dig cs i idx).testBit t)) one
        rw [testBit_dig cs i idx t ht])]
  simp only [mul_one]

/-- The read sum `Σ_k ra(k, hi) Val(k, hi)` at cycle `hi`. -/
def rSum (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (vt : Nat → R) (hi : Nat) : R :=
  sumTo (fun lo => mul (indTab cs a A (lo + 2 ^ cs.sum * hi)) (vt (lo + 2 ^ cs.sum * hi))) (2 ^ cs.sum)

/-- The share of one-hot column `p` in the cube sum. -/
def colCube (cs : List Nat) (rp rho sigma : List R) (B : Batch R) (C : Cols R) (p : Nat) : R :=
  add (mul (B.g1 p) (mle (sW cs (wcol cs p).2 (colT cs C p)) rp))
    (add (mul (B.g2 p) (mle (qW cs (wcol cs p).2 (colT cs C p) (digPt cs (wcol cs p).2 rho)
        (digPt cs (wcol cs p).2 sigma)) rp))
      (sumTo (fun t => mul (B.lam p t) (mle (lW cs (wcol cs p).2 (colT cs C p) t) rp))
        (wd cs (wcol cs p).2)))

/-- **The cube sum of the first sum-check.** -/
theorem mainTermsW_cubeSum (cs : List Nat) (τ : Nat) (rp : List R) (hrp : rp.length = τ)
    (rho sigma : List R) (B : Batch R) (C : Cols R) (vt : Nat → R) :
    cubeSum (mainTermsW cs rp rho sigma B C vt) (cs.sum + τ)
      = add (mle (fun hi => add (rSum cs C.ra C.RA vt hi) (mul B.g (rSum cs C.wa C.WA vt hi))) rp)
          (sumTo (colCube cs rp rho sigma B C) (nwide cs)) := by
  unfold mainTermsW
  rw [cubeSum_append, cubeSum_cons, cube_read cs τ rp hrp, cube_read cs τ rp hrp, cubeSum_wideAll]
  congr 1
  · rw [one_mul, mle_add, mle_scale]
    rfl
  · exact sumTo_congr _ (fun p _ => cube_colTerms (R := R) cs τ rp hrp _ _ _ _ _ _ _)

end Cube

/-! ## 6. The final check -/

section Final

variable {R : Type} [LawfulCommRing R]

theorem evalMle_cons (t : Term R) (ts : List (Term R)) (rs : List R) :
    evalMle (t :: ts) rs = add (evalMle [t] rs) (evalMle ts rs) := evalMle_append [t] ts rs

theorem evalMle_wideAll (f : Nat → List (Term R)) (rs : List R) : ∀ n,
    evalMle (wideAll f n) rs = sumTo (fun p => evalMle (f p) rs) n
  | 0 => rfl
  | n + 1 => by
    rw [wideAll, evalMle_append, evalMle_wideAll f rs n]
    rfl

theorem evalMle_single (t : Term R) (rs : List R) : evalMle [t] rs = mul t.1 (prodMle t.2 rs) :=
  add_zero _

theorem digPt_length (cs : List Nat) (i : Nat) (x : List R) (hx : x.length = cs.sum) :
    (digPt cs i x).length = wd cs i :=
  seg_length _ _ _ (by rw [hx]; exact off_wd_le cs i)

/-- The extension of a table that reads only digit `i` is its extension at digit `i`'s
coordinates. -/
theorem mle_dig (cs : List Nat) (i : Nat) (H : Nat → R) (x : List R) (hx : x.length = cs.sum) :
    mle (fun lo => H (dig cs i lo)) x = mle H (digPt cs i x) := by
  have hle := off_wd_le cs i
  have e : x.take (off cs i) ++ (digPt cs i x ++ (x.drop (off cs i)).drop (wd cs i)) = x := by
    unfold digPt seg
    rw [List.take_append_drop, List.take_append_drop]
  have htl : (x.take (off cs i)).length = off cs i := by rw [List.length_take]; omega
  have hml := digPt_length cs i x hx
  rw [← congrArg (mle (fun lo => H (dig cs i lo))) e, mle_append, htl]
  have h1 : ∀ hi, mle (fun lo => H (dig cs i (lo + 2 ^ off cs i * hi))) (x.take (off cs i))
      = H (hi % 2 ^ wd cs i) := by
    intro hi
    refine (mle_congr _ (w := fun _ => H (hi % 2 ^ wd cs i)) (fun lo hlo => ?_)).trans (mle_const _ _)
    rw [htl] at hlo
    show H ((lo + 2 ^ off cs i * hi) / 2 ^ off cs i % 2 ^ wd cs i) = H (hi % 2 ^ wd cs i)
    rw [div_low _ _ _ hlo]
  simp only [h1]
  rw [mle_append, hml]
  have h2 : ∀ hi, mle (fun lo => H ((lo + 2 ^ wd cs i * hi) % 2 ^ wd cs i)) (digPt cs i x)
      = mle H (digPt cs i x) := by
    intro hi
    exact mle_congr _ (fun lo hlo => by rw [hml] at hlo; rw [mod_low _ _ _ hlo])
  simp only [h2]
  exact mle_const _ _

/-- **The window lemma**: a digit table on the index `k + 2^kappa j` has, at `(x, y)`, the
extension of the table at `(x_i, y)`. -/
theorem mle_window (cs : List Nat) (i : Nat) (G : Nat → R) (x y : List R) (hx : x.length = cs.sum) :
    mle (fun idx => G (dig cs i idx + 2 ^ wd cs i * (idx / 2 ^ cs.sum))) (x ++ y)
      = mle G (digPt cs i x ++ y) := by
  rw [mle_append x y, mle_append (digPt cs i x) y, digPt_length cs i x hx, hx]
  have h : ∀ hi, mle (fun lo => G (dig cs i (lo + 2 ^ cs.sum * hi)
        + 2 ^ wd cs i * ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum))) x
      = mle (fun lo => G (lo + 2 ^ wd cs i * hi)) (digPt cs i x) := by
    intro hi
    refine (mle_congr x (w := fun lo => G (dig cs i lo + 2 ^ wd cs i * hi)) (fun lo hlo => ?_)).trans
      (mle_dig cs i (fun m => G (m + 2 ^ wd cs i * hi)) x hx)
    rw [hx] at hlo
    show G (dig cs i (lo + 2 ^ cs.sum * hi) + 2 ^ wd cs i * ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum))
      = G (dig cs i lo + 2 ^ wd cs i * hi)
    rw [dig_low _ _ _ _ hlo, div_low _ _ _ hlo]
  simp only [h]

theorem mle_zFactor (cs : List Nat) (i b : Nat) (x y : List R) (hx : x.length = cs.sum)
    (hb : b < cs.sum) :
    mle (zFactor cs i b : Factor R).tab (x ++ y)
      = if inDig cs i b then one else sub one (x.getD b zero) := by
  by_cases hd : inDig cs i b = true
  · have e : (zFactor cs i b : Factor R).tab = fun _ => one := funext (fun _ => ite_eq_left hd)
    rw [e, mle_const, ite_eq_left hd]
  · have e : (zFactor cs i b : Factor R).tab = fun idx => sub one (bitVal (idx.testBit b)) :=
      funext (fun _ => ite_eq_right hd)
    rw [e, ite_eq_right hd, mle_sub (fun _ => one), mle_const,
      mle_testBit (x ++ y) b (by rw [List.length_append]; omega), getD_app x y zero (by omega)]

/-- `Z_i(x) = Π_{b ∉ digit i} (1 - x_b)`. -/
def zVal (cs : List Nat) (i : Nat) (x : List R) : R :=
  prodTo (fun b => if inDig cs i b then one else sub one (x.getD b zero)) cs.sum

theorem prodMle_zFactors (cs : List Nat) (i : Nat) (x y : List R) (hx : x.length = cs.sum) :
    prodMle (zFactors cs i) (x ++ y) = (zVal cs i x : R) := by
  unfold zFactors zVal
  rw [prodMle_range]
  exact prodTo_congr _ (fun b hb => mle_zFactor cs i b x y hx hb)

theorem mle_eqDigFactor (cs : List Nat) (i : Nat) (rs x y : List R) (hx : x.length = cs.sum)
    (hrs : rs.length = wd cs i) :
    mle (eqDigFactor cs i rs).tab (x ++ y) = eqPoints rs (digPt cs i x) := by
  have e : (eqDigFactor cs i rs).tab
      = fun idx => (fun q => eqTab rs (q % 2 ^ wd cs i)) (dig cs i idx + 2 ^ wd cs i * (idx / 2 ^ cs.sum)) :=
    funext (fun idx => by
      show eqTab rs (dig cs i idx) = eqTab rs ((dig cs i idx + 2 ^ wd cs i * (idx / 2 ^ cs.sum)) % 2 ^ wd cs i)
      rw [mod_low _ _ _ (dig_lt cs i idx)])
  rw [e]
  refine (mle_window cs i (fun q => eqTab rs (q % 2 ^ wd cs i)) x y hx).trans ?_
  rw [mle_append, digPt_length cs i x hx]
  have h : ∀ hi, mle (fun lo => eqTab rs ((lo + 2 ^ wd cs i * hi) % 2 ^ wd cs i)) (digPt cs i x)
      = eqPoints rs (digPt cs i x) := by
    intro hi
    rw [← mle_eqTab rs _ (by rw [hrs, digPt_length cs i x hx])]
    exact mle_congr _ (fun lo hlo => by
      rw [digPt_length cs i x hx] at hlo; rw [mod_low _ _ _ hlo])
  simp only [h]
  exact mle_const _ _

theorem mle_bitFactor (b : Nat) (x y : List R) (hb : b < x.length) :
    mle (bitFactor b : Factor R).tab (x ++ y) = x.getD b zero := by
  rw [show (bitFactor b : Factor R).tab = fun idx => bitVal (idx.testBit b) from rfl,
    mle_testBit (x ++ y) b (by rw [List.length_append]; omega), getD_app x y zero hb]

theorem evalMle_wTerm (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (c : R)
    (Es : List (Factor R)) (x y : List R) (hx : x.length = cs.sum) (hy : rp.length = y.length) :
    evalMle [wTerm cs rp i T c Es] (x ++ y)
      = mul c (mul (eqPoints rp y) (mul (mle T (digPt cs i x ++ y))
          (mul (prodMle Es (x ++ y)) (zVal cs i x)))) := by
  rw [evalMle_single]
  show mul c (mul (mle (eqFactor cs.sum rp).tab (x ++ y)) (mul (mle (colFactor cs i T).tab (x ++ y))
    (prodMle (Es ++ zFactors cs i) (x ++ y)))) = _
  rw [mle_eqFactor cs.sum rp x y hx hy, prodMle_append, prodMle_zFactors cs i x y hx]
  rw [show (colFactor cs i T).tab = fun idx => T (dig cs i idx + 2 ^ wd cs i * (idx / 2 ^ cs.sum))
    from rfl, mle_window cs i T x y hx]

theorem alg_w (c E A P Z : R) :
    mul c (mul E (mul A (mul P Z))) = mul (mul E A) (mul Z (mul c P)) := by
  rw [mul_left_comm' c E, mul_left_comm' c A, mul_comm P Z, ← mul_assoc E A, mul_left_comm' c Z]

/-- The verifier's coefficient of column `T` of digit `i`:
`Z_i(x) · (g₁ + g₂ eq(rho, x_i) eq(sigma, x_i) + Σ_t λ_t x_(off i + t))`. -/
def wideCoefW (cs : List Nat) (i : Nat) (x rho sigma : List R) (g₁ g₂ : R) (lam : Nat → R) : R :=
  mul (zVal cs i x) (add (add g₁ (mul g₂ (mul (eqPoints rho (digPt cs i x))
    (eqPoints sigma (digPt cs i x))))) (sumTo (fun t => mul (lam t) (x.getD (off cs i + t) zero)) (wd cs i)))

theorem evalMle_colTerms (cs : List Nat) (rp : List R) (i : Nat) (T : Nat → R) (g₁ g₂ : R)
    (lam : Nat → R) (rho sigma x y : List R) (hx : x.length = cs.sum) (hy : rp.length = y.length)
    (hrho : rho.length = wd cs i) (hsig : sigma.length = wd cs i) :
    evalMle (colTerms cs rp i T g₁ g₂ lam rho sigma) (x ++ y)
      = mul (eqPoints rp y) (mul (wideCoefW cs i x rho sigma g₁ g₂ lam) (mle T (digPt cs i x ++ y))) := by
  unfold colTerms
  rw [evalMle_append, evalMle_cons, evalMle_wTerm cs rp i T _ _ x y hx hy,
    evalMle_wTerm cs rp i T _ _ x y hx hy, evalMle_wideAll,
    sumTo_congr _ (fun t ht => evalMle_wTerm cs rp i T _ _ x y hx hy)]
  show add (add (mul g₁ (mul _ (mul _ (mul one _))))
      (mul g₂ (mul _ (mul _ (mul (mul (mle (eqDigFactor cs i rho).tab (x ++ y))
        (mul (mle (eqDigFactor cs i sigma).tab (x ++ y)) one)) _)))))
        (sumTo (fun t => mul (lam t) (mul _ (mul _ (mul (mul (mle (bitFactor (off cs i + t)).tab
          (x ++ y)) one) _)))) (wd cs i)) = _
  rw [mle_eqDigFactor cs i rho x y hx hrho, mle_eqDigFactor cs i sigma x y hx hsig,
    sumTo_congr _ (fun t ht => by
      rw [mle_bitFactor (off cs i + t) x y (by have := off_wd_le cs i; omega)])]
  rw [alg_w g₁ (eqPoints rp y) (mle T (digPt cs i x ++ y)) one (zVal cs i x),
    alg_w g₂ (eqPoints rp y) (mle T (digPt cs i x ++ y))
      (mul (eqPoints rho (digPt cs i x)) (mul (eqPoints sigma (digPt cs i x)) one)) (zVal cs i x),
    sumTo_congr _ (fun t _ => alg_w (lam t) (eqPoints rp y) (mle T (digPt cs i x ++ y))
      (mul (x.getD (off cs i + t) zero) one) (zVal cs i x))]
  simp only [mul_one]
  rw [sumTo_mul_left, sumTo_mul_left, ← left_distrib, ← left_distrib, ← left_distrib,
    ← left_distrib]
  unfold wideCoefW
  rw [mul_assoc (eqPoints rp y), mul_comm (mle T _)]

/-- The product of the digit claims of an address column at `(x, y)`. -/
def dProd (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (x y : List R) : R :=
  prodTo (fun i => mle (digTab cs a A i) (digPt cs i x ++ y)) cs.length

theorem prodMle_digits (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (x y : List R)
    (hx : x.length = cs.sum) : prodMle (digits cs a A) (x ++ y) = dProd cs a A x y := by
  unfold digits dProd
  rw [prodMle_range]
  exact prodTo_congr _ (fun i _ => mle_window cs i _ x y hx)

theorem alg_main (E P₁ P₂ V g S : R) :
    add (add (mul one (mul E (mul P₁ (mul V one)))) (mul g (mul E (mul P₂ (mul V one))))) (mul E S)
      = mul E (add (mul (add P₁ (mul g P₂)) V) S) := by
  rw [one_mul, mul_one, mul_left_comm' g E, ← left_distrib, ← left_distrib,
    right_distrib, mul_assoc g]

/-- **The final check of the first sum-check** on the extensions of its tables:
`eq_points(r', y) · ((Π_i ra_i~ + g Π_i wa_i~) · Val~(x, y) + Σ_A coef_A · A~(x_i, y))`. -/
theorem mainTermsW_evalMle (cs : List Nat) (rp rho sigma x y : List R) (hx : x.length = cs.sum)
    (hy : rp.length = y.length) (hrho : rho.length = cs.sum) (hsig : sigma.length = cs.sum)
    (B : Batch R) (C : Cols R) (vt : Nat → R) :
    evalMle (mainTermsW cs rp rho sigma B C vt) (x ++ y)
      = mul (eqPoints rp y)
          (add (mul (add (dProd cs C.ra C.RA x y) (mul B.g (dProd cs C.wa C.WA x y))) (mle vt (x ++ y)))
            (sumTo (fun p => mul (wideCoefW cs (wcol cs p).2 x (digPt cs (wcol cs p).2 rho)
                (digPt cs (wcol cs p).2 sigma) (B.g1 p) (B.g2 p) (B.lam p))
              (mle (colT cs C p) (digPt cs (wcol cs p).2 x ++ y))) (nwide cs))) := by
  unfold mainTermsW
  rw [evalMle_append, evalMle_cons, evalMle_single, evalMle_single, evalMle_wideAll,
    sumTo_congr _ (fun p _ => evalMle_colTerms cs rp _ _ _ _ _ _ _ x y hx hy
      (digPt_length cs _ rho hrho) (digPt_length cs _ sigma hsig)), sumTo_mul_left]
  show add (add (mul one (mul (mle (eqFactor cs.sum rp).tab (x ++ y))
      (prodMle (digits cs C.ra C.RA ++ [Factor.full vt]) (x ++ y))))
    (mul B.g (mul (mle (eqFactor cs.sum rp).tab (x ++ y))
      (prodMle (digits cs C.wa C.WA ++ [Factor.full vt]) (x ++ y))))) _ = _
  rw [mle_eqFactor cs.sum rp x y hx hy, prodMle_append, prodMle_append,
    prodMle_digits cs _ _ x y hx, prodMle_digits cs _ _ x y hx]
  exact alg_main _ _ _ _ _ _

end Final

end Wide

end Dsig.Piop.Twist

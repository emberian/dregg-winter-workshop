/-
# `Dsig.Piop.TwistWideZeroCheck` — the first Twist challenges with one-hot digits

The challenges before the first sum-check are `r'` (`tau`), `rho`, `sigma` (`kappa` each), `g`,
`(g₁, g₂)` per one-hot column and one `λ` per digit bit of each one-hot column.  With the word,
orthogonality and link values true, the first sum-check's claim minus its cube sum is the
batched combination of the defect tables of (R), (W), and per one-hot column of (S), (O) and,
per digit bit, (L) (`notes/twist.md` section 4.1).

`wide_defect_of_bad`: if the one-hot columns are 0/1-valued and it is not the case that every
one-hot digit vector is a unit vector, (L) holds and the trace the addresses define is
consistent, then one of those tables is non-zero somewhere on the cube.

`twist_wide_zero_check`: in that case the challenge tuples on which the batched combination
vanishes are at most `(tau + 2 kappa + 1 + 2 wide + links) / |S|` of all tuples.
-/
import Dsig.Piop.TwistWideDefects
import Dsig.Piop.TwistDigits

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

/-- The committed data of a Twist instance with digit widths `cs`. -/
structure WData (R : Type) where
  cs : List Nat
  τ : Nat
  init : Nat → R
  C : Cols R
  rv : Nat → R
  wv : Nat → R
  inc : Nat → R

namespace WData

variable {R : Type} [LawfulIntegralDomain R] (D : WData R)

def tr : Nat → Cycle R := fun j => ⟨D.C.ra j, D.rv j, D.C.wa j, D.wv j⟩

/-- `Val` from the committed write columns. -/
def vt : Nat → R := vtW D.cs.sum D.init (indTab D.cs D.C.wa D.C.WA) D.inc

def nw : Nat := nwide D.cs
def col (p : Nat) : Nat := (wcol D.cs p).2
def T (p : Nat) : Nat → R := colT D.cs D.C p
def addrOf (p : Nat) : Nat → Nat := if (wcol D.cs p).1 then D.C.wa else D.C.ra

/-- Defect of (R): `rv(j) - Σ_k ra(k, j) Val(k, j)`. -/
def RD (j : Nat) : R := sub (D.rv j) (rSum D.cs D.C.ra D.C.RA D.vt j)
/-- Defect of (W): `wv(j) - inc(j) - Σ_k wa(k, j) Val(k, j)`. -/
def WD (j : Nat) : R := sub (sub (D.wv j) (D.inc j)) (rSum D.cs D.C.wa D.C.WA D.vt j)
/-- Defect of (S) for one-hot column `p`: `1 - Σ_m A(m, j)`. -/
def SD (p j : Nat) : R := sub one (sW D.cs (D.col p) (D.T p) j)
/-- Defect of (L) for bit `t` of one-hot column `p`: `a_b(j) - Σ_m m_t A(m, j)`. -/
def LD (p t j : Nat) : R :=
  sub (bitVal ((D.addrOf p j).testBit (off D.cs (D.col p) + t))) (lW D.cs (D.col p) (D.T p) t j)

def pad (f : Nat → R) (idx : Nat) : R := f (idx % 2 ^ D.τ)

/-- The batched tables after `(R)`, in challenge order: `(W)`, then `(S), (O)` per column, then
`(L)` per column and digit bit. -/
def tabs : List (Nat → R) :=
  [D.pad D.WD] ++ catL (fun p => [D.pad (D.SD p), oTab D.cs D.τ (D.col p) (D.T p)]) D.nw
    ++ catL (fun p => (List.range (wd D.cs (D.col p))).map (fun t => D.pad (D.LD p t))) D.nw

/-- The number of `λ` scalars: one per digit bit of each one-hot column. -/
def links : Nat := blkOff (fun p => wd D.cs (D.col p)) D.nw

/-- **The good case**: every one-hot digit vector is a unit vector, (L) ties it to the address
bits, and the trace the addresses define is consistent. -/
abbrev Good : Prop :=
  (∀ p, p < D.nw → ∀ j, j < 2 ^ D.τ →
      IsUnitVector (fun m => D.T p (m + 2 ^ wd D.cs (D.col p) * j)) (2 ^ wd D.cs (D.col p)))
    ∧ (∀ p, p < D.nw → ∀ j, j < 2 ^ D.τ → ∀ t, t < wd D.cs (D.col p) →
      bitVal ((D.addrOf p j).testBit (off D.cs (D.col p) + t)) = lW D.cs (D.col p) (D.T p) t j)
    ∧ TrueInc D.init D.tr D.inc (2 ^ D.τ) ∧ Consistent D.init D.tr (2 ^ D.τ)

end WData

section ZeroCheck

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem mem_catL {α : Type} (f : Nat → List α) (x : α) (p : Nat) (hx : x ∈ f p) :
    ∀ n, p < n → x ∈ catL f n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show x ∈ catL f n ++ f n
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact List.mem_append_left _ (mem_catL f x p hx n h)
    · exact List.mem_append_right _ hx

theorem length_catL {α : Type} (f : Nat → List α) (len : Nat → Nat) (h : ∀ p, (f p).length = len p) :
    ∀ n, (catL f n).length = blkOff len n
  | 0 => rfl
  | n + 1 => by rw [catL, List.length_append, length_catL f len h n, h]; rfl

theorem wcol_lookup (cs : List Nat) (b : Bool) (i : Nat) (hi : i ∈ wideIdx cs) :
    ∃ p, p < nwide cs ∧ wcol cs p = (b, i) := by
  have hm : (b, i) ∈ wcols cs := by
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨p, hp, e⟩ := List.mem_iff_getElem.mp hm
  refine ⟨p, hp, ?_⟩
  unfold wcol
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, e]
  rfl

theorem dig_place (cs : List Nat) (i x : Nat) (hx : x < 2 ^ wd cs i) :
    dig cs i (2 ^ off cs i * x) = x ∧ 2 ^ off cs i * x < 2 ^ cs.sum := by
  constructor
  · have := dig_split cs i 0 x 0 (Nat.pow_pos (by decide)) hx
    simpa using this
  · have h1 : 2 ^ off cs i * x < 2 ^ off cs i * 2 ^ wd cs i :=
      Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide))
    have h2 : 2 ^ off cs i * 2 ^ wd cs i ≤ 2 ^ cs.sum := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (off_wd_le cs i)
    omega

/-- **Not good means a non-zero defect.** -/
theorem wide_defect_of_bad (D : WData R) (hw : ∀ i, i < D.cs.length → 0 < wd D.cs i)
    (h01 : ∀ p, p < D.nw → ∀ m, m < 2 ^ wd D.cs (D.col p) → ∀ j, j < 2 ^ D.τ →
      D.T p (m + 2 ^ wd D.cs (D.col p) * j) = zero ∨ D.T p (m + 2 ^ wd D.cs (D.col p) * j) = one)
    (hra : ∀ j, j < 2 ^ D.τ → D.C.ra j < 2 ^ D.cs.sum) (hwa : ∀ j, j < 2 ^ D.τ → D.C.wa j < 2 ^ D.cs.sum)
    (hbad : ¬ D.Good) :
    ∃ v, v ∈ D.pad D.RD :: D.tabs ∧ ∃ x, x < 2 ^ (D.τ + (D.cs.sum + D.cs.sum)) ∧ v x ≠ zero := by
  apply Classical.byContradiction
  intro hno
  have hz : ∀ v, v ∈ D.pad D.RD :: D.tabs → ∀ x, x < 2 ^ (D.τ + (D.cs.sum + D.cs.sum)) → v x = zero :=
    fun v hv x hx => Classical.byContradiction (fun h => hno ⟨v, hv, x, hx, h⟩)
  have hjn : ∀ j, j < 2 ^ D.τ → j < 2 ^ (D.τ + (D.cs.sum + D.cs.sum)) := fun j hj =>
    Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
  have hpad : ∀ f, D.pad f ∈ D.pad D.RD :: D.tabs → ∀ j, j < 2 ^ D.τ → f j = zero := by
    intro f hf j hj
    have := hz _ hf j (hjn j hj)
    unfold WData.pad at this
    rwa [Nat.mod_eq_of_lt hj] at this
  have memT : ∀ v, v ∈ D.tabs → v ∈ D.pad D.RD :: D.tabs := fun v hv => List.mem_cons_of_mem _ hv
  -- (S) and (O): unit vectors
  have hunit : ∀ p, p < D.nw → ∀ j, j < 2 ^ D.τ →
      IsUnitVector (fun m => D.T p (m + 2 ^ wd D.cs (D.col p) * j)) (2 ^ wd D.cs (D.col p)) := by
    intro p hp j hj
    have hne : (one : R) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm
    rw [unitVector_iff_orth_sum hne _ _ (fun m hm => h01 p hp m hm j hj)]
    constructor
    · intro x y hx hy hxy
      have hO : oTab D.cs D.τ (D.col p) (D.T p) ∈ D.pad D.RD :: D.tabs :=
        memT _ (List.mem_append_left _ (List.mem_append_right _
          (mem_catL _ _ p (List.mem_cons_of_mem _ List.mem_cons_self) _ hp)))
      obtain ⟨dx, hxl⟩ := dig_place D.cs (D.col p) x hx
      obtain ⟨dy, hyl⟩ := dig_place D.cs (D.col p) y hy
      let u := 2 ^ off D.cs (D.col p) * x + 2 ^ D.cs.sum * (2 ^ off D.cs (D.col p) * y)
      have hu : u < 2 ^ (D.cs.sum + D.cs.sum) := by
        rw [Nat.pow_add]; exact lt_mul_of_lt hxl hyl
      have hidx : j + 2 ^ D.τ * u < 2 ^ (D.τ + (D.cs.sum + D.cs.sum)) := by
        rw [Nat.pow_add]; exact lt_mul_of_lt hj hu
      have h := hz _ hO _ hidx
      unfold oTab at h
      rw [div_low _ _ _ hj, mod_low _ _ _ hj, mod_low _ _ _ hxl, div_low _ _ _ hxl, dx, dy,
        decide_eq_false hxy] at h
      rw [show mul (bitVal false) (D.T p (y + 2 ^ wd D.cs (D.col p) * j)) = (zero : R) from
        LawfulCommRing.zero_mul _, LawfulCommRing.sub_zero] at h
      exact h
    · have hS : D.pad (D.SD p) ∈ D.pad D.RD :: D.tabs :=
        memT _ (List.mem_append_left _ (List.mem_append_right _
          (mem_catL _ _ p List.mem_cons_self _ hp)))
      have := hpad _ hS j hj
      unfold WData.SD sW at this
      exact (LawfulCommRing.eq_of_sub_eq_zero this).symm
  -- (L)
  have hlink : ∀ p, p < D.nw → ∀ j, j < 2 ^ D.τ → ∀ t, t < wd D.cs (D.col p) →
      bitVal ((D.addrOf p j).testBit (off D.cs (D.col p) + t)) = lW D.cs (D.col p) (D.T p) t j := by
    intro p hp j hj t ht
    have hL : D.pad (D.LD p t) ∈ D.pad D.RD :: D.tabs :=
      memT _ (List.mem_append_right _ (mem_catL _ _ p
        (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) _ hp))
    exact LawfulCommRing.eq_of_sub_eq_zero (hpad _ hL j hj)
  -- every digit table is its digit's indicator
  have hdig : ∀ (wr : Bool), ∀ j, j < 2 ^ D.τ → ∀ i, i < D.cs.length → ∀ m, m < 2 ^ wd D.cs i →
      digTab D.cs (if wr then D.C.wa else D.C.ra) (if wr then D.C.WA else D.C.RA) i
          (m + 2 ^ wd D.cs i * j)
        = bitVal (decide (m = dig D.cs i ((if wr then D.C.wa else D.C.ra) j))) := by
    intro wr j hj i hi m hm
    by_cases h1 : wd D.cs i = 1
    · exact onebit_onehot D.cs i _ _ h1 j m hm
    · have hwi : i ∈ wideIdx D.cs :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true (by have := hw i hi; omega)⟩
      obtain ⟨p, hp, hpc⟩ := wcol_lookup D.cs wr i hwi
      have hcol : D.col p = i := by unfold WData.col; rw [hpc]
      have hT : D.T p = digTab D.cs (if wr then D.C.wa else D.C.ra) (if wr then D.C.WA else D.C.RA) i := by
        unfold WData.T colT; rw [hpc]; cases wr <;> rfl
      have hA : D.addrOf p = (if wr then D.C.wa else D.C.ra) := by
        unfold WData.addrOf; rw [hpc]
      have := wide_onehot D.cs i (D.T p) ((if wr then D.C.wa else D.C.ra) j) j
        (by have := hunit p hp j hj; rwa [hcol] at this)
        (fun t ht => by have := hlink p hp j hj t (by rw [hcol]; exact ht); rwa [hcol, hA] at this)
        m hm
      rwa [hT] at this
  have hind : ∀ (wr : Bool), ∀ j, j < 2 ^ D.τ → ∀ k, k < 2 ^ D.cs.sum →
      indTab D.cs (if wr then D.C.wa else D.C.ra) (if wr then D.C.WA else D.C.RA) (k + 2 ^ D.cs.sum * j)
        = bitVal (decide (k = (if wr then D.C.wa else D.C.ra) j)) := by
    intro wr j hj k hk
    exact indTab_onehot D.cs _ _ j k (hdig wr j hj) hk (by cases wr <;> simp [hra j hj, hwa j hj])
  have hval : ∀ j, j < 2 ^ D.τ → ∀ k, k < 2 ^ D.cs.sum → D.vt (k + 2 ^ D.cs.sum * j) = val D.init D.tr D.inc k j :=
    fun j hj k hk => vtW_eq_val D.cs.sum D.init _ D.inc D.tr k hk (2 ^ D.τ)
      (fun j' hj' => hind true j' hj' k hk) j (Nat.le_of_lt hj)
  have hsum : ∀ (wr : Bool), ∀ j, j < 2 ^ D.τ →
      rSum D.cs (if wr then D.C.wa else D.C.ra) (if wr then D.C.WA else D.C.RA) D.vt j
        = val D.init D.tr D.inc ((if wr then D.C.wa else D.C.ra) j) j := by
    intro wr j hj
    have hal : (if wr then D.C.wa else D.C.ra) j < 2 ^ D.cs.sum := by
      cases wr <;> simp [hra j hj, hwa j hj]
    unfold rSum
    rw [sumTo_congr _ (fun k hk => by rw [hind wr j hj k hk])]
    rw [sumTo_ind_mul (fun k => D.vt (k + 2 ^ D.cs.sum * j)) _ _ hal]
    exact hval j hj _ hal
  apply hbad
  refine ⟨hunit, hlink, ?_⟩
  rw [← twist_identities_iff]
  constructor
  · intro j hj
    have h := hpad _ List.mem_cons_self j hj
    unfold WData.RD at h
    have := hsum false j hj
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this] at h
    exact LawfulCommRing.eq_of_sub_eq_zero h
  · intro j hj
    have h := hpad _ (memT _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))) j hj
    unfold WData.WD at h
    have := hsum true j hj
    simp only [ite_true] at this
    rw [this] at h
    have h2 := LawfulCommRing.eq_of_sub_eq_zero h
    show D.wv j = add (D.inc j) (val D.init D.tr D.inc (D.C.wa j) j)
    rw [← h2, add_comm, LawfulCommRing.sub_add_cancel]

/-- **The batched one-hot zero-check.**  With the challenges `r' ++ rho ++ sigma` (`tau + 2 kappa`)
followed by `g`, the `(g₁, g₂)` pairs and the `λ`s, a bad instance makes the batched defect
vanish on at most `(tau + 2 kappa + 1 + 2 wide + links) / |S|` of the tuples. -/
theorem twist_wide_zero_check (S : List R) (hS : S.Nodup) (D : WData R)
    (hw : ∀ i, i < D.cs.length → 0 < wd D.cs i)
    (h01 : ∀ p, p < D.nw → ∀ m, m < 2 ^ wd D.cs (D.col p) → ∀ j, j < 2 ^ D.τ →
      D.T p (m + 2 ^ wd D.cs (D.col p) * j) = zero ∨ D.T p (m + 2 ^ wd D.cs (D.col p) * j) = one)
    (hra : ∀ j, j < 2 ^ D.τ → D.C.ra j < 2 ^ D.cs.sum) (hwa : ∀ j, j < 2 ^ D.τ → D.C.wa j < 2 ^ D.cs.sum)
    (hbad : ¬ D.Good) :
    ((tuples S (D.τ + (D.cs.sum + D.cs.sum) + (1 + 2 * D.nw + D.links))).filter (fun rs => decide
        (linComb (mle (D.pad D.RD) (rs.take (D.τ + (D.cs.sum + D.cs.sum))))
          (D.tabs.map (fun v => mle v (rs.take (D.τ + (D.cs.sum + D.cs.sum)))))
          (rs.drop (D.τ + (D.cs.sum + D.cs.sum))) = zero))).length * S.length
      ≤ (D.τ + (D.cs.sum + D.cs.sum) + (1 + 2 * D.nw + D.links))
          * S.length ^ (D.τ + (D.cs.sum + D.cs.sum) + (1 + 2 * D.nw + D.links)) := by
  have hlen : D.tabs.length = 1 + 2 * D.nw + D.links := by
    unfold WData.tabs WData.links
    rw [List.length_append, List.length_append,
      length_catL _ (fun _ => 2) (fun _ => rfl),
      length_catL _ (fun p => wd D.cs (D.col p)) (fun p => by simp)]
    have : ∀ n, blkOff (fun _ => 2) n = 2 * n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => show blkOff _ n + 2 = _; rw [ih]; omega
    rw [this]
    rfl
  rw [← hlen]
  exact batched_zero_count S hS (D.pad D.RD) D.tabs _ (wide_defect_of_bad D hw h01 hra hwa hbad)

end ZeroCheck

end Wide

end Dsig.Piop.Twist

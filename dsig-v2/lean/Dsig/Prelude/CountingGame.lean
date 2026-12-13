import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Prelude.CountingGame` — Zero-Mathlib Finite Counting, Game-Hopping, Pigeonhole & 32-Bit Pack/Split Prelude

Reusable zero-Mathlib foundation exported from `dsig-v2/lean` for finite concrete-security reductions,
multi-hop IND-CPA / Bad-event game-hopping proofs, constructive pigeonhole arguments, and 64-bit
sub-word packing/splitting across downstream packages (`Dsig`, `PanZk`, `Hfhss`, `Dreggference`):

1. **Finite sums & natural absolute difference:**
   `qsum`, `qsum_le_qsum`, `qsum_add`, `qsum_const`, `natAbsDiff`, `natAbsDiff_triangle`,
   `natAbsDiff_add_le`, `natAbsDiff_qsum_le`.
2. **Fundamental Game-Hopping / Bad-Event Coupling (`bad_event_coupling_bound`):**
   For any finite coin family `coin : Fin n → Coins`, two experiments `real ideal : Coins → Out`,
   and failure predicate `bad : Coins → Bool` such that `bad c = false → real c = ideal c`,
   every distinguisher `D : Out → Bool` satisfies:
   `natAbsDiff (count n coin real D) (count n coin ideal D) ≤ countBad n coin bad`,
   together with the 2-challenge IND-CPA triangle corollary `ind_cpa_bad_event_bound` (and its
   2-coin product-space specialization `ind_cpa_bad_event_bound_prod`).
3. **Constructive Finite Pigeonhole Principle (`fin_pigeonhole`):**
   Computable witness search proving `∀ n (f : Fin (n + 1) → Fin n), ∃ i j, i.val < j.val ∧ f i = f j`
   and `fin_surjective_of_injective`, with zero `Classical.choice`.
4. **64-Bit / 32-Bit Pack & Split (`[simp]`):**
   `split32Lo`, `split32Hi`, `split32`, `pack32`, `pack32_split32`, `split32_pack32`,
   `split32_pack32_of_u32`, `pack32_eq_xor`, and typed `BitVec 32` roundtrips.
-/

namespace Dsig.Prelude.CountingGame

set_option autoImplicit false

/-! ## 1. Finite Counting Sums & Natural Absolute Difference -/

/-- Sum `∑_{i < n} f i` over `Fin n`. -/
def qsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => qsum n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem qsum_zero (f : Fin 0 → Nat) : qsum 0 f = 0 := rfl

theorem qsum_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    qsum (n + 1) f = qsum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem qsum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    qsum n f = qsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsum, ih (fun i => h i.castSucc), h (Fin.last n)]

@[simp] theorem qsum_const (n c : Nat) : qsum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [qsum]
  | succ n ih =>
    simp only [qsum, ih, Nat.succ_mul]

theorem qsum_add (n : Nat) (f g : Fin n → Nat) :
    qsum n (fun i => f i + g i) = qsum n f + qsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem qsum_le_qsum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    qsum n f ≤ qsum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [qsum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem qsum_le_mul {n c : Nat} {f : Fin n → Nat} (h : ∀ i, f i ≤ c) :
    qsum n f ≤ n * c := by
  rw [← qsum_const n c]
  exact qsum_le_qsum h

/-- Natural-number absolute difference `|a - b| = (a - b) + (b - a)`. -/
def natAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

@[simp] theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff; omega

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; omega

theorem natAbsDiff_eq_zero_iff (a b : Nat) : natAbsDiff a b = 0 ↔ a = b := by
  unfold natAbsDiff; omega

theorem natAbsDiff_triangle (a b c : Nat) :
    natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  unfold natAbsDiff; omega

theorem natAbsDiff_add_le (a b c d : Nat) :
    natAbsDiff (a + c) (b + d) ≤ natAbsDiff a b + natAbsDiff c d := by
  unfold natAbsDiff; omega

theorem natAbsDiff_qsum_le {n : Nat} (f g : Fin n → Nat) :
    natAbsDiff (qsum n f) (qsum n g) ≤ qsum n (fun i => natAbsDiff (f i) (g i)) := by
  induction n with
  | zero => simp [qsum, natAbsDiff]
  | succ n ih =>
    simp only [qsum]
    have h1 := natAbsDiff_add_le
      (qsum n fun i => f i.castSucc) (qsum n fun i => g i.castSucc)
      (f (Fin.last n)) (g (Fin.last n))
    have h2 := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
    omega

theorem natAbsDiff_indicator_le (b₁ b₂ : Bool) :
    natAbsDiff (if b₁ then 1 else 0) (if b₂ then 1 else 0) ≤ 1 := by
  cases b₁ <;> cases b₂ <;> decide

/-! ## 2. Fundamental Game-Hopping / Bad-Event Coupling Theorems -/

/-- Count of coin draws `i : Fin n` on which distinguisher `D` outputs `true` in experiment `exp`. -/
def count {Coins Out : Type} (n : Nat) (coin : Fin n → Coins)
    (exp : Coins → Out) (D : Out → Bool) : Nat :=
  qsum n fun i => if D (exp (coin i)) then 1 else 0

/-- Count of coin draws `i : Fin n` triggering bad event `bad`. -/
def countBad {Coins : Type} (n : Nat) (coin : Fin n → Coins) (bad : Coins → Bool) : Nat :=
  qsum n fun i => if bad (coin i) then 1 else 0

/-- Direct `Fin n`-indexed experiment count (`Coins = Fin n`). -/
abbrev countFin {Out : Type} (n : Nat) (exp : Fin n → Out) (D : Out → Bool) : Nat :=
  count n id exp D

/-- Direct `Fin n`-indexed bad-event count (`Coins = Fin n`). -/
abbrev countBadFin (n : Nat) (bad : Fin n → Bool) : Nat :=
  countBad n id bad

theorem count_le {Coins Out : Type} (n : Nat) (coin : Fin n → Coins)
    (exp : Coins → Out) (D : Out → Bool) :
    count n coin exp D ≤ n := by
  unfold count
  have h := qsum_le_mul (n := n) (c := 1) (f := fun i => if D (exp (coin i)) then 1 else 0)
    (fun i => by split <;> omega)
  omega

private theorem bool_or_indicator_le (b₁ b₂ : Bool) :
    (if (b₁ || b₂) then 1 else 0) ≤ (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
  cases b₁ <;> cases b₂ <;> decide

theorem countBad_or_le {Coins : Type} (n : Nat) (coin : Fin n → Coins)
    (bad₁ bad₂ : Coins → Bool) :
    countBad n coin (fun c => bad₁ c || bad₂ c) ≤ countBad n coin bad₁ + countBad n coin bad₂ := by
  unfold countBad
  rw [← qsum_add]
  apply qsum_le_qsum
  intro i
  exact bool_or_indicator_le (bad₁ (coin i)) (bad₂ (coin i))

/-- Pointwise Bad-event indicator coupling inequality. -/
theorem indicator_coupling_pointwise {Out : Type} (rOut iOut : Out) (b : Bool) (D : Out → Bool)
    (hSame : b = false → rOut = iOut) :
    natAbsDiff (if D rOut then 1 else 0) (if D iOut then 1 else 0) ≤ (if b then 1 else 0) := by
  cases b
  · rw [hSame rfl, natAbsDiff_self]; exact Nat.zero_le 0
  · exact natAbsDiff_indicator_le (D rOut) (D iOut)

/-- **Fundamental Game-Hopping / Bad-Event Coupling Lemma (`bad_event_coupling_bound`).**
Given two experiments `real : Coins → Out` and `ideal : Coins → Out` coupled over a finite coin
space `coin : Fin n → Coins` such that `real c = ideal c` whenever `bad c = false`, the
distinguishing count gap under *any* distinguisher `D : Out → Bool` is bounded by `countBad`:
`|#{i | D(real(coin i))} - #{i | D(ideal(coin i))}| ≤ #{i | bad(coin i)}`. -/
theorem bad_event_coupling_bound {Coins Out : Type}
    (n : Nat) (coin : Fin n → Coins)
    (real ideal : Coins → Out) (bad : Coins → Bool)
    (hAgree : ∀ c : Coins, bad c = false → real c = ideal c)
    (D : Out → Bool) :
    natAbsDiff (count n coin real D) (count n coin ideal D) ≤ countBad n coin bad := by
  unfold count countBad
  refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
  apply qsum_le_qsum
  intro i
  exact indicator_coupling_pointwise (real (coin i)) (ideal (coin i)) (bad (coin i)) D
    (hAgree (coin i))

/-- Pointwise-indexed variant of `bad_event_coupling_bound` where agreement is only required on
the sampled coins `coin i`. -/
theorem bad_event_coupling_bound_on {Coins Out : Type}
    (n : Nat) (coin : Fin n → Coins)
    (real ideal : Coins → Out) (bad : Coins → Bool)
    (hAgree : ∀ i : Fin n, bad (coin i) = false → real (coin i) = ideal (coin i))
    (D : Out → Bool) :
    natAbsDiff (count n coin real D) (count n coin ideal D) ≤ countBad n coin bad := by
  unfold count countBad
  refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
  apply qsum_le_qsum
  intro i
  exact indicator_coupling_pointwise (real (coin i)) (ideal (coin i)) (bad (coin i)) D
    (hAgree i)

/-- Direct `Fin n` specialization of `bad_event_coupling_bound`. -/
theorem bad_event_coupling_fin {Out : Type}
    (n : Nat) (real ideal : Fin n → Out) (bad : Fin n → Bool)
    (hAgree : ∀ c : Fin n, bad c = false → real c = ideal c)
    (D : Out → Bool) :
    natAbsDiff (countFin n real D) (countFin n ideal D) ≤ countBadFin n bad :=
  bad_event_coupling_bound n id real ideal bad hAgree D

/-- **Two-Challenge IND-CPA Game-Hopping Triangle Corollary (`ind_cpa_bad_event_bound`).**
For challenge-bit-indexed real experiments `real : Bool → Coins → Out` and ideal experiments
`ideal : Bool → Coins → Out` coupled outside `bad : Bool → Coins → Bool`, the real 2-challenge
IND-CPA distinguishing gap is bounded by the ideal IND-CPA gap plus both challenges' bad-event
masses. -/
theorem ind_cpa_bad_event_bound {Coins Out : Type}
    (n : Nat) (coin : Fin n → Coins)
    (real ideal : Bool → Coins → Out) (bad : Bool → Coins → Bool)
    (hAgree : ∀ (b : Bool) (c : Coins), bad b c = false → real b c = ideal b c)
    (D : Out → Bool) :
    natAbsDiff (count n coin (real false) D) (count n coin (real true) D) ≤
      natAbsDiff (count n coin (ideal false) D) (count n coin (ideal true) D) +
        countBad n coin (bad false) + countBad n coin (bad true) := by
  have h0 := bad_event_coupling_bound n coin (real false) (ideal false) (bad false) (hAgree false) D
  have h1 := bad_event_coupling_bound n coin (real true) (ideal true) (bad true) (hAgree true) D
  have hTri1 := natAbsDiff_triangle
    (count n coin (real false) D) (count n coin (ideal false) D) (count n coin (real true) D)
  have hTri2 := natAbsDiff_triangle
    (count n coin (ideal false) D) (count n coin (ideal true) D) (count n coin (real true) D)
  unfold natAbsDiff at h0 h1 hTri1 hTri2 ⊢
  omega

/-- Two-dimensional product coin space (`Fin n₁ × Fin n₂`) bad-event coupling bound. -/
theorem bad_event_coupling_bound_prod {Coins₁ Coins₂ Out : Type}
    (n₁ n₂ : Nat) (c₁ : Fin n₁ → Coins₁) (c₂ : Fin n₂ → Coins₂)
    (real ideal : Coins₁ → Coins₂ → Out) (bad : Coins₁ → Coins₂ → Bool)
    (hAgree : ∀ i j, bad (c₁ i) (c₂ j) = false → real (c₁ i) (c₂ j) = ideal (c₁ i) (c₂ j))
    (D : Out → Bool) :
    natAbsDiff
      (qsum n₁ fun i => qsum n₂ fun j => if D (real (c₁ i) (c₂ j)) then 1 else 0)
      (qsum n₁ fun i => qsum n₂ fun j => if D (ideal (c₁ i) (c₂ j)) then 1 else 0) ≤
      (qsum n₁ fun i => qsum n₂ fun j => if bad (c₁ i) (c₂ j) then 1 else 0) := by
  refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
  refine Nat.le_trans (qsum_le_qsum fun i => natAbsDiff_qsum_le _ _) ?_
  apply qsum_le_qsum; intro i
  apply qsum_le_qsum; intro j
  exact indicator_coupling_pointwise _ _ (bad (c₁ i) (c₂ j)) D (hAgree i j)

/-- Two-dimensional product coin space IND-CPA triangle corollary. -/
theorem ind_cpa_bad_event_bound_prod {Coins₁ Coins₂ Out : Type}
    (n₁ n₂ : Nat) (c₁ : Fin n₁ → Coins₁) (c₂ : Fin n₂ → Coins₂)
    (real ideal : Bool → Coins₁ → Coins₂ → Out) (bad : Bool → Coins₁ → Coins₂ → Bool)
    (hAgree : ∀ b i j, bad b (c₁ i) (c₂ j) = false → real b (c₁ i) (c₂ j) = ideal b (c₁ i) (c₂ j))
    (D : Out → Bool) :
    let rc (b : Bool) := qsum n₁ fun i => qsum n₂ fun j => if D (real b (c₁ i) (c₂ j)) then 1 else 0
    let ic (b : Bool) := qsum n₁ fun i => qsum n₂ fun j => if D (ideal b (c₁ i) (c₂ j)) then 1 else 0
    let bc (b : Bool) := qsum n₁ fun i => qsum n₂ fun j => if bad b (c₁ i) (c₂ j) then 1 else 0
    natAbsDiff (rc false) (rc true) ≤ natAbsDiff (ic false) (ic true) + bc false + bc true := by
  intro rc ic bc
  have h0 := bad_event_coupling_bound_prod n₁ n₂ c₁ c₂ (real false) (ideal false) (bad false) (hAgree false) D
  have h1 := bad_event_coupling_bound_prod n₁ n₂ c₁ c₂ (real true) (ideal true) (bad true) (hAgree true) D
  have hTri1 := natAbsDiff_triangle (rc false) (ic false) (rc true)
  have hTri2 := natAbsDiff_triangle (ic false) (ic true) (rc true)
  dsimp only [rc, ic, bc] at hTri1 hTri2 ⊢
  unfold natAbsDiff at h0 h1 hTri1 hTri2 ⊢
  omega

/-! ## 3. Constructive Finite Pigeonhole Principle (`fin_pigeonhole`) -/

/-- Decidable linear search over `Fin n`: returns `some i` with `p i = true` if one exists,
or `none` if `∀ i, p i = false`. Uses zero classical axioms. -/
def findFin? : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p (Fin.last n) then some (Fin.last n)
    else (findFin? n (fun i => p i.castSucc)).map Fin.castSucc

theorem findFin?_some : ∀ {n : Nat} {p : Fin n → Bool} {i : Fin n},
    findFin? n p = some i → p i = true
  | 0, _, _, h => nomatch h
  | n + 1, p, i, h => by
    unfold findFin? at h
    split at h
    · rename_i hlast
      cases h
      exact hlast
    · cases hrec : findFin? n (fun j => p j.castSucc) with
      | none => rw [hrec] at h; nomatch h
      | some j =>
        rw [hrec] at h
        injection h with hij
        subst hij
        exact @findFin?_some n (fun j => p j.castSucc) j hrec

theorem findFin?_none : ∀ {n : Nat} {p : Fin n → Bool},
    findFin? n p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => nomatch i
  | n + 1, p, h, i => by
    unfold findFin? at h
    split at h
    · nomatch h
    · rename_i hnotLast
      have hnone : findFin? n (fun j => p j.castSucc) = none := by
        cases hrec : findFin? n (fun j => p j.castSucc) with
        | none => rfl
        | some _ => rw [hrec] at h; nomatch h
      by_cases hi : i.val < n
      · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        rw [heq]
        exact @findFin?_none n (fun j => p j.castSucc) hnone ⟨i.val, hi⟩
      · have heq : i = Fin.last n := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
        rw [heq]
        exact Bool.eq_false_iff.mpr hnotLast

/-- **Constructive Finite Pigeonhole Principle (`fin_pigeonhole`).**
Every map `f : Fin (n + 1) → Fin n` identifies two strictly ordered indices `i.val < j.val`
with `f i = f j`. Completely constructive (zero `Classical.choice`). -/
theorem fin_pigeonhole : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => nomatch (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    let top : Fin (m + 1) := f lastIdx
    cases hsearch : findFin? (m + 1) (fun i => decide (f i.castSucc = top)) with
    | some i =>
      have hhit : f i.castSucc = top := of_decide_eq_true (findFin?_some hsearch)
      exact ⟨i.castSucc, lastIdx, i.isLt, hhit⟩
    | none =>
      have hmiss : ∀ i : Fin (m + 1), (f i.castSucc).val ≠ top.val := by
        intro i heq
        have hfalse := findFin?_none hsearch i
        exact absurd (decide_eq_true (Fin.ext heq)) (by rw [hfalse]; decide)
      let g : Fin (m + 1) → Fin m := fun i =>
        let v := (f i.castSucc).val
        have hv_lt : v < m + 1 := (f i.castSucc).isLt
        have hv_ne : v ≠ top.val := hmiss i
        ⟨if v < top.val then v else v - 1, by
          by_cases hv : v < top.val
          · simp [hv]; have := top.isLt; omega
          · simp [hv]; omega⟩
      obtain ⟨i, j, hij, hg⟩ := fin_pigeonhole m g
      have hg_val : (g i).val = (g j).val := congrArg Fin.val hg
      dsimp only [g] at hg_val
      have hvi_ne := hmiss i
      have hvj_ne := hmiss j
      have hv_eq : (f i.castSucc).val = (f j.castSucc).val := by
        by_cases h1 : (f i.castSucc).val < top.val <;>
          by_cases h2 : (f j.castSucc).val < top.val <;>
          simp [h1, h2] at hg_val <;> omega
      exact ⟨i.castSucc, j.castSucc, hij, Fin.ext hv_eq⟩

/-- Corollary: no map `Fin (n + 1) → Fin n` is injective. -/
theorem fin_not_injective (n : Nat) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hinj
  obtain ⟨i, j, hij, hfeq⟩ := fin_pigeonhole n f
  have heq : i.val = j.val := congrArg Fin.val (hinj hfeq)
  omega

/-- Constructive surjectivity of every injective endomorphism `Fin n → Fin n` (zero `Classical.choice`). -/
theorem fin_surjective_of_injective : ∀ {n : Nat} (f : Fin n → Fin n),
    Function.Injective f → Function.Surjective f
  | 0, _, _, y => nomatch y
  | m + 1, f, hf, y => by
    cases hsearch : findFin? (m + 1) (fun x => decide (f x = y)) with
    | some x =>
      exact ⟨x, of_decide_eq_true (findFin?_some hsearch)⟩
    | none =>
      have hmiss : ∀ x : Fin (m + 1), (f x).val ≠ y.val := by
        intro x heq
        have hfalse := findFin?_none hsearch x
        exact absurd (decide_eq_true (Fin.ext heq)) (by rw [hfalse]; decide)
      let g : Fin (m + 1) → Fin m := fun x =>
        let v := (f x).val
        have hv_lt : v < m + 1 := (f x).isLt
        have hv_ne : v ≠ y.val := hmiss x
        ⟨if v < y.val then v else v - 1, by
          by_cases hv : v < y.val
          · simp [hv]; have := y.isLt; omega
          · simp [hv]; omega⟩
      obtain ⟨i, j, hij, hg⟩ := fin_pigeonhole m g
      have hg_val : (g i).val = (g j).val := congrArg Fin.val hg
      dsimp only [g] at hg_val
      have hvi_ne := hmiss i
      have hvj_ne := hmiss j
      have hv_eq : (f i).val = (f j).val := by
        by_cases h1 : (f i).val < y.val <;>
          by_cases h2 : (f j).val < y.val <;>
          simp [h1, h2] at hg_val <;> omega
      have hij_eq : i.val = j.val := congrArg Fin.val (hf (Fin.ext hv_eq))
      omega

/-! ## 4. Clean `[simp]` `BitVec 64` 32-Bit Split & Pack Lemmas -/

/-- Low 32 bits of a 64-bit word (zero-extended in `BitVec 64`). -/
def split32Lo (w : BitVec 64) : BitVec 64 :=
  w &&& 0xFFFFFFFF#64

/-- High 32 bits of a 64-bit word (shifted into bits `0..31` of `BitVec 64`). -/
def split32Hi (w : BitVec 64) : BitVec 64 :=
  w >>> 32

/-- Split a 64-bit word into `(lo32, hi32)` as `BitVec 64` halves. -/
def split32 (w : BitVec 64) : BitVec 64 × BitVec 64 :=
  (split32Lo w, split32Hi w)

/-- Pack `(lo, hi)` into a 64-bit word `(lo & 0xFFFF_FFFF) | (hi << 32)`. -/
def pack32 (lo hi : BitVec 64) : BitVec 64 :=
  (lo &&& 0xFFFFFFFF#64) ||| (hi <<< 32)

private theorem mask32_getLsbD_fin :
    ∀ k : Fin 64, (0xFFFFFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 32) := by
  decide

private theorem mask32_getLsbD (i : Nat) :
    (0xFFFFFFFF#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  by_cases hi : i < 64
  · exact mask32_getLsbD_fin ⟨i, hi⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

theorem split32Lo_getLsbD (w : BitVec 64) (i : Nat) :
    (split32Lo w).getLsbD i = (w.getLsbD i && decide (i < 32)) := by
  simp [split32Lo, mask32_getLsbD]

theorem split32Hi_getLsbD (w : BitVec 64) (i : Nat) :
    (split32Hi w).getLsbD i = w.getLsbD (32 + i) := by
  simp [split32Hi, BitVec.getLsbD_ushiftRight]

@[simp] theorem pack32_split32 (w : BitVec 64) :
    pack32 (split32Lo w) (split32Hi w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack32, split32Lo, split32Hi, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask32_getLsbD, hi, decide_true,
    Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hge : ¬ (i < 32) := h32
    have hadd : 32 + (i - 32) = i := by omega
    simp [hge, hadd]

@[simp] theorem split32Lo_pack32 (lo hi : BitVec 64) :
    split32Lo (pack32 lo hi) = lo &&& 0xFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [split32Lo, pack32, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, mask32_getLsbD, hi_lt, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32]

@[simp] theorem split32Hi_pack32 (lo hi : BitVec 64) :
    split32Hi (pack32 lo hi) = hi &&& 0xFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [split32Hi, pack32, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, mask32_getLsbD]
  by_cases h32 : i < 32
  · have h1 : ¬ (32 + i < 32) := by omega
    have h2 : 32 + i < 64 := by omega
    have h3 : 32 + i - 32 = i := by omega
    simp [h32, h1, h2, h3]
  · have h1 : ¬ (32 + i < 32) := by omega
    have h2 : ¬ (32 + i < 64) := by omega
    simp [h32, h1, h2]

@[simp] theorem split32_pack32 (lo hi : BitVec 64) :
    split32 (pack32 lo hi) = (lo &&& 0xFFFFFFFF#64, hi &&& 0xFFFFFFFF#64) := by
  simp [split32]

theorem and_mask32_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    x &&& 0xFFFFFFFF#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, mask32_getLsbD]
  by_cases h32 : i < 32
  · simp [h32]
  · have hpow : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit : x.getLsbD i = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
    simp [h32, hbit]

theorem split32_pack32_of_u32 {lo hi : BitVec 64}
    (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    split32 (pack32 lo hi) = (lo, hi) := by
  simp [and_mask32_of_lt hlo, and_mask32_of_lt hhi]

@[simp] theorem split32Lo_lt (w : BitVec 64) : (split32Lo w).toNat < 2 ^ 32 := by
  have hle : (w &&& 0xFFFFFFFF#64).toNat ≤ (0xFFFFFFFF#64 : BitVec 64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hm : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  unfold split32Lo
  omega

@[simp] theorem split32Hi_lt (w : BitVec 64) : (split32Hi w).toNat < 2 ^ 32 := by
  unfold split32Hi
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  omega

/-- Because the low 32-bit half and the left-shifted high 32-bit half have disjoint bit support,
`pack32` is identically `GF(2)` XOR (`^^^`), allowing zero-cost linear packing in `SlabLin`. -/
theorem pack32_eq_xor (lo hi : BitVec 64) :
    pack32 lo hi = (lo &&& 0xFFFFFFFF#64) ^^^ (hi <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [pack32, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, mask32_getLsbD, hi_lt, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

/-- Exact 32-bit typed halves `BitVec 64 ≃ BitVec 32 × BitVec 32`. -/
def split32BV (w : BitVec 64) : BitVec 32 × BitVec 32 :=
  (BitVec.extractLsb' 0 32 w, BitVec.extractLsb' 32 32 w)

def pack32BV (lo hi : BitVec 32) : BitVec 64 :=
  (BitVec.setWidth 64 lo) ||| ((BitVec.setWidth 64 hi) <<< 32)

@[simp] theorem pack32BV_split32BV (w : BitVec 64) :
    pack32BV (split32BV w).1 (split32BV w).2 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack32BV, split32BV, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h32, hsub, hsub64, hadd]

@[simp] theorem split32BV_pack32BV (lo hi : BitVec 32) :
    split32BV (pack32BV lo hi) = (lo, hi) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    have hi64 : i < 64 := by omega
    simp [split32BV, pack32BV, hi_lt, hi64]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    have hnot : ¬ (32 + i < 32) := by omega
    have h64 : 32 + i < 64 := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp [split32BV, pack32BV, hi_lt, hnot, h64, hsub]

/-! ## 5. Canonical Shared Positive-Modulus Congruence (`X-02`) & 4-Bit Nibble Codec (`X-01`) -/

/-- Positive-modulus integer congruence via Euclidean remainder (`a % q = b % q`). -/
abbrev ModEqQNat (q : Nat) (a b : Int) : Prop :=
  a % (q : Int) = b % (q : Int)

/-- Integer congruence via existential quotient (`a - b = t * q`). -/
def ModEqQInt (q : Int) (a b : Int) : Prop :=
  ∃ t : Int, a - b = t * q

/-- Canonical equivalence between existential and remainder modular congruence at any positive
modulus `q > 0` (`AUDIT_W5_02 X-02`). -/
theorem modEqQInt_iff_modEqQNat {q : Nat} (_hq : 0 < q) (a b : Int) :
    ModEqQInt (q : Int) a b ↔ ModEqQNat q a b := by
  constructor
  · rintro ⟨t, ht⟩
    unfold ModEqQNat
    have heq : a = b + t * (q : Int) := by omega
    rw [heq, Int.add_mul_emod_self_right]
  · intro h
    unfold ModEqQNat at h
    unfold ModEqQInt
    refine ⟨a / (q : Int) - b / (q : Int), ?_⟩
    have ha := Int.mul_ediv_add_emod a (q : Int)
    have hb := Int.mul_ediv_add_emod b (q : Int)
    rw [Int.sub_mul]
    have hm1 : (q : Int) * (a / (q : Int)) = a / (q : Int) * (q : Int) := Int.mul_comm _ _
    have hm2 : (q : Int) * (b / (q : Int)) = b / (q : Int) * (q : Int) := Int.mul_comm _ _
    omega

/-- Strict 4-bit-per-coefficient threshold decoding radius `floor(q / 32) - 1`. -/
def nibble4DecodeRadius (q : Nat) : Nat := q / 32 - 1

/-- Canonical 4-bit nibble encoding `round(nib * q / 16) = (nib * q + 8) / 16` shared by
`DRGWIBE1` (`sec_gated_release.rs`) and `DRGBLE1` (`cuckoo_module_ble.rs`) (`AUDIT_W5_02 X-01`). -/
def encodeNibble4 (q : Nat) (nib : Fin 16) : Int :=
  (((nib.val * q + 8) / 16 : Nat) : Int)

/-- Canonical 4-bit nibble threshold decoding `((r * 16 + q / 2) / q) % 16` (`AUDIT_W5_02 X-01`). -/
def decodeNibble4 (q : Nat) (y : Int) : Fin 16 :=
  let r : Nat := (y % (q : Int)).toNat
  ⟨((r * 16 + q / 2) / q) % 16, Nat.mod_lt _ (by decide)⟩

/-- **Canonical Shared 4-Bit Nibble Decoding Exactness (`nibble4_decode_exact`, `X-01`).**
For any odd modulus `q ≥ 64` (including `p61`), any nibble `nib : Fin 16`, and any noisy integer
`noisy % q = (encodeNibble4 q nib + err) % q` with `|err| < q / 32 - 1`, `decodeNibble4 q noisy = nib`
with zero failure probability! -/
theorem nibble4_decode_exact {q : Nat} (hq : 64 ≤ q) (hOdd : q % 2 = 1)
    (nib : Fin 16) (noisy err : Int)
    (hMod : ModEqQNat q noisy (encodeNibble4 q nib + err))
    (hErr : err.natAbs < nibble4DecodeRadius q) :
    decodeNibble4 q noisy = nib := by
  unfold decodeNibble4
  apply Fin.ext
  dsimp only
  unfold ModEqQNat at hMod
  rw [hMod]
  unfold encodeNibble4 nibble4DecodeRadius at *
  let c : Nat := (nib.val * q + 8) / 16
  have hc_div : 16 * c + (nib.val * q + 8) % 16 = nib.val * q + 8 := Nat.div_add_mod _ 16
  have hc_rem : (nib.val * q + 8) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hnib_lt : nib.val < 16 := nib.isLt
  have hnib15 : nib.val * q ≤ 15 * q := Nat.mul_le_mul_right q (by omega)
  have h16err : 16 * err.natAbs + 16 ≤ q / 2 := by omega
  by_cases hnonneg : (0 : Int) ≤ (c : Int) + err
  · have hlt_q : (c : Int) + err < (q : Int) := by omega
    rw [Int.emod_eq_of_lt hnonneg hlt_q]
    let r : Nat := ((c : Int) + err).toNat
    have hr_int : (r : Int) = (c : Int) + err := Int.toNat_of_nonneg hnonneg
    have hlo : nib.val * q ≤ r * 16 + q / 2 := by omega
    have hhi : r * 16 + q / 2 < (nib.val + 1) * q := by
      have hmul : (nib.val + 1) * q = nib.val * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hquot : (r * 16 + q / 2) / q = nib.val := by
      have hqpos : 0 < q := by omega
      have hge : nib.val ≤ (r * 16 + q / 2) / q := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt : (r * 16 + q / 2) / q < nib.val + 1 := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hquot, Nat.mod_eq_of_lt hnib_lt]
  · have hnib0 : nib.val = 0 := by
      by_cases h0 : nib.val = 0
      · exact h0
      · have h1 : q ≤ nib.val * q := Nat.le_mul_of_pos_left q (by omega)
        omega
    have hc0 : c = 0 := by dsimp [c]; rw [hnib0]; simp
    have hlo_wrap : (0 : Int) ≤ (c : Int) + err + (q : Int) := by omega
    have hhi_wrap : (c : Int) + err + (q : Int) < (q : Int) := by omega
    have hrem : ((c : Int) + err) % (q : Int) = (c : Int) + err + (q : Int) := by
      have h1 := Int.add_emod_right ((c : Int) + err) (q : Int)
      rw [Int.emod_eq_of_lt hlo_wrap hhi_wrap] at h1
      exact h1.symm
    rw [hrem]
    let r : Nat := ((c : Int) + err + (q : Int)).toNat
    have hr_int : (r : Int) = (c : Int) + err + (q : Int) := Int.toNat_of_nonneg hlo_wrap
    have hlo : 16 * q ≤ r * 16 + q / 2 := by omega
    have hhi : r * 16 + q / 2 < 17 * q := by omega
    have hquot : (r * 16 + q / 2) / q = 16 := by
      have hqpos : 0 < q := by omega
      have hge : 16 ≤ (r * 16 + q / 2) / q := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt : (r * 16 + q / 2) / q < 17 := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hquot, hnib0]

end Dsig.Prelude.CountingGame

#assert_std_axioms
  Dsig.Prelude.CountingGame.modEqQInt_iff_modEqQNat
  Dsig.Prelude.CountingGame.nibble4_decode_exact
  Dsig.Prelude.CountingGame.qsum_congr
  Dsig.Prelude.CountingGame.qsum_const
  Dsig.Prelude.CountingGame.qsum_add
  Dsig.Prelude.CountingGame.qsum_le_qsum
  Dsig.Prelude.CountingGame.qsum_le_mul
  Dsig.Prelude.CountingGame.natAbsDiff_self
  Dsig.Prelude.CountingGame.natAbsDiff_comm
  Dsig.Prelude.CountingGame.natAbsDiff_eq_zero_iff
  Dsig.Prelude.CountingGame.natAbsDiff_triangle
  Dsig.Prelude.CountingGame.natAbsDiff_add_le
  Dsig.Prelude.CountingGame.natAbsDiff_qsum_le
  Dsig.Prelude.CountingGame.bad_event_coupling_bound
  Dsig.Prelude.CountingGame.bad_event_coupling_bound_on
  Dsig.Prelude.CountingGame.bad_event_coupling_fin
  Dsig.Prelude.CountingGame.ind_cpa_bad_event_bound
  Dsig.Prelude.CountingGame.bad_event_coupling_bound_prod
  Dsig.Prelude.CountingGame.ind_cpa_bad_event_bound_prod
  Dsig.Prelude.CountingGame.fin_pigeonhole
  Dsig.Prelude.CountingGame.fin_not_injective
  Dsig.Prelude.CountingGame.fin_surjective_of_injective
  Dsig.Prelude.CountingGame.pack32_split32
  Dsig.Prelude.CountingGame.split32Lo_pack32
  Dsig.Prelude.CountingGame.split32Hi_pack32
  Dsig.Prelude.CountingGame.split32_pack32
  Dsig.Prelude.CountingGame.split32_pack32_of_u32
  Dsig.Prelude.CountingGame.split32Lo_lt
  Dsig.Prelude.CountingGame.split32Hi_lt
  Dsig.Prelude.CountingGame.pack32_eq_xor
  Dsig.Prelude.CountingGame.pack32BV_split32BV
  Dsig.Prelude.CountingGame.split32BV_pack32BV

import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame

/-!
# `Dsig.Prelude.ProbabilisticRelationalHoare` — Zero-Mathlib Finite Probabilistic Relational Hoare Logic (`pRHL`), Rényi-`∞` Scaling & Finite Martingale Concentration

Extends `Dsig.Prelude.CountingGame` (zero Mathlib, zero external axioms) with a mechanized
Probabilistic Relational Hoare Logic (`apRHL` / Barthe–Grégoire–Heraud–Zanella Béguelin style) over
finite coin-indexed monadic computations `Dist (n : Nat) (A : Type)`:

1. **Product Coin Indexing & Constructive Permutation Invariance (`qsum_perm`, `qsum_mul_prod`):**
   Exact bijections `Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂)` and constructive proof (via
   `CountingGame.fin_surjective_of_injective`, zero `Classical.choice`) that `qsum n (f ∘ π) = qsum n f`
   for every injective endomorphism `π : Fin n → Fin n`.
2. **Relational Judgments (`PrhlTriple` & general cross-space `PrhlCoupling`):**
   - `PrhlCoupling n₁ n₂ c₁ c₂ (R : A → B → Prop) (eps_num : Nat)`: uniform joint coupling over
     `Fin (n₁ * n₂)` establishing the Strassen monotone inequality
     `n₂ * c₁.mass P₁ ≤ n₁ * c₂.mass P₂ + eps_num` and distinguishing bound
     `natAbsDiff (n₂ * c₁.mass P₁) (n₁ * c₂.mass P₂) ≤ eps_num`.
   - `PrhlTriple n c₁ c₂ R eps`: same-space coupling over `Fin n` lifting into
     `PrhlCoupling n n c₁ c₂ R (n * eps)` and giving `natAbsDiff (c₁.mass P₁) (c₂.mass P₂) ≤ eps`.
3. **Core `pRHL` Rules:**
   - **Bijection / Permutation Coupling (`prhl_bijection_zero_loss`, `prhl_bijection_coupling_zero_loss`):**
     Any bijection `π : Fin n → Fin n` with `∀ i, R (c₁ i) (c₂ (π i))` yields exact `0` error.
   - **Up-to-Bad Relational Rule (`prhl_upto_bad`, `prhl_perm_upto_bad`):**
     Generalizes `CountingGame.bad_event_coupling_bound` to arbitrary relational postconditions `R`.
   - **Sequential Monadic Bind Composition (`prhl_bind`, `prhl_coupling_bind`):**
     Composes `Dist n₁` and `Dist n₂` stages over `Dist (n₁ * n₂)` with exact additive error
     `eps₁ * n₂ + n₁ * eps₂`.
   - **Pointwise & Synchronized Conditional Branching (`prhl_cond_sync`, `prhl_cond_pointwise`).**
4. **Max-Divergence (Rényi `α = ∞`) Scaling & Bounded-Difference Finite Martingale Concentration:**
   - Constructive bounded-fiber Rényi-`∞` dominance (`renyi_inf_of_bounded_fiber`) and bad-event
     game-hop scaling (`prhl_upto_bad_renyi_inf_scaling`).
   - Exact integer martingale difference orthogonality (`martingale_step_pythagoras`) and
     `T`-step bounded-difference tail concentration (`martingale_tail_concentration_bound`).
-/

namespace Dsig.Prelude.ProbabilisticRelationalHoare

set_option autoImplicit false

open Dsig.Prelude.CountingGame

/-! ## 1. Product Coin Indexing & Sum Algebra -/

theorem qsum_cast {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Fin n₁ → Nat) :
    qsum n₁ f = qsum n₂ (fun i => f (Fin.cast h.symm i)) := by
  subst h
  exact qsum_congr (fun _ => rfl)

theorem qsum_mul_left (c n : Nat) (f : Fin n → Nat) :
    qsum n (fun i => c * f i) = c * qsum n f := by
  induction n with
  | zero => simp [qsum]
  | succ n ih =>
    simp only [qsum, ih (fun i => f i.castSucc), Nat.mul_add]

theorem qsum_mul_right (n c : Nat) (f : Fin n → Nat) :
    qsum n (fun i => f i * c) = qsum n f * c := by
  induction n with
  | zero => simp [qsum]
  | succ n ih =>
    simp only [qsum, ih (fun i => f i.castSucc), Nat.add_mul]

theorem qsum_add_split (a b : Nat) (f : Fin (a + b) → Nat) :
    qsum (a + b) f =
      qsum a (fun i => f ⟨i.val, by omega⟩) +
      qsum b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    rw [qsum_cast (Nat.add_zero a)]
    simp only [qsum, Nat.add_zero]
    exact qsum_congr (fun _ => rfl)
  | succ m ih =>
    have hstep : qsum (a + (m + 1)) f =
        qsum (a + m) (fun k => f ⟨k.val, by omega⟩) + f ⟨a + m, by omega⟩ := rfl
    rw [hstep, ih (fun k => f ⟨k.val, by omega⟩)]
    simp only [qsum]
    have hmid : qsum m (fun j : Fin m => f ⟨a + j.castSucc.val, by omega⟩) =
        qsum m (fun j : Fin m => f ⟨a + j.val, by omega⟩) :=
      qsum_congr (fun _ => rfl)
    have hlast : f ⟨a + (Fin.last m).val, by omega⟩ = f ⟨a + m, by omega⟩ :=
      congrArg f (Fin.ext rfl)
    rw [hmid, hlast]
    omega

/-- Join `(i, j) : Fin n₁ × Fin n₂` into `Fin (n₁ * n₂)` via row-major index `i * n₂ + j`. -/
def finProdJoin {n₁ n₂ : Nat} (i : Fin n₁) (j : Fin n₂) : Fin (n₁ * n₂) :=
  ⟨i.val * n₂ + j.val, by
    have h1 : (i.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ i.isLt
    have h2 : i.val * n₂ + n₂ = (i.val + 1) * n₂ := by
      rw [Nat.add_mul, Nat.one_mul]
    have hj := j.isLt
    omega⟩

/-- Split `k : Fin (n₁ * n₂)` into `(k / n₂, k % n₂) : Fin n₁ × Fin n₂`. -/
def finProdSplit {n₁ n₂ : Nat} (k : Fin (n₁ * n₂)) : Fin n₁ × Fin n₂ :=
  have hn₂ : 0 < n₂ := by
    cases n₂ with
    | zero => exact absurd k.isLt (by simp)
    | succ m => omega
  (⟨k.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr k.isLt⟩,
   ⟨k.val % n₂, Nat.mod_lt k.val hn₂⟩)

@[simp] theorem finProdJoin_split {n₁ n₂ : Nat} (k : Fin (n₁ * n₂)) :
    finProdJoin (finProdSplit k).1 (finProdSplit k).2 = k := by
  apply Fin.ext
  dsimp [finProdJoin, finProdSplit]
  have h := Nat.div_add_mod k.val n₂
  rw [Nat.mul_comm] at h
  exact h

@[simp] theorem finProdSplit_join {n₁ n₂ : Nat} (i : Fin n₁) (j : Fin n₂) :
    finProdSplit (finProdJoin i j) = (i, j) := by
  have hn₂ : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  apply Prod.ext
  · apply Fin.ext
    dsimp [finProdSplit, finProdJoin]
    have hdiv : (i.val * n₂ + j.val) / n₂ = i.val + j.val / n₂ := by
      rw [Nat.add_comm (i.val * n₂) j.val, Nat.add_mul_div_right _ _ hn₂, Nat.add_comm]
    have hj0 : j.val / n₂ = 0 := Nat.div_eq_of_lt j.isLt
    omega
  · apply Fin.ext
    dsimp [finProdSplit, finProdJoin]
    rw [Nat.add_comm (i.val * n₂) j.val, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt j.isLt

/-- Double-sum Fubini identity over `Fin (n₁ * n₂)`. -/
theorem qsum_mul_prod (n₁ n₂ : Nat) (f : Fin (n₁ * n₂) → Nat) :
    qsum (n₁ * n₂) f =
      qsum n₁ (fun i => qsum n₂ (fun j => f (finProdJoin i j))) := by
  induction n₁ with
  | zero =>
    rw [qsum_cast (Nat.zero_mul n₂)]
    rfl
  | succ m ih =>
    rw [qsum_cast (Nat.succ_mul m n₂), qsum_add_split (m * n₂) n₂]
    have hleft : qsum (m * n₂) (fun i => f (Fin.cast (Nat.succ_mul m n₂).symm ⟨i.val, by omega⟩)) =
        qsum m (fun i => qsum n₂ (fun j => f (finProdJoin i.castSucc j))) := by
      rw [ih]
      apply qsum_congr; intro i
      apply qsum_congr; intro j
      rfl
    have hright : qsum n₂ (fun j => f (Fin.cast (Nat.succ_mul m n₂).symm ⟨m * n₂ + j.val, by omega⟩)) =
        qsum n₂ (fun j => f (finProdJoin (Fin.last m) j)) := by
      apply qsum_congr; intro j; rfl
    rw [hleft, hright]
    rfl

/-- Fibered product of an injective base map and a fiberwise-injective family is injective. -/
theorem finProdJoin_injective_fiber {n₁ n₂ : Nat}
    (π_a : Fin n₁ → Fin n₁) (π_b : Fin n₁ → Fin n₂ → Fin n₂)
    (ha : Function.Injective π_a)
    (hb : ∀ u : Fin n₁, Function.Injective (π_b u)) :
    Function.Injective (fun uv : Fin (n₁ * n₂) =>
      let p := finProdSplit uv
      finProdJoin (π_a p.1) (π_b p.1 p.2)) := by
  intro x y hxy
  have hsplit := congrArg finProdSplit hxy
  simp only [finProdSplit_join] at hsplit
  have h1 : (finProdSplit x).1 = (finProdSplit y).1 := ha (congrArg Prod.fst hsplit)
  have h2_raw : π_b (finProdSplit x).1 (finProdSplit x).2 =
      π_b (finProdSplit y).1 (finProdSplit y).2 := congrArg Prod.snd hsplit
  rw [← h1] at h2_raw
  have h2 : (finProdSplit x).2 = (finProdSplit y).2 := hb _ h2_raw
  have hx := finProdJoin_split x
  have hy := finProdJoin_split y
  rw [← hx, ← hy, h1, h2]

/-! ## 2. Constructive Permutation Invariance of `qsum` (`qsum_perm`) -/

private theorem qsum_point_update : ∀ (n : Nat) (g : Fin n → Nat) (a : Fin n) (v : Nat),
    qsum n (fun i => if i = a then v else g i) + g a = qsum n g + v
  | 0, _, a, _ => nomatch a
  | m + 1, g, a, v => by
    simp only [qsum]
    by_cases ha : a = Fin.last m
    · rw [ha]
      have hhead : qsum m (fun i : Fin m => if i.castSucc = Fin.last m then v else g i.castSucc) =
          qsum m (fun i => g i.castSucc) := by
        apply qsum_congr; intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := i.isLt; omega
        simp [hne]
      simp [hhead]; omega
    · have ha_lt : a.val < m := by
        have hlt := a.isLt
        by_cases h : a.val < m
        · exact h
        · exfalso; apply ha; apply Fin.ext; dsimp [Fin.last]; omega
      let a₀ : Fin m := ⟨a.val, ha_lt⟩
      have ha_eq : a₀.castSucc = a := Fin.ext rfl
      have hlast_ne : Fin.last m ≠ a := fun h => ha h.symm
      have hhead : qsum m (fun i : Fin m => if i.castSucc = a then v else g i.castSucc) =
          qsum m (fun i : Fin m => if i = a₀ then v else g i.castSucc) := by
        apply qsum_congr; intro i
        by_cases hi : i = a₀
        · rw [hi, ha_eq]; simp
        · have hne : i.castSucc ≠ a := by
            intro hc; apply hi
            have hv : i.castSucc.val = a.val := congrArg Fin.val hc
            exact Fin.ext hv
          simp [hi, hne]
      have ih := qsum_point_update m (fun i => g i.castSucc) a₀ v
      have hg_a : g a₀.castSucc = g a := congrArg g ha_eq
      rw [hhead]
      simp only [hlast_ne, ↓reduceIte]
      omega

private def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private theorem finSwap_invol {n : Nat} (a b i : Fin n) :
    finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases hia : i = a
  · rw [hia]
    by_cases hab : a = b
    · rw [hab]; simp
    · have hba : b ≠ a := fun h => hab h.symm
      simp [hba]
  · by_cases hib : i = b
    · rw [hib]; simp
    · simp [hia, hib]

private theorem finSwap_injective {n : Nat} (a b : Fin n) :
    Function.Injective (finSwap a b) := by
  intro x y hxy
  have := congrArg (finSwap a b) hxy
  simpa [finSwap_invol] using this

private theorem qsum_swap {n : Nat} (g : Fin n → Nat) (a b : Fin n) :
    qsum n (fun i => g (finSwap a b i)) = qsum n g := by
  by_cases hab : a = b
  · rw [hab]
    apply qsum_congr; intro i; unfold finSwap; by_cases h : i = b <;> simp [h]
  · let g₁ : Fin n → Nat := fun i => if i = a then g b else g i
    have h1 : qsum n g₁ + g a = qsum n g + g b := qsum_point_update n g a (g b)
    have h2 : qsum n (fun i => if i = b then g a else g₁ i) + g₁ b = qsum n g₁ + g a :=
      qsum_point_update n g₁ b (g a)
    have hg₁b : g₁ b = g b := by
      have hba : b ≠ a := fun h => hab h.symm
      dsimp [g₁]
      simp [hba]
    have hswap_eq : qsum n (fun i => if i = b then g a else g₁ i) =
        qsum n (fun i => g (finSwap a b i)) := by
      apply qsum_congr; intro i
      unfold finSwap g₁
      by_cases hia : i = a
      · rw [hia]; simp [hab]
      · by_cases hib : i = b
        · rw [hib]; have hba : b ≠ a := fun h => hab h.symm; simp [hba]
        · simp [hia, hib]
    rw [hswap_eq, hg₁b] at h2
    omega

/-- **Constructive Permutation Invariance of `qsum` (`qsum_perm`).**
Every injective map `π : Fin n → Fin n` (automatically bijective by
`CountingGame.fin_surjective_of_injective`) preserves `qsum n` (zero `Classical.choice`). -/
theorem qsum_perm : ∀ (n : Nat) (f : Fin n → Nat) (π : Fin n → Fin n),
    Function.Injective π → qsum n (fun i => f (π i)) = qsum n f
  | 0, _, _, _ => rfl
  | m + 1, f, π, hπ => by
    obtain ⟨k, hk⟩ := fin_surjective_of_injective π hπ (Fin.last m)
    let τ := finSwap k (Fin.last m)
    let π' : Fin (m + 1) → Fin (m + 1) := fun i => π (τ i)
    have hπ'_inj : Function.Injective π' := fun x y h =>
      finSwap_injective k (Fin.last m) (hπ h)
    have hswap : qsum (m + 1) (fun i => f (π' i)) = qsum (m + 1) (fun i => f (π i)) :=
      qsum_swap (fun i => f (π i)) k (Fin.last m)
    have hπ'_last : π' (Fin.last m) = Fin.last m := by
      dsimp [π', τ, finSwap]
      by_cases hkl : Fin.last m = k
      · simp [hkl, hk]
      · simp [hkl, hk]
    have hlt : ∀ i : Fin m, (π' i.castSucc).val < m := by
      intro i
      have hne : π' i.castSucc ≠ Fin.last m := by
        intro heq
        rw [← hπ'_last] at heq
        have hi := hπ'_inj heq
        have hv := congrArg Fin.val hi
        dsimp [Fin.last] at hv
        have := i.isLt
        omega
      have hisLt := (π' i.castSucc).isLt
      by_cases h : (π' i.castSucc).val < m
      · exact h
      · exfalso; apply hne; apply Fin.ext; dsimp [Fin.last]; omega
    let π₀ : Fin m → Fin m := fun i => ⟨(π' i.castSucc).val, hlt i⟩
    have hπ₀_inj : Function.Injective π₀ := by
      intro x y hxy
      have hval : (π₀ x).val = (π₀ y).val := congrArg Fin.val hxy
      dsimp [π₀] at hval
      have hcs : x.castSucc = y.castSucc := hπ'_inj (Fin.ext hval)
      have hxv : x.castSucc.val = y.castSucc.val := congrArg Fin.val hcs
      exact Fin.ext hxv
    have ih := qsum_perm m (fun j => f j.castSucc) π₀ hπ₀_inj
    rw [← hswap]
    simp only [qsum, hπ'_last]
    have hhead : qsum m (fun i => f (π' i.castSucc)) =
        qsum m (fun i => f (π₀ i).castSucc) := by
      apply qsum_congr; intro i
      apply congrArg f
      exact Fin.ext rfl
    rw [hhead, ih]

/-! ## 3. Finite Coin-Indexed Monadic Computations (`Dist n A`) & Relational Judgments -/

/-- Coin-indexed finite discrete computation over `n` equiprobable coin draws `Fin n`. -/
def Dist (n : Nat) (A : Type) : Type := Fin n → A

namespace Dist

/-- Deterministic point-mass computation over `1` coin. -/
def pure {A : Type} (x : A) : Dist 1 A := fun _ => x

/-- Constant computation over `n` coins. -/
def const {A : Type} (n : Nat) (x : A) : Dist n A := fun _ => x

/-- Functorial post-processing of a `Dist n A`. -/
def map {n : Nat} {A B : Type} (f : A → B) (c : Dist n A) : Dist n B :=
  fun i => f (c i)

/-- Sequential monadic composition over the product coin space `Fin (n₁ * n₂)`. -/
def bind {n₁ n₂ : Nat} {A B : Type} (c : Dist n₁ A) (k : A → Dist n₂ B) : Dist (n₁ * n₂) B :=
  fun uv =>
    let p := finProdSplit uv
    k (c p.1) p.2

/-- Count of coin draws `i : Fin n` satisfying boolean event `P : A → Bool`. -/
def mass {n : Nat} {A : Type} (c : Dist n A) (P : A → Bool) : Nat :=
  countFin n c P

theorem mass_le {n : Nat} {A : Type} (c : Dist n A) (P : A → Bool) :
    c.mass P ≤ n :=
  count_le n id c P

@[simp] theorem bind_apply_join {n₁ n₂ : Nat} {A B : Type}
    (c : Dist n₁ A) (k : A → Dist n₂ B) (i : Fin n₁) (j : Fin n₂) :
    (c.bind k) (finProdJoin i j) = k (c i) j := by
  simp [Dist.bind]

end Dist

/-- **General Cross-Space `pRHL` Relational Judgment (`PrhlCoupling`).**
Couples `c₁ : Dist n₁ A` and `c₂ : Dist n₂ B` over the joint coin space `Fin (n₁ * n₂)` via
marginal-preserving bijections `σ₁, σ₂ : Fin (n₁ * n₂) → Fin (n₁ * n₂)` and failure event `bad`
such that `R` holds whenever `bad = false` and `countBadFin (n₁ * n₂) bad ≤ eps_num`. -/
def PrhlCoupling {A B : Type} (n₁ n₂ : Nat) (c₁ : Dist n₁ A) (c₂ : Dist n₂ B)
    (R : A → B → Prop) (eps_num : Nat) : Prop :=
  ∃ (σ₁ σ₂ : Fin (n₁ * n₂) → Fin (n₁ * n₂)) (bad : Fin (n₁ * n₂) → Bool),
    Function.Injective σ₁ ∧
    Function.Injective σ₂ ∧
    (∀ u : Fin (n₁ * n₂), bad u = false →
      R (c₁ (finProdSplit (σ₁ u)).1) (c₂ (finProdSplit (σ₂ u)).2)) ∧
    countBadFin (n₁ * n₂) bad ≤ eps_num

/-- **Same-Space `pRHL` Relational Judgment (`PrhlTriple`).**
Couples `c₁ : Dist n A` and `c₂ : Dist n B` directly over `Fin n` with bad-event count `≤ eps`. -/
def PrhlTriple {A B : Type} (n : Nat) (c₁ : Dist n A) (c₂ : Dist n B)
    (R : A → B → Prop) (eps : Nat) : Prop :=
  ∃ (π₁ π₂ : Fin n → Fin n) (bad : Fin n → Bool),
    Function.Injective π₁ ∧
    Function.Injective π₂ ∧
    (∀ i : Fin n, bad i = false → R (c₁ (π₁ i)) (c₂ (π₂ i))) ∧
    countBadFin n bad ≤ eps

/-- Every same-space `PrhlTriple n c₁ c₂ R eps` lifts canonically to a cross-space
`PrhlCoupling n n c₁ c₂ R (n * eps)`. -/
theorem PrhlTriple.toCoupling {A B : Type} {n : Nat} {c₁ : Dist n A} {c₂ : Dist n B}
    {R : A → B → Prop} {eps : Nat} (h : PrhlTriple n c₁ c₂ R eps) :
    PrhlCoupling n n c₁ c₂ R (n * eps) := by
  rcases h with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
  let σ₁ : Fin (n * n) → Fin (n * n) := fun uv =>
    let p := finProdSplit uv
    finProdJoin (π₁ p.1) p.2
  let σ₂ : Fin (n * n) → Fin (n * n) := fun uv =>
    let p := finProdSplit uv
    finProdJoin p.2 (π₂ p.1)
  have hσ₁ : Function.Injective σ₁ :=
    finProdJoin_injective_fiber π₁ (fun _ j => j) hπ₁ (fun _ _ _ h => h)
  have hσ₂ : Function.Injective σ₂ := by
    intro x y hxy
    have hs := congrArg finProdSplit hxy
    simp only [σ₂, finProdSplit_join] at hs
    have h2 : (finProdSplit x).2 = (finProdSplit y).2 := congrArg Prod.fst hs
    have h1 : (finProdSplit x).1 = (finProdSplit y).1 := hπ₂ (congrArg Prod.snd hs)
    rw [← finProdJoin_split x, ← finProdJoin_split y, h1, h2]
  refine ⟨σ₁, σ₂, fun uv => bad (finProdSplit uv).1, hσ₁, hσ₂, ?_, ?_⟩
  · intro uv hbf
    dsimp [σ₁, σ₂]
    simp only [finProdSplit_join]
    exact hR (finProdSplit uv).1 hbf
  · unfold countBadFin countBad
    rw [qsum_mul_prod]
    simp only [id_eq, finProdSplit_join, qsum_const]
    rw [qsum_mul_left]
    exact Nat.mul_le_mul_left n hbad

/-! ## 4. Strassen Monotone & Distinguisher Soundness Bounds -/

private theorem proj1_marginal_mass {A : Type} (n₁ n₂ : Nat) (c₁ : Dist n₁ A) (P₁ : A → Bool)
    (σ₁ : Fin (n₁ * n₂) → Fin (n₁ * n₂)) (hσ₁ : Function.Injective σ₁) :
    qsum (n₁ * n₂) (fun u => if P₁ (c₁ (finProdSplit (σ₁ u)).1) then 1 else 0) =
      n₂ * c₁.mass P₁ := by
  rw [qsum_perm (n₁ * n₂) (fun u => if P₁ (c₁ (finProdSplit u).1) then 1 else 0) σ₁ hσ₁]
  rw [qsum_mul_prod]
  simp only [finProdSplit_join, qsum_const]
  rw [qsum_mul_left]
  rfl

private theorem proj2_marginal_mass {B : Type} (n₁ n₂ : Nat) (c₂ : Dist n₂ B) (P₂ : B → Bool)
    (σ₂ : Fin (n₁ * n₂) → Fin (n₁ * n₂)) (hσ₂ : Function.Injective σ₂) :
    qsum (n₁ * n₂) (fun u => if P₂ (c₂ (finProdSplit (σ₂ u)).2) then 1 else 0) =
      n₁ * c₂.mass P₂ := by
  rw [qsum_perm (n₁ * n₂) (fun u => if P₂ (c₂ (finProdSplit u).2) then 1 else 0) σ₂ hσ₂]
  rw [qsum_mul_prod]
  simp only [finProdSplit_join, qsum_const]
  rfl

/-- **Strassen Monotone Inequality for `PrhlCoupling` (`prhl_coupling_monotone_le`).** -/
theorem prhl_coupling_monotone_le {A B : Type} {n₁ n₂ : Nat}
    {c₁ : Dist n₁ A} {c₂ : Dist n₂ B} {R : A → B → Prop} {eps_num : Nat}
    (hc : PrhlCoupling n₁ n₂ c₁ c₂ R eps_num)
    (P₁ : A → Bool) (P₂ : B → Bool)
    (hMono : ∀ a b, R a b → P₁ a = true → P₂ b = true) :
    n₂ * c₁.mass P₁ ≤ n₁ * c₂.mass P₂ + eps_num := by
  rcases hc with ⟨σ₁, σ₂, bad, hσ₁, hσ₂, hR, hbad⟩
  rw [← proj1_marginal_mass n₁ n₂ c₁ P₁ σ₁ hσ₁,
      ← proj2_marginal_mass n₁ n₂ c₂ P₂ σ₂ hσ₂]
  have hpw : qsum (n₁ * n₂) (fun u => if P₁ (c₁ (finProdSplit (σ₁ u)).1) then 1 else 0) ≤
      qsum (n₁ * n₂) (fun u =>
        (if P₂ (c₂ (finProdSplit (σ₂ u)).2) then 1 else 0) + (if bad u then 1 else 0)) := by
    apply qsum_le_qsum; intro u
    cases hb : bad u
    · have hr := hR u hb
      cases hp1 : P₁ (c₁ (finProdSplit (σ₁ u)).1)
      · simp
      · simp [hMono _ _ hr hp1]
    · simp only [↓reduceIte]
      split <;> omega
  rw [qsum_add] at hpw
  unfold countBadFin countBad at hbad
  simp only [id_eq] at hbad
  omega

/-- **Distinguisher Bound for `PrhlCoupling` (`prhl_coupling_distinguisher_bound`).** -/
theorem prhl_coupling_distinguisher_bound {A B : Type} {n₁ n₂ : Nat}
    {c₁ : Dist n₁ A} {c₂ : Dist n₂ B} {R : A → B → Prop} {eps_num : Nat}
    (hc : PrhlCoupling n₁ n₂ c₁ c₂ R eps_num)
    (P₁ : A → Bool) (P₂ : B → Bool)
    (hInv : ∀ a b, R a b → P₁ a = P₂ b) :
    natAbsDiff (n₂ * c₁.mass P₁) (n₁ * c₂.mass P₂) ≤ eps_num := by
  have h1 := prhl_coupling_monotone_le hc P₁ P₂ (fun a b hr hp => by rw [← hInv a b hr]; exact hp)
  have hsym : PrhlCoupling n₂ n₁ c₂ c₁ (fun b a => R a b) eps_num := by
    rcases hc with ⟨σ₁, σ₂, bad, hσ₁, hσ₂, hR, hbad⟩
    let flip : Fin (n₂ * n₁) → Fin (n₁ * n₂) := fun uv =>
      let p := finProdSplit uv
      finProdJoin p.2 p.1
    let unflip : Fin (n₁ * n₂) → Fin (n₂ * n₁) := fun uv =>
      let p := finProdSplit uv
      finProdJoin p.2 p.1
    have hflip_inv : ∀ x, unflip (flip x) = x := by
      intro x; dsimp [flip, unflip]; simp [finProdSplit_join]
    have hunflip_inv : ∀ y, flip (unflip y) = y := by
      intro y; dsimp [flip, unflip]; simp [finProdSplit_join]
    have hflip_inj : Function.Injective flip := fun x y h => by
      have := congrArg unflip h; simpa [hflip_inv] using this
    have hunflip_inj : Function.Injective unflip := fun x y h => by
      have := congrArg flip h; simpa [hunflip_inv] using this
    refine ⟨fun u => unflip (σ₂ (flip u)), fun u => unflip (σ₁ (flip u)),
            fun u => bad (flip u),
            fun x y h => hflip_inj (hσ₂ (hunflip_inj h)),
            fun x y h => hflip_inj (hσ₁ (hunflip_inj h)), ?_, ?_⟩
    · intro u hbu
      dsimp [unflip]
      simp only [finProdSplit_join]
      exact hR (flip u) hbu
    · unfold countBadFin countBad at hbad ⊢
      simp only [id_eq] at hbad ⊢
      have hlen : n₂ * n₁ = n₁ * n₂ := Nat.mul_comm n₂ n₁
      let cast21 : Fin (n₁ * n₂) → Fin (n₂ * n₁) := Fin.cast hlen.symm
      let perm : Fin (n₁ * n₂) → Fin (n₁ * n₂) := fun w => flip (cast21 w)
      have hperm_inj : Function.Injective perm := by
        intro x y h
        have hf : cast21 x = cast21 y := hflip_inj h
        have hv : (cast21 x).val = (cast21 y).val := congrArg Fin.val hf
        exact Fin.ext hv
      rw [qsum_cast hlen,
          qsum_perm (n₁ * n₂) (fun w => if bad w then 1 else 0) perm hperm_inj]
      exact hbad
  have h2 := prhl_coupling_monotone_le hsym P₂ P₁ (fun b a hr hp => by rw [hInv a b hr]; exact hp)
  unfold natAbsDiff
  omega

/-- **Strassen Monotone Inequality for `PrhlTriple` (`prhl_triple_monotone_le`).** -/
theorem prhl_triple_monotone_le {A B : Type} {n : Nat}
    {c₁ : Dist n A} {c₂ : Dist n B} {R : A → B → Prop} {eps : Nat}
    (ht : PrhlTriple n c₁ c₂ R eps)
    (P₁ : A → Bool) (P₂ : B → Bool)
    (hMono : ∀ a b, R a b → P₁ a = true → P₂ b = true) :
    c₁.mass P₁ ≤ c₂.mass P₂ + eps := by
  rcases ht with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
  have hm1 : c₁.mass P₁ = qsum n (fun i => if P₁ (c₁ (π₁ i)) then 1 else 0) :=
    (qsum_perm n (fun i => if P₁ (c₁ i) then 1 else 0) π₁ hπ₁).symm
  have hm2 : c₂.mass P₂ = qsum n (fun i => if P₂ (c₂ (π₂ i)) then 1 else 0) :=
    (qsum_perm n (fun i => if P₂ (c₂ i) then 1 else 0) π₂ hπ₂).symm
  rw [hm1, hm2]
  have hpw : qsum n (fun i => if P₁ (c₁ (π₁ i)) then 1 else 0) ≤
      qsum n (fun i => (if P₂ (c₂ (π₂ i)) then 1 else 0) + (if bad i then 1 else 0)) := by
    apply qsum_le_qsum; intro i
    cases hb : bad i
    · have hr := hR i hb
      cases hp1 : P₁ (c₁ (π₁ i))
      · simp
      · simp [hMono _ _ hr hp1]
    · simp only [↓reduceIte]
      split <;> omega
  rw [qsum_add] at hpw
  unfold countBadFin countBad at hbad
  simp only [id_eq] at hbad
  omega

/-- **Distinguisher Bound for `PrhlTriple` (`prhl_triple_distinguisher_bound`).** -/
theorem prhl_triple_distinguisher_bound {A B : Type} {n : Nat}
    {c₁ : Dist n A} {c₂ : Dist n B} {R : A → B → Prop} {eps : Nat}
    (ht : PrhlTriple n c₁ c₂ R eps)
    (P₁ : A → Bool) (P₂ : B → Bool)
    (hInv : ∀ a b, R a b → P₁ a = P₂ b) :
    natAbsDiff (c₁.mass P₁) (c₂.mass P₂) ≤ eps := by
  have h1 := prhl_triple_monotone_le ht P₁ P₂ (fun a b hr hp => by rw [← hInv a b hr]; exact hp)
  have hsym : PrhlTriple n c₂ c₁ (fun b a => R a b) eps := by
    rcases ht with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
    exact ⟨π₂, π₁, bad, hπ₂, hπ₁, hR, hbad⟩
  have h2 := prhl_triple_monotone_le hsym P₂ P₁ (fun b a hr hp => by rw [hInv a b hr]; exact hp)
  unfold natAbsDiff
  omega

/-! ## 5. Core `pRHL` Inference Rules: Pure, Consequence, Bijection, Up-to-Bad, Bind & Branching -/

/-- Pure deterministic relational lifting with `0` error. -/
theorem prhl_pure {A B : Type} (a : A) (b : B) {R : A → B → Prop} (h : R a b) :
    PrhlTriple 1 (Dist.pure a) (Dist.pure b) R 0 :=
  ⟨id, id, fun _ => false, fun _ _ h => h, fun _ _ h => h, fun _ _ => h, by simp [countBadFin, countBad, qsum]⟩

/-- Rule of Consequence (`prhl_conseq`): weaken postcondition `R ⊆ R'` and relax error `eps ≤ eps'`. -/
theorem prhl_conseq {A B : Type} {n : Nat} {c₁ : Dist n A} {c₂ : Dist n B}
    {R R' : A → B → Prop} {eps eps' : Nat}
    (ht : PrhlTriple n c₁ c₂ R eps)
    (hR : ∀ a b, R a b → R' a b) (heps : eps ≤ eps') :
    PrhlTriple n c₁ c₂ R' eps' := by
  rcases ht with ⟨π₁, π₂, bad, hπ₁, hπ₂, hrel, hbad⟩
  exact ⟨π₁, π₂, bad, hπ₁, hπ₂, fun i hb => hR _ _ (hrel i hb), Nat.le_trans hbad heps⟩

/-- Rule of Consequence for `PrhlCoupling`. -/
theorem prhl_coupling_conseq {A B : Type} {n₁ n₂ : Nat} {c₁ : Dist n₁ A} {c₂ : Dist n₂ B}
    {R R' : A → B → Prop} {eps eps' : Nat}
    (hc : PrhlCoupling n₁ n₂ c₁ c₂ R eps)
    (hR : ∀ a b, R a b → R' a b) (heps : eps ≤ eps') :
    PrhlCoupling n₁ n₂ c₁ c₂ R' eps' := by
  rcases hc with ⟨σ₁, σ₂, bad, hσ₁, hσ₂, hrel, hbad⟩
  exact ⟨σ₁, σ₂, bad, hσ₁, hσ₂, fun u hb => hR _ _ (hrel u hb), Nat.le_trans hbad heps⟩

/-- **Bijection / Permutation Coupling Rule (`prhl_bijection_zero_loss`).**
Any injective map (hence constructive bijection) `π : Fin n → Fin n` satisfying
`∀ i, R (c₁ i) (c₂ (π i))` gives `PrhlTriple n c₁ c₂ R 0` with exact `0` distinguishing distance! -/
theorem prhl_bijection_zero_loss {A B : Type} (n : Nat)
    (c₁ : Dist n A) (c₂ : Dist n B) (R : A → B → Prop)
    (π : Fin n → Fin n) (hπ : Function.Injective π)
    (hRel : ∀ i : Fin n, R (c₁ i) (c₂ (π i))) :
    PrhlTriple n c₁ c₂ R 0 := by
  refine ⟨id, π, fun _ => false, fun _ _ h => h, hπ, fun i _ => hRel i, ?_⟩
  unfold countBadFin countBad
  simp [qsum_const]

/-- Cross-space `PrhlCoupling n n c₁ c₂ R 0` corollary of `prhl_bijection_zero_loss`. -/
theorem prhl_bijection_coupling_zero_loss {A B : Type} (n : Nat)
    (c₁ : Dist n A) (c₂ : Dist n B) (R : A → B → Prop)
    (π : Fin n → Fin n) (hπ : Function.Injective π)
    (hRel : ∀ i : Fin n, R (c₁ i) (c₂ (π i))) :
    PrhlCoupling n n c₁ c₂ R 0 := by
  have h := (prhl_bijection_zero_loss n c₁ c₂ R π hπ hRel).toCoupling
  simpa using h

/-- Exact zero-loss distinguishing corollary of `prhl_bijection_zero_loss` for `R = Eq`. -/
theorem prhl_bijection_eq_mass {A : Type} (n : Nat)
    (c₁ c₂ : Dist n A) (π : Fin n → Fin n) (hπ : Function.Injective π)
    (hEq : ∀ i : Fin n, c₁ i = c₂ (π i)) (D : A → Bool) :
    c₁.mass D = c₂.mass D := by
  have hdiff := prhl_triple_distinguisher_bound
    (prhl_bijection_zero_loss n c₁ c₂ Eq π hπ hEq) D D (fun _ _ h => congrArg D h)
  exact (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hdiff)

/-- **Permuted Up-to-Bad Relational Rule (`prhl_perm_upto_bad`).**
Combines a bijection `π : Fin n → Fin n` with a failure predicate `bad : Fin n → Bool`. -/
theorem prhl_perm_upto_bad {A B : Type} (n : Nat)
    (c₁ : Dist n A) (c₂ : Dist n B) (R : A → B → Prop)
    (π : Fin n → Fin n) (hπ : Function.Injective π)
    (bad : Fin n → Bool)
    (hRel : ∀ i : Fin n, bad i = false → R (c₁ i) (c₂ (π i))) :
    PrhlTriple n c₁ c₂ R (countBadFin n bad) :=
  ⟨id, π, bad, fun _ _ h => h, hπ, hRel, Nat.le_refl _⟩

/-- **Fundamental Up-to-Bad Relational Rule (`prhl_upto_bad`).**
Generalizes `CountingGame.bad_event_coupling_bound` to arbitrary relational postconditions
`R : A → B → Prop`. -/
theorem prhl_upto_bad {A B : Type} (n : Nat)
    (c₁ : Dist n A) (c₂ : Dist n B) (R : A → B → Prop)
    (bad : Fin n → Bool)
    (hRel : ∀ i : Fin n, bad i = false → R (c₁ i) (c₂ i)) :
    PrhlTriple n c₁ c₂ R (countBadFin n bad) :=
  prhl_perm_upto_bad n c₁ c₂ R id (fun _ _ h => h) bad hRel

/-- Cross-space `PrhlCoupling` variant of `prhl_upto_bad`. -/
theorem prhl_upto_bad_coupling {A B : Type} (n : Nat)
    (c₁ : Dist n A) (c₂ : Dist n B) (R : A → B → Prop)
    (bad : Fin n → Bool)
    (hRel : ∀ i : Fin n, bad i = false → R (c₁ i) (c₂ i)) :
    PrhlCoupling n n c₁ c₂ R (n * countBadFin n bad) :=
  (prhl_upto_bad n c₁ c₂ R bad hRel).toCoupling

/-- **Sequential Monadic Bind Composition (`prhl_bind`).**
Over product coin spaces `Fin (n₁ * n₂)`, stage errors `eps₁` (out of `n₁`) and `eps₂` (out of `n₂`)
add cleanly as `eps₁ * n₂ + n₁ * eps₂`! -/
theorem prhl_bind {A B C D : Type} {n₁ n₂ : Nat}
    {c₁ : Dist n₁ A} {c₂ : Dist n₁ B}
    {f₁ : A → Dist n₂ C} {f₂ : B → Dist n₂ D}
    {R₁ : A → B → Prop} {R₂ : C → D → Prop}
    {eps₁ eps₂ : Nat}
    (h₁ : PrhlTriple n₁ c₁ c₂ R₁ eps₁)
    (h₂ : ∀ a b, R₁ a b → PrhlTriple n₂ (f₁ a) (f₂ b) R₂ eps₂) :
    PrhlTriple (n₁ * n₂) (c₁.bind f₁) (c₂.bind f₂) R₂ (eps₁ * n₂ + n₁ * eps₂) := by
  classical
  rcases h₁ with ⟨π₁_a, π₂_a, bad_a, hπ₁_a, hπ₂_a, hR₁, hbad_a⟩
  let step2 : (u : Fin n₁) →
      (Fin n₂ → Fin n₂) × (Fin n₂ → Fin n₂) × (Fin n₂ → Bool) := fun u =>
    if hbu : bad_a u = false then
      let hw := h₂ (c₁ (π₁_a u)) (c₂ (π₂_a u)) (hR₁ u hbu)
      let p1 := Classical.choose hw
      let hw1 := Classical.choose_spec hw
      let p2 := Classical.choose hw1
      let hw2 := Classical.choose_spec hw1
      let b2 := Classical.choose hw2
      (p1, p2, b2)
    else
      (id, id, fun _ => true)
  have hstep2_spec : ∀ (u : Fin n₁) (hbu : bad_a u = false),
      Function.Injective (step2 u).1 ∧
      Function.Injective (step2 u).2.1 ∧
      (∀ v : Fin n₂, (step2 u).2.2 v = false →
        R₂ (f₁ (c₁ (π₁_a u)) ((step2 u).1 v)) (f₂ (c₂ (π₂_a u)) ((step2 u).2.1 v))) ∧
      countBadFin n₂ (step2 u).2.2 ≤ eps₂ := by
    intro u hbu
    simp only [step2, hbu, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h₂ (c₁ (π₁_a u)) (c₂ (π₂_a u)) (hR₁ u hbu))))
  have hstep2_inj1 : ∀ u : Fin n₁, Function.Injective (step2 u).1 := by
    intro u
    by_cases hbu : bad_a u = false
    · exact (hstep2_spec u hbu).1
    · simp only [step2, hbu]; exact fun _ _ h => h
  have hstep2_inj2 : ∀ u : Fin n₁, Function.Injective (step2 u).2.1 := by
    intro u
    by_cases hbu : bad_a u = false
    · exact (hstep2_spec u hbu).2.1
    · simp only [step2, hbu]; exact fun _ _ h => h
  let π₁ : Fin (n₁ * n₂) → Fin (n₁ * n₂) := fun uv =>
    let p := finProdSplit uv
    finProdJoin (π₁_a p.1) ((step2 p.1).1 p.2)
  let π₂ : Fin (n₁ * n₂) → Fin (n₁ * n₂) := fun uv =>
    let p := finProdSplit uv
    finProdJoin (π₂_a p.1) ((step2 p.1).2.1 p.2)
  let bad : Fin (n₁ * n₂) → Bool := fun uv =>
    let p := finProdSplit uv
    bad_a p.1 || (step2 p.1).2.2 p.2
  refine ⟨π₁, π₂, bad,
    finProdJoin_injective_fiber π₁_a (fun u => (step2 u).1) hπ₁_a hstep2_inj1,
    finProdJoin_injective_fiber π₂_a (fun u => (step2 u).2.1) hπ₂_a hstep2_inj2,
    ?_, ?_⟩
  · intro uv hbf
    dsimp [bad] at hbf
    have hba : bad_a (finProdSplit uv).1 = false := by
      cases h : bad_a (finProdSplit uv).1
      · rfl
      · rw [h] at hbf; simp at hbf
    have hbb : (step2 (finProdSplit uv).1).2.2 (finProdSplit uv).2 = false := by
      rw [hba, Bool.false_or] at hbf; exact hbf
    dsimp [π₁, π₂]
    simp only [Dist.bind_apply_join]
    exact (hstep2_spec (finProdSplit uv).1 hba).2.2.1 (finProdSplit uv).2 hbb
  · unfold countBadFin countBad
    rw [qsum_mul_prod]
    simp only [id_eq, bad, finProdSplit_join]
    have hrow : qsum n₁ (fun u =>
          qsum n₂ (fun v => if (bad_a u || (step2 u).2.2 v) then 1 else 0)) ≤
        qsum n₁ (fun u => (if bad_a u then 1 else 0) * n₂ + eps₂) := by
      apply qsum_le_qsum; intro u
      cases hbu : bad_a u
      · have hb2 := (hstep2_spec u hbu).2.2.2
        unfold countBadFin countBad at hb2
        simpa using hb2
      · simp only [Bool.true_or, ↓reduceIte, qsum_const, Nat.one_mul]
        omega
    rw [qsum_add, qsum_mul_right, qsum_const] at hrow
    unfold countBadFin countBad at hbad_a
    simp only [id_eq] at hbad_a
    have hmul_le : qsum n₁ (fun u => if bad_a u then 1 else 0) * n₂ ≤ eps₁ * n₂ :=
      Nat.mul_le_mul_right n₂ hbad_a
    omega

/-- **Cross-Space Sequential Monadic Bind Composition (`prhl_coupling_bind`).** -/
theorem prhl_coupling_bind {A B C D : Type} {n₁ m₁ n₂ m₂ : Nat}
    {c₁ : Dist n₁ A} {c₂ : Dist m₁ B}
    {f₁ : A → Dist n₂ C} {f₂ : B → Dist m₂ D}
    {R₁ : A → B → Prop} {R₂ : C → D → Prop}
    {eps₁ eps₂ : Nat}
    (h₁ : PrhlCoupling n₁ m₁ c₁ c₂ R₁ eps₁)
    (h₂ : ∀ a b, R₁ a b → PrhlCoupling n₂ m₂ (f₁ a) (f₂ b) R₂ eps₂) :
    PrhlCoupling (n₁ * n₂) (m₁ * m₂) (c₁.bind f₁) (c₂.bind f₂) R₂
      (eps₁ * (n₂ * m₂) + (n₁ * m₁) * eps₂) := by
  classical
  rcases h₁ with ⟨σ₁_a, σ₂_a, bad_a, hσ₁_a, hσ₂_a, hR₁, hbad_a⟩
  let step2 : (u : Fin (n₁ * m₁)) →
      (Fin (n₂ * m₂) → Fin (n₂ * m₂)) ×
      (Fin (n₂ * m₂) → Fin (n₂ * m₂)) ×
      (Fin (n₂ * m₂) → Bool) := fun u =>
    if hbu : bad_a u = false then
      let hw := h₂ (c₁ (finProdSplit (σ₁_a u)).1) (c₂ (finProdSplit (σ₂_a u)).2) (hR₁ u hbu)
      let s1 := Classical.choose hw
      let hw1 := Classical.choose_spec hw
      let s2 := Classical.choose hw1
      let hw2 := Classical.choose_spec hw1
      let b2 := Classical.choose hw2
      (s1, s2, b2)
    else
      (id, id, fun _ => true)
  have hspec : ∀ (u : Fin (n₁ * m₁)) (hbu : bad_a u = false),
      Function.Injective (step2 u).1 ∧
      Function.Injective (step2 u).2.1 ∧
      (∀ v : Fin (n₂ * m₂), (step2 u).2.2 v = false →
        R₂ (f₁ (c₁ (finProdSplit (σ₁_a u)).1) (finProdSplit ((step2 u).1 v)).1)
           (f₂ (c₂ (finProdSplit (σ₂_a u)).2) (finProdSplit ((step2 u).2.1 v)).2)) ∧
      countBadFin (n₂ * m₂) (step2 u).2.2 ≤ eps₂ := by
    intro u hbu
    simp only [step2, hbu, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h₂ (c₁ (finProdSplit (σ₁_a u)).1) (c₂ (finProdSplit (σ₂_a u)).2) (hR₁ u hbu))))
  have hinj1 : ∀ u, Function.Injective (step2 u).1 := by
    intro u; by_cases h : bad_a u = false
    · exact (hspec u h).1
    · simp only [step2, h]; exact fun _ _ h => h
  have hinj2 : ∀ u, Function.Injective (step2 u).2.1 := by
    intro u; by_cases h : bad_a u = false
    · exact (hspec u h).2.1
    · simp only [step2, h]; exact fun _ _ h => h
  let toBlocks : Fin ((n₁ * n₂) * (m₁ * m₂)) → Fin ((n₁ * m₁) * (n₂ * m₂)) := fun w =>
    let pq := finProdSplit w
    let p := finProdSplit pq.1
    let q := finProdSplit pq.2
    finProdJoin (finProdJoin p.1 q.1) (finProdJoin p.2 q.2)
  let fromBlocks : Fin ((n₁ * m₁) * (n₂ * m₂)) → Fin ((n₁ * n₂) * (m₁ * m₂)) := fun w =>
    let uv := finProdSplit w
    let u := finProdSplit uv.1
    let v := finProdSplit uv.2
    finProdJoin (finProdJoin u.1 v.1) (finProdJoin u.2 v.2)
  have hto_from : ∀ w, toBlocks (fromBlocks w) = w := by
    intro w; dsimp [toBlocks, fromBlocks]; simp [finProdSplit_join]
  have hfrom_to : ∀ w, fromBlocks (toBlocks w) = w := by
    intro w; dsimp [toBlocks, fromBlocks]; simp [finProdSplit_join]
  have hto_inj : Function.Injective toBlocks := fun x y h => by
    have := congrArg fromBlocks h; simpa [hfrom_to] using this
  have hfrom_inj : Function.Injective fromBlocks := fun x y h => by
    have := congrArg toBlocks h; simpa [hto_from] using this
  let core₁ := fun w : Fin ((n₁ * m₁) * (n₂ * m₂)) =>
    let p := finProdSplit w
    finProdJoin (σ₁_a p.1) ((step2 p.1).1 p.2)
  let core₂ := fun w : Fin ((n₁ * m₁) * (n₂ * m₂)) =>
    let p := finProdSplit w
    finProdJoin (σ₂_a p.1) ((step2 p.1).2.1 p.2)
  have hcore₁_inj : Function.Injective core₁ :=
    finProdJoin_injective_fiber σ₁_a (fun u => (step2 u).1) hσ₁_a hinj1
  have hcore₂_inj : Function.Injective core₂ :=
    finProdJoin_injective_fiber σ₂_a (fun u => (step2 u).2.1) hσ₂_a hinj2
  let σ₁ := fun w => fromBlocks (core₁ (toBlocks w))
  let σ₂ := fun w => fromBlocks (core₂ (toBlocks w))
  let bad := fun w =>
    let p := finProdSplit (toBlocks w)
    bad_a p.1 || (step2 p.1).2.2 p.2
  refine ⟨σ₁, σ₂, bad,
    fun x y h => hto_inj (hcore₁_inj (hfrom_inj h)),
    fun x y h => hto_inj (hcore₂_inj (hfrom_inj h)),
    ?_, ?_⟩
  · intro w hbw
    dsimp [bad] at hbw
    let p := finProdSplit (toBlocks w)
    have hba : bad_a p.1 = false := by
      cases h : bad_a p.1
      · rfl
      · change (bad_a p.1 || (step2 p.1).2.2 p.2) = false at hbw
        rw [h] at hbw; simp at hbw
    have hbb : (step2 p.1).2.2 p.2 = false := by
      change (bad_a p.1 || (step2 p.1).2.2 p.2) = false at hbw
      rw [hba, Bool.false_or] at hbw; exact hbw
    dsimp [σ₁, σ₂, fromBlocks, core₁, core₂]
    simp only [finProdSplit_join, Dist.bind_apply_join]
    exact (hspec p.1 hba).2.2.1 p.2 hbb
  · unfold countBadFin countBad
    simp only [id_eq, bad]
    have hlen : (n₁ * n₂) * (m₁ * m₂) = (n₁ * m₁) * (n₂ * m₂) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc n₂ m₁ m₂, Nat.mul_comm n₂ m₁,
          Nat.mul_assoc m₁ n₂ m₂, ← Nat.mul_assoc]
    let castBack : Fin ((n₁ * m₁) * (n₂ * m₂)) → Fin ((n₁ * n₂) * (m₁ * m₂)) :=
      Fin.cast hlen.symm
    let perm : Fin ((n₁ * m₁) * (n₂ * m₂)) → Fin ((n₁ * m₁) * (n₂ * m₂)) :=
      fun z => toBlocks (castBack z)
    have hperm_inj : Function.Injective perm := by
      intro x y h
      have ht : castBack x = castBack y := hto_inj h
      have hv : (castBack x).val = (castBack y).val := congrArg Fin.val ht
      exact Fin.ext hv
    rw [qsum_cast hlen,
        qsum_perm ((n₁ * m₁) * (n₂ * m₂))
          (fun z => if (bad_a (finProdSplit z).1 ||
                        (step2 (finProdSplit z).1).2.2 (finProdSplit z).2)
                    then 1 else 0)
          perm hperm_inj,
        qsum_mul_prod]
    simp only [finProdSplit_join]
    have hrow : qsum (n₁ * m₁) (fun u =>
          qsum (n₂ * m₂) (fun v => if (bad_a u || (step2 u).2.2 v) then 1 else 0)) ≤
        qsum (n₁ * m₁) (fun u => (if bad_a u then 1 else 0) * (n₂ * m₂) + eps₂) := by
      apply qsum_le_qsum; intro u
      cases hbu : bad_a u
      · have hb2 := (hspec u hbu).2.2.2
        unfold countBadFin countBad at hb2
        simpa using hb2
      · simp only [Bool.true_or, ↓reduceIte, qsum_const, Nat.one_mul]
        omega
    rw [qsum_add, qsum_mul_right, qsum_const] at hrow
    unfold countBadFin countBad at hbad_a
    simp only [id_eq] at hbad_a
    have hmul_le := Nat.mul_le_mul_right (n₂ * m₂) hbad_a
    omega

/-- **Synchronized Conditional Branching (`prhl_cond_sync`).** -/
theorem prhl_cond_sync {A B : Type} {n : Nat}
    (b₁ b₂ : Bool) (hSync : b₁ = b₂)
    (t₁ e₁ : Dist n A) (t₂ e₂ : Dist n B)
    (R : A → B → Prop) (eps_t eps_e : Nat)
    (ht : b₁ = true → PrhlTriple n t₁ t₂ R eps_t)
    (he : b₁ = false → PrhlTriple n e₁ e₂ R eps_e) :
    PrhlTriple n (if b₁ then t₁ else e₁) (if b₂ then t₂ else e₂) R
      (if b₁ then eps_t else eps_e) := by
  subst hSync
  cases b₁ with
  | false => exact he rfl
  | true => exact ht rfl

/-- **Pointwise Coin-Indexed Conditional Branching (`prhl_cond_pointwise`).**
Couples coin-dependent branches `(fun i => if g₁ i then t₁ i else e₁ i)` and
`(fun i => if g₂ i then t₂ i else e₂ i)` where guards agree outside `bad_g`, then-branches
relate outside `bad_t`, and else-branches relate outside `bad_e`. -/
theorem prhl_cond_pointwise {A B : Type} (n : Nat)
    (g₁ g₂ : Fin n → Bool) (t₁ e₁ : Dist n A) (t₂ e₂ : Dist n B)
    (R : A → B → Prop)
    (bad_g bad_t bad_e : Fin n → Bool)
    (hGuard : ∀ i : Fin n, bad_g i = false → g₁ i = g₂ i)
    (hThen : ∀ i : Fin n, bad_t i = false → g₁ i = true → R (t₁ i) (t₂ i))
    (hElse : ∀ i : Fin n, bad_e i = false → g₁ i = false → R (e₁ i) (e₂ i)) :
    PrhlTriple n
      (fun i => if g₁ i then t₁ i else e₁ i)
      (fun i => if g₂ i then t₂ i else e₂ i)
      R
      (countBadFin n bad_g + countBadFin n (fun i => if g₁ i then bad_t i else bad_e i)) := by
  let badAll : Fin n → Bool := fun i => bad_g i || (if g₁ i then bad_t i else bad_e i)
  refine prhl_conseq
    (prhl_upto_bad n
      (fun i => if g₁ i then t₁ i else e₁ i)
      (fun i => if g₂ i then t₂ i else e₂ i)
      R badAll ?_)
    (fun _ _ h => h) ?_
  · intro i hbf
    dsimp [badAll] at hbf
    have hbg : bad_g i = false := by
      cases h : bad_g i
      · rfl
      · rw [h] at hbf; simp at hbf
    rw [hbg, Bool.false_or] at hbf
    rw [← hGuard i hbg]
    cases hg : g₁ i
    · rw [hg] at hbf
      simp [hElse i hbf hg]
    · rw [hg] at hbf
      simp [hThen i hbf hg]
  · exact countBad_or_le n id bad_g (fun i => if g₁ i then bad_t i else bad_e i)

/-! ## 6. Max-Divergence (Rényi `α = ∞`) Scaling & Bounded-Difference Finite Martingale Concentration -/

/-- Cross-multiplied Max-Divergence / Rényi `α = ∞` event dominance:
every boolean event under `c₁` has probability at most `(M_num / M_den)` times its probability
under `c₂`. -/
def MaxDivergenceBound {A : Type} (n₁ n₂ : Nat) (c₁ : Dist n₁ A) (c₂ : Dist n₂ A)
    (M_num M_den : Nat) : Prop :=
  ∀ E : A → Bool, M_den * (n₂ * c₁.mass E) ≤ M_num * (n₁ * c₂.mass E)

/-- Constructive fiber-partition identity: summing `f i` over `Fin n₁` equals summing over target
fibers `j : Fin n₂` of `w : Fin n₁ → Fin n₂`. -/
theorem qsum_fiber_partition : ∀ (n₁ n₂ : Nat) (w : Fin n₁ → Fin n₂) (f : Fin n₁ → Nat),
    qsum n₁ f = qsum n₂ (fun j => qsum n₁ (fun i => if w i = j then f i else 0))
  | 0, n₂, _, _ => by simp [qsum_const]
  | m + 1, n₂, w, f => by
    simp only [qsum]
    rw [qsum_fiber_partition m n₂ (fun i => w i.castSucc) (fun i => f i.castSucc)]
    have hpt := qsum_point_update n₂ (fun _ => 0) (w (Fin.last m)) (f (Fin.last m))
    simp only [qsum_const, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hpt
    conv => lhs; arg 2; rw [← hpt]
    rw [← qsum_add]
    apply qsum_congr; intro j
    by_cases hj : w (Fin.last m) = j
    · rw [hj]
    · have hne : j ≠ w (Fin.last m) := fun h => hj h.symm
      simp [hj, hne]

/-- **Constructive Bounded-Fiber Rényi-`∞` Scaling Lemma (`renyi_inf_of_bounded_fiber`).**
If `c₁ : Dist n₁ A` factors through `c₂ : Dist n₂ A` via a map `w : Fin n₁ → Fin n₂`
(`∀ i, c₁ i = c₂ (w i)`) whose fibers each have size at most `M`, then for *every* event
`E : A → Bool`, `c₁.mass E ≤ M * c₂.mass E` (yielding the normalized max-divergence bound
`MaxDivergenceBound n₁ n₂ c₁ c₂ (M * n₂) n₁` in `max_divergence_of_bounded_fiber`, `AUDIT_W5_02 F-09`). -/
theorem renyi_inf_of_bounded_fiber {A : Type} (n₁ n₂ M : Nat)
    (c₁ : Dist n₁ A) (c₂ : Dist n₂ A)
    (w : Fin n₁ → Fin n₂)
    (hFactor : ∀ i : Fin n₁, c₁ i = c₂ (w i))
    (hFiber : ∀ j : Fin n₂, qsum n₁ (fun i => if w i = j then 1 else 0) ≤ M)
    (E : A → Bool) :
    c₁.mass E ≤ M * c₂.mass E := by
  unfold Dist.mass countFin count
  simp only [id_eq]
  rw [qsum_fiber_partition n₁ n₂ w]
  have hfib : qsum n₂ (fun j =>
        qsum n₁ (fun i => if w i = j then (if E (c₁ i) then 1 else 0) else 0)) ≤
      qsum n₂ (fun j => M * (if E (c₂ j) then 1 else 0)) := by
    apply qsum_le_qsum; intro j
    cases hej : E (c₂ j)
    · have hzero : qsum n₁ (fun i => if w i = j then (if E (c₁ i) then 1 else 0) else 0) = 0 := by
        rw [← Nat.mul_zero n₁, ← qsum_const n₁ 0]
        apply qsum_congr; intro i
        by_cases hwij : w i = j
        · rw [hFactor i, hwij, hej]; simp
        · simp [hwij]
      simp [hzero]
    · simp only [↓reduceIte, Nat.mul_one]
      refine Nat.le_trans ?_ (hFiber j)
      apply qsum_le_qsum; intro i
      by_cases hwij : w i = j
      · rw [hFactor i, hwij, hej]; simp
      · simp [hwij]
  rwa [qsum_mul_left] at hfib

/-- **Normalized Bounded-Fiber Max-Divergence Theorem (`max_divergence_of_bounded_fiber`, `F-09`).**
Derives the exact cross-multiplied Rényi-`∞` bound `MaxDivergenceBound n₁ n₂ c₁ c₂ (M * n₂) n₁`
directly from `renyi_inf_of_bounded_fiber` (`n₁ * (n₂ * c₁.mass E) ≤ (M * n₂) * (n₁ * c₂.mass E)`). -/
theorem max_divergence_of_bounded_fiber {A : Type} (n₁ n₂ M : Nat)
    (c₁ : Dist n₁ A) (c₂ : Dist n₂ A)
    (w : Fin n₁ → Fin n₂)
    (hFactor : ∀ i : Fin n₁, c₁ i = c₂ (w i))
    (hFiber : ∀ j : Fin n₂, qsum n₁ (fun i => if w i = j then 1 else 0) ≤ M) :
    MaxDivergenceBound n₁ n₂ c₁ c₂ (M * n₂) n₁ := by
  intro E
  have hCount := renyi_inf_of_bounded_fiber n₁ n₂ M c₁ c₂ w hFactor hFiber E
  have hMul := Nat.mul_le_mul_left (n₁ * n₂) hCount
  have hLhs : n₁ * (n₂ * c₁.mass E) = n₁ * n₂ * c₁.mass E := (Nat.mul_assoc _ _ _).symm
  have hRhs : M * n₂ * (n₁ * c₂.mass E) = n₁ * n₂ * (M * c₂.mass E) := by
    calc
      M * n₂ * (n₁ * c₂.mass E) = M * (n₂ * (n₁ * c₂.mass E)) := Nat.mul_assoc _ _ _
      _ = M * (n₁ * n₂ * c₂.mass E) := by rw [← Nat.mul_assoc n₂ n₁, Nat.mul_comm n₂ n₁]
      _ = n₁ * n₂ * (M * c₂.mass E) := by rw [← Nat.mul_assoc M (n₁ * n₂), Nat.mul_comm M (n₁ * n₂), Nat.mul_assoc]
  rw [hLhs, hRhs]
  exact hMul

/-- **Non-empty Probability-Bearing pRHL Judgment (`NonemptyPrhlTriple`, `F-14`).**
Requires `0 < n` so probability-facing security statements can never hold vacuously on `Fin 0`. -/
structure NonemptyPrhlTriple {A B : Type} (n : Nat) (c₁ : Dist n A) (c₂ : Dist n B)
    (R : A → B → Prop) (eps : Nat) : Prop where
  nonempty : 0 < n
  triple : PrhlTriple n c₁ c₂ R eps

/-- Negative `#tooth` (`F-09`): refutes the inverted normalization `MaxDivergenceBound 1 4 c1 c2 (1 * 1) 4`
while confirming the proved normalization `MaxDivergenceBound 1 4 c1 c2 (1 * 4) 1`! -/
theorem tooth_renyi_bounded_fiber_normalization :
    let c1 : Dist 1 Bool := fun _ => true
    let c2 : Dist 4 Bool := fun _ => true
    (¬ MaxDivergenceBound 1 4 c1 c2 (1 * 1) 4) ∧
    MaxDivergenceBound 1 4 c1 c2 (1 * 4) 1 := by
  refine ⟨?_, ?_⟩
  · intro hBad
    have hE := hBad id
    have hm1 : Dist.mass (n := 1) (fun _ => true) id = 1 := by decide
    have hm2 : Dist.mass (n := 4) (fun _ => true) id = 4 := by decide
    rw [hm1, hm2] at hE
    omega
  · apply max_divergence_of_bounded_fiber 1 4 1 (fun _ => true) (fun _ => true) (fun _ => ⟨0, by decide⟩)
    · intro _; rfl
    · intro j
      simp [qsum]
      split <;> omega

/-- Negative `#tooth` (`F-14`): documents that an empty `Dist 0` admits `PrhlTriple 0 _ _ (fun _ _ => False) 0`
vacuously, whereas `NonemptyPrhlTriple 0` is strictly uninhabited! -/
theorem tooth_empty_dist_prhl_vacuous :
    (PrhlTriple 0 (fun i : Fin 0 => nomatch i) (fun i : Fin 0 => nomatch i) (fun (_ _ : Bool) => False) 0) ∧
    (¬ NonemptyPrhlTriple 0 (fun i : Fin 0 => nomatch i) (fun i : Fin 0 => nomatch i) (fun (_ _ : Bool) => True) 0) := by
  refine ⟨?_, ?_⟩
  · exact ⟨id, id, fun _ => false, (fun _ _ h => h), (fun _ _ h => h), (fun i _ => nomatch i), Nat.le_refl 0⟩
  · intro h; exact Nat.lt_irrefl 0 h.nonempty

/-- **Rényi-`∞` Bad-Event Game-Hop Scaling (`prhl_upto_bad_renyi_inf_scaling`).**
If `f₁, f₂` over shifted measure `c₁ : Dist n Dom` agree outside rare event `bad : Dom → Bool`,
and `c₁` is Rényi-`∞` dominated by reference measure `c_ref : Dist n Dom` with factor `M`, then
the relational distinguishing gap is at most `M * c_ref.mass bad`. -/
theorem prhl_upto_bad_renyi_inf_scaling {Dom Out : Type} (n M : Nat)
    (c₁ c_ref : Dist n Dom)
    (f₁ f₂ : Dom → Out) (bad : Dom → Bool)
    (hAgree : ∀ x : Dom, bad x = false → f₁ x = f₂ x)
    (hRenyi : ∀ E : Dom → Bool, c₁.mass E ≤ M * c_ref.mass E) :
    PrhlTriple n (c₁.map f₁) (c₁.map f₂) Eq (M * c_ref.mass bad) :=
  prhl_conseq
    (prhl_upto_bad n (c₁.map f₁) (c₁.map f₂) Eq (fun i => bad (c₁ i))
      (fun i hb => hAgree (c₁ i) hb))
    (fun _ _ h => h)
    (hRenyi bad)

/-- Integer finite sum `∑_{i < n} f i` over `Fin n`. -/
def qsumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => qsumInt n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem qsumInt_zero_len (f : Fin 0 → Int) : qsumInt 0 f = 0 := rfl

theorem qsumInt_congr_fn {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    qsumInt n f = qsumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsumInt, ih (fun i => h i.castSucc), h (Fin.last n)]

@[simp] theorem qsumInt_const (n : Nat) (c : Int) :
    qsumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [qsumInt]
  | succ n ih =>
    simp only [qsumInt, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

theorem qsumInt_add (n : Nat) (f g : Fin n → Int) :
    qsumInt n (fun i => f i + g i) = qsumInt n f + qsumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem qsumInt_mul_left (c : Int) (n : Nat) (f : Fin n → Int) :
    qsumInt n (fun i => c * f i) = c * qsumInt n f := by
  induction n with
  | zero => simp [qsumInt]
  | succ n ih =>
    simp only [qsumInt, ih (fun i => f i.castSucc), Int.mul_add]

private theorem int_sq_eq_ofNat_natAbs_sq (z : Int) :
    z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
  cases z with
  | ofNat k =>
    simp only [Int.natAbs]
    rfl
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := Int.negSucc_eq k
    have habs : (Int.negSucc k).natAbs = k + 1 := rfl
    rw [habs, hneg, Int.neg_mul_neg]
    rfl

theorem qsumInt_natAbs_sq_eq (n : Nat) (f : Fin n → Int) :
    qsumInt n (fun i => f i * f i) = ((qsum n (fun i => (f i).natAbs * (f i).natAbs) : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsumInt, qsum]
    rw [ih (fun i => f i.castSucc), int_sq_eq_ofNat_natAbs_sq]
    omega

/-- **Martingale Difference Orthogonality / Pythagorean Second-Moment Identity (`martingale_step_pythagoras`).**
For any prefix variable `X : Fin m → Int` and conditional zero-mean increment
`Δ : Fin m → Fin n → Int` (`∀ i, ∑_{j < n} Δ(i, j) = 0`), the cross term vanishes identically:
`∑_{i < m} ∑_{j < n} (X i + Δ i j)^2 = n * ∑_{i < m} (X i)^2 + ∑_{i < m} ∑_{j < n} (Δ i j)^2`. -/
theorem martingale_step_pythagoras (m n : Nat)
    (X : Fin m → Int) (delta : Fin m → Fin n → Int)
    (hZeroMean : ∀ i : Fin m, qsumInt n (fun j => delta i j) = 0) :
    qsumInt m (fun i => qsumInt n (fun j => (X i + delta i j) * (X i + delta i j))) =
      (n : Int) * qsumInt m (fun i => X i * X i) +
      qsumInt m (fun i => qsumInt n (fun j => delta i j * delta i j)) := by
  have hinner : ∀ i : Fin m,
      qsumInt n (fun j => (X i + delta i j) * (X i + delta i j)) =
        (n : Int) * (X i * X i) + qsumInt n (fun j => delta i j * delta i j) := by
    intro i
    have hexp : (fun j : Fin n => (X i + delta i j) * (X i + delta i j)) =
        (fun j : Fin n => (X i * X i + (2 * X i) * delta i j) + delta i j * delta i j) := by
      funext j
      have h1 : (X i + delta i j) * (X i + delta i j) =
          X i * X i + X i * delta i j + delta i j * X i + delta i j * delta i j := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
      have h2 : X i * delta i j + delta i j * X i = (2 * X i) * delta i j := by
        rw [Int.mul_comm (delta i j) (X i), Int.mul_assoc]
        omega
      omega
    rw [hexp, qsumInt_add, qsumInt_add, qsumInt_const, qsumInt_mul_left, hZeroMean i]
    omega
  have hcongr : qsumInt m (fun i => qsumInt n (fun j => (X i + delta i j) * (X i + delta i j))) =
      qsumInt m (fun i => (n : Int) * (X i * X i) + qsumInt n (fun j => delta i j * delta i j)) :=
    qsumInt_congr_fn hinner
  rw [hcongr, qsumInt_add, qsumInt_mul_left]

/-- Inductively constructed `T`-step finite martingale over branching factor `b` (`b^T` sample paths). -/
inductive BoundedMartingale (b c : Nat) : (steps : Nat) → (Fin (b ^ steps) → Int) → Prop where
  | zero : BoundedMartingale b c 0 (fun _ => 0)
  | step {T : Nat} {X : Fin (b ^ T) → Int}
      (prev : BoundedMartingale b c T X)
      (delta : Fin (b ^ T) → Fin b → Int)
      (hMean : ∀ i : Fin (b ^ T), qsumInt b (fun j => delta i j) = 0)
      (hBound : ∀ (i : Fin (b ^ T)) (j : Fin b), (delta i j).natAbs ≤ c) :
      BoundedMartingale b c (T + 1)
        (fun w : Fin (b ^ (T + 1)) =>
          let p := finProdSplit (Fin.cast (Nat.pow_succ b T) w)
          X p.1 + delta p.1 p.2)

/-- **Bounded-Difference `T`-Step Martingale Second-Moment Bound (`martingale_second_moment_bound`).** -/
theorem martingale_second_moment_bound {b c T : Nat} {X : Fin (b ^ T) → Int}
    (hm : BoundedMartingale b c T X) :
    qsum (b ^ T) (fun w => (X w).natAbs * (X w).natAbs) ≤ (b ^ T) * T * (c * c) := by
  induction hm with
  | zero =>
    simp
  | @step T X prev delta hMean hBound ih =>
    have hpyth := martingale_step_pythagoras (b ^ T) b X delta hMean
    rw [qsumInt_natAbs_sq_eq] at hpyth
    have hsum_cast : ∀ (n : Nat) (g : Fin n → Nat),
        qsumInt n (fun i => ((g i : Nat) : Int)) = ((qsum n g : Nat) : Int) := by
      intro n g
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [qsumInt, qsum, ihn (fun i => g i.castSucc)]
        omega
    have hlhs : qsumInt (b ^ T) (fun i => qsumInt b (fun j => (X i + delta i j) * (X i + delta i j))) =
        ((qsum (b ^ (T + 1)) (fun w =>
            let p := finProdSplit (Fin.cast (Nat.pow_succ b T) w)
            (X p.1 + delta p.1 p.2).natAbs * (X p.1 + delta p.1 p.2).natAbs) : Nat) : Int) := by
      have h1 : qsumInt (b ^ T) (fun i => qsumInt b (fun j => (X i + delta i j) * (X i + delta i j))) =
          qsumInt (b ^ T) (fun i => ((qsum b (fun j => (X i + delta i j).natAbs * (X i + delta i j).natAbs) : Nat) : Int)) :=
        qsumInt_congr_fn (fun i => qsumInt_natAbs_sq_eq b (fun j => X i + delta i j))
      rw [h1, hsum_cast]
      apply congrArg Nat.cast
      have hpow : b ^ (T + 1) = b ^ T * b := Nat.pow_succ b T
      rw [qsum_cast hpow]
      let gProd : Fin (b ^ T * b) → Nat := fun uv =>
        let p := finProdSplit uv
        (X p.1 + delta p.1 p.2).natAbs * (X p.1 + delta p.1 p.2).natAbs
      have hmul := qsum_mul_prod (b ^ T) b gProd
      simp only [gProd, finProdSplit_join] at hmul
      rw [← hmul]
      apply qsum_congr; intro uv
      have hcast_id : Fin.cast hpow (Fin.cast hpow.symm uv) = uv := Fin.ext rfl
      rw [hcast_id]
    have hrhs_del : qsumInt (b ^ T) (fun i => qsumInt b (fun j => delta i j * delta i j)) =
        ((qsum (b ^ T) (fun i => qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs)) : Nat) : Int) := by
      have h2 := qsumInt_congr_fn (n := b ^ T)
        (f := fun i => qsumInt b (fun j => delta i j * delta i j))
        (g := fun i => ((qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs) : Nat) : Int))
        (fun i => qsumInt_natAbs_sq_eq b (fun j => delta i j))
      rw [h2, hsum_cast]
    rw [hlhs, hrhs_del] at hpyth
    have hrhs_comb : (b : Int) * ((qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs) : Nat) : Int) +
          ((qsum (b ^ T) (fun i => qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs)) : Nat) : Int) =
        (((b * qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs) +
           qsum (b ^ T) (fun i => qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs))) : Nat) : Int) := by
      have hm1 : (b : Int) * ((qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs) : Nat) : Int) =
          (((b * qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs)) : Nat) : Int) := rfl
      rw [hm1]
      omega
    rw [hrhs_comb] at hpyth
    have hnat_eq : qsum (b ^ (T + 1)) (fun w =>
          let p := finProdSplit (Fin.cast (Nat.pow_succ b T) w)
          (X p.1 + delta p.1 p.2).natAbs * (X p.1 + delta p.1 p.2).natAbs) =
        b * qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs) +
        qsum (b ^ T) (fun i => qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs)) :=
      Int.ofNat.inj hpyth
    rw [hnat_eq]
    have hdel_le : qsum (b ^ T) (fun i => qsum b (fun j => (delta i j).natAbs * (delta i j).natAbs)) ≤
        (b ^ T) * (b * (c * c)) := by
      apply qsum_le_mul
      intro i
      apply qsum_le_mul
      intro j
      exact Nat.mul_le_mul (hBound i j) (hBound i j)
    have hprev_le : b * qsum (b ^ T) (fun i => (X i).natAbs * (X i).natAbs) ≤
        b * ((b ^ T) * T * (c * c)) := Nat.mul_le_mul_left b ih
    have halg : b * ((b ^ T) * T * (c * c)) + (b ^ T) * (b * (c * c)) =
        (b ^ (T + 1)) * (T + 1) * (c * c) := by
      rw [Nat.pow_succ b T, Nat.mul_add (b ^ T * b) T 1, Nat.mul_one, Nat.add_mul]
      have h1 : b * (b ^ T * T * (c * c)) = b ^ T * b * T * (c * c) := by
        rw [← Nat.mul_assoc b (b ^ T * T) (c * c),
            ← Nat.mul_assoc b (b ^ T) T,
            Nat.mul_comm b (b ^ T)]
      have h2 : b ^ T * (b * (c * c)) = b ^ T * b * (c * c) :=
        (Nat.mul_assoc (b ^ T) b (c * c)).symm
      rw [h1, h2]
    omega

/-- Constructive second-moment Markov inequality over `Fin n`. -/
theorem markov_second_moment_tail_le (n B : Nat) (X : Fin n → Int) :
    countBadFin n (fun w => decide (B ≤ (X w).natAbs)) * (B * B) ≤
      qsum n (fun w => (X w).natAbs * (X w).natAbs) := by
  unfold countBadFin countBad
  simp only [id_eq]
  rw [← qsum_mul_right]
  apply qsum_le_qsum; intro w
  by_cases h : B ≤ (X w).natAbs
  · simp [h, Nat.mul_le_mul h h]
  · simp [h]

/-- **Bounded-Difference Finite Martingale Tail Concentration Bound (`martingale_tail_concentration_bound`).**
For any `T`-step zero-mean bounded-difference finite martingale (`|Δ_t| ≤ c`) over `b^T` coins and
any deviation threshold `B : Nat`,
`#{ω | B ≤ |X_T(ω)|} * B^2 ≤ b^T * T * c^2`. -/
theorem martingale_tail_concentration_bound {b c T : Nat} {X : Fin (b ^ T) → Int}
    (hm : BoundedMartingale b c T X) (B : Nat) :
    countBadFin (b ^ T) (fun w => decide (B ≤ (X w).natAbs)) * (B * B) ≤
      (b ^ T) * T * (c * c) :=
  Nat.le_trans (markov_second_moment_tail_le (b ^ T) B X) (martingale_second_moment_bound hm)

end Dsig.Prelude.ProbabilisticRelationalHoare

#assert_std_axioms
  Dsig.Prelude.ProbabilisticRelationalHoare.finProdJoin_split
  Dsig.Prelude.ProbabilisticRelationalHoare.finProdSplit_join
  Dsig.Prelude.ProbabilisticRelationalHoare.qsum_mul_prod
  Dsig.Prelude.ProbabilisticRelationalHoare.finProdJoin_injective_fiber
  Dsig.Prelude.ProbabilisticRelationalHoare.qsum_perm
  Dsig.Prelude.ProbabilisticRelationalHoare.PrhlTriple.toCoupling
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_coupling_monotone_le
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_coupling_distinguisher_bound
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_triple_monotone_le
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_triple_distinguisher_bound
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_pure
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_conseq
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_coupling_conseq
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_bijection_zero_loss
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_bijection_coupling_zero_loss
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_bijection_eq_mass
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_perm_upto_bad
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_upto_bad
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_upto_bad_coupling
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_bind
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_coupling_bind
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_cond_sync
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_cond_pointwise
  Dsig.Prelude.ProbabilisticRelationalHoare.qsum_fiber_partition
  Dsig.Prelude.ProbabilisticRelationalHoare.renyi_inf_of_bounded_fiber
  Dsig.Prelude.ProbabilisticRelationalHoare.max_divergence_of_bounded_fiber
  Dsig.Prelude.ProbabilisticRelationalHoare.tooth_renyi_bounded_fiber_normalization
  Dsig.Prelude.ProbabilisticRelationalHoare.tooth_empty_dist_prhl_vacuous
  Dsig.Prelude.ProbabilisticRelationalHoare.prhl_upto_bad_renyi_inf_scaling
  Dsig.Prelude.ProbabilisticRelationalHoare.martingale_step_pythagoras
  Dsig.Prelude.ProbabilisticRelationalHoare.martingale_second_moment_bound
  Dsig.Prelude.ProbabilisticRelationalHoare.markov_second_moment_tail_le
  Dsig.Prelude.ProbabilisticRelationalHoare.martingale_tail_concentration_bound

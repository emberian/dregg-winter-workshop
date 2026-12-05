import DragonsBreath.FiniteSums

/-!
# Elementary linear algebra over a field

Matrices are functions `Fin m → Fin k → F`. The one nontrivial result is that a matrix whose rows
are linearly independent (no nonzero combination of rows vanishes) acts surjectively,
`mulVec_surjective`. It is proved by induction on the number of rows, without bases or dimension
theory: either some vector killed by the first `m` rows is not killed by the last row (and the
last coordinate can be adjusted freely), or the last row is a combination of the others, which
contradicts independence.
-/

namespace DragonsBreath

open Lean.Grind FinEnum

universe u

section Linear

variable {F : Type u} [Fld F]

/-- `(A x)_i = sum_t A i t * x t`. -/
def mulVec {m k : Nat} (A : Fin m → Fin k → F) (x : Fin k → F) : Fin m → F :=
  fun i => fsum k (fun t => A i t * x t)

/-- `(w^T A)_t = sum_i w i * A i t`. -/
def vecMul {m k : Nat} (w : Fin m → F) (A : Fin m → Fin k → F) : Fin k → F :=
  fun t => fsum m (fun i => w i * A i t)

theorem mulVec_comb {m k : Nat} (A : Fin m → Fin k → F) (y z : Fin k → F) (s : F) (i : Fin m) :
    mulVec A (fun t => y t + s * z t) i = mulVec A y i + s * mulVec A z i := by
  unfold mulVec
  rw [mul_fsum, ← fsum_add]
  exact fsum_congr (fun t => by grind)

theorem mulVec_add {m k : Nat} (A : Fin m → Fin k → F) (y z : Fin k → F) (i : Fin m) :
    mulVec A (fun t => y t + z t) i = mulVec A y i + mulVec A z i := by
  unfold mulVec
  rw [← fsum_add]
  exact fsum_congr (fun t => by grind)

theorem mulVec_sum {m k n : Nat} (A : Fin m → Fin k → F) (u : Fin n → F) (Y : Fin n → Fin k → F)
    (j : Fin m) :
    mulVec A (fun t => fsum n (fun i => u i * Y i t)) j =
      fsum n (fun i => u i * mulVec A (Y i) j) := by
  unfold mulVec
  have h1 : ∀ t, A j t * fsum n (fun i => u i * Y i t) =
      fsum n (fun i => u i * (A j t * Y i t)) := by
    intro t
    rw [mul_fsum]
    exact fsum_congr (fun i => by grind)
  rw [fsum_congr h1, fsum_comm]
  refine fsum_congr (fun i => ?_)
  rw [mul_fsum]

theorem mulVec_basis {m k : Nat} (A : Fin m → Fin k → F) (s : Fin k) (i : Fin m) :
    mulVec A (fun t => if t = s then 1 else 0) i = A i s := by
  unfold mulVec
  exact fsum_ite_mul' s (fun t => A i t)

/-- **Rows independent implies surjective.** If no nonzero combination of the rows of `A` vanishes,
every target vector is `A x` for some `x`. -/
theorem mulVec_surjective : ∀ {m k : Nat} (A : Fin m → Fin k → F),
    (∀ w : Fin m → F, vecMul w A = (fun _ => 0) → ∀ i, w i = 0) →
    ∀ v : Fin m → F, ∃ x : Fin k → F, mulVec A x = v
  | 0, k, A, _, v => ⟨fun _ => 0, funext fun i => i.elim0⟩
  | m + 1, k, A, hind, v => by
    let A' : Fin m → Fin k → F := fun i => A i.succ
    have hind' : ∀ w : Fin m → F, vecMul w A' = (fun _ => 0) → ∀ i, w i = 0 := by
      intro w hw i
      have h := hind (cons 0 w) (by
        funext t
        have := congrFun hw t
        unfold vecMul at this ⊢
        rw [fsum_succ]
        simp only [cons_zero, cons_succ]
        have e : fsum m (fun i => w i * A i.succ t) = 0 := this
        rw [e]; grind) i.succ
      simpa using h
    have IH := mulVec_surjective A' hind'
    obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → F) → Fin k → F, ∀ u, mulVec A' (Y u) = u :=
      ⟨fun u => Classical.choose (IH u), fun u => Classical.choose_spec (IH u)⟩
    by_cases h1 : ∃ z, mulVec A' z = (fun _ => 0) ∧ mulVec A (fun t => z t) 0 ≠ 0
    · obtain ⟨z, hz0, hzc⟩ := h1
      let y := Y (fun i => v i.succ)
      let c := mulVec A z 0
      let δ := v 0 - mulVec A y 0
      refine ⟨fun t => y t + (δ * Fld.inv c) * z t, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero =>
        rw [mulVec_comb]
        have := Fld.mul_inv_cancel c hzc
        show mulVec A y 0 + δ * Fld.inv c * c = v 0
        have e : δ * Fld.inv c * c = δ := by
          calc δ * Fld.inv c * c = δ * (c * Fld.inv c) := by grind
            _ = δ := by rw [this]; grind
        rw [e]
        show mulVec A y 0 + (v 0 - mulVec A y 0) = v 0
        grind
      | succ j =>
        rw [mulVec_comb]
        have h2 : mulVec A y j.succ = v j.succ := congrFun (hY (fun i => v i.succ)) j
        have h3 : mulVec A z j.succ = 0 := congrFun hz0 j
        rw [h2, h3]; grind
    · exfalso
      have h1' : ∀ z, mulVec A' z = (fun _ => 0) → mulVec A z 0 = 0 := by
        intro z hz
        exact Classical.byContradiction (fun hne => h1 ⟨z, hz, hne⟩)
      let e : Fin m → Fin m → F := fun i j => if j = i then 1 else 0
      let w : Fin m → F := fun i => mulVec A (Y (e i)) 0
      have hclaim : ∀ x : Fin k → F, mulVec A x 0 = fsum m (fun i => mulVec A' x i * w i) := by
        intro x
        let u := mulVec A' x
        let xs : Fin k → F := fun t => fsum m (fun i => u i * Y (e i) t)
        have hxs : mulVec A' xs = u := by
          funext j
          change mulVec A' (fun t => fsum m (fun i => u i * Y (e i) t)) j = u j
          rw [mulVec_sum]
          have : ∀ i, u i * mulVec A' (Y (e i)) j = u i * (if j = i then 1 else 0) := by
            intro i
            have := congrFun (hY (e i)) j
            rw [this]
          rw [fsum_congr this]
          rw [fsum_single _ j (fun i hi => by simp [Ne.symm hi]; grind)]
          simp; grind
        have hd : mulVec A' (fun t => x t + (-1 : F) * xs t) = (fun _ => 0) := by
          funext j
          rw [mulVec_comb, hxs]
          show u j + -1 * u j = 0
          grind
        have h0 := h1' _ hd
        rw [mulVec_comb] at h0
        have hA : mulVec A xs 0 = fsum m (fun i => u i * w i) := by
          change mulVec A (fun t => fsum m (fun i => u i * Y (e i) t)) 0 = _
          rw [mulVec_sum]
        rw [hA] at h0
        have : mulVec A x 0 = fsum m (fun i => u i * w i) := by grind
        exact this
      let W : Fin (m + 1) → F := cons 1 (fun i => - w i)
      have hW : vecMul W A = (fun _ => 0) := by
        funext s
        unfold vecMul
        rw [fsum_succ]
        simp only [cons_zero, cons_succ, W]
        have hs := hclaim (fun t => if t = s then 1 else 0)
        rw [mulVec_basis] at hs
        have h2 : ∀ i, mulVec A' (fun t => if t = s then 1 else 0) i = A i.succ s :=
          fun i => mulVec_basis A' s i
        rw [fsum_congr (fun i => by rw [h2 i] : ∀ i, mulVec A' (fun t => if t = s then 1 else 0) i * w i
          = A i.succ s * w i)] at hs
        have h3 : fsum m (fun i => -w i * A i.succ s) = -fsum m (fun i => A i.succ s * w i) := by
          rw [← fsum_neg]
          exact fsum_congr (fun i => by grind)
        rw [h3, ← hs]
        grind
      have := hind W hW 0
      simp [W] at this
      exact Fld.one_ne_zero this

end Linear

end DragonsBreath

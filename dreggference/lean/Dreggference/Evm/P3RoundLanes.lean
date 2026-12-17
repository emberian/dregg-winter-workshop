-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RoundClosed
import Dreggference.Evm.P3RoundShifts

/-!
# The lanes' stencil, grouped by the lane read

The closed form `krSame` (`P3RoundClosed`) groups the 25 chi gates of a round by gate lane `j`:
lane weight `L_j` times the three sides' terms (`krA j`, `krB j`, `krC j`, each the eleven terms of
a theta-rho-pi lane `bLin`). The round evaluators' `lanes` block (`P3EqTable.lanes`) groups the same
sum by the lane `d` that the sides read: chi gate `d - 1` reads it as `B`... and one table of shift
correlations serves every term. `lanesW` is that grouping over `Zku1.piTable`, entry
`(d, piSrc d, rhoOff (piSrc d))`:

  `Σ_d (L_{d-1} + γ (L_{d-2} + γ L_d)) ((W_i + cols_{i-1}) C(s) + cols_{i+1} C(s + 1))`

with `W` the witness lanes' weights, `cols` their column sums and `C = corrC` the correlation
table `shifts` builds. `lanesW_closed` proves `lanesW = krSame`, so the evaluator's stencil is the
closed form's, in any integral domain of characteristic two.
-/

namespace Dreggference.Evm.P3RoundLanes
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3RoundShifts (corrC corrC_mod)
open Dreggference.Evm.P3S03Program (opBit)
open Dsig.Emit.MlDsa (piSrc)
set_option autoImplicit false

/-! ## Index facts, checked over the 25 lanes -/

/-- The lane chi gate `d`'s `A` side reads is `d + 1` in its row; `prev 1` inverts it. -/
def prev (n d : Nat) : Nat := 5 * (d / 5) + (d + 5 - n) % 5

def nextA (j : Nat) : Nat := (j + 1) % 5 + 5 * (j / 5)
def nextB (j : Nat) : Nat := (j + 2) % 5 + 5 * (j / 5)

theorem piTable_eq : Zku1.piTable = (List.range 25).map fun d => (d, piSrc d, rhoOff (piSrc d)) := by
  decide

theorem nextA_perm : ((List.range 25).map nextA).Perm (List.range 25) := by decide
theorem nextB_perm : ((List.range 25).map nextB).Perm (List.range 25) := by decide
theorem prev_nextA : ∀ j : Fin 25, prev 1 (nextA j.val) = j.val := by decide
theorem prev_nextB : ∀ j : Fin 25, prev 2 (nextB j.val) = j.val := by decide
theorem rhoOff_lt : ∀ d : Fin 25, rhoOff (piSrc d.val) < 64 := by decide

section Ring
variable {R : Type} [LawfulIntegralDomain R]

/-- Reindex a sum over the lanes by a permutation `σ` with left inverse `τ`. -/
theorem total_reindex (σ τ : Nat → Nat) (hp : ((List.range 25).map σ).Perm (List.range 25))
    (hτ : ∀ j : Fin 25, τ (σ j.val) = j.val) (F : Nat → Nat → R) :
    total ((List.range 25).map fun j => F j (σ j)) = total ((List.range 25).map fun d => F (τ d) d) := by
  have e : (List.range 25).map (fun j => F j (σ j)) = ((List.range 25).map σ).map (fun d => F (τ d) d) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    show F j (σ j) = F (τ (σ j)) (σ j)
    rw [hτ ⟨j, List.mem_range.1 hj⟩]
  rw [e]
  exact total_perm _ hp

/-! ## A rotation's correlation is a shift correlation -/

theorem opBit_rotOp (k b : Nat) (hb : b < 64) : opBit (rotOp k) b = some ((b + 64 - k % 64) % 64) := by
  unfold rotOp
  by_cases h : k % 64 = 0
  · rw [if_pos h, h]
    show some b = some ((b + 64 - 0) % 64)
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [if_neg h]
    show some ((b + (UInt8.ofNat (64 - k % 64)).toNat % 64 % 64) % 64) = _
    have : (UInt8.ofNat (64 - k % 64)).toNat = 64 - k % 64 := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.mod_eq_of_lt (show 64 - k % 64 < 64 by omega), Nat.mod_eq_of_lt (show 64 - k % 64 < 64 by omega)]
    congr 2; omega

/-- A cyclic sum read from either end. -/
theorem sumTo_rotate (f : Nat → Nat → R) (r : Nat) (hr : r ≤ 64) :
    sumTo (fun z => f ((z + r) % 64) z) 64 = sumTo (fun b => f b ((b + 64 - r) % 64)) 64 := by
  have h1 := sumTo_add_len (fun z => f ((z + r) % 64) z) (64 - r) r
  have h2 := sumTo_add_len (fun b => f b ((b + 64 - r) % 64)) r (64 - r)
  rw [show 64 - r + r = 64 by omega] at h1
  rw [show r + (64 - r) = 64 by omega] at h2
  rw [h1, h2, add_comm]
  congr 1
  · apply sumTo_congr
    intro i hi
    show f ((64 - r + i + r) % 64) (64 - r + i) = f i ((i + 64 - r) % 64)
    rw [show (64 - r + i + r) % 64 = i by omega, show (i + 64 - r) % 64 = 64 - r + i by omega]
  · apply sumTo_congr
    intro i hi
    show f ((i + r) % 64) i = f (r + i) ((r + i + 64 - r) % 64)
    rw [show (i + r) % 64 = r + i by omega, show (r + i + 64 - r) % 64 = i by omega]

theorem opCorr_rotOp (U V : List R) (hU : U.length = 6) (k : Nat) :
    opCorr U V (rotOp k) = corrC U V k := by
  rw [← corrC_mod, hU]
  unfold opCorr corrC
  rw [total_range, hU, show (2 : Nat) ^ 6 = 64 from rfl]
  rw [sumTo_rotate (fun b z => mul (tab U b) (tab V z)) (k % 64) (by omega)]
  apply sumTo_congr
  intro b hb
  show mul (tab U b) ((opBit (rotOp k) b).elim zero (tab V)) = _
  rw [opBit_rotOp k b hb]
  rfl

/-! ## One lane's eleven terms -/

/-- The witness weights of column `x`, in the order `colLin` lists its lanes. -/
def colW (vL : List R) (x : Nat) : R := total ((colLin 0 x 0).terms.map fun t => tab vL t.1)

/-- What the evaluator multiplies lane `d`'s three gate weights by, for `i = piSrc d` and
`s = rhoOff i`. -/
def laneTerm (U V vL : List R) (i s : Nat) : R :=
  add (mul (add (tab vL (0 + i)) (colW vL ((i % 5 + 4) % 5))) (corrC U V s))
    (mul (colW vL ((i % 5 + 1) % 5)) (corrC U V ((s + 1) % 64)))

theorem sideW_colLin (U V vL : List R) (x k : Nat) :
    sideW U V vL (colLin 0 x k).terms = mul (opCorr U V (rotOp k)) (colW vL x) := by
  simp only [sideW, colW, colLin, List.map_cons, List.map_nil, total_cons, total_nil, left_distrib, mul_zero,
    mul_comm (tab vL _)]

theorem sideW_bLin (U V vL : List R) (hU : U.length = 6) (d : Nat) :
    sideW U V vL (bLin 0 d).terms = laneTerm U V vL (piSrc d) (rhoOff (piSrc d)) := by
  have hc : ∀ k, corrC U V ((k + 1) % 64) = corrC U V (k + 1) := fun k => by
    have := corrC_mod U V (k + 1); rwa [hU] at this
  have hs : ∀ ts ts' : List (Nat × SlabShiftOp), sideW U V vL (ts ++ ts') = add (sideW U V vL ts) (sideW U V vL ts') :=
    fun ts ts' => by simp only [sideW, List.map_append, total_append]
  unfold laneTerm bLin thetaLin
  rw [hc]
  simp only [SlabLin.xor, SlabLin.shift]
  rw [hs, hs, sideW_colLin, sideW_colLin, opCorr_rotOp U V hU, opCorr_rotOp U V hU]
  simp only [sideW, List.map_cons, List.map_nil, total_cons, total_nil, add_zero, opCorr_rotOp U V hU,
    right_distrib]
  ac_rfl

theorem horner_mul_left (l a b c g : R) :
    mul l (add a (mul g (add b (mul g c)))) = add (mul l a) (mul g (add (mul l b) (mul g (mul l c)))) := by
  simp only [left_distrib]
  ac_rfl

theorem horner_mul_right (a b c g s : R) :
    mul (add a (mul g (add b (mul g c)))) s = add (mul a s) (mul g (add (mul b s) (mul g (mul c s)))) := by
  rw [mul_comm, horner_mul_left, mul_comm s a, mul_comm s b, mul_comm s c]

theorem total_horner {α : Type} (l : List α) (p q r : α → R) (g : R) :
    total (l.map fun x => add (p x) (mul g (add (q x) (mul g (r x))))) =
      add (total (l.map p)) (mul g (add (total (l.map q)) (mul g (total (l.map r))))) := by
  rw [total_map_add, total_map_mul_left, total_map_add, total_map_mul_left]

/-- **The evaluator's stencil**, grouped by the lane read, over `Zku1.piTable`. -/
def lanesW (U V uL vL : List R) (g : R) : R :=
  total (Zku1.piTable.map fun t =>
    mul (add (tab uL (prev 1 t.1)) (mul g (add (tab uL (prev 2 t.1)) (mul g (tab uL t.1)))))
      (laneTerm U V vL t.2.1 t.2.2))

/-- **`lanesW = krSame`**: grouping the chi gates' terms by the lane they read gives the closed
form's stencil. -/
theorem lanesW_closed (U V uL vL : List R) (hU : U.length = 6) (g : R) :
    lanesW U V uL vL g = krSame U V uL vL g := by
  have side : ∀ d, sideW U V vL (bLin 0 d).terms = laneTerm U V vL (piSrc d) (rhoOff (piSrc d)) :=
    sideW_bLin U V vL hU
  let S := fun d => laneTerm U V vL (piSrc d) (rhoOff (piSrc d))
  have hA : total ((List.range 25).map fun j => mul (tab uL j) (sideW U V vL (krA j))) =
      total ((List.range 25).map fun d => mul (tab uL (prev 1 d)) (S d)) := by
    rw [total_map_congr (g := fun j => mul (tab uL j) (S (nextA j))) fun j _ => by
      rw [krA, side]; rfl]
    exact total_reindex nextA (prev 1) nextA_perm prev_nextA (fun j d => mul (tab uL j) (S d))
  have hB : total ((List.range 25).map fun j => mul (tab uL j) (sideW U V vL (krB j))) =
      total ((List.range 25).map fun d => mul (tab uL (prev 2 d)) (S d)) := by
    rw [total_map_congr (g := fun j => mul (tab uL j) (S (nextB j))) fun j _ => by
      rw [krB, side]; rfl]
    exact total_reindex nextB (prev 2) nextB_perm prev_nextB (fun j d => mul (tab uL j) (S d))
  have hC : total ((List.range 25).map fun j => mul (tab uL j) (sideW U V vL (krC j))) =
      total ((List.range 25).map fun d => mul (tab uL d) (S d)) :=
    total_map_congr fun j _ => by rw [krC, side]
  unfold krSame lanesW
  rw [piTable_eq, List.map_map]
  simp only [Function.comp_def]
  rw [total_map_congr (g := fun d => add (mul (tab uL (prev 1 d)) (S d)) (mul g (add
      (mul (tab uL (prev 2 d)) (S d)) (mul g (mul (tab uL d) (S d)))))) fun d _ =>
    horner_mul_right _ _ _ _ _]
  rw [total_map_congr (f := fun j => mul (tab uL j) (add (sideW U V vL (krA j)) (mul g
      (add (sideW U V vL (krB j)) (mul g (sideW U V vL (krC j)))))))
    (g := fun j => add (mul (tab uL j) (sideW U V vL (krA j))) (mul g (add
      (mul (tab uL j) (sideW U V vL (krB j))) (mul g (mul (tab uL j) (sideW U V vL (krC j))))))) fun j _ =>
    horner_mul_left _ _ _ _ _]
  rw [total_horner, total_horner, hA, hB, hC]

#assert_std_axioms opCorr_rotOp sideW_bLin lanesW_closed

end Ring

end Dreggference.Evm.P3RoundLanes

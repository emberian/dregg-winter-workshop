import Dsig.Verifier.IntMulCRootRun

/-! # The compiled receiver's column phase runs `colRed`

The receiver's second phase (`IntMulC.receive` from the first batch's end to the Frobenius
step's final check) as a function of the token `t3` the first batch leaves: `cT4` … `cT12` are
its tokens (the sent columns, the claims `A_g`, `γ`, `Q`, the public twisted sum, the Frobenius
rounds, `r2`, the sent `Âbar_k` and `B_k`, the twist tables and the weights `W_c(r2)`) and
`colFn` its last, after the check `c' = Σ_c W_c(r2) + Σ_k B_k (Âbar_k + 1)`.

* `sb0_eq`, `leafPt_eq`, `leafY_eq`: the first batch's positions in `t3` (`lpN`, `lyN`).
* `cT4_eq`: the sent columns `ŝ` (`msg3`); `cT5_eq`: per group its fold `foldG` and its claim
  `A_g` (`aBlock`); `cT6_eq`, `cT6_len`: `γ`; `cT7_eq`: `Q`.
* In progress: `cT8` to `cT12` (the public twisted sum, the rounds, `r2`, the sent values, the
  weights), then `col_runs`: `colFn` runs `Plan.colPhase` from `encBT` at `D0`.
-/

namespace Dsig.Verifier.IntMulCColRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun
open Dsig.BinField (sqIter)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

local infixl:65 " ⊞ " => IntMulC.Ops.add
local infixl:65 " ⊟ " => IntMulC.Ops.sub
local infixl:70 " ⊠ " => IntMulC.Ops.mul

/-! ## The phase's tokens, as `receive` writes them -/

section Defs

variable (env)

/-- Where the first batch's state starts in `t3`. -/
noncomputable def sb0 (t3 : Tok env) : UInt64 :=
  IntMulC.Ops.len (H := Model env) t3 -
    IntMulC.stateSize (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env)) (IntMulC.dMax (Model env) false)
      (IntMulC.dMax (Model env) false)

noncomputable def cT4 (t3 : Tok env) : Tok env := IntMulC.Ops.recv (H := Model env) t3 3 (IntMulC.lbTot (Model env))

noncomputable def cT5 (t3 : Tok env) : Tok env :=
  IntMulC.loop (IntMulC.gOf (Model env)) (fun (t' : Tok env) g =>
    let o := IntMulC.grp (Model env) g
    let t'' := IntMulC.colFold (H := Model env) t'
      (IntMulC.leafPt (sb0 env t3) (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env)) (IntMulC.dMax (Model env) false) (2 * g)
        + IntMulC.nOf (Model env))
      (IntMulC.kbG (Model env) o) (IntMulC.Ops.len (H := Model env) t3 + IntMulC.cOff (Model env) g) (IntMulC.lbG (Model env) o)
    IntMulC.Ops.push t'' (((IntMulC.Ops.get t''
      (IntMulC.leafY (sb0 env t3) (IntMulC.nOf (Model env)) (IntMulC.dMax (Model env) false) (2 * g)) : Model env)
        ⊞ IntMulC.one) ⊞ IntMulC.top t'')) 0 (cT4 env t3)

noncomputable def cT6 (t3 : Tok env) : Tok env :=
  IntMulC.loop (IntMulC.depth (IntMulC.lbTot (Model env))) (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t')
    0 (cT5 env t3)

noncomputable def cT7 (t3 : Tok env) : Tok env := IntMulC.Ops.recv (H := Model env) (cT6 env t3) 4 1

noncomputable def cT8 (t3 : Tok env) : Tok env :=
  IntMulC.twistPublic (H := Model env) (cT7 env t3) (IntMulC.Ops.len (H := Model env) (cT5 env t3))
    (IntMulC.depth (IntMulC.lbTot (Model env))) (IntMulC.Ops.len (H := Model env) t3)

noncomputable def cT9 (t3 : Tok env) : Tok env :=
  IntMulC.cubicRounds (H := Model env) (cT8 env t3)
    ((IntMulC.top (cT8 env t3) : Model env) ⊞ IntMulC.Ops.get (cT8 env t3) (IntMulC.Ops.len (H := Model env) (cT6 env t3)))
    (IntMulC.nOf (Model env)) 6

noncomputable def cT10 (t3 : Tok env) : Tok env :=
  IntMulC.pointOf (H := Model env) (cT9 env t3) (IntMulC.Ops.len (H := Model env) (cT8 env t3)) 5 (IntMulC.nOf (Model env))

noncomputable def cT11 (t3 : Tok env) : Tok env :=
  IntMulC.Ops.recv (H := Model env) (cT10 env t3) 5 (2 * IntMulC.kTot (Model env))

noncomputable def cT12 (t3 : Tok env) : Tok env :=
  IntMulC.wAll (H := Model env) (cT11 env t3) (sb0 env t3) (IntMulC.nOf (Model env)) (IntMulC.dMax (Model env) false)
    (IntMulC.Ops.len (H := Model env) (cT5 env t3)) (IntMulC.depth (IntMulC.lbTot (Model env)))
    (IntMulC.Ops.len (H := Model env) (cT9 env t3))

/-- The receiver's column phase: its tokens, then the Frobenius step's final check. -/
noncomputable def colFn (t3 : Tok env) : Tok env :=
  let t12 := cT12 env t3
  let fiB := IntMulC.Ops.len (H := Model env) (cT10 env t3)
  let kN := IntMulC.kTot (Model env)
  let wcB := IntMulC.twistPos (H := Model env) (IntMulC.Ops.len (H := Model env) (cT11 env t3)) (IntMulC.nOf (Model env))
    (IntMulC.gOf (Model env))
  let wSum : Model env := IntMulC.sum (IntMulC.lbTot (Model env)) fun c => IntMulC.Ops.get t12 (wcB + c)
  let abSum : Model env := IntMulC.sum kN fun k =>
    IntMulC.Ops.get t12 (fiB + kN + k) ⊠ (IntMulC.Ops.get t12 (fiB + k) ⊞ IntMulC.one)
  IntMulC.Ops.assertZero t12
    ((IntMulC.Ops.get t12 (IntMulC.Ops.len (H := Model env) (cT9 env t3) - 1) : Model env) ⊟ (wSum ⊞ abSum))

/-- The first batch's state size at its depth. -/
def SS : Nat :=
  ((decode env.w).n + (decode env.w).D0) + 2 * (decode env.w).G + 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0)

end Defs

/-! ## The tokens at the model -/

theorem lit2 : (2 : UInt64) = UInt64.ofNat 2 := rfl

section Tokens

variable (hW : WordsOk env.w) (t3 : Tok env)
include hW

theorem sb0_eq (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    sb0 env t3 = UInt64.ofNat (t3.s.length - SS env) := by
  unfold sb0 IntMulC.stateSize SS
  rw [len_def, nOf_eq (env := env), gOf_eq (env := env), dMax_false hW, lit2]
  simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
  exact (UInt64.ofNat_sub h).symm

/-- The sent columns `ŝ`. -/
def msg3 (t3 : Tok env) : List F := env.P (env.ch.take t3.d) 3

omit hW in
theorem cT4_len_of (h : IntMulC.lbTot (Model env) = UInt64.ofNat (decode env.w).LB) (hLB : (decode env.w).LB < 2 ^ 64) :
    cT4 env t3 = St.mk (t3.s ++ (List.range (decode env.w).LB).map (fun c => (msg3 t3).getD c zero)) t3.d t3.ok := by
  unfold cT4; rw [h, recv_def, u_ofNat hLB]; rfl

theorem cT4_eq : cT4 env t3 = St.mk (t3.s ++ (List.range (decode env.w).LB).map (fun c => (msg3 t3).getD c zero)) t3.d t3.ok :=
  cT4_len_of t3 (lbTot_eq hW) (by have := LB_le hW; omega)

end Tokens

/-! ## The claims `A_g` -/

section Fold

variable (env)

/-- Group `g`'s part of its mask claim, `Σ_i eq(ρ_g, i) (ŝ_(cOff g + i) + 1)`, `ρ_g` read from
`t3` at `rb`. -/
def foldG (t3 : Tok env) (rb : Nat) (g : Nat) : F :=
  sumTo (fun i => mul (eqTab (vec t3.s rb ((decode env.w).grp g).kb) i)
    (add ((msg3 t3).getD ((decode env.w).cOff g + i) zero) one)) ((decode env.w).LBg g)

/-- Where tree `k`'s leaf point and claim sit in the first batch's final state. -/
def lpN (t3 : Tok env) (k : Nat) : Nat :=
  t3.s.length - SS env + ((decode env.w).n + (decode env.w).D0) + 2 * (decode env.w).G
    + k * ((decode env.w).n + (decode env.w).D0)
def lyN (t3 : Tok env) (k : Nat) : Nat := t3.s.length - SS env + ((decode env.w).n + (decode env.w).D0) + k

/-- The two entries the loop of claims `A_g` pushes for group `g`. -/
def aBlock (t3 : Tok env) (g : Nat) : List F :=
  [foldG env t3 (lpN env t3 (2 * g) + (decode env.w).n) g,
   add (add (t3.s.getD (lyN env t3 (2 * g)) zero) one) (foldG env t3 (lpN env t3 (2 * g) + (decode env.w).n) g)]

end Fold

section Tokens5

variable (hW : WordsOk env.w) (t3 : Tok env)
include hW

theorem leafPt_eq (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) (k : Nat) :
    IntMulC.leafPt (sb0 env t3) (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env)) (IntMulC.dMax (Model env) false)
      (UInt64.ofNat k) = UInt64.ofNat (lpN env t3 k) := by
  unfold IntMulC.leafPt lpN
  rw [sb0_eq hW t3 h hL, nOf_eq (env := env), gOf_eq (env := env), dMax_false hW, lit2]
  simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]

theorem leafY_eq (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) (k : Nat) :
    IntMulC.leafY (sb0 env t3) (IntMulC.nOf (Model env)) (IntMulC.dMax (Model env) false) (UInt64.ofNat k)
      = UInt64.ofNat (lyN env t3 k) := by
  unfold IntMulC.leafY lyN
  rw [sb0_eq hW t3 h hL, nOf_eq (env := env), dMax_false hW]
  simp only [← UInt64.ofNat_add]

/-- **The loop of claims `A_g`** pushes, per group, its fold and its claim. -/
theorem cT5_eq (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    cT5 env t3 = St.mk ((cT4 env t3).s ++ (List.range (decode env.w).G).flatMap (aBlock env t3)) t3.d t3.ok := by
  have hG := G_lt hW
  have hn := n_le hW
  have hD := D0_le hW
  have hLB := LB_le hW
  have hW' : SS env ≤ t3.s.length := h
  unfold SS at hW'
  have h4 := cT4_eq hW t3
  unfold cT5
  rw [gOf_eq (env := env)]
  refine (loop_blocks (env := env) _ _ _ (aBlock env t3) ?_).trans (by rw [u_ofNat (by omega), h4])
  intro k hk
  rw [u_ofNat (by omega)] at hk
  have hkb : ((decode env.w).grp k).kb ≤ (decode env.w).D0 := by
    have := le_maxDepth (decode env.w).d0 (2 * (decode env.w).G) (2 * k) (by omega)
    unfold Plan.d0 at this; simp only [show 2 * k % 2 = 0 by omega, ite_true, show 2 * k / 2 = k by omega] at this
    exact this
  have hcl : (decode env.w).cOff k + (decode env.w).LBg k ≤ (decode env.w).LB :=
    blockOff_mono (decode env.w).LBg (show k + 1 ≤ (decode env.w).G by omega)
  generalize hNW : (decode env.w).n + (decode env.w).D0 = NW at hW'
  have hm : 2 * k * NW + NW ≤ 2 * (decode env.w).G * NW := by
    have := Nat.mul_le_mul_right NW (show 2 * k + 1 ≤ 2 * (decode env.w).G by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
  simp only []
  rw [← gOf_eq (env := env), show (2 : UInt64) * UInt64.ofNat k = UInt64.ofNat (2 * k) by rw [UInt64.ofNat_mul]; rfl,
    leafPt_eq hW t3 h hL, leafY_eq hW t3 h hL, nOf_eq (env := env),
    ← UInt64.ofNat_add, kbG_eq hW k hk, lbG_eq hW k hk, cOff_eq hW k (by omega), len_def, ← UInt64.ofNat_add]
  have hLBk := LB_g_le hW k hk
  have hlp : lpN env t3 (2 * k) + (decode env.w).n + ((decode env.w).grp k).kb ≤ t3.s.length := by
    unfold lpN SS; rw [hNW]; omega
  have hly : lyN env t3 (2 * k) < t3.s.length := by unfold lyN SS; rw [hNW]; omega
  rw [colFold_eq _ _ _ _ _ (by
    rw [u_ofNat (show t3.s.length + (decode env.w).cOff k < 2 ^ 64 by omega), u_ofNat (show ((decode env.w).grp k).LB < 2 ^ 64 by omega)]
    omega)]
  rw [u_ofNat (show lpN env t3 (2 * k) + (decode env.w).n < 2 ^ 64 by omega),
    u_ofNat (show ((decode env.w).grp k).kb < 2 ^ 64 by omega),
    u_ofNat (show t3.s.length + (decode env.w).cOff k < 2 ^ 64 by omega), u_ofNat (show ((decode env.w).grp k).LB < 2 ^ 64 by omega)]
  rw [h4]
  simp only []
  generalize hX : List.flatMap (aBlock env t3) (List.range k) = X
  generalize hM : (List.range (decode env.w).LB).map (fun c => (msg3 t3).getD c zero) = M
  have hMl : M.length = (decode env.w).LB := by rw [← hM]; simp
  have hv : vec (t3.s ++ M ++ X) (lpN env t3 (2 * k) + (decode env.w).n) ((decode env.w).grp k).kb
      = vec t3.s (lpN env t3 (2 * k) + (decode env.w).n) ((decode env.w).grp k).kb := by
    rw [List.append_assoc, vec_left _ _ _ _ hlp]
  have hsv : ∀ i, i < ((decode env.w).grp k).LB →
      (t3.s ++ M ++ X).getD (t3.s.length + (decode env.w).cOff k + i) zero = (msg3 t3).getD ((decode env.w).cOff k + i) zero := by
    intro i hi
    have hi' : (decode env.w).cOff k + i < (decode env.w).LB := by
      have : (decode env.w).LBg k = ((decode env.w).grp k).LB := rfl; omega
    rw [getD_left _ _ _ (by simp [hMl]; omega), Nat.add_assoc, getD_mid, ← hM, IntMulCSound.getD_range_map _ _ _ hi']
  have hF : sumTo (fun i => mul (eqTab (vec (t3.s ++ M ++ X) (lpN env t3 (2 * k) + (decode env.w).n)
      ((decode env.w).grp k).kb) i) (add ((t3.s ++ M ++ X).getD (t3.s.length + (decode env.w).cOff k + i) zero) one))
      ((decode env.w).grp k).LB = foldG env t3 (lpN env t3 (2 * k) + (decode env.w).n) k := by
    unfold foldG
    rw [hv]
    exact sumTo_congr _ fun i hi => by rw [hsv i hi]
  rw [hF]
  have hlen : (t3.s ++ M ++ X ++ [foldG env t3 (lpN env t3 (2 * k) + (decode env.w).n) k]).length < 2 ^ 64 := by
    rw [← hX]; simp only [List.length_append, hMl, List.length_singleton]
    rw [flatMap_length (aBlock env t3) 2 (fun _ => rfl)]; omega
  simp only [push_def, get_def, IntMulC.top, len_def]
  rw [u_ofNat (show lyN env t3 (2 * k) < 2 ^ 64 by omega),
    getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by omega)]
  have htop : (t3.s ++ M ++ X ++ [foldG env t3 (lpN env t3 (2 * k) + (decode env.w).n) k]).getD
      (UInt64.ofNat (t3.s ++ M ++ X ++ [foldG env t3 (lpN env t3 (2 * k) + (decode env.w).n) k]).length - 1).toNat zero
      = foldG env t3 (lpN env t3 (2 * k) + (decode env.w).n) k := by
    rw [u_sub (by rw [u_ofNat hlen]; simp; omega), u_ofNat hlen, List.length_append, List.length_singleton,
      show (1 : UInt64).toNat = 1 from rfl, Nat.add_sub_cancel]
    exact getD_concat _ _ _ rfl
  rw [htop, ← hX, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp only [aBlock, List.append_assoc, List.cons_append, List.nil_append]
  rfl

end Tokens5

section Tokens67

variable (hW : WordsOk env.w) (t3 : Tok env)
include hW

theorem cT6_len : (cT6 env t3).s.length = (cT5 env t3).s.length + (decode env.w).kb := by
  unfold cT6; rw [kb_eq hW]; exact draws_len _ _ (by have := kb_le' hW; omega)

theorem cT6_ok : (cT6 env t3).ok = (cT5 env t3).ok := by unfold cT6; exact draws_ok _ _

/-- **`γ`**: the `kb` challenges after the column phase's first `t.d`. -/
theorem cT6_eq (hN : (cT5 env t3).d + (decode env.w).kb ≤ env.ch.length) :
    cT6 env t3 = St.mk ((cT5 env t3).s ++ (env.ch.drop (cT5 env t3).d).take (decode env.w).kb)
      ((cT5 env t3).d + (decode env.w).kb) (cT5 env t3).ok := by
  unfold cT6; rw [kb_eq hW]; exact draws_eq _ _ (by have := kb_le' hW; omega) hN

omit hW in
/-- **`Q`**: the one value of message `4`. -/
theorem cT7_eq : cT7 env t3 = St.mk ((cT6 env t3).s ++ [(env.P (env.ch.take (cT6 env t3).d) 4).getD 0 zero])
    (cT6 env t3).d (cT6 env t3).ok := by
  unfold cT7; simp only [recv_def]; rfl

end Tokens67

end Dsig.Verifier.IntMulCColRun

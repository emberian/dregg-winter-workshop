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

theorem sb0_eq (h : SS env ≤ t3.s.length) :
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

theorem leafPt_eq (h : SS env ≤ t3.s.length) (k : Nat) :
    IntMulC.leafPt (sb0 env t3) (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env)) (IntMulC.dMax (Model env) false)
      (UInt64.ofNat k) = UInt64.ofNat (lpN env t3 k) := by
  unfold IntMulC.leafPt lpN
  rw [sb0_eq hW t3 h, nOf_eq (env := env), gOf_eq (env := env), dMax_false hW, lit2]
  simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]

theorem leafY_eq (h : SS env ≤ t3.s.length) (k : Nat) :
    IntMulC.leafY (sb0 env t3) (IntMulC.nOf (Model env)) (IntMulC.dMax (Model env) false) (UInt64.ofNat k)
      = UInt64.ofNat (lyN env t3 k) := by
  unfold IntMulC.leafY lyN
  rw [sb0_eq hW t3 h, nOf_eq (env := env), dMax_false hW]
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
    leafPt_eq hW t3 h, leafY_eq hW t3 h, nOf_eq (env := env),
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

omit hW in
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

/-! ## The public twisted sum -/

section Twist

variable (env)

/-- `γ`: the `kb` entries after the claims `A_g`. -/
noncomputable def gam (t3 : Tok env) : List F :=
  vec (cT6 env t3).s (cT5 env t3).s.length (decode env.w).kb

/-- Product `k` of group `g`'s part of the public twisted sum. -/
noncomputable def fsG (t3 : Tok env) (g k : Nat) : F :=
  sumTo (fun i => mul (eqTab (gam env t3) ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k + i))
    (sqIter ((msg3 t3).getD ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k + i) zero)
      (((decode env.w).grp g).lb k - 1 - i))) (((decode env.w).grp g).lb k)

/-- `Σ_{c < LB} eq(γ, c) ŝ_c^(2^j_c)`, `twistStep`'s sum. -/
noncomputable def twTot (t3 : Tok env) : F :=
  sumTo (fun c => mul (eqTab (gam env t3) c) (sqIter ((msg3 t3).getD c zero) ((decode env.w).jcol c)))
    (decode env.w).LB

end Twist

omit [LawfulIntegralDomain F] [DecidableEq F] in
/-- Column `cOff g + col_k + i`'s twist is `lb_k - 1 - i`. -/
theorem jcol_blocks (P : Plan) (g k i : Nat) (hg : g < P.G) (hk : k < (P.grp g).K) (hi : i < (P.grp g).lb k) :
    P.jcol (P.cOff g + (blockOff (P.grp g).lb k + i)) = (P.grp g).lb k - 1 - i := by
  unfold Plan.jcol Plan.colOf Plan.cOff
  have h1 : blockOff (P.grp g).lb k + i < P.LBg g := blockOff_lt _ hk hi
  rw [blockOf_off P.LBg P.G g _ hg h1]
  unfold Shape.jcol Shape.kcol Shape.icol
  rw [blockOf_off _ _ k i hk hi]

theorem twTot_blocks (t3 : Tok env) :
    twTot env t3 = sumTo (fun g => sumTo (fsG env t3 g) ((decode env.w).grp g).K) (decode env.w).G := by
  unfold twTot
  rw [show (decode env.w).LB = blockOff (decode env.w).LBg (decode env.w).G from rfl, sumTo_blocks]
  apply sumTo_congr
  intro g hg
  rw [show (decode env.w).LBg g = blockOff ((decode env.w).grp g).lb ((decode env.w).grp g).K from rfl, sumTo_blocks]
  apply sumTo_congr
  intro k hk
  apply sumTo_congr
  intro i hi
  rw [show (decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k + i
      = blockOff (decode env.w).LBg g + (blockOff ((decode env.w).grp g).lb k + i) by unfold Plan.cOff; omega,
    ← show (decode env.w).cOff g = blockOff (decode env.w).LBg g from rfl, jcol_blocks _ g k i hg hk hi]

/-- `f (… (f a 0) …) (n - 1)` satisfies `I n` when each step keeps `I`. -/
theorem loop_pred {α : Type} (n : Nat) (f : α → UInt64 → α) (I : Nat → α → Prop) (hn : n < 2 ^ 64) (a : α)
    (h0 : I 0 a) (hs : ∀ j b, j < n → I j b → I (j + 1) (f b (UInt64.ofNat j))) :
    I n (IntMulC.loop (UInt64.ofNat n) f 0 a) := by
  rw [loop_eq, u_ofNat hn]
  suffices h : ∀ j, j ≤ n → I j ((List.range j).foldl (fun b k => f b (UInt64.ofNat k)) a) from h n (Nat.le_refl n)
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih => rw [List.range_succ, List.foldl_append]; exact hs j _ (by omega) (ih (by omega))

theorem getD_pre {l l' : List F} (h : l <+: l') {n : Nat} (hn : n < l.length) : l'.getD n zero = l.getD n zero := by
  obtain ⟨r, rfl⟩ := h; exact getD_left _ _ _ hn

theorem vec_pre {l l' : List F} (h : l <+: l') {b n : Nat} (hb : b + n ≤ l.length) : vec l' b n = vec l b n := by
  obtain ⟨r, rfl⟩ := h; exact vec_left _ _ _ _ hb

section Tokens8

variable (hW : WordsOk env.w) (t3 : Tok env)
include hW

theorem cT4_len : (cT4 env t3).s.length = t3.s.length + (decode env.w).LB := by
  rw [cT4_eq hW t3]; simp

theorem cT5_len (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    (cT5 env t3).s.length = t3.s.length + (decode env.w).LB + 2 * (decode env.w).G := by
  rw [cT5_eq hW t3 h hL]
  simp only [List.length_append, cT4_len hW t3, flatMap_length (aBlock env t3) 2 (fun _ => rfl)]
  omega

omit hW in
theorem cT7_len : (cT7 env t3).s.length = (cT6 env t3).s.length + 1 := by rw [cT7_eq]; simp

omit hW in
theorem cT7_d : (cT7 env t3).d = (cT6 env t3).d := by rw [cT7_eq]

omit hW in
theorem cT7_ok : (cT7 env t3).ok = (cT6 env t3).ok := by rw [cT7_eq]

/-- `t3`'s list is a prefix of the column phase's lists up to `Q`. -/
theorem pre47 (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    t3.s <+: (cT4 env t3).s ∧ (cT4 env t3).s <+: (cT5 env t3).s ∧ (cT5 env t3).s <+: (cT6 env t3).s ∧
      (cT6 env t3).s <+: (cT7 env t3).s := by
  refine ⟨by rw [cT4_eq hW t3]; exact List.prefix_append _ _, by rw [cT5_eq hW t3 h hL]; exact List.prefix_append _ _,
    ?_, by rw [cT7_eq]; exact List.prefix_append _ _⟩
  unfold cT6
  rw [kb_eq hW]
  exact loop_pred (decode env.w).kb _ (fun _ (t' : Tok env) => (cT5 env t3).s <+: t'.s)
    (by have := kb_le' hW; omega) _ (List.prefix_refl _)
    (fun j b _ hb => hb.trans (by rw [draw_def]; exact List.prefix_append _ _))

omit hW in
theorem off_lt (len : Nat → Nat) {K k i : Nat} (hk : k < K) (hi : i ≤ len k) : blockOff len k + i ≤ blockOff len K := by
  have h1 : blockOff len (k + 1) ≤ blockOff len K := blockOff_mono len hk
  have h1' : blockOff len k + len k ≤ blockOff len K := h1
  omega

/-- **The public twisted sum**: `twistPublic` pushes `1 + 2 K` entries, the last `twTot`. -/
theorem cT8_eq (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    (cT8 env t3).d = (cT7 env t3).d ∧ (cT8 env t3).ok = (cT7 env t3).ok ∧
      ∃ L, (cT8 env t3).s = (cT7 env t3).s ++ L ∧ L.length = 1 + 2 * (decode env.w).K ∧
        L.getD (2 * (decode env.w).K) zero = twTot env t3 := by
  obtain ⟨p4, p5, p6, p7⟩ := pre47 hW t3 h hL
  have hG := G_lt hW
  have hLB := LB_le hW
  have hK := K_le hW
  have hkb := kb_le' hW
  have l5 := cT5_len hW t3 h hL
  have l6 := cT6_len hW t3
  have l7 := cT7_len t3
  have l4 := cT4_len hW t3
  have hγ : ∀ (t : Tok env), (cT7 env t3).s <+: t.s →
      vec t.s (cT5 env t3).s.length (decode env.w).kb = gam env t3 := fun t ht => by
    unfold gam; rw [vec_pre (p7.trans ht) (by omega)]
  have hs : ∀ (t : Tok env), (cT7 env t3).s <+: t.s → ∀ c, c < (decode env.w).LB →
      t.s.getD (t3.s.length + c) zero = (msg3 t3).getD c zero := fun t ht c hc => by
    rw [getD_pre ((p5.trans (p6.trans p7)).trans ht) (by omega), cT4_eq hW t3, getD_mid,
      IntMulCSound.getD_range_map _ _ _ hc]
  let S := fun g => sumTo (fsG env t3 g) ((decode env.w).grp g).K
  let Ii : Nat → Nat → Tok env → Prop := fun g k t => t.d = (cT7 env t3).d ∧ t.ok = (cT7 env t3).ok ∧
    ∃ L, t.s = (cT7 env t3).s ++ L ∧ L.length = 1 + 2 * ((decode env.w).kOff g + k) ∧
      L.getD (2 * ((decode env.w).kOff g + k)) zero = add (sumTo S g) (sumTo (fsG env t3 g) k)
  suffices hI : Ii (decode env.w).G 0 (cT8 env t3) by
    obtain ⟨hd, hok, L, hs, hl, hv⟩ := hI
    refine ⟨hd, hok, L, hs, hl, ?_⟩
    rw [twTot_blocks]
    exact hv.trans (add_zero _)
  unfold cT8 IntMulC.twistPublic
  rw [gOf_eq (env := env)]
  refine loop_pred (decode env.w).G _ (fun g t => Ii g 0 t) (by omega) _
    ⟨rfl, rfl, [zero], by simp, rfl, (add_zero _).symm⟩ ?_
  intro j b hj hb
  rw [kOf_eq (env := env) j hj]
  have hKj := K_lt hW j hj
  have hconv : ∀ t, Ii j ((decode env.w).grp j).K t → Ii (j + 1) 0 t := by
    intro t hIj
    obtain ⟨hd, hok, L, hsL, hlen, hv⟩ := hIj
    refine ⟨hd, hok, L, hsL, ?_, ?_⟩
    · rw [hlen]; rfl
    · rw [show 2 * ((decode env.w).kOff (j + 1) + 0) = 2 * ((decode env.w).kOff j + ((decode env.w).grp j).K) from rfl, hv,
        show sumTo (fsG env t3 (j + 1)) 0 = zero from rfl, add_zero]
      rfl
  refine hconv _ (loop_pred ((decode env.w).grp j).K _ (fun k t => Ii j k t) (by omega) b hb (fun k b hk hb => ?_))
  · obtain ⟨hd, hok, L, hsL, hlen, hv⟩ := hb
    have hkK : (decode env.w).kOff j + k < (decode env.w).K := blockOff_lt (decode env.w).Kg hj hk
    have hlb := lb_bd hW j hj k hk
    have hc0 : (decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k + ((decode env.w).grp j).lb k
        ≤ (decode env.w).LB := by
      have := off_lt ((decode env.w).grp j).lb hk (Nat.le_refl _)
      have := off_lt (decode env.w).LBg hj (Nat.le_refl _)
      unfold Plan.cOff Plan.LB
      have e : (decode env.w).LBg j = blockOff ((decode env.w).grp j).lb ((decode env.w).grp j).K := rfl
      omega
    have hbl : b.s.length = (cT7 env t3).s.length + 1 + 2 * ((decode env.w).kOff j + k) := by
      rw [hsL, List.length_append, hlen]; omega
    have hpre : (cT7 env t3).s <+: b.s := by rw [hsL]; exact List.prefix_append _ _
    simp only []
    rw [colOf_eq hW j hj k (Nat.le_of_lt hk), lbOf_eq (env := env) j hj k hk, len_def, len_def, kb_eq hW,
      frobSum_eq _ _ _ _ _ _ (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega), u_ofNat (by omega)]; omega)]
    rw [u_ofNat (show (cT5 env t3).s.length < 2 ^ 64 by omega), u_ofNat (show (decode env.w).kb < 2 ^ 64 by omega),
      u_ofNat (show (decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k < 2 ^ 64 by omega),
      u_ofNat (show t3.s.length < 2 ^ 64 by omega), u_ofNat (show ((decode env.w).grp j).lb k < 2 ^ 64 by omega),
      hγ b hpre]
    have hX : sumTo (fun i => mul (eqTab (gam env t3) ((decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k + i))
        (sqIter (b.s.getD (t3.s.length + ((decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k) + i) zero)
          (((decode env.w).grp j).lb k - 1 - i))) (((decode env.w).grp j).lb k) = fsG env t3 j k := by
      unfold fsG
      apply sumTo_congr
      intro i hi
      rw [show t3.s.length + ((decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k) + i
          = t3.s.length + ((decode env.w).cOff j + blockOff ((decode env.w).grp j).lb k + i) by omega,
        hs b hpre _ (by omega)]
    rw [hX]
    have htop : (IntMulC.top (H := Model env) b : F) = add (sumTo S j) (sumTo (fsG env t3 j) k) := by
      simp only [IntMulC.top, get_def, len_def]
      rw [u_sub (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega), show (1 : UInt64).toNat = 1 from rfl,
        hsL, show ((cT7 env t3).s ++ L).length - 1 = (cT7 env t3).s.length + 2 * ((decode env.w).kOff j + k) by
          rw [List.length_append, hlen]; omega, getD_mid, hv]
    simp only [push_def]
    rw [top_eq _ _ (by omega), htop]
    refine ⟨hd, hok, L ++ [fsG env t3 j k, add (add (sumTo S j) (sumTo (fsG env t3 j) k)) (fsG env t3 j k)],
      by rw [hsL]; simp, by simp [hlen]; omega, ?_⟩
    rw [show 2 * ((decode env.w).kOff j + (k + 1)) = L.length + 1 by rw [hlen]; omega,
      show L ++ [fsG env t3 j k, add (add (sumTo S j) (sumTo (fsG env t3 j) k)) (fsG env t3 j k)]
        = L ++ [fsG env t3 j k] ++ [add (add (sumTo S j) (sumTo (fsG env t3 j) k)) (fsG env t3 j k)] by simp,
      getD_concat _ _ _ (by simp), add_assoc]
    rfl

end Tokens8

/-! ## The Frobenius rounds, `r2` and the sent values -/

section Frob

variable (env)

/-- `Q`, the one value of message `4`. -/
noncomputable def qv (t3 : Tok env) : F := (env.P (env.ch.take (cT6 env t3).d) 4).getD 0 zero

/-- `r2`: the Frobenius sum-check's challenges. -/
noncomputable def r2v (t3 : Tok env) : List F := (env.ch.drop (cT8 env t3).d).take (decode env.w).n

/-- Message `5`: the sent `Âbar_k` and `B_k`. -/
noncomputable def msg5 (t3 : Tok env) : List F := env.P (env.ch.take ((cT8 env t3).d + (decode env.w).n)) 5

/-- The Frobenius sum-check's rounds as `roundsSt` pushes them. -/
noncomputable def frobQ (t3 : Tok env) : List F → List F := fun p => stratAt env (cT8 env t3).d p 6

end Frob

section Tokens9

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
include hW h hL

theorem cT8_len : (cT8 env t3).s.length = (cT7 env t3).s.length + 1 + 2 * (decode env.w).K := by
  obtain ⟨_, _, L, hs, hl, _⟩ := cT8_eq hW t3 h hL
  rw [hs, List.length_append, hl]; omega

theorem len7_bd : (cT7 env t3).s.length < 2 ^ 41 := by
  have := LB_le hW; have := G_lt hW; have := kb_le' hW
  rw [cT7_len, cT6_len hW, cT5_len hW t3 h hL]; omega

theorem cT8_top : (IntMulC.top (H := Model env) (cT8 env t3) : F) = twTot env t3 := by
  obtain ⟨_, _, L, hs, hl, hv⟩ := cT8_eq hW t3 h hL
  have := len7_bd hW t3 h hL; have := K_le hW
  simp only [IntMulC.top, get_def, len_def]
  rw [u_sub (by rw [u_ofNat (by rw [hs]; simp; omega)]; simp; rw [hs]; simp; omega),
    u_ofNat (by rw [hs]; simp; omega), show (1 : UInt64).toNat = 1 from rfl, hs,
    show ((cT7 env t3).s ++ L).length - 1 = (cT7 env t3).s.length + 2 * (decode env.w).K by
      rw [List.length_append, hl]; omega, getD_mid, hv]

theorem cT8_q : (IntMulC.Ops.get (H := Model env) (cT8 env t3) (IntMulC.Ops.len (H := Model env) (cT6 env t3)) : F) = qv env t3 := by
  obtain ⟨_, _, L, hs, _, _⟩ := cT8_eq hW t3 h hL
  have := len7_bd hW t3 h hL
  rw [get_def, len_def, u_ofNat (by rw [cT7_len] at this; omega), hs,
    getD_left _ _ _ (by rw [cT7_len]; omega), cT7_eq, getD_concat _ _ _ rfl]
  rfl

theorem cT8_d : (cT8 env t3).d = (cT6 env t3).d := by
  rw [(cT8_eq hW t3 h hL).1, cT7_d]

theorem cT8_ok : (cT8 env t3).ok = (cT6 env t3).ok := by
  rw [(cT8_eq hW t3 h hL).2.1, cT7_ok]

/-- **The Frobenius rounds**: a compiled cubic sum-check of `n` rounds of message `6` from
`twTot + Q`. -/
theorem cT9_eq (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    cT9 env t3 = roundsSt (cT8 env t3) (add (twTot env t3) (qv env t3)) 3 (decode env.w).n 6 (decode env.w).n := by
  have := len7_bd hW t3 h hL; have := K_le hW; have := n_le hW
  unfold cT9
  rw [add_def, cT8_top hW t3 h hL, cT8_q hW t3 h hL, nOf_eq (env := env)]
  exact cubicRounds_eq _ _ _ _ hN (by rw [cT8_len hW t3 h hL]; omega)

omit hW h hL in
theorem r2v_length (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    (r2v env t3).length = (decode env.w).n := by
  unfold r2v; simp; omega

theorem cT9_s (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    (cT9 env t3).s = (cT8 env t3).s ++ add (twTot env t3) (qv env t3) ::
      rBlock (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3) := by
  rw [cT9_eq hW t3 h hL hN]
  simp only [roundsSt, List.take_take, Nat.min_self]
  rfl

theorem cT9_len (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    (cT9 env t3).s.length = (cT8 env t3).s.length + 1 + 5 * (decode env.w).n := by
  rw [cT9_s hW t3 h hL hN]
  simp only [List.length_append, List.length_cons, rBlock_length, r2v_length (env := env) t3 hN]
  omega

/-- The Frobenius sum-check's last claim, where `cT9` leaves it. -/
theorem cT9_claim (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    (cT9 env t3).s.getD ((cT8 env t3).s.length + 5 * (decode env.w).n) zero
      = scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3) := by
  rw [cT9_s hW t3 h hL hN, getD_mid, ← rBlock_claim, r2v_length (env := env) t3 hN]

/-- **`r2`**: `pointOf` reads the Frobenius rounds' challenges. -/
theorem cT10_eq (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    cT10 env t3 = St.mk ((cT9 env t3).s ++ r2v env t3) (cT9 env t3).d (cT9 env t3).ok := by
  have := len7_bd hW t3 h hL; have := K_le hW; have := n_le hW
  have hl := cT8_len hW t3 h hL
  have hr := r2v_length (env := env) t3 hN
  unfold cT10
  rw [len_def, nOf_eq (env := env), show (5 : UInt64) = UInt64.ofNat (3 + 2) from rfl, ← hr]
  exact pointOf_rounds _ (cT8 env t3).s [] (frobQ env t3) 3 [] _ _ (by rw [cT9_s hW t3 h hL hN, List.append_nil])
    (by rw [cT9_len hW t3 h hL hN, hr]; omega)

/-- **The sent `Âbar_k` and `B_k`**: the `2 K` entries of message `5`. -/
theorem cT11_eq (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    cT11 env t3 = St.mk ((cT10 env t3).s ++ (List.range (2 * (decode env.w).K)).map fun i => (msg5 env t3).getD i zero)
      ((cT8 env t3).d + (decode env.w).n) (cT8 env t3).ok := by
  have := K_le hW
  have h10 := cT10_eq hW t3 h hL hN
  have h9 := cT9_eq hW t3 h hL hN
  unfold cT11
  rw [kTot_eq hW, show (2 : UInt64) * UInt64.ofNat (decode env.w).K = UInt64.ofNat (2 * (decode env.w).K) by
    rw [UInt64.ofNat_mul]; rfl, recv_def, u_ofNat (by omega)]
  have hd : (cT10 env t3).d = (cT8 env t3).d + (decode env.w).n := by rw [h10, h9]; rfl
  have hok : (cT10 env t3).ok = (cT8 env t3).ok := by rw [h10, h9]; rfl
  simp only [hd, hok]
  rfl

end Tokens9

/-! ## The weights `W_c(r2)` -/

section W

variable (env)

/-- Group `g`'s `r1`: the row coordinates of its variable-base leaf point in `t3`. -/
def r1G (t3 : Tok env) (g : Nat) : List F := vec t3.s (lpN env t3 (2 * g)) (decode env.w).n

/-- The twists group `g`'s table covers: its largest `lb`. -/
def jG (g : Nat) : Nat := maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K

/-- Group `g`'s twist table. -/
noncomputable def twG (t3 : Tok env) (g : Nat) : List F :=
  (List.range (jG env g)).flatMap (twBlock (r1G env t3 g) (r2v env t3))

/-- Where the twist tables end, past their start. -/
def twLen (g : Nat) : Nat := blockOff (fun g' => jG env g' * ((decode env.w).n + 1)) g

/-- `W_c(r2) = eq(γ, c) eq(r1_(g(c))^(2^j_c), r2)`. -/
noncomputable def wcol (t3 : Tok env) (c : Nat) : F :=
  mul (eqTab (gam env t3) c)
    (eqPoints ((r1G env t3 ((decode env.w).colOf c).1).map fun x => sqIter x ((decode env.w).jcol c)) (r2v env t3))

end W

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem colOf_blocks (P : Plan) (g k i : Nat) (hg : g < P.G) (hk : k < (P.grp g).K) (hi : i < (P.grp g).lb k) :
    P.colOf (P.cOff g + (blockOff (P.grp g).lb k + i)) = (g, blockOff (P.grp g).lb k + i) := by
  unfold Plan.colOf Plan.cOff
  exact blockOf_off P.LBg P.G g _ hg (blockOff_lt _ hk hi)

omit [DecidableEq F] in
theorem flatMap_blocks (len : Nat → Nat) (f : Nat → F) : ∀ K,
    (List.range K).flatMap (fun k => (List.range (len k)).map (fun i => f (blockOff len k + i)))
      = (List.range (blockOff len K)).map f
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_blocks len f K, List.flatMap_singleton,
      show blockOff len (K + 1) = blockOff len K + len K from rfl, List.range_add, List.map_append, List.map_map]
    rfl

omit [DecidableEq F] in
theorem flatMap_prefix (B : Nat → List F) {a b : Nat} (h : a ≤ b) :
    (List.range a).flatMap B <+: (List.range b).flatMap B := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]; exact List.prefix_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · rw [List.range_succ, List.flatMap_append]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · rw [h']; exact List.prefix_refl _

section Tokens12

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length)
include hW h hL hN

theorem pre11 : t3.s <+: (cT11 env t3).s ∧ (cT6 env t3).s <+: (cT11 env t3).s ∧ (cT10 env t3).s <+: (cT11 env t3).s := by
  obtain ⟨p4, p5, p6, p7⟩ := pre47 hW t3 h hL
  have p8 : (cT7 env t3).s <+: (cT8 env t3).s := by
    obtain ⟨_, _, L, hs, _⟩ := cT8_eq hW t3 h hL; rw [hs]; exact List.prefix_append _ _
  have p9 : (cT8 env t3).s <+: (cT9 env t3).s := by rw [cT9_s hW t3 h hL hN]; exact List.prefix_append _ _
  have p10 : (cT9 env t3).s <+: (cT10 env t3).s := by rw [cT10_eq hW t3 h hL hN]; exact List.prefix_append _ _
  have p11 : (cT10 env t3).s <+: (cT11 env t3).s := by rw [cT11_eq hW t3 h hL hN]; exact List.prefix_append _ _
  exact ⟨p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans p11)))))),
    p7.trans (p8.trans (p9.trans (p10.trans p11))), p11⟩

theorem cT11_len : (cT11 env t3).s.length = (cT9 env t3).s.length + (decode env.w).n + 2 * (decode env.w).K := by
  rw [cT11_eq hW t3 h hL hN, cT10_eq hW t3 h hL hN]
  simp [r2v_length (env := env) t3 hN]; omega

theorem len11_bd : (cT11 env t3).s.length < 2 ^ 42 := by
  have := len7_bd hW t3 h hL; have := K_le hW; have := n_le hW
  rw [cT11_len hW t3 h hL hN, cT9_len hW t3 h hL hN, cT8_len hW t3 h hL]; omega

omit hW hL hN in
theorem lpN_bd (g : Nat) (hg : g < (decode env.w).G) :
    lpN env t3 (2 * g) + (decode env.w).n + ((decode env.w).grp g).kb ≤ t3.s.length := by
  have hkb : ((decode env.w).grp g).kb ≤ (decode env.w).D0 := by
    have := le_maxDepth (decode env.w).d0 (2 * (decode env.w).G) (2 * g) (by omega)
    unfold Plan.d0 at this; simp only [show 2 * g % 2 = 0 by omega, ite_true, show 2 * g / 2 = g by omega] at this
    exact this
  have hW' : SS env ≤ t3.s.length := h
  unfold SS at hW'
  unfold lpN SS
  generalize hNW : (decode env.w).n + (decode env.w).D0 = NW at hW' ⊢
  have hm : 2 * g * NW + NW ≤ 2 * (decode env.w).G * NW := by
    have := Nat.mul_le_mul_right NW (show 2 * g + 1 ≤ 2 * (decode env.w).G by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  omega

/-- What the receiver reads from any list past `r2`: `γ`, every group's `r1` and `r2`. -/
theorem reads11 (t : Tok env) (ht : (cT11 env t3).s <+: t.s) :
    vec t.s (cT5 env t3).s.length (decode env.w).kb = gam env t3 ∧
    (∀ g, g < (decode env.w).G → vec t.s (lpN env t3 (2 * g)) (decode env.w).n = r1G env t3 g) ∧
    vec t.s (cT9 env t3).s.length (decode env.w).n = r2v env t3 := by
  obtain ⟨q3, q6, q10⟩ := pre11 hW t3 h hL hN
  refine ⟨?_, fun g hg => ?_, ?_⟩
  · unfold gam; rw [vec_pre (q6.trans ht) (by rw [cT6_len hW]; omega)]
  · unfold r1G; rw [vec_pre (q3.trans ht) (by have := lpN_bd (env := env) t3 h g hg; omega)]
  · rw [vec_pre (q10.trans ht) (by rw [cT10_eq hW t3 h hL hN]; simp [r2v_length (env := env) t3 hN]),
      cT10_eq hW t3 h hL hN, ← Nat.add_zero (cT9 env t3).s.length, vec_mid, ← r2v_length (env := env) t3 hN, vec_self]

end Tokens12

omit [DecidableEq F] in
theorem flatMap_len (B : Nat → List F) : ∀ g, ((List.range g).flatMap B).length = blockOff (fun i => (B i).length) g
  | 0 => rfl
  | g + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_len B g, List.flatMap_singleton]; rfl

omit [DecidableEq F] in
theorem twG_length (t3 : Tok env) (g : Nat) : (twG env t3 g).length = jG env g * ((decode env.w).n + 1) := by
  unfold twG; rw [flatMap_length _ ((decode env.w).n + 1) (fun j => by rw [twBlock_length, r1G, vec_length])]

theorem jG_le (hW : WordsOk env.w) (g : Nat) (hg : g < (decode env.w).G) : jG env g ≤ 320 :=
  maxDepth_le _ _ _ fun k hk => (lb_bd hW g hg k hk).2

theorem twLen_le (hW : WordsOk env.w) (g : Nat) (hg : g ≤ (decode env.w).G) : twLen env g ≤ 320 * 41 * 2 ^ 10 := by
  have := blockOff_le (fun g' => jG env g' * ((decode env.w).n + 1)) (320 * 41) g fun i hi =>
    Nat.mul_le_mul (jG_le hW i (by omega)) (by have := n_le hW; omega)
  have := G_lt hW
  have := Nat.mul_le_mul_left (320 * 41) (show g ≤ 2 ^ 10 by omega)
  unfold twLen; omega

section Tokens12b

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length)
include hW h hL hN

/-- **The twist tables**: `wAll`'s first loop appends every group's. -/
theorem tw_loop : IntMulC.loop (IntMulC.gOf (Model env)) (fun (t' : Tok env) g =>
    IntMulC.twistTab (H := Model env) t' (IntMulC.leafPt (sb0 env t3) (IntMulC.nOf (Model env))
      (2 * IntMulC.gOf (Model env)) (IntMulC.dMax (Model env) false) (2 * g)) (IntMulC.Ops.len (H := Model env) (cT9 env t3))
      (IntMulC.nOf (Model env)) (IntMulC.lbMax (Model env) (IntMulC.grp (Model env) g))) 0 (cT11 env t3)
    = St.mk ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok := by
  have hG := G_lt hW; have hn := n_le hW; have h11 := len11_bd hW t3 h hL hN
  have hl11 := cT11_len hW t3 h hL hN
  rw [gOf_eq (env := env)]
  refine (loop_blocks _ _ _ (twG env t3) ?_).trans (by rw [u_ofNat (by omega)])
  intro k hk
  rw [u_ofNat (by omega)] at hk
  have hJ : maxDepth ((decode env.w).grp k).lb ((decode env.w).grp k).K ≤ 320 := jG_le hW k hk
  have hX : ((List.range k).flatMap (twG env t3)).length ≤ 320 * 41 * 2 ^ 10 := by
    rw [flatMap_len, show blockOff (fun i => (twG env t3 i).length) k = twLen env k from
      blockOff_congr _ _ _ fun i _ => twG_length t3 i]
    exact twLen_le hW k (by omega)
  have hlp := lpN_bd (env := env) t3 h k hk
  obtain ⟨_, hr1, hr2⟩ := reads11 hW t3 h hL hN
    (St.mk ((cT11 env t3).s ++ (List.range k).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok) (List.prefix_append _ _)
  have q3 := (pre11 hW t3 h hL hN).1
  have l3 : t3.s.length ≤ (cT11 env t3).s.length := q3.length_le
  rw [show (2 : UInt64) * UInt64.ofNat k = UInt64.ofNat (2 * k) by rw [UInt64.ofNat_mul]; rfl, ← gOf_eq (env := env),
    leafPt_eq hW t3 h, nOf_eq (env := env), lbMax_eq hW k hk, len_def]
  rw [twistTab_eq _ _ _ _ _ (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega)
    (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega)
    (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; have := Nat.mul_le_mul hJ (show (decode env.w).n + 1 ≤ 41 by omega); omega)]
  simp only [u_ofNat (show lpN env t3 (2 * k) < 2 ^ 64 by omega), u_ofNat (show (decode env.w).n < 2 ^ 64 by omega),
    u_ofNat (show (cT9 env t3).s.length < 2 ^ 64 by omega),
    u_ofNat (show maxDepth ((decode env.w).grp k).lb ((decode env.w).grp k).K < 2 ^ 64 by omega)]
  rw [hr1 k hk, hr2]
  simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rfl

omit h hL hN in
theorem twistPos_eq (g : Nat) (hg : g ≤ (decode env.w).G) :
    IntMulC.twistPos (H := Model env) (UInt64.ofNat (cT11 env t3).s.length) (IntMulC.nOf (Model env)) (UInt64.ofNat g)
      = UInt64.ofNat ((cT11 env t3).s.length + twLen env g) := by
  have hG := G_lt hW; have hn := n_le hW
  unfold IntMulC.twistPos
  rw [sumW_eq g _ (fun g' => jG env g' * ((decode env.w).n + 1)) (by omega) (fun i hi => by
    have hJi : maxDepth ((decode env.w).grp i).lb ((decode env.w).grp i).K ≤ 320 := jG_le hW i (by omega)
    have hm := Nat.mul_le_mul hJi (show (decode env.w).n + 1 ≤ 41 by omega)
    rw [lbMax_eq hW i (by omega), nOf_eq (env := env), show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add,
      ← UInt64.ofNat_mul, u_ofNat (by omega)]
    rfl), ← UInt64.ofNat_add]
  rfl

/-- **The weights**: `wAll`'s second loop appends `W_c(r2)` of every column, in column order. -/
theorem w_loop : IntMulC.loop (IntMulC.gOf (Model env)) (fun (t' : Tok env) g =>
    IntMulC.loop (IntMulC.kOf (Model env) (IntMulC.grp (Model env) g)) (fun (t'' : Tok env) k =>
      IntMulC.wCols (H := Model env) t'' (IntMulC.Ops.len (H := Model env) (cT5 env t3))
        (IntMulC.depth (IntMulC.lbTot (Model env)))
        (IntMulC.cOff (Model env) g + IntMulC.sumW k (fun k' => IntMulC.lbOf (Model env) (IntMulC.prodAt (IntMulC.grp (Model env) g) k')))
        (IntMulC.lbOf (Model env) (IntMulC.prodAt (IntMulC.grp (Model env) g) k))
        (IntMulC.twistPos (H := Model env) (IntMulC.Ops.len (H := Model env) (cT11 env t3)) (IntMulC.nOf (Model env)) g)
        (IntMulC.nOf (Model env))) 0 t') 0
      (St.mk ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok)
    = St.mk ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3) ++
        (List.range (decode env.w).LB).map (wcol env t3)) (cT11 env t3).d (cT11 env t3).ok := by
  have hG := G_lt hW; have hn := n_le hW; have h11 := len11_bd hW t3 h hL hN
  have hLB := LB_le hW; have hkb := kb_le' hW
  have hl5 : (cT5 env t3).s.length + (decode env.w).kb ≤ (cT11 env t3).s.length := by
    have := (pre11 hW t3 h hL hN).2.1.length_le; rw [cT6_len hW] at this; exact this
  have hl9 : (cT9 env t3).s.length + (decode env.w).n ≤ (cT11 env t3).s.length := by
    rw [cT11_len hW t3 h hL hN]; omega
  have l3 : t3.s.length ≤ (cT11 env t3).s.length := (pre11 hW t3 h hL hN).1.length_le
  have hTW := twLen_le hW _ (Nat.le_refl _)
  have hTWl : ((List.range (decode env.w).G).flatMap (twG env t3)).length = twLen env (decode env.w).G := by
    rw [flatMap_len]; exact blockOff_congr _ _ _ fun i _ => twG_length t3 i
  rw [gOf_eq (env := env)]
  refine (loop_blocks _ _ _ (fun g => (List.range ((decode env.w).LBg g)).map
    (fun i => wcol env t3 ((decode env.w).cOff g + i))) ?_).trans ?_
  · intro g hg
    rw [u_ofNat (by omega)] at hg
    rw [kOf_eq (env := env) g hg]
    have hKg := K_lt hW g hg
    have hJ : maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K ≤ 320 := jG_le hW g hg
    have hcl : (decode env.w).cOff g + (decode env.w).LBg g ≤ (decode env.w).LB := off_lt (decode env.w).LBg hg (Nat.le_refl _)
    have hpre1 : (cT11 env t3).s ++ (List.range (g + 1)).flatMap (twG env t3) <+:
        (cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3) :=
      (List.prefix_append_right_inj _).2 (flatMap_prefix _ (by omega))
    have hlt0 : ((List.range g).flatMap (twG env t3)).length = twLen env g := by
      rw [flatMap_len]; exact blockOff_congr _ _ _ fun i _ => twG_length t3 i
    have hTg := twLen_le hW g (by omega)
    have hlp := lpN_bd (env := env) t3 h g hg
    obtain ⟨_, hr1, hr2⟩ := reads11 hW t3 h hL hN
      (St.mk ((cT11 env t3).s ++ (List.range g).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok) (List.prefix_append _ _)
    refine (loop_blocks _ _ _ (fun k => (List.range (((decode env.w).grp g).lb k)).map
      (fun i => wcol env t3 ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i)))) ?_).trans ?_
    · intro k hk
      rw [u_ofNat (by omega)] at hk
      have hlb := lb_bd hW g hg k hk
      have hkl : blockOff ((decode env.w).grp g).lb k + ((decode env.w).grp g).lb k ≤ (decode env.w).LBg g :=
        off_lt _ hk (Nat.le_refl _)
      have hlbJ : ((decode env.w).grp g).lb k ≤ maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K :=
        le_maxDepth _ _ _ hk
      rw [cOff_eq hW g (by omega), sumW_eq k _ (((decode env.w).grp g).lb) (by omega) (fun i hi => by
          rw [lbOf_eq (env := env) g hg i (by omega), u_ofNat (by have := (lb_bd hW g hg i (by omega)).2; omega)]),
        ← UInt64.ofNat_add, lbOf_eq (env := env) g hg k hk, len_def, len_def, kb_eq hW, twistPos_eq hW t3 g (by omega),
        nOf_eq (env := env)]
      rw [show (cT11 env t3).s.length + twLen env g
          = (St.mk ((cT11 env t3).s ++ (List.range g).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok : St F).s.length by
        simp only [List.length_append, hlt0]]
      have htt := twistTab_eq (env := env) (St.mk ((cT11 env t3).s ++ (List.range g).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok : St F)
        (UInt64.ofNat (lpN env t3 (2 * g))) (UInt64.ofNat (cT9 env t3).s.length) (UInt64.ofNat (decode env.w).n)
        (UInt64.ofNat (maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K))
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]
            have := Nat.mul_le_mul hJ (show (decode env.w).n + 1 ≤ 41 by omega); omega)
      rw [wCols_twistTab (St.mk ((cT11 env t3).s ++ (List.range g).flatMap (twG env t3)) (cT11 env t3).d (cT11 env t3).ok) _
        (UInt64.ofNat (lpN env t3 (2 * g))) (UInt64.ofNat (cT9 env t3).s.length) (UInt64.ofNat (decode env.w).n)
        (UInt64.ofNat (maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K)) (UInt64.ofNat (cT5 env t3).s.length)
        (UInt64.ofNat (decode env.w).kb)
        (UInt64.ofNat ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k))
        (UInt64.ofNat (((decode env.w).grp g).lb k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_]
      · simp only [u_ofNat (show lpN env t3 (2 * g) < 2 ^ 64 by omega), u_ofNat (show (decode env.w).n < 2 ^ 64 by omega),
          u_ofNat (show (cT9 env t3).s.length < 2 ^ 64 by omega), u_ofNat (show (cT5 env t3).s.length < 2 ^ 64 by omega),
          u_ofNat (show (decode env.w).kb < 2 ^ 64 by omega),
          u_ofNat (show (decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k < 2 ^ 64 by omega),
          u_ofNat (show ((decode env.w).grp g).lb k < 2 ^ 64 by omega)]
        simp only [] at hr1 hr2
        rw [hr1 g hg, hr2, vec_pre (l := (cT6 env t3).s) (b := (cT5 env t3).s.length) (n := (decode env.w).kb)
          (by simp only [List.append_assoc]; exact (pre11 hW t3 h hL hN).2.1.trans (List.prefix_append _ _))
          (by rw [cT6_len hW]; exact Nat.le_refl _)]
        rw [show vec (cT6 env t3).s (cT5 env t3).s.length (decode env.w).kb = gam env t3 from rfl]
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, St.mk.injEq,
          List.append_cancel_left_eq, and_true]
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        unfold wcol
        rw [colOf_blocks _ g k i hg hk hi, jcol_blocks _ g k i hg hk hi, Nat.add_assoc]
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]
        have := Nat.mul_le_mul hJ (show (decode env.w).n + 1 ≤ 41 by omega); omega
      · rw [htt]
        simp only [u_ofNat (show lpN env t3 (2 * g) < 2 ^ 64 by omega), u_ofNat (show (decode env.w).n < 2 ^ 64 by omega),
          u_ofNat (show (cT9 env t3).s.length < 2 ^ 64 by omega),
          u_ofNat (show maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K < 2 ^ 64 by omega)]
        rw [hr1 g hg, hr2, List.append_assoc]
        refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
        refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
        refine List.IsPrefix.trans ?_ hpre1
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        exact List.prefix_refl _
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; exact hlbJ
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; simp only [List.length_append]; omega
      · rw [u_ofNat (by omega), u_ofNat (by omega)]; omega
    · rw [u_ofNat (by omega)]
      have hb : ((List.range ((decode env.w).grp g).K).flatMap fun k => (List.range (((decode env.w).grp g).lb k)).map
          (fun i => wcol env t3 ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i))))
          = (List.range ((decode env.w).LBg g)).map (fun i => wcol env t3 ((decode env.w).cOff g + i)) :=
        flatMap_blocks ((decode env.w).grp g).lb (fun i => wcol env t3 ((decode env.w).cOff g + i)) _
      rw [hb]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · rw [u_ofNat (by omega)]
    have hb : ((List.range (decode env.w).G).flatMap fun g => (List.range ((decode env.w).LBg g)).map
        (fun i => wcol env t3 ((decode env.w).cOff g + i))) = (List.range (decode env.w).LB).map (wcol env t3) :=
      flatMap_blocks (decode env.w).LBg (wcol env t3) _
    rw [hb]


/-- **The twist tables and the weights**: `wAll` appends every group's twist table, then
`W_c(r2)` of every column. -/
theorem cT12_eq : cT12 env t3 = St.mk ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3) ++
    (List.range (decode env.w).LB).map (wcol env t3)) (cT11 env t3).d (cT11 env t3).ok := by
  unfold cT12 IntMulC.wAll
  dsimp only
  rw [tw_loop hW t3 h hL hN, w_loop hW t3 h hL hN]

end Tokens12b

end Dsig.Verifier.IntMulCColRun

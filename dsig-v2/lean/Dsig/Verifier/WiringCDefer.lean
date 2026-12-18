import Dsig.Verifier.WiringCRun
import Dsig.Verifier.WiringCRecv

/-! # The wiring receiver with one block's weight deferred

`Dsig.Verifier.WiringC.receive` checks every touched block's last claim against its value times
the wiring's weight `W~(r ‖ ρ_B ‖ bits(sel_B))`, which it evaluates (`evalAt` at the block's
`Focus`). A verified cycle leaf records the receiver as rows, and that evaluation is nearly all of
its products. `receiveD wd dj` is the same receiver with block `dj`'s weight the handle `wd` in place
of its evaluation: the leaf's rows read `wd` from a slot (`WiringCDeferRecord`), and the leaf's carry
claims that slot's value as the weight at block `dj`'s point, which the cycle's final receiver
decides by evaluating the weight once (`Dsig.Sheetpan.Carry.template`, `SlotLeaf.slot_base`).

* `checkBlocksD`, `receiveD`: the receiver, block `dj`'s check `claim + value · wd`.
* `checkBlocksD_hom`, `receiveD_hom`: straight-line in the operations, as `WiringCRecv.receive_hom`.
* `checkBlocksD_model`, `receiveD_model`: at the model, if `receiveD` accepts then the target check
  holds and every block's rounds end at its value times its weight, block `dj`'s weight being `wd`.
* `receiveD_sound`: with `wd` the weight at block `dj`'s point (what the carry claims and the final
  receiver checks), an accepting `receiveD` gives `WiringCRun.receive_model`'s conclusion for every
  block, and `receive` itself accepts when its scratch list fits (`receive_iff`'s bound). -/

namespace Dsig.Verifier.WiringCDefer

open Dsig.Verifier.WiringC hiding zero one bit eqBit

set_option autoImplicit false

section recv

variable {H T : Type} [RecvOps H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- `checkBlocks`, block `dj`'s weight the handle `wd`: from block `i`, whose entries start at `p`
and whose challenges at coordinate `pb`, check that its last claim is its value times its weight. -/
def checkBlocksD (wd : H) (dj mu n bw nB i p pb : UInt64) (t : T) : T :=
  if _h : i < nB then
    if Ops.len (H := H) t < pow2 58 then
      let v := blkVars (H := H) bw i
      let sel := shr (blkOff (H := H) bw i) v
      let claim : H := Ops.get t (p + 4 * v)
      let value : H := Ops.get t (p + 4 * v + 1)
      if i = dj then
        checkBlocksD wd dj mu n bw nB (i + 1) (p + 4 * v + 2) (pb + v) (RecvOps.assertZero t (claim ⊞ value ⊠ wd))
      else
        let t1 := evalAt (H := Focus H mu pb v sel) false t mu n
        let w : H := top (H := Focus H mu pb v sel) t1
        checkBlocksD wd dj mu n bw nB (i + 1) (p + 4 * v + 2) (pb + v) (RecvOps.assertZero t1 (claim ⊞ value ⊠ w))
    else RecvOps.assertZero t (WiringC.one : H)
  else t
termination_by (nB - i).toNat
decreasing_by all_goals exact sub_succ_lt _h

/-- `receive`, block `dj`'s weight the handle `wd`. -/
def receiveD (wd : H) (dj : UInt64) (t : T) (bw nB : UInt64) : T :=
  if !recvOk (H := H) bw nB then RecvOps.assertZero t (WiringC.one : H) else
  let mu := muOf H
  let n := rd H 0
  let t1 := drawN (H := H) mu t
  let sb := Ops.len (H := H) t1
  let t2 := RecvOps.recv (H := H) t1 0 nB
  let t3 := evalAt (H := H) true t2 mu 0
  let t4 := RecvOps.assertZero t3 (sumFrom t3 sb nB 0 (top (H := H) t3))
  let p := Ops.len (H := H) t4
  let t5 := recvBlocks (H := H) sb bw nB 0 t4
  pushValues (H := H) bw nB 0 p (checkBlocksD (H := H) wd dj mu n bw nB 0 p mu t5)

end recv

section hom

open Dsig.Verifier.WiringCRecv

variable {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : RHom φ ψ)
include hφ

theorem checkBlocksD_hom (wd : H₁) (dj mu n bw nB i p pb : UInt64) (t : T₁) :
    ψ (checkBlocksD (H := H₁) wd dj mu n bw nB i p pb t) = checkBlocksD (H := H₂) (φ wd) dj mu n bw nB i p pb (ψ t) := by
  conv => lhs; rw [checkBlocksD]
  conv => rhs; rw [checkBlocksD]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte]
    rw [← hφ.len]
    split
    · rw [blkVars_hom hφ bw i, blkOff_hom hφ bw i]
      split
      · rw [checkBlocksD_hom wd dj mu n bw nB (i + 1), hφ.assertZero, hφ.add, hφ.mul, hφ.get, hφ.get]
      · have hl := focusHom_lift hφ.toHom mu pb (blkVars (H := H₂) bw i) (shr (blkOff (H := H₂) bw i) (blkVars (H := H₂) bw i))
        rw [checkBlocksD_hom wd dj mu n bw nB (i + 1), hφ.assertZero, WiringCRecord.evalAt_hom hl, hφ.add, hφ.get]
        erw [hφ.mul, hφ.get, WiringCRecord.top_hom hl, WiringCRecord.evalAt_hom hl]
    · rw [hφ.assertZero, WiringCRecord.one_hom hφ.toHom]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- **The deferred receiver is straight-line in the operations.** -/
theorem receiveD_hom (wd : H₁) (dj : UInt64) (t : T₁) (bw nB : UInt64) :
    ψ (receiveD (H := H₁) wd dj t bw nB) = receiveD (H := H₂) (φ wd) dj (ψ t) bw nB := by
  unfold receiveD
  rw [recvOk_hom hφ]
  split
  · rw [hφ.assertZero, WiringCRecord.one_hom hφ.toHom]
  extract_lets mu n t1 sb t2 t3 t4 p t5 mu' n' t1' sb' t2' t3' t4' p' t5'
  have hmu : mu = mu' := WiringCRecord.muOf_hom hφ.toHom
  have hn : n = n' := WiringCRecord.rd_hom hφ.toHom 0
  have h1 : ψ t1 = t1' := by simp only [t1, t1', drawN_hom hφ, hmu]
  have hsb : sb = sb' := by simp only [sb, sb', ← h1, hφ.len]
  have h2 : ψ t2 = t2' := by simp only [t2, t2', hφ.recv, h1]
  have h3 : ψ t3 = t3' := by simp only [t3, t3', WiringCRecord.evalAt_hom hφ.toHom, h2, hmu]
  have h4 : ψ t4 = t4' := by
    simp only [t4, t4', hφ.assertZero, sumFrom_hom hφ, WiringCRecord.top_hom hφ.toHom, h3, hsb]
  have hp : p = p' := by simp only [p, p', ← h4, hφ.len]
  have h5 : ψ t5 = t5' := by simp only [t5, t5', recvBlocks_hom hφ, h4, hsb]
  rw [pushValues_hom hφ, checkBlocksD_hom hφ, h5, hmu, hn, hp]

end hom

#assert_std_axioms checkBlocksD_hom receiveD_hom

section model

open Dsig.Verifier.WiringCDyn
open Dsig.Verifier.WiringCRun
open Dsig.Verifier.WiringCWords (WordsOk decode muOf_eq)
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_mul)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (scRunC)
open Dsig.Verifier.WiringCDyn (focusPoint Env.fenv focusPoint_getD evalAt_focus vec_toNat_add)

variable {F : Type} [LawfulIntegralDomain F]

/-- Block `j`'s weight in the deferred receiver's checks: `wd` at block `dj`, the wiring's weight
at the block's point elsewhere. -/
noncomputable def wtD (env : Env F) (bw : UInt64) (wd : F) (dj : UInt64) (j : Nat) : F :=
  if j = dj.toNat then wd
  else (decode env.w).weightAt (rOf env (muOf (Model env)).toNat) (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat j)

/-- **The deferred final checks.** As `WiringCRun.checkBlocks_model`'s first two parts: from block
`i`, `checkBlocksD` extends the list, and if it leaves the verdict true then the verdict was true and
every block's claim is its value times `wtD` (block `dj`'s weight `wd`). Hypotheses as
`checkBlocks_model`'s. -/
theorem checkBlocksD_model (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (wd : F) (dj bw nB : UInt64) (hv : ∀ j, j < nB.toNat → vB env bw j ≤ (env.w 0).toNat)
    (hn64 : (env.w 0).toNat < 64) (hnB : nB.toNat < 2 ^ 32) (p0 : Nat) (hp0 : p0 + eB env bw nB.toNat < 2 ^ 41)
    (claims vals : Nat → F) :
    ∀ (m : Nat) (i p pb : UInt64) (t : St F), nB.toNat - i.toNat = m → i.toNat ≤ nB.toNat →
      p.toNat = p0 + eB env bw i.toNat → pb.toNat = dB env bw (muOf (Model env)).toNat i.toNat →
      t.s.length < 2 ^ 62 → p0 + eB env bw nB.toNat ≤ t.s.length →
      (∀ j, i.toNat ≤ j → j < nB.toNat →
        t.s.getD (p0 + eB env bw j + 4 * vB env bw j) zero = claims j ∧
        t.s.getD (p0 + eB env bw j + 4 * vB env bw j + 1) zero = vals j) →
      (∃ mid, (checkBlocksD (H := Model env) wd dj (muOf (Model env)) (env.w 0) bw nB i p pb t).s = t.s ++ mid) ∧
      ((checkBlocksD (H := Model env) wd dj (muOf (Model env)) (env.w 0) bw nB i p pb t).ok = true →
        t.ok = true ∧ ∀ j, i.toNat ≤ j → j < nB.toNat → claims j = mul (wtD env bw wd dj j) (vals j))
  | 0, i, p, pb, t, hm, hi, _, _, _, _, _ => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [checkBlocksD, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨⟨[], by simp⟩, fun hok' => ⟨hok', fun j hj1 hj2 => by omega⟩⟩
  | m + 1, i, p, pb, t, hm, hi, hp, hpb, hlen, hcov, hent => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    obtain ⟨hmuE, hmu64⟩ := muOf_mu env hw hok
    have hmuN : (muOf (Model env)).toNat = (decode env.w).mu := by rw [hmuE]; exact u_ofNat (by omega)
    have hvi : (blkVars (H := Model env) bw i).toNat = vB env bw i.toNat := by
      unfold vB; rw [UInt64.ofNat_toNat]
    have hvi' := hv i.toNat (by omega)
    have hE1 := eB_succ env bw i.toNat
    have hmono : eB env bw (i.toNat + 1) ≤ eB env bw nB.toNat :=
      psum_mono (fun k => 4 * vB env bw k + 2) (show i.toNat + 1 ≤ nB.toNat by omega)
    have hdle : psum (vB env bw) i.toNat ≤ i.toNat * 64 :=
      psum_le _ _ _ (fun k hk => by have := hv k (by omega); omega)
    have hpbv : pb.toNat + (blkVars (H := Model env) bw i).toNat < 2 ^ 40 := by
      rw [hpb, hvi]; unfold dB; have : i.toNat * 64 ≤ 2 ^ 32 * 64 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmv : (muOf (Model env)).toNat + (blkVars (H := Model env) bw i).toNat < 2 ^ 64 := by
      rw [hmuN, hvi]; omega
    have h6 : 6 ≤ (env.w 0).toNat := hok.1
    have h4v : (4 * blkVars (H := Model env) bw i).toNat = 4 * vB env bw i.toNat := by
      rw [u_mul (by rw [hvi]; simp; omega), hvi]; rfl
    have hp4 : (p + 4 * blkVars (H := Model env) bw i).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat := by
      rw [u_add (by rw [h4v, hp]; omega), h4v, hp]
    have hp41 : (p + 4 * blkVars (H := Model env) bw i + 1).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 1 := by
      rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
    have hp42 : (p + 4 * blkVars (H := Model env) bw i + 2).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 2 := by
      rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
    have hcl : (Ops.get t (p + 4 * blkVars (H := Model env) bw i) : Model env) = claims i.toNat := by
      rw [get_def, hp4]
      exact (hent i.toNat (Nat.le_refl _) (by omega)).1
    have hvl : (Ops.get t (p + 4 * blkVars (H := Model env) bw i + 1) : Model env) = vals i.toNat := by
      rw [get_def, hp41]
      exact (hent i.toNat (Nat.le_refl _) (by omega)).2
    -- the rest from block `i + 1`, once block `i`'s check has pushed `tl` and asserted `c`
    have rest : ∀ (tl : List F) (wv : F), wv = wtD env bw wd dj i.toNat → tl.length ≤ 2 ^ 61 →
        t.s.length < 2 ^ 58 →
        (∃ mid, (checkBlocksD (H := Model env) wd dj (muOf (Model env)) (env.w 0) bw nB (i + 1)
          (p + 4 * blkVars (H := Model env) bw i + 2) (pb + blkVars (H := Model env) bw i)
          { s := t.s ++ tl, d := t.d, ok := t.ok && isZeroB (add (claims i.toNat) (mul (vals i.toNat) wv)) }).s
            = t.s ++ mid) ∧
        ((checkBlocksD (H := Model env) wd dj (muOf (Model env)) (env.w 0) bw nB (i + 1)
          (p + 4 * blkVars (H := Model env) bw i + 2) (pb + blkVars (H := Model env) bw i)
          { s := t.s ++ tl, d := t.d, ok := t.ok && isZeroB (add (claims i.toNat) (mul (vals i.toNat) wv)) }).ok
            = true →
          t.ok = true ∧ ∀ j, i.toNat ≤ j → j < nB.toNat → claims j = mul (wtD env bw wd dj j) (vals j)) := by
      intro tl wv hwv htl hlen58
      have ih := checkBlocksD_model h2 env hw hok wd dj bw nB hv hn64 hnB p0 hp0 claims vals m (i + 1)
        (p + 4 * blkVars (H := Model env) bw i + 2) (pb + blkVars (H := Model env) bw i)
        { s := t.s ++ tl, d := t.d, ok := t.ok && isZeroB (add (claims i.toNat) (mul (vals i.toNat) wv)) }
        (by rw [hi1]; omega) (by rw [hi1]; omega)
        (by rw [hp42, hi1, hE1]; omega)
        (by rw [u_add (by omega), hpb, hvi, hi1, dB_succ])
        (by simp; omega) (by simp; omega)
        (fun j hj1 hj2 => by
          rw [hi1] at hj1
          have := hent j (by omega) hj2
          have hm2 : eB env bw (j + 1) ≤ eB env bw nB.toNat := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
          rw [eB_succ] at hm2
          simp only
          rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega)]
          exact this)
      obtain ⟨⟨mid, hmid⟩, hcheck⟩ := ih
      refine ⟨⟨tl ++ mid, by rw [hmid]; simp⟩, fun hok' => ?_⟩
      obtain ⟨hok2, hrest⟩ := hcheck hok'
      simp only [Bool.and_eq_true, isZeroB_iff] at hok2
      refine ⟨hok2.1, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_or_ge i.toNat j with hij | hij
      · exact hrest j (by rw [hi1]; omega) hj2
      · have hj : j = i.toNat := by omega
        subst hj
        rw [eq_of_add_eq_zero h2 _ _ hok2.2, LawfulCommRing.mul_comm, hwv]
    rw [checkBlocksD, dite_eq_left_of_eq_true (eq_true h)]
    by_cases hg : Ops.len (H := Model env) t < pow2 58
    · rw [WiringCSound.ite_t _ _ hg]
      have hlen58 : t.s.length < 2 ^ 58 := by
        have := UInt64.lt_iff_toNat_lt.1 hg
        rw [len_def, u_ofNat (by omega), WiringCSound.pow2_toNat _ (by decide)] at this
        exact this
      dsimp only
      by_cases hd : i = dj
      · simp only [show (i = dj) = True from eq_true hd, ↓reduceIte]
        rw [hcl, hvl, assertZero_def]
        simp only [add_def, mul_def]
        have := rest [] wd (by unfold wtD; simp [hd]) (by simp) hlen58
        simpa using this
      · simp only [show (i = dj) = False from eq_false hd, ↓reduceIte]
        rw [evalAt_focus h2 env _ _ _ _ hmv (by omega)]
        obtain ⟨tl, e1, e2, e3⟩ := WiringCEval.evalAt_weight_eq
          (env := env.fenv (muOf (Model env)) pb (blkVars (H := Model env) bw i)
            (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))
          hw hok h2 t.s (env.w 0) (by omega) h6 (by omega)
        have hmuF : muOf (WiringCSound.Model (env.fenv (muOf (Model env)) pb (blkVars (H := Model env) bw i)
            (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))) = muOf (Model env) :=
          (WiringCWords.muOf_eq (env := env.fenv _ _ _ _) hw hok).1.trans hmuE.symm
        rw [hmuF] at e1 e3
        rw [e1]
        have htop : (WiringC.top (H := Focus (Model env) (muOf (Model env)) pb (blkVars (H := Model env) bw i)
              (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))
              ({ s := t.s ++ tl, d := t.d, ok := t.ok } : St F) : F)
            = (decode env.w).weightAt (rOf env (muOf (Model env)).toNat)
                (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat i.toNat) := by
          refine (show _ = (WiringC.top (H := WiringCSound.Model (env.fenv (muOf (Model env)) pb
            (blkVars (H := Model env) bw i) (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i))))
            (t.s ++ tl) : F) from rfl).trans ?_
          rw [e3]
          congr 1
          · exact vec_focus_r _ _ _ _ _
          · show vec (focusPoint env.ch _ _ _ _) _ _ = _
            rw [vec_focus_rho _ _ _ _ _ _ (by omega) (by rw [hvi]; exact hvi'), hvi, hpb]
            unfold fullB rhoB selB
            rw [UInt64.ofNat_toNat]
        rw [htop]
        have hcl' : (Ops.get (({ s := t.s ++ tl, d := t.d, ok := t.ok } : St F))
            (p + 4 * blkVars (H := Model env) bw i) : Model env) = claims i.toNat := by
          rw [get_def, hp4, getD_append_left' _ _ _ (by omega)]
          exact (hent i.toNat (Nat.le_refl _) (by omega)).1
        have hvl' : (Ops.get (({ s := t.s ++ tl, d := t.d, ok := t.ok } : St F))
            (p + 4 * blkVars (H := Model env) bw i + 1) : Model env) = vals i.toNat := by
          rw [get_def, hp41, getD_append_left' _ _ _ (by omega)]
          exact (hent i.toNat (Nat.le_refl _) (by omega)).2
        rw [hcl, hvl, assertZero_def]
        dsimp only
        simp only [add_def, mul_def]
        exact rest tl _ (by unfold wtD; simp only [show ¬ i.toNat = dj.toNat from fun e => hd (UInt64.toNat_inj.1 e), ↓reduceIte]) (by omega) hlen58
    · rw [WiringCSound.ite_f _ _ hg, assertZero_def]
      refine ⟨⟨[], by simp⟩, fun hok' => ?_⟩
      simp only [one_def, isZeroB_one, Bool.and_false, Bool.false_eq_true] at hok'

/-- **The deferred receiver at the model.** As `WiringCRun.receive_model`'s first two parts: run
from an empty scratch list, `receiveD wd dj` ends its scratch list with the blocks' values, and if
it accepts, the target check holds at `r` and every block's compressed rounds end at its value times
`wtD` (block `dj`'s weight `wd`, every other block's the wiring's weight at its point). Hypotheses
as `receive_model`'s. -/
theorem receiveD_model (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (wd : F) (dj bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (hch : dB env bw (decode env.w).mu nB.toNat ≤ env.ch.length) :
    (∃ mid, (receiveD (H := Model env) wd dj (⟨[], 0, true⟩ : St F) bw nB).s
        = mid ++ (List.range nB.toNat).map (valB env bw (decode env.w).mu)) ∧
    ((receiveD (H := Model env) wd dj (⟨[], 0, true⟩ : St F) bw nB).ok = true →
      add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero ∧
      ∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul (wtD env bw wd dj j) (valB env bw (decode env.w).mu j)) := by
  obtain ⟨hmuE, hmu64⟩ := muOf_mu env hw hok
  have hmuN : (muOf (Model env)).toNat = (decode env.w).mu := by rw [hmuE]; exact u_ofNat (by omega)
  have hbits : (decode env.w).bitVars = (env.w 0).toNat := rfl
  rw [← hmuN]
  rw [← hmuN] at hch
  generalize hμ : (muOf (Model env)).toNat = μ at hch hmuN ⊢
  -- what `recvOk` gives
  have hr := hrecv
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨-, hn64⟩, hnB⟩, hbl⟩ := hr
  have hn64' : (env.w 0).toNat < 64 := UInt64.lt_iff_toNat_lt.1 hn64
  have hnB' : nB.toNat < 2 ^ 32 := by
    have := UInt64.lt_iff_toNat_lt.1 hnB; rw [WiringCSound.pow2_toNat _ (by decide)] at this; exact this
  have hv := blocksOk_model env (env.w 0) bw nB nB.toNat 0 (by simp) hbl
  have hv' : ∀ j, j < nB.toNat → vB env bw j ≤ (env.w 0).toNat := fun j hj => hv j (Nat.zero_le _) hj
  have hv63 : ∀ j, j < nB.toNat → vB env bw j ≤ 63 := fun j hj => by have := hv' j hj; omega
  have heB : eB env bw nB.toNat ≤ nB.toNat * 254 :=
    psum_le _ _ _ (fun k hk => by have := hv63 k hk; omega)
  have heB' : nB.toNat * 254 ≤ (2 ^ 32 - 1) * 254 := Nat.mul_le_mul_right _ (by omega)
  -- the draws and the shares
  have h1 : drawN (H := Model env) (muOf (Model env)) (⟨[], 0, true⟩ : St F) = ⟨rOf env μ, μ, true⟩ := by
    rw [drawN_model μ _ _ hμ]
    simp [rOf]
  have h2' : RecvOps.recv (H := Model env) (⟨rOf env μ, μ, true⟩ : St F) 0 nB
      = ⟨rOf env μ ++ (List.range nB.toNat).map (share env μ), μ, true⟩ := by
    rw [recv_def]; rfl
  have hl2 : (rOf env μ ++ (List.range nB.toNat).map (share env μ)).length = μ + nB.toNat := by simp [rOf]
  -- the target
  obtain ⟨tl, e1, e2, e3⟩ := WiringCEval.evalAt_target_eq (env := env.wenv) hw hok
    (rOf env μ ++ (List.range nB.toNat).map (share env μ)) 0 (by rw [hl2]; omega)
  rw [← muOf_model] at e1 e3
  have h3 : evalAt (H := Model env) true (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ), μ, true⟩ : St F)
      (muOf (Model env)) 0 = ⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ := by
    rw [evalAt_model]; dsimp only; rw [e1]
  have hrv : WiringCSound.vec env.wenv.x 0 (muOf (Model env)) = rOf env μ := by
    rw [WiringCDyn.vec_toNat_add _ _ _ (by simpa using (muOf (Model env)).toNat_lt), hμ]
    simp [rOf, Env.wenv]
  rw [hrv] at e3
  have hsb : (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)).toNat = μ := by
    rw [len_def]; simp [rOf]; omega
  have hsum : (sumFrom (H := Model env)
      (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F)
      (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) nB 0
      (WiringC.top (H := Model env) (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F)) : F)
      = add ((decode env.w).target (rOf env μ)) (sumTo (share env μ) nB.toNat) := by
    rw [sumFrom_model env _ _ _ (by rw [hsb]; omega) nB.toNat 0 _ (by simp) (by simp)]
    have htop : (WiringC.top (H := Model env)
        (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F) : F)
        = (decode env.w).target (rOf env μ) := e3
    rw [htop]
    congr 1
    refine sumTo_congr _ (fun k hk => ?_)
    rw [hsb, UInt64.toNat_zero, Nat.add_zero, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [rOf]), List.getElem?_append_left (by simp [rOf]; omega)]
    simp [rOf, hk]
  -- the receiver's first part
  unfold receiveD
  rw [hrecv]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, rd, word_def]
  rw [h1, h2', h3, assertZero_def]
  dsimp only
  rw [hsum]
  generalize hX : add ((decode env.w).target (rOf env μ)) (sumTo (share env μ) nB.toNat) = X
  generalize hS3 : rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl = S3
  have hL3 : S3.length = μ + nB.toNat + tl.length := by rw [← hS3]; simp [rOf]; omega
  have hp4 : (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)).toNat = S3.length := by
    rw [len_def]; show (UInt64.ofNat S3.length).toNat = _; exact u_ofNat (by omega)
  -- the blocks' rounds
  obtain ⟨r1, r2, ⟨mid5, hmid5⟩, r4, r5⟩ := recvBlocks_model h2 env bw
    (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) nB μ hv63 hch nB.toNat 0
    (⟨S3, μ, true && isZeroB X⟩ : St F) (by simp) (by simp) (by simp [dB, psum])
    (by simp only [UInt64.toNat_zero]; rw [hL3]; unfold eB at heB ⊢; simp [psum]; omega)
    (by rw [hsb, hL3]; omega)
    (fun j _ hj => by
      rw [hsb, ← hS3, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [rOf]), List.getElem?_append_left (by simp [rOf]; omega)]
      simp [rOf, hj])
  simp only [UInt64.toNat_zero] at r4 r5
  have heB0 : eB env bw 0 = 0 := rfl
  rw [heB0] at r4 r5
  generalize hR5 : recvBlocks (H := Model env) (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) bw nB 0
    (⟨S3, μ, true && isZeroB X⟩ : St F) = R5 at r1 r2 hmid5 r4 r5
  dsimp only at r1 r4 r5 hmid5
  -- the final checks
  have hmuP : (muOf (Model env)).toNat = dB env bw (muOf (Model env)).toNat (UInt64.toNat 0) := by
    simp [dB, psum]
  obtain ⟨⟨mid6, hmid6⟩, hchk⟩ := checkBlocksD_model h2 env hw hok wd dj bw nB hv' hn64' hnB' S3.length
    (by rw [hL3]; omega)
    (fun j => scRunC (Qb env bw μ j) 2 [] (share env μ j) (rhoB env bw μ j)) (valB env bw μ) nB.toNat 0
    (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)) (muOf (Model env)) R5 (by simp) (by simp)
    (by rw [hp4]; rfl) hmuP (by rw [r4, hL3]; omega) (by rw [r4]; omega)
    (fun j _ hj => by
      have := r5 j (Nat.zero_le _) hj
      simp only [Nat.sub_zero] at this
      exact this)
  generalize hR6 : checkBlocksD (H := Model env) wd dj (muOf (Model env)) (env.w 0) bw nB 0
    (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)) (muOf (Model env)) R5 = R6 at hmid6 hchk
  -- the values
  rw [pushValues_model env bw nB S3.length (by rw [hL3]; omega) (valB env bw μ) nB.toNat 0 _ R6 (by simp) (by simp)
    (by rw [hp4]; rfl) (by rw [hmid6, List.length_append, r4]; omega)
    (fun j _ hj => by
      rw [hmid6, getD_append_left' _ _ _ (by
        have hm2 : eB env bw (j + 1) ≤ eB env bw nB.toNat := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
        rw [eB_succ] at hm2
        rw [r4]; omega)]
      have := (r5 j (Nat.zero_le _) hj).2
      simp only [Nat.sub_zero] at this
      exact this)]
  refine ⟨⟨R6.s, by simp⟩, fun hok7 => ?_⟩
  obtain ⟨hok5, hcl⟩ := hchk hok7
  rw [r1] at hok5
  simp only [Bool.true_and, isZeroB_iff] at hok5
  refine ⟨hX ▸ hok5, fun j hj => ?_⟩
  exact hcl j (Nat.zero_le _) hj

/-- **The deferred receiver, its weight the carried one.** When block `dj`'s weight `wd` is the
wiring's weight at block `dj`'s point `r ‖ ρ_dj ‖ bits(sel_dj)` (what a verified leaf's carry claims
of the slot `wd` is read from, and the cycle's final receiver checks by evaluating the weight), an
accepting `receiveD` gives `WiringCRun.receive_model`'s conclusion for every block: the target check,
and every block's rounds ending at its value times the weight at its point; and `receive` itself
accepts when its scratch list ends below `2^58` entries (`hfit`, `receive_iff`'s bound). Hypotheses:
`receive_model`'s (`Char2 F`, Rust's `hw` and `hok`, `recvOk`, the challenges `hch`), and `hwd`,
which the cycle's final receiver discharges by evaluating the deferred map. -/
theorem receiveD_sound (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (wd : F) (dj bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (hch : dB env bw (decode env.w).mu nB.toNat ≤ env.ch.length)
    (hwd : wd = (decode env.w).weightAt (rOf env (decode env.w).mu)
      (fullB env bw (decode env.w).bitVars (decode env.w).mu dj.toNat))
    (hD : (receiveD (H := Model env) wd dj (⟨[], 0, true⟩ : St F) bw nB).ok = true) :
    (add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
        = zero ∧
      ∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s.length < 2 ^ 58 →
      (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true) := by
  obtain ⟨hmuE, hmu64⟩ := muOf_mu env hw hok
  have hmuN : (muOf (Model env)).toNat = (decode env.w).mu := by rw [hmuE]; exact u_ofNat (by omega)
  have hwt : ∀ j, wtD env bw wd dj j = (decode env.w).weightAt (rOf env (decode env.w).mu)
      (fullB env bw (decode env.w).bitVars (decode env.w).mu j) := by
    intro j
    unfold wtD
    rw [hmuN]
    by_cases hj : j = dj.toNat
    · simp only [hj, ↓reduceIte, hwd]
    · simp only [hj, ↓reduceIte]; rfl
  obtain ⟨-, hacc⟩ := receiveD_model h2 env hw hok wd dj bw nB hrecv hch
  obtain ⟨htgt, hcl⟩ := hacc hD
  have hall : ∀ j, j < nB.toNat →
      scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
        = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
            (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j) :=
    fun j hj => (hcl j hj).trans (by rw [hwt])
  exact ⟨⟨htgt, hall⟩, fun hfit => (receive_model h2 env hw hok bw nB hrecv hch).2.2 hfit htgt hall⟩

#assert_std_axioms checkBlocksD_model receiveD_model receiveD_sound

end model

end Dsig.Verifier.WiringCDefer

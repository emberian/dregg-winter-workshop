-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.UnifiedCDynOuter

/-! # `dynK` after the inner target

`finishK` is the end of `Dsig.Verifier.UnifiedC.dynK` as a function of the
token after the query draws and of the inner target: the inner degree-two
rounds, the table value received, the coordinates pushed, and the final check
(`finishK_eq`).
-/

namespace Dsig.Verifier.UnifiedCDyn

open Dsig.Verifier.UnifiedC Dsig.Verifier.UnifiedCSound Lean.Grind Dsig.Spine
open Dsig.Verifier.UnifiedDyn (Shape Proof Out)

set_option autoImplicit false

variable {F : Type} [CommRing F] [DecidableEq F] (env : Env F)

theorem u_add5 (a b c d e : UInt64) (h : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat < 2 ^ 64) :
    (a + b + c + d + e).toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by
  have h1 := u_add (a := a) (b := b) (by omega)
  have h2 := u_add (a := a + b) (b := c) (by rw [h1]; omega)
  have h3 := u_add (a := a + b + c) (b := d) (by rw [h2, h1]; omega)
  rw [u_add (by rw [h3, h2, h1]; exact h), h3, h2, h1]

theorem u_add6 (a b c d e f : UInt64) (h : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat < 2 ^ 64) :
    (a + b + c + d + e + f).toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat := by
  have h1 := u_add5 a b c d e (by omega)
  rw [u_add (by rw [h1]; exact h), h1]

/-- `dynK` after the inner target. -/
def finishK (t3 : Tok env) (hid : F) (np bv m d bb fv e1 a nq : UInt64) : Tok env :=
  let aIn : Model env := Ops.get (H := Model env) t3 a
  let q0 := Ops.len (H := Model env) t3
  let t4 := quadRounds (H := Model env) t3 hid bv
  let fH : Model env := top t4
  let t5 := Ops.recv (H := Model env) t4
  let tv : Model env := Ops.get (H := Model env) t5 (q0 + 1 + 4 * bv)
  let cb := Ops.len (H := Model env) t5
  let t10 := gather (H := Model env) (gather (H := Model env) (gatherRev (H := Model env) (gather (H := Model env)
    (gather (H := Model env) t5 (e1 - m) 1 m) e1 1 (d + bb)) (a - 2) fv) (q0 + 3) 4 bv) a 1 nq
  let nc := m + d + bb + fv + bv + nq
  let rhoB := cb + m + d + bb + fv
  let pw : Model env := sumK (H := Model env) np fun i => Ops.mul (H := Model env) (powK (H := Model env) aIn i) (eqVec (H := Model env) t10 (i * (bv + 1)) rhoB bv)
  let t11 := Ops.assertZero (H := Model env) t10
    (Ops.add (H := Model env) (Ops.add (H := Model env) fH (Ops.mul (H := Model env) (Ops.corr (H := Model env) t10 cb nc) (prodK (H := Model env) t10 rhoB bv)))
      (Ops.mul (H := Model env) tv (Ops.add (H := Model env) (Ops.weight (H := Model env) t10 cb nc) pw)))
  Ops.push (H := Model env) t11 tv

/-- **The inner rounds, the coordinates and the final check.** From a list `S` in which the prior
    points, the outer point, the FFT-GKR points and the query draws are where `dynK` reads them,
    `finishK` pushes the coordinates and the table value received, and conjoins the final check with
    the static values read at those coordinates. -/
theorem finishK_eq (S : List F) (i j : Nat) (ok : Bool) (hid : F) (np bv m d bb fv e1 a nq : UInt64)
    (priors : List (List F × F)) (rO rB rC Q : List F)
    (hbv : bv.toNat < 2 ^ 17) (hnp : np.toNat < 2 ^ 17) (hm : m.toNat < 2 ^ 17) (hd : d.toNat < 2 ^ 17)
    (hbb : bb.toNat < 2 ^ 17) (hfv : fv.toNat < 2 ^ 17) (hnq : nq.toNat < 2 ^ 20) (hS : S.length < 2 ^ 50)
    (hpl : priors.length = np.toNat)
    (hpr : ∀ q, q < np.toNat → q * (bv.toNat + 1) + bv.toNat ≤ S.length ∧
      vec S (q * (bv.toNat + 1)) bv.toNat = (priors.getD q ([], 0)).1)
    (hme : m.toNat ≤ e1.toNat) (he1 : e1.toNat + d.toNat + bb.toNat ≤ S.length)
    (ha : a.toNat + nq.toNat = S.length) (hfa : ∀ k, k < fv.toNat → fv.toNat + 2 ≤ a.toNat)
    (hrO : vec S (e1.toNat - m.toNat) m.toNat = rO) (hrB : vec S e1.toNat (d.toNat + bb.toNat) = rB)
    (hrC : (List.range fv.toNat).map (fun k => S.getD (a.toNat - 2 - k) 0) = rC) (hQ : vec S a.toNat nq.toNat = Q) :
    ∃ X, finishK env (⟨S, i, j, ok⟩ : Tok env) hid np bv m d bb fv e1 a nq =
      ⟨S ++ X ++ (rO ++ rB ++ rC ++ (List.range bv.toNat).map (fun k => env.ch (j + k)) ++ Q) ++ [env.rs (i + 2 * bv.toNat)],
        i + 2 * bv.toNat + 1, j + bv.toNat,
        ok && decide (Sumcheck.quadRounds env.ch j hid (quadMsgs env i bv.toNat) +
          env.corr (rO ++ rB ++ rC ++ (List.range bv.toNat).map (fun k => env.ch (j + k)) ++ Q) *
            (List.range bv.toNat).foldl (fun x k => x * env.ch (j + k)) 1 +
          env.rs (i + 2 * bv.toNat) *
            (env.wt (rO ++ rB ++ rC ++ (List.range bv.toNat).map (fun k => env.ch (j + k)) ++ Q) +
              UnifiedDyn.priorWeight priors (S.getD a.toNat 0) ((List.range bv.toNat).map (fun k => env.ch (j + k)))) = 0)⟩ := by
  unfold finishK
  dsimp only
  have hL : (Ops.len (H := Model env) (⟨S, i, j, ok⟩ : Tok env)).toNat = S.length := u_lt (by show S.length < _; omega)
  generalize Ops.len (H := Model env) (⟨S, i, j, ok⟩ : Tok env) = q0 at hL ⊢
  have haIn : Ops.get (H := Model env) (⟨S, i, j, ok⟩ : Tok env) a = S.getD a.toNat 0 := rfl
  rw [haIn]
  have hbd : S.length + 1 + 4 * bv.toNat < 2 ^ 64 := by omega
  have hver := quadRounds_verify env (⟨S, i, j, ok⟩ : Tok env) hid bv hbd
  obtain ⟨fH, hfH⟩ : ∃ f, top (H := Model env) (quadRounds (H := Model env) (⟨S, i, j, ok⟩ : Tok env) hid bv) = f := ⟨_, rfl⟩
  rw [hfH] at hver ⊢
  have hfq : Sumcheck.quadRounds env.ch j hid (quadMsgs env i bv.toNat) = fH := by
    simpa [Sumcheck.verifyQuad, quadMsgs] using hver
  rw [hfq, quadRounds_eq env _ _ _ hbd]
  dsimp only
  have hTl := quadTail_length env bv.toNat i j hid
  have hTg := quadTail_getD env bv.toNat i j hid
  generalize quadTail env i j hid bv.toNat = T at hTl hTg ⊢
  obtain ⟨tv, htv⟩ : ∃ tv, env.rs (i + 2 * bv.toNat) = tv := ⟨_, rfl⟩
  have hrecv : Ops.recv (H := Model env) (⟨S ++ hid :: T, i + 2 * bv.toNat, j + bv.toNat, ok⟩ : Tok env) =
      ⟨S ++ (hid :: T ++ [tv]), i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ := by
    rw [← htv]; show (⟨_, _, _, _⟩ : St F) = _; simp
  rw [hrecv, htv]
  obtain ⟨X, hX⟩ : ∃ X, hid :: T ++ [tv] = X := ⟨_, rfl⟩
  have hXl : X.length = 4 * bv.toNat + 2 := by rw [← hX]; simp [hTl]
  rw [hX]
  obtain ⟨rho, hrho⟩ : ∃ rho, (List.range bv.toNat).map (fun k => env.ch (j + k)) = rho := ⟨_, rfl⟩
  have hrl : rho.length = bv.toNat := by rw [← hrho]; simp
  rw [hrho]
  have lO : rO.length = m.toNat := by rw [← hrO]; simp [vec]
  have lB : rB.length = d.toNat + bb.toNat := by rw [← hrB]; simp [vec]
  have lC : rC.length = fv.toNat := by rw [← hrC]; simp
  have lQ : Q.length = nq.toNat := by rw [← hQ]; simp [vec]
  have hCb : (Ops.len (H := Model env) (⟨S ++ X, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env)).toNat = (S ++ X).length :=
    u_lt (by simp only [List.length_append]; omega)
  generalize Ops.len (H := Model env) (⟨S ++ X, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) = cb at hCb ⊢
  have lSX : (S ++ X).length = S.length + 4 * bv.toNat + 2 := by rw [List.length_append, hXl]; omega
  have hTv : Ops.get (H := Model env) (⟨S ++ X, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) (q0 + 1 + 4 * bv) = tv := by
    rw [get_eq env _ _ (S.length + 1 + 4 * bv.toNat)
      (by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hL]; omega)]
    rw [seg_get (S ++ X) (S ++ hid :: T) [tv] [] _ 0 (by rw [← hX]; simp) (by simp [hTl]; omega) (by simp)]
    rfl
  rw [hTv]
  -- a gather from a position inside `S`, whatever has been pushed after `S`
  have ga : ∀ (Y : List F) (b n : UInt64) (bn nn : Nat), b.toNat = bn → n.toNat = nn → bn + nn ≤ S.length →
      Y.length < 2 ^ 50 →
      gather (H := Model env) (⟨S ++ Y, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) b 1 n =
        ⟨S ++ (Y ++ vec S bn nn), i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ := by
    intro Y b n bn nn hb hn h1 h2
    rw [gather_vec env _ _ _ _ _ _ bn nn hb hn (by rw [List.length_append]; omega) (by rw [List.length_append]; omega),
      vec_pre _ _ _ _ h1, List.append_assoc]
  have e1m : (e1 - m).toNat = e1.toNat - m.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hme)
  have hdb : (d + bb).toNat = d.toNat + bb.toNat := u_add (by omega)
  have ha2 : ∀ k, k < fv.toNat → (a - 2).toNat = a.toNat - 2 := fun k h => by
    have := hfa k h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega))
  rw [ga X (e1 - m) m _ _ e1m rfl (by omega) (by omega), hrO,
    ga (X ++ rO) e1 (d + bb) _ _ rfl hdb (by omega) (by rw [List.length_append]; omega), hrB]
  rw [gatherRev_eq env _ _ _ _ _ _ (fun k h => by have := hfa k h; rw [ha2 k h, List.length_append]; omega)
    (by
      rcases Nat.eq_zero_or_pos fv.toNat with h | h
      · rw [h]; exact Nat.zero_le _
      · have := hfa 0 h
        rw [ha2 0 h]; omega)
    (by simp only [List.length_append]; omega)]
  have hrC' : (List.range fv.toNat).map (fun k => (S ++ (X ++ rO ++ rB)).getD ((a - 2).toNat - k) 0) = rC := by
    rw [← hrC]
    exact List.map_congr_left fun k hk => by
      have h := List.mem_range.1 hk
      have := hfa k h
      rw [ha2 k h, getD_pre (by omega)]
  rw [hrC']
  have hq3 : (q0 + 3).toNat = S.length + 3 := by simp only [UInt64.toNat_add, UInt64.reduceToNat, hL]; omega
  rw [gather_eq env _ _ _ _ (q0 + 3) 4 bv (by
      intro k hk; simp only [UInt64.reduceToNat, hq3, List.length_append]; omega)
    (by simp only [List.length_append]; omega)]
  have hrho' : (List.range bv.toNat).map (fun k => (S ++ (X ++ rO ++ rB) ++ rC).getD ((q0 + 3).toNat + (4 : UInt64).toNat * k) 0) = rho := by
    rw [← hrho]
    refine List.map_congr_left fun q hq => ?_
    have hq' := List.mem_range.1 hq
    rw [hq3, seg_get _ (S ++ [hid]) T ([tv] ++ rO ++ rB ++ rC) _ (4 * q + 2) (by rw [← hX]; simp)
      (by simp only [List.length_append, List.length_singleton, UInt64.reduceToNat]; omega) (by omega), hTg q hq']
  rw [hrho', show S ++ (X ++ rO ++ rB) ++ rC ++ rho = S ++ (X ++ rO ++ rB ++ rC ++ rho) by simp,
    ga _ a nq _ _ rfl rfl (by omega) (by simp only [List.length_append]; omega), hQ]
  obtain ⟨C, hC⟩ : ∃ C, rO ++ rB ++ rC ++ rho ++ Q = C := ⟨_, rfl⟩
  have hCl : C.length = m.toNat + d.toNat + bb.toNat + fv.toNat + bv.toNat + nq.toNat := by
    rw [← hC]; simp only [List.length_append]; omega
  rw [show S ++ (X ++ rO ++ rB ++ rC ++ rho ++ Q) = S ++ X ++ C by rw [← hC]; simp, hC]
  have hnc : (m + d + bb + fv + bv + nq).toNat = C.length := by
    rw [hCl]; exact u_add6 _ _ _ _ _ _ (by omega)
  have hrhoB : (cb + m + d + bb + fv).toNat = (S ++ X).length + (m.toNat + d.toNat + bb.toNat + fv.toNat) := by
    rw [u_add5 _ _ _ _ _ (by rw [hCb, lSX]; omega), hCb]; simp only [Nat.add_assoc]
  generalize cb + m + d + bb + fv = rhoB at hrhoB ⊢
  have hvC : vec (S ++ X ++ C) cb.toNat (m + d + bb + fv + bv + nq).toNat = C := by
    rw [hCb, hnc, vec_app _ _ _ (Nat.le_refl _), List.take_length]
  have hvr : vec (S ++ X ++ C) rhoB.toNat bv.toNat = rho :=
    seg_vec _ (S ++ X ++ rO ++ rB ++ rC) rho Q _ _ (by rw [← hC]; simp)
      (by rw [hrhoB]; simp only [List.length_append]; omega) hrl.symm
  have hcor : Ops.corr (H := Model env) (⟨S ++ X ++ C, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) cb
      (m + d + bb + fv + bv + nq) = env.corr C := by
    show env.corr (vec (S ++ X ++ C) cb.toNat (m + d + bb + fv + bv + nq).toNat) = _; rw [hvC]
  have hwt : Ops.weight (H := Model env) (⟨S ++ X ++ C, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) cb
      (m + d + bb + fv + bv + nq) = env.wt C := by
    show env.wt (vec (S ++ X ++ C) cb.toNat (m + d + bb + fv + bv + nq).toNat) = _; rw [hvC]
  have hprod : prodK (H := Model env) (⟨S ++ X ++ C, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) rhoB bv =
      (List.range bv.toNat).foldl (fun x k => x * env.ch (j + k)) 1 := by
    rw [prodK_eq env _ _ _ (by rw [hrhoB]; omega)]
    refine foldl_mem_congr _ _ _ _ fun x k hk => ?_
    have hk' := List.mem_range.1 hk
    rw [← getD_map_range (fun k => (S ++ X ++ C).getD (rhoB.toNat + k) 0) 0 hk']
    show x * (vec (S ++ X ++ C) rhoB.toNat bv.toNat).getD k 0 = _
    rw [hvr, ← hrho, getD_map_range _ _ hk']
  have hpw : (sumK (H := Model env) np fun q => Ops.mul (powK (H := Model env) (S.getD a.toNat 0) q)
      (eqVec (H := Model env) (⟨S ++ X ++ C, i + 2 * bv.toNat + 1, j + bv.toNat, ok⟩ : Tok env) (q * (bv + 1)) rhoB bv)) =
      UnifiedDyn.priorWeight priors (S.getD a.toNat 0) rho := by
    refine sumK_idx env np _ _ ([], 0) _ hpl fun q hq => ?_
    have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
    obtain ⟨hq1, hq2⟩ := hpr q hq
    have hmul : (UInt64.ofNat q * (bv + 1)).toNat = q * (bv.toNat + 1) := by
      rw [UInt64.toNat_mul, UInt64.toNat_add, hq0, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (a := bv.toNat + 1) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [powK_eq, hq0, eqVec_eq env _ _ _ _ (by rw [hmul]; omega) (by rw [hrhoB]; omega), hvr, hmul]
    simp only [List.append_assoc S]
    rw [vec_pre _ _ _ _ hq1, hq2]
    rfl
  rw [hcor, hwt, hprod, hpw, assertZero_eq]
  exact ⟨X, rfl⟩

#assert_std_axioms finishK_eq

end Dsig.Verifier.UnifiedCDyn

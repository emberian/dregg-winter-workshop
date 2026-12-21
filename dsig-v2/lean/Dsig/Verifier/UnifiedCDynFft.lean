-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.UnifiedCDyn

/-! # The compiled FFT-GKR verifier is `Radix4FftGkr.verify`

`Dsig.Verifier.UnifiedC.fftK` at the model of `Dsig.Verifier.UnifiedCSound`:

* `fftLayer_eq`: a layer pushes the next point and claim, `lstep`, and
  conjoins the layer's check to the verdict.
* `fftK_eq`: `fftK` pushes `r0`, `r_batch`, the codeword's claim and, last,
  the state `fftSt` after the layers.
* `fft_verify`: that state's verdict is `Radix4FftGkr.verify`'s on the proof
  the stream holds (`fftOf`), and the obligation is read off it (`fftOb`).
-/

namespace Dsig.Verifier.UnifiedCDyn

open Dsig.Verifier.UnifiedC Dsig.Verifier.UnifiedCSound Lean.Grind Dsig.Spine
open Dsig.Verifier.UnifiedDyn (Shape Proof Out)

set_option autoImplicit false

variable {F : Type} [CommRing F] [DecidableEq F] (env : Env F)

/-- The state of the FFT-GKR verifier between layers: the point, the claim, the stream
    positions and the verdict. -/
structure LSt (F : Type) where
  r : List F
  v : F
  i : Nat
  j : Nat
  ok : Bool

/-- Four values received from position `i`. -/
def fin4 (i : Nat) : F × F × F × F := (env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3))

/-- Layer `l` of `Radix4FftGkr.verifyLayers` with the messages and challenges read from the
    streams, the check conjoined to the verdict instead of stopping. -/
def lstep (s : Radix4FftGkr.Spec) (st : LSt F) (l : Nat) : LSt F :=
  let q := s.q l
  let rho := (List.range q).map fun k => env.ch (st.j + k)
  let fin := fin4 env (st.i + 4 * q)
  let claim := Radix4FftGkr.chain st.v (quartMsgs env st.i q) rho
  let rhs := Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l) (st.r.getD 0 0) (st.r.getD 1 0)
    ((st.r.drop 2).take q) rho fin
  let b0 := env.ch (st.j + q)
  let b1 := env.ch (st.j + q + 1)
  { r := rho ++ [b0, b1] ++ st.r.drop (2 + q), v := Radix4FftGkr.foldFinals b0 b1 fin,
    i := st.i + 4 * q + 4, j := st.j + q + 2, ok := st.ok && decide (claim + rhs = 0) }

theorem fftLayer_eq (s : Radix4FftGkr.Spec) (d d0 nsub tf l : UInt64) (hd : d.toNat = s.d)
    (hd0 : d0.toNat = s.d0) (hn : nsub.toNat = s.totalFolds + s.finalVars) (htf : tf.toNat = s.totalFolds)
    (hl : 2 * l.toNat + 2 ≤ s.d) (hstep : s.totalFolds + s.d < 2 ^ 63) (p : List F) (st : LSt F)
    (hr : st.r.length = s.d)
    (hlen : (p ++ st.r ++ [st.v]).length + 8 * s.d + 8 < 2 ^ 64) :
    ∃ y, fftLayer (H := Model env) d d0 nsub tf (⟨p ++ st.r ++ [st.v], st.i, st.j, st.ok⟩ : Tok env) l =
      ⟨p ++ y ++ (lstep env s st l.toNat).r ++ [(lstep env s st l.toNat).v], (lstep env s st l.toNat).i,
        (lstep env s st l.toNat).j, (lstep env s st l.toNat).ok⟩ ∧
      y.length = 7 * s.q l.toNat + s.d + 8 := by
  obtain ⟨r, v, i, j, ok⟩ := st
  simp only at hr hlen ⊢
  have hS : (p ++ r ++ [v]).length = p.length + s.d + 1 := by simp [hr]; omega
  rw [hS] at hlen
  obtain ⟨q, hq'⟩ : ∃ q, s.q l.toNat = q := ⟨_, rfl⟩
  have hqd : q + 2 ≤ s.d := by rw [← hq']; simp only [Radix4FftGkr.Spec.q]; omega
  have hql : q = s.d - 2 * l.toNat - 2 := by rw [← hq']; rfl
  unfold fftLayer
  dsimp only
  have hLn : (Ops.len (H := Model env) (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env)).toNat = p.length + s.d + 1 := by
    show (UInt64.ofNat (p ++ r ++ [v]).length).toNat = _; rw [hS, u_lt (by omega)]
  rw [top_eq env (p ++ r) v i j ok (by simp; omega)]
  generalize Ops.len (H := Model env) (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env) = L at hLn ⊢
  have hq : (d - 2 * l - 2).toNat = q := by
    rw [hql]; simp only [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.reduceToNat, hd]; omega
  generalize d - 2 * l - 2 = Q at hq ⊢
  -- the positions the layer reads and writes
  have u0 : At (L - d - 1) (p.length) := by
    unfold At; simp only [UInt64.toNat_sub, UInt64.reduceToNat, hLn, hd]; omega
  have u1 : At (L - d - 1 + 1) (p.length + 1) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq]; omega
  have u5 : At (L + 5) (p.length + s.d + 1 + 5) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, hLn]; omega
  have uF : ∀ k : UInt64, k.toNat < 6 → At (L + 1 + 6 * Q + Q + k) (p.length + s.d + 2 + 6 * q + q + k.toNat) := by
    intro k hk; unfold At; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hLn, hq]; omega
  have u2 : At (L - d - 1 + 2) (p.length + 2) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq]; omega
  have uR : At (L + 1 + 6 * Q) (p.length + s.d + 2 + 6 * q) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hLn, hq]; omega
  have uS : At (tf + 2 * l) (s.totalFolds + 2 * l.toNat) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, htf]; omega
  have ud : At (L - d - 1 + 2 + Q) (p.length + 2 + q) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq, hq]; omega
  have un : At (d - 2 - Q) (s.d - 2 - q) := by
    unfold At; simp only [UInt64.toNat_sub, UInt64.reduceToNat, hd, hq]; omega
  have uF0 := uF 0 (by decide)
  have uF1 := uF 1 (by decide)
  have uF2 := uF 2 (by decide)
  have uF3 := uF 3 (by decide)
  have uF4 := uF 4 (by decide)
  have uF5 := uF 5 (by decide)
  simp only [UInt64.reduceToNat, Nat.add_zero, UInt64.add_zero] at uF0 uF1 uF2 uF3 uF4 uF5
  -- the lists
  have hQT := quartTail_length env q i j v
  obtain ⟨rho, hrho⟩ : ∃ rho, (List.range q).map (fun k => env.ch (j + k)) = rho := ⟨_, rfl⟩
  have hrl : rho.length = q := by rw [← hrho]; simp
  obtain ⟨fins, hfin⟩ : ∃ fins, [env.rs (i + 4 * q), env.rs (i + 4 * q + 1), env.rs (i + 4 * q + 2),
      env.rs (i + 4 * q + 3)] = fins := ⟨_, rfl⟩
  have hfl : fins.length = 4 := by rw [← hfin]; rfl
  obtain ⟨B, hB⟩ : ∃ B, [env.ch (j + q), env.ch (j + q + 1)] = B := ⟨_, rfl⟩
  have hBl : B.length = 2 := by rw [← hB]; rfl
  obtain ⟨S3, hS3⟩ : ∃ S3, p ++ (r ++ v :: v :: (quartTail env i j v q ++ (rho ++ fins))) = S3 := ⟨_, rfl⟩
  have hS3l : S3.length = p.length + s.d + 2 + 6 * q + q + 4 := by rw [← hS3]; simp [hr, hQT, hrl, hfl]; omega
  have hS5 : (S3 ++ B).length = p.length + s.d + 2 + 6 * q + q + 6 := by
    simp only [List.length_append, hS3l, hBl]
  have hS6 : (S3 ++ B ++ rho).length = p.length + s.d + 2 + 6 * q + q + 6 + q := by
    simp only [List.length_append, hS3l, hBl, hrl]
  -- the reads
  have hr0 : 0 < r.length := by omega
  have hr1 : 1 < r.length := by omega
  have g0 : S3.getD p.length 0 = r.getD 0 0 := by
    have := getD_mid p (r ++ v :: v :: (quartTail env i j v q ++ (rho ++ fins))) 0
    rw [Nat.add_zero, getD_pre hr0] at this
    rw [← hS3, this]
  have g1 : S3.getD (p.length + 1) 0 = r.getD 1 0 := by rw [← hS3, getD_mid, getD_pre hr1]
  have hF : ∀ k, k < 4 → S3.getD (p.length + s.d + 2 + 6 * q + q + k) 0 = fins.getD k 0 := by
    intro k hk
    rw [← hS3, show p.length + s.d + 2 + 6 * q + q + k = p.length + (r.length + ((6 * q + (q + k)) + 1 + 1)) by omega,
      getD_mid, getD_mid, List.getD_cons_succ, List.getD_cons_succ, ← hQT, getD_mid, ← hrl, getD_mid]
  have hF0 := hF 0 (by decide)
  simp only [Nat.add_zero] at hF0
  have hv1 : vec S3 (p.length + 2) q = (r.drop 2).take q := by
    rw [← hS3, vec_mid, vec_pre _ _ _ _ (by omega), vec_slice _ _ _ (by omega)]
  have hv2 : vec S3 (p.length + s.d + 2 + 6 * q) q = rho := by
    rw [show S3 = (p ++ r ++ [v, v] ++ quartTail env i j v q) ++ (rho ++ fins) by rw [← hS3]; simp,
      show p.length + s.d + 2 + 6 * q = (p ++ r ++ [v, v] ++ quartTail env i j v q).length by simp [hr, hQT]; omega,
      vec_app _ _ _ (by simp; omega), List.take_append_of_le_length (by omega), ← hrl, List.take_length]
  have hv2' : vec (S3 ++ B) (p.length + s.d + 2 + 6 * q) q = rho := by
    rw [vec_pre _ _ _ _ (by omega), hv2]
  have hvB : vec (S3 ++ B ++ rho) S3.length 2 = B := by
    rw [vec_pre _ _ _ _ (by simp only [List.length_append, hBl]; omega), vec_app _ _ _ (by omega),
      List.take_of_length_le (by omega)]
  have hv3 : vec (S3 ++ B ++ rho ++ B) (p.length + 2 + q) (s.d - 2 - q) = r.drop (2 + q) := by
    rw [vec_pre _ _ _ _ (by rw [hS6]; omega),
      vec_pre _ _ _ _ (by rw [hS5]; omega),
      vec_pre _ _ _ _ (by omega), ← hS3, show p.length + 2 + q = p.length + (2 + q) by omega, vec_mid,
      vec_pre _ _ _ _ (by omega), vec_slice _ _ _ (by omega), List.take_of_length_le (by simp; omega)]
  have hb0 : (S3 ++ B).getD S3.length 0 = env.ch (j + q) := by
    rw [← Nat.add_zero S3.length, getD_mid, ← hB]; rfl
  have hb1 : (S3 ++ B).getD (S3.length + 1) 0 = env.ch (j + q + 1) := by rw [getD_mid, ← hB]; rfl
  have n1 : p.length + s.d + 2 + 6 * q + q ≤ (S3 ++ B).length ∧ (S3 ++ B).length + q < 2 ^ 64 := by
    rw [hS5]; omega
  have n2 : S3.length + 2 ≤ (S3 ++ B ++ rho).length ∧ (S3 ++ B ++ rho).length + 2 < 2 ^ 64 := by
    rw [hS6, hS3l]; omega
  have n3 : p.length + 2 + q + (s.d - 2 - q) ≤ (S3 ++ B ++ rho ++ B).length ∧
      (S3 ++ B ++ rho ++ B).length + (s.d - 2 - q) < 2 ^ 64 := by
    simp only [List.length_append, hS6, hBl] at *; omega
  have n4 : p.length + 2 + q < 2 ^ 64 ∧ p.length + s.d + 2 + 6 * q + q < 2 ^ 64 ∧ q + 1 < 2 ^ 64 ∧
      s.totalFolds + 2 * l.toNat + 1 < 2 ^ 64 := by omega
  have n5 : ∀ k, k < q → p.length + s.d + 1 + 5 + 6 * k < (p ++ r ++ [v] ++ v :: quartTail env i j v q).length := by
    intro k hk; simp [hQT, hr]; omega
  have n6 : (p ++ r ++ [v] ++ v :: quartTail env i j v q).length + q < 2 ^ 64 := by simp [hQT, hr]; omega
  have u4 : At (L + 1 + 6 * Q + Q + 4) S3.length := by rw [hS3l]; exact uF4
  -- the gathers
  have hg1 : gather (H := Model env) (⟨p ++ r ++ [v] ++ v :: quartTail env i j v q, i + 4 * q, j + q, ok⟩ : Tok env)
      (L + 5) 6 Q = ⟨p ++ r ++ [v] ++ v :: quartTail env i j v q ++ rho, i + 4 * q, j + q, ok⟩ := by
    rw [gather_eq env _ _ _ _ _ _ _ (by intro k hk; rw [u5.eq]; rw [hq] at hk; exact n5 k hk) (by rw [hq]; exact n6),
      ← hrho]
    simp only [hq, u5.eq, UInt64.reduceToNat, St.mk.injEq, and_true, List.append_cancel_left_eq]
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.1 hk
    rw [show p.length + s.d + 1 + 5 + 6 * k = (p ++ r ++ [v]).length + 1 + (6 * k + 4) by simp [hr]; omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [show (p ++ r ++ [v]).length + 1 + (6 * k + 4) - (p ++ r ++ [v]).length = (6 * k + 4) + 1 by omega,
      List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD, quartTail_getD env q i j v k hk']
  have hga1 := gather_vec env (S3 ++ B) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v (quartMsgs env i q) rho +
      Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0) (r.getD 1 0) ((r.drop 2).take q)
        rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L + 1 + 6 * Q) Q _ _ uR hq n1.1 n1.2
  rw [hv2'] at hga1
  have hga2 := gather_vec env (S3 ++ B ++ rho) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v (quartMsgs env i q) rho +
      Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0) (r.getD 1 0) ((r.drop 2).take q)
        rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L + 1 + 6 * Q + Q + 4) 2 S3.length 2 u4 rfl n2.1 n2.2
  rw [hvB] at hga2
  have hga3 := gather_vec env (S3 ++ B ++ rho ++ B) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v
      (quartMsgs env i q) rho + Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0)
        (r.getD 1 0) ((r.drop 2).take q) rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L - d - 1 + 2 + Q) (d - 2 - Q) _ _ ud un n3.1 n3.2
  rw [hv3] at hga3
  have hrhs := layerRhsK_eq env (⟨S3, i + 4 * q + 4, j + q, ok⟩ : Tok env) (L - d - 1 + 2) (L + 1 + 6 * Q) Q d0 nsub
    (tf + 2 * l) (r.getD 0 0) (r.getD 1 0) (fins.getD 0 0) (fins.getD 1 0) (fins.getD 2 0) (fins.getD 3 0)
    (by rw [u2.eq, hq]; exact n4.1) (by rw [uR.eq, hq]; exact n4.2.1) (by rw [hq]; exact n4.2.2.1)
    (by rw [uS.eq]; exact n4.2.2.2)
  simp only [u2.eq, uR.eq, hq, uS.eq, hd0, hn, hv1, hv2] at hrhs
  have e4 : (List.range (4 : UInt64).toNat).map (fun k => env.rs (i + 4 * q + k)) = fins := by
    rw [← hfin]; simp [List.range_succ]
  have e2 : (List.range (2 : UInt64).toNat).map (fun k => env.ch (j + q + k)) = B := by
    rw [← hB]; simp [List.range_succ]
  have u5' : At (L + 1 + 6 * Q + Q + 5) (S3.length + 1) := by rw [hS3l]; exact uF5
  have hTop : top (H := Model env) (quartRounds (H := Model env) (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env) v Q) =
      Radix4FftGkr.chain v (quartMsgs env i q) rho := by
    rw [quartRounds_chain env _ _ _ (by rw [hS, hq]; omega), hq, hrho]
  have hT3 : recvs (H := Model env) (gather (H := Model env) (quartRounds (H := Model env)
      (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env) v Q) (L + 5) 6 Q) 4 = ⟨S3, i + 4 * q + 4, j + q, ok⟩ := by
    rw [quartRounds_eq env _ _ _ (by rw [hS, hq]; omega)]
    simp only [hq]
    rw [hg1, recvs_eq, e4, ← hS3]
    simp
  have G : ∀ (X : List F) (i' j' : Nat) (o : Bool) (k : UInt64) (n : Nat), At k n →
      Ops.get (H := Model env) (⟨X, i', j', o⟩ : Tok env) k = X.getD n 0 := fun X i' j' o k n h => get_eq env _ k n h
  have hadd : ∀ a b : F, Ops.add (H := Model env) a b = a + b := fun _ _ => rfl
  rw [show BinPcsVerify.twBases s.d0 (s.totalFolds + s.finalVars) = s.subs from rfl] at hrhs
  rw [hTop, hT3, G _ _ _ _ _ _ u0, G _ _ _ _ _ _ u1, G _ _ _ _ _ _ uF0, G _ _ _ _ _ _ uF1, G _ _ _ _ _ _ uF2,
    G _ _ _ _ _ _ uF3, g0, g1, hF0, hF 1 (by decide), hF 2 (by decide), hF 3 (by decide), hrhs, hadd, assertZero_eq,
    draws_eq, e2, G _ _ _ _ _ _ u4, G _ _ _ _ _ _ u5', hb0, hb1]
  simp only [UInt64.reduceToNat]
  rw [hga1, hga2, hga3]
  have hf : (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = fin4 env (i + 4 * q) := by
    rw [← hfin]; rfl
  refine ⟨r ++ v :: v :: (quartTail env i j v q ++ (rho ++ fins)) ++ B, ?_, by simp [hr, hQT, hrl, hfl, hBl]; omega⟩
  simp only [lstep, hq', hrho, ← hf, hB]
  rw [← List.append_assoc p, hS3]
  simp only [← List.append_assoc]
  rfl

theorem lstep_length (s : Radix4FftGkr.Spec) (st : LSt F) (l : Nat) (hr : st.r.length = s.d) (hl : 2 * l + 2 ≤ s.d) :
    (lstep env s st l).r.length = s.d := by
  simp [lstep, hr, Radix4FftGkr.Spec.q]; omega

/-- The verifier's state after layers `0 .. m - 1` from `st`. -/
def lsteps (s : Radix4FftGkr.Spec) (st : LSt F) (m : Nat) : LSt F := (List.range m).foldl (lstep env s) st

theorem lsteps_succ (s : Radix4FftGkr.Spec) (st : LSt F) (m : Nat) :
    lsteps env s st (m + 1) = lstep env s (lsteps env s st m) m := by
  simp [lsteps, List.range_succ]

theorem lsteps_length (s : Radix4FftGkr.Spec) (st : LSt F) (hr : st.r.length = s.d) :
    ∀ m, 2 * m ≤ s.d → (lsteps env s st m).r.length = s.d
  | 0, _ => hr
  | m + 1, h => by
    rw [lsteps_succ]; exact lstep_length env s _ m (lsteps_length s st hr m (by omega)) (by omega)

/-- The layers of `fftK`, from the scratch list ending in the point and the claim. -/
theorem fftLayers_eq (s : Radix4FftGkr.Spec) (d d0 nsub tf : UInt64) (hd : d.toNat = s.d)
    (hd0 : d0.toNat = s.d0) (hn : nsub.toNat = s.totalFolds + s.finalVars) (htf : tf.toNat = s.totalFolds)
    (hstep : s.totalFolds + s.d < 2 ^ 63) (p : List F) (st : LSt F) (hr : st.r.length = s.d) :
    ∀ m, 2 * m ≤ s.d → p.length + (m + 1) * (8 * s.d + 9) < 2 ^ 64 →
    ∃ y, (List.range m).foldl (fun t' k => fftLayer (H := Model env) d d0 nsub tf t' (UInt64.ofNat k))
        (⟨p ++ st.r ++ [st.v], st.i, st.j, st.ok⟩ : Tok env) =
      ⟨p ++ y ++ (lsteps env s st m).r ++ [(lsteps env s st m).v], (lsteps env s st m).i,
        (lsteps env s st m).j, (lsteps env s st m).ok⟩ ∧ y.length ≤ m * (8 * s.d + 9)
  | 0, _, _ => ⟨[], by simp [lsteps], by simp⟩
  | m + 1, h, hb => by
    have hb' : p.length + (m + 1) * (8 * s.d + 9) + (8 * s.d + 9) < 2 ^ 64 := by
      rw [Nat.succ_mul (m + 1)] at hb; omega
    obtain ⟨y, hy, hyl⟩ := fftLayers_eq s d d0 nsub tf hd hd0 hn htf hstep p st hr m (by omega) (by omega)
    have hm : (UInt64.ofNat m).toNat = m := u_lt (by omega)
    have hrl := lsteps_length env s st hr m (by omega)
    obtain ⟨z, hz, hzl⟩ := fftLayer_eq env s d d0 nsub tf (UInt64.ofNat m) hd hd0 hn htf (by rw [hm]; omega) hstep
      (p ++ y) (lsteps env s st m) hrl (by
        rw [Nat.succ_mul] at hb'
        simp only [List.length_append, List.length_singleton, hrl]; omega)
    rw [hm] at hz hzl
    refine ⟨y ++ z, ?_, ?_⟩
    · rw [List.range_succ, List.foldl_append, hy, List.foldl_cons, List.foldl_nil, hz, lsteps_succ, List.append_assoc p]
    · have : s.q m ≤ s.d := by simp only [Radix4FftGkr.Spec.q]; omega
      rw [List.length_append, Nat.succ_mul]; simp only [Radix4FftGkr.Spec.q] at *; omega

/-- The layer proofs `l, l + 1, …` the stream holds from position `i`: per round `c0 c2 c3 c4`, then the
    four finals. -/
def layersOf (s : Radix4FftGkr.Spec) : Nat → Nat → Nat → List (Radix4FftGkr.Layer F)
  | 0, _, _ => []
  | n + 1, l, i => ⟨quartMsgs env i (s.q l), fin4 env (i + 4 * s.q l)⟩ :: layersOf s n (l + 1) (i + 4 * s.q l + 4)

omit [CommRing F] [DecidableEq F] in
theorem layersOf_length (s : Radix4FftGkr.Spec) : ∀ n l i, (layersOf env s n l i).length = n
  | 0, _, _ => rfl
  | n + 1, l, i => by rw [layersOf, List.length_cons, layersOf_length s n]

/-- `verifyLayers` on the layers the stream holds is the iterated `lstep`. -/
theorem verifyLayers_eq (s : Radix4FftGkr.Spec) (b : Nat) : ∀ (n l pos : Nat) (st : LSt F), st.j = b + pos →
    (if st.ok then Radix4FftGkr.verifyLayers env.emb s (fun k => env.ch (b + k)) l pos st.r st.v (layersOf env s n l st.i)
      else none) =
      if ((List.range' l n).foldl (lstep env s) st).ok then
        some (((List.range' l n).foldl (lstep env s) st).r, ((List.range' l n).foldl (lstep env s) st).v) else none
  | 0, _, _, _, _ => rfl
  | n + 1, l, pos, st, hj => by
    rw [List.range'_succ, List.foldl_cons, ← verifyLayers_eq s b n (l + 1) (pos + s.q l + 2) (lstep env s st l)
      (by simp only [lstep]; omega)]
    have hq : (quartMsgs env st.i (s.q l)).length = s.q l := by simp [quartMsgs]
    simp only [layersOf, Radix4FftGkr.verifyLayers, hq, ne_eq, not_true_eq_false, ite_false]
    simp only [lstep, ← Nat.add_assoc, ← hj]
    obtain ⟨r, v, i, j, ok⟩ := st
    cases ok
    · simp
    · simp only [ite_true, Bool.true_and, decide_eq_true_eq]

theorem lsteps_pos (s : Radix4FftGkr.Spec) (st : LSt F) : ∀ m,
    (lsteps env s st m).i = st.i + ((List.range m).map fun l => 4 * s.q l + 4).sum ∧
    (lsteps env s st m).j = st.j + ((List.range m).map fun l => s.q l + 2).sum
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    have := lsteps_pos s st m
    rw [lsteps_succ]
    simp only [lstep, this.1, this.2, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- The proof `Radix4FftGkrSpec::verify_in` reads from the stream at position `i`: the codeword's
    claim, then the layers. -/
def fftOf (s : Radix4FftGkr.Spec) (i : Nat) : Radix4FftGkr.Proof F := ⟨env.rs i, layersOf env s s.layers 0 (i + 1)⟩

/-- `Radix4FftGkrSpec::sends`: the values that proof holds. -/
def fftSends (s : Radix4FftGkr.Spec) : Nat := 1 + ((List.range s.layers).map fun l => 4 * s.q l + 4).sum

/-- The state after the FFT-GKR verifier started at stream positions `i`, `j`. -/
def fftSt (s : Radix4FftGkr.Spec) (i j : Nat) (ok : Bool) : LSt F :=
  lsteps env s ⟨(List.range s.d).map fun k => env.ch (j + k), env.rs i, i + 1, j + s.d + s.batchVars, ok⟩ s.layers

/-- The obligation read off that state. -/
def fftOb (s : Radix4FftGkr.Spec) (i j : Nat) (ok : Bool) : Radix4FftGkr.Obligation F :=
  { r0 := (List.range s.d).map fun k => env.ch (j + k)
    rBatch := (List.range s.batchVars).map fun k => env.ch (j + s.d + k)
    rCoeffs := (List.range s.finalVars).map fun k => (fftSt env s i j ok).r.getD (s.d - 1 - k) 0
    cwVal := env.rs i, coeffsVal := (fftSt env s i j ok).v }

theorem fftSt_pos (s : Radix4FftGkr.Spec) (i j : Nat) (ok : Bool) :
    (fftSt env s i j ok).i = i + fftSends s ∧ (fftSt env s i j ok).j = j + UnifiedDyn.fftDraws s := by
  have := lsteps_pos env s
    ⟨(List.range s.d).map fun k => env.ch (j + k), env.rs i, i + 1, j + s.d + s.batchVars, ok⟩ s.layers
  simp only [fftSt, fftSends, UnifiedDyn.fftDraws, this]; omega

/-- **The FFT-GKR verifier's verdict.** -/
theorem fft_verify (s : Radix4FftGkr.Spec) (i j : Nat) (ok : Bool) :
    (if ok then Radix4FftGkr.verify env.emb s (fun k => env.ch (j + k)) (fftOf env s i) else none) =
      if (fftSt env s i j ok).ok then some (fftOb env s i j ok) else none := by
  have h := verifyLayers_eq env s j s.layers 0 (s.d + s.batchVars)
    ⟨(List.range s.d).map fun k => env.ch (j + k), env.rs i, i + 1, j + s.d + s.batchVars, ok⟩ (by simp only; omega)
  rw [← List.range_eq_range'] at h
  simp only [Radix4FftGkr.verify, fftOf, layersOf_length, ne_eq, not_true_eq_false, ite_false]
  change _ = if (fftSt env s i j ok).ok then some ((fftSt env s i j ok).r, (fftSt env s i j ok).v) else none at h
  cases ok
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    cases hs : (fftSt env s i j false).ok
    · rfl
    · rw [hs] at h; simp at h
  · simp only [ite_true] at h ⊢
    rw [h]
    cases hs : (fftSt env s i j true).ok
    · rfl
    · simp only [ite_true, fftOb, Nat.add_assoc]

/-- **`fftK` is `Radix4FftGkr.verify`** (with `fft_verify`). -/
theorem fftK_eq (s : Radix4FftGkr.Spec) (d bv d0 nsub tf nl : UInt64) (hd : d.toNat = s.d)
    (hbv : bv.toNat = s.batchVars) (hd0 : d0.toNat = s.d0) (hn : nsub.toNat = s.totalFolds + s.finalVars)
    (htf : tf.toNat = s.totalFolds) (hnl : nl.toNat = s.layers) (hstep : s.totalFolds + s.d < 2 ^ 63)
    (p : List F) (i j : Nat) (ok : Bool)
    (hb : p.length + s.d + s.batchVars + 1 + (s.layers + 1) * (8 * s.d + 9) < 2 ^ 64) :
    ∃ y, fftK (H := Model env) (⟨p, i, j, ok⟩ : Tok env) d bv d0 nsub tf nl =
      ⟨p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch ++ [env.rs i] ++ y ++ (fftSt env s i j ok).r ++
        [(fftSt env s i j ok).v], (fftSt env s i j ok).i, (fftSt env s i j ok).j, (fftSt env s i j ok).ok⟩ ∧
      y.length ≤ s.layers * (8 * s.d + 9) := by
  have hdb : (d + bv).toNat = s.d + s.batchVars := by rw [u_add (by rw [hd, hbv]; omega), hd, hbv]
  have hK : 8 * s.d + 9 ≤ (s.layers + 1) * (8 * s.d + 9) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hld : 2 * s.layers ≤ s.d := by simp only [Radix4FftGkr.Spec.layers, Radix4FftGkr.Spec.d]; omega
  unfold fftK
  dsimp only
  have hL : (Ops.len (H := Model env) (⟨p, i, j, ok⟩ : Tok env)).toNat = p.length := u_lt (by show p.length < _; omega)
  generalize Ops.len (H := Model env) (⟨p, i, j, ok⟩ : Tok env) = L at hL ⊢
  have hD : draws (H := Model env) (⟨p, i, j, ok⟩ : Tok env) (d + bv) =
      ⟨p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch, i, j + s.d + s.batchVars, ok⟩ := by
    rw [draws_eq, hdb]
    simp only [fftOb, List.append_assoc, St.mk.injEq, List.append_cancel_left_eq, and_true, true_and]
    refine ⟨?_, by omega⟩
    rw [List.range_add, List.map_append, List.map_map]
    simp only [Function.comp_def, Nat.add_assoc]
  have hR : Ops.recv (H := Model env) (⟨p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch, i,
      j + s.d + s.batchVars, ok⟩ : Tok env) = ⟨p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch ++ [env.rs i],
        i + 1, j + s.d + s.batchVars, ok⟩ := rfl
  have h0 : (fftOb env s i j ok).r0.length = s.d := by simp [fftOb]
  have h1 : (fftOb env s i j ok).rBatch.length = s.batchVars := by simp [fftOb]
  obtain ⟨P, hP⟩ : ∃ P, p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch ++ [env.rs i] = P := ⟨_, rfl⟩
  have hPl : P.length = p.length + s.d + s.batchVars + 1 := by rw [← hP]; simp [h0, h1]; omega
  have hv : vec P p.length s.d = (fftOb env s i j ok).r0 := by
    rw [← hP, List.append_assoc, List.append_assoc, vec_app _ _ _ (by simp [h0]),
      List.take_append_of_le_length (by omega), ← h0, List.take_length]
  rw [hD, hR, hP, gather_eq env _ _ _ _ _ _ _ (by intro k hk; simp only [UInt64.reduceToNat]; omega) (by omega)]
  simp only [UInt64.reduceToNat, hL, hd, map_vec, hv]
  have hc : Ops.get (H := Model env) (⟨P ++ (fftOb env s i j ok).r0, i + 1, j + s.d + s.batchVars, ok⟩ : Tok env)
      (L + d + bv) = env.rs i := by
    rw [get_eq env _ _ (p.length + s.d + s.batchVars) (by
      rw [u_add (by rw [u_add (by omega)]; omega), u_add (by omega)]; omega)]
    show (P ++ _).getD _ 0 = _
    rw [getD_pre (by omega), ← hP, show p.length + s.d + s.batchVars =
      (p ++ (fftOb env s i j ok).r0 ++ (fftOb env s i j ok).rBatch).length + 0 by simp [h0, h1]; omega, getD_mid]
    rfl
  rw [hc, loop_eq, hnl]
  exact fftLayers_eq env s d d0 nsub tf hd hd0 hn htf hstep P
    ⟨(fftOb env s i j ok).r0, env.rs i, i + 1, j + s.d + s.batchVars, ok⟩ h0 s.layers hld (by omega)

#assert_std_axioms fftLayer_eq fftLayers_eq verifyLayers_eq fftSt_pos fft_verify fftK_eq

end Dsig.Verifier.UnifiedCDyn

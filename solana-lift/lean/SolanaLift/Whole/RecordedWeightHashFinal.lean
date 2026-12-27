-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightHashPart1

/-!
# Phases C & D and complete `wpG` specification of `hashWeightsG` (`Wired.lean`)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

section HashPhases
variable (E : Env) (I : Bytes) (w : Nat)

private theorem eqPoints_comm_len (xs ys : List Ext) (h : xs.length = ys.length) :
    eqPoints xs ys = eqPoints ys xs := by
  rw [← mle_eqTab _ _ h, mle_eqTab_comm _ _ h, mle_eqTab _ _ h.symm]

/-- Helper for the `for j in [6:k]` high-bit product in `side`. -/
private theorem step_colHighBits (d xA xbA first k : Nat) (hk : 6 ≤ k)
    {b : Build} {s : VSt} {xr : List Ext} {v0 : Ext} (hxr_len : xr.length = k)
    (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w))
    (hd : s.elts d = some v0)
    (hxr : ∀ j, ∀ h : j < k, s.elts (xA + 24 * 11 + 24 * j) = some (xr[j]'(by omega)) ∧
      (xA + 24 * 11 + 24 * j + 24 ≤ d ∨ d + 24 ≤ xA + 24 * 11 + 24 * j))
    (hco : ∀ j, ∀ h : j < k, s.elts (xbA + 48 * (11 + j)) = some (CommRingOps.sub one (xr[j]'(by omega))) ∧
      (xbA + 48 * (11 + j) + 24 ≤ d ∨ d + 24 ≤ xbA + 48 * (11 + j))) :
    wpG (for j in [6:k] do
          mulTo d d (if (first >>> j) % 2 = 1 then xA + 24 * 11 + 24 * j else xbA + 48 * (11 + j)))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts d = some (CommRingOps.mul v0 (eqTab (xr.drop 6) (first / 64))) ∧
          KeptOut d (d + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let stepF (acc : Ext) (j : Nat) : Ext :=
    CommRingOps.mul acc (if (first >>> (6 + j)) % 2 = 1 then xr.getD (6 + j) zero
      else CommRingOps.sub one (xr.getD (6 + j) zero))
  have hfold_mul : ∀ m (a : Ext), (List.range m).foldl stepF a =
      CommRingOps.mul a ((List.range m).foldl stepF one) := by
    intro m
    induction m with
    | zero => intro a; simp [mul_one]
    | succ m ih =>
      intro a
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih a]
      simp only [stepF, mul_assoc]
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts d = some ((List.range i).foldl stepF v0) ∧
      KeptOut d (d + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 6 k () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      rw [hfold_mul, col_high_bits_eq xr first (k - 6) (by omega),
          show (xr.drop 6).take (k - 6) = xr.drop 6 by rw [List.take_of_length_le (by simp [hxr_len])]] at hdx
      exact ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, hd, keptOut_refl _ _ _, rfl⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hj : 6 + i < k := by omega
  have hget : xr.getD (6 + i) zero = xr[6 + i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hval : sx.elts (if (first >>> (6 + i)) % 2 = 1 then xA + 24 * 11 + 24 * (6 + i) else xbA + 48 * (11 + (6 + i))) =
      some (if (first >>> (6 + i)) % 2 = 1 then xr.getD (6 + i) zero else CommRingOps.sub one (xr.getD (6 + i) zero)) := by
    rw [hget]
    split
    · exact (hkx.1 _ (hxr (6 + i) hj).2).trans (hxr (6 + i) hj).1
    · exact (hkx.1 _ (hco (6 + i) hj).2).trans (hco (6 + i) hj).1
  rw [wpG_bind]
  refine wpG_mono (mulTo d d _) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w d d _ hw hdx hval)
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · rw [primitiveSteps_append, afterSteps_append, hv1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hkx hk1
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Helper for `side first rows places` in `hashWeightsG`'s column block. -/
private theorem step_colSide (p : Plan) (oneA xA xbA wordA first rowsA placesA : Nat)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext} {rv pv : List Ext} {wv : Ext}
    (hk6 : 6 ≤ p.k) (hp : X.p.length = 6) (hr : X.r.length = p.k)
    (hrv : rv.length = 6) (hpv : pv.length = 6)
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ w))
    (h1 : s.elts oneA = some one ∧ (oneA + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ oneA))
    (hwd : s.elts wordA = some wv ∧ (wordA + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ wordA))
    (hxp : ∀ i, ∀ h : i < 6, s.elts (xA + 24 * 5 + 24 * i) = some (X.p[i]'(by omega)) ∧
      (xA + 24 * 5 + 24 * i + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ xA + 24 * 5 + 24 * i))
    (hxr : ∀ i, ∀ h : i < p.k, s.elts (xA + 24 * 11 + 24 * i) = some (X.r[i]'(by omega)) ∧
      (xA + 24 * 11 + 24 * i + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ xA + 24 * 11 + 24 * i))
    (hco : ∀ i, ∀ h : i < p.k, s.elts (xbA + 48 * (11 + i)) = some (CommRingOps.sub one (X.r[i]'(by omega))) ∧
      (xbA + 48 * (11 + i) + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ xbA + 48 * (11 + i)))
    (hrows : ∀ i, ∀ h : i < 6, s.elts (rowsA + 24 * i) = some (rv[i]'(by omega)) ∧
      (rowsA + 24 * i + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ rowsA + 24 * i))
    (hplaces : ∀ i, ∀ h : i < 6, s.elts (placesA + 24 * i) = some (pv[i]'(by omega)) ∧
      (placesA + 24 * i + 24 ≤ b.next ∨ b.next + 24 * 7 ≤ placesA + 24 * i)) :
    wpG (do
          let d ← fMulNew wordA (← eqOf oneA placesA (xA + 24 * 5) 6)
          mulTo d d (← eqOf oneA rowsA (xA + 24 * 11) 6)
          for j in [6 : p.k] do
            mulTo d d (if (first >>> j) % 2 = 1 then xA + 24 * 11 + 24 * j else xbA + 48 * (11 + j))
          return d)
      (fun d b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next + 72 ∧
          b'.next = b.next + 24 * 7 ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts d = some (CommRingOps.mul (CommRingOps.mul wv (mle (eqTab X.p) pv))
            (CommRingOps.mul (mle (eqTab (X.r.take 6)) rv) (eqTab (X.r.drop 6) (first / 64)))) ∧
          KeptOut b.next (b.next + 24 * 7) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  rw [wpG_bind]
  refine wpG_mono (eqOf oneA placesA (xA + 24 * 5) 6)
    (fun e1 b1 ⟨t1, hs1, he1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b
    (step_eqOf E I w oneA placesA (xA + 24 * 5) 6 (by omega) h1.1 (by omega) hpv hp
      (fun j hj => (hplaces j hj).1) (fun j hj => (hxp j hj).1)
      (fun j hj => by have := (hplaces j hj).2; omega) (fun j hj => by have := (hxp j hj).2; omega))
  subst he1
  let s1 := afterSteps E I s (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (fMulNew wordA N)
    (fun d b2 ⟨t2, hs2, hd2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_fMulNew E I w wordA N (by rw [hn1]; omega) ((hk1.1 _ (by omega)).trans hwd.1) hv1)
  rw [hn1] at hd2 hn2 hk2
  subst hd2
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk12 : KeptOut N (N + 96) s s2 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1) (keptOut_mono (by omega) (Nat.le_refl _) hk2)
  rw [wpG_bind]
  have htake6 : (X.r.take 6).length = 6 := by rw [List.length_take, hr]; omega
  refine wpG_mono (eqOf oneA rowsA (xA + 24 * 11) 6)
    (fun e2 b3 ⟨t3, hs3, he2, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_eqOf E I w oneA rowsA (xA + 24 * 11) 6 (by rw [hn2]; omega)
      ((hk12.1 _ (by omega)).trans h1.1) (by rw [hn2]; omega) hrv htake6
      (fun j hj => (hk12.1 _ (by have := (hrows j hj).2; omega)).trans (hrows j hj).1)
      (fun j hj => by
        rw [List.getElem_take]
        exact (hk12.1 _ (by have := (hxr j (by omega)).2; omega)).trans (hxr j (by omega)).1)
      (fun j hj => by rw [hn2]; have := (hrows j hj).2; omega)
      (fun j hj => by rw [hn2]; have := (hxr j (by omega)).2; omega))
  rw [hn2] at he2 hn3 hk3
  subst he2
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  have hk123 : KeptOut N (N + 24 * 7) s s3 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk12) (keptOut_mono (by omega) (by omega) hk3)
  rw [wpG_bind]
  refine wpG_mono (mulTo (N + 72) (N + 72) (N + 96))
    (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3
    (step_mulTo E I w (N + 72) (N + 72) (N + 96) (by omega) ((hk3.1 _ (by omega)).trans hv2) hv3)
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  have hk1234 : KeptOut N (N + 24 * 7) s s4 :=
    keptOut_trans hk123 (keptOut_mono (by omega) (by omega) hk4)
  rw [wpG_bind]
  refine wpG_mono _ (fun _ b5 ⟨t5, hs5, hn5, hm5, hv5, hk5, hi5⟩ => ?_) b4
    (step_colHighBits E I w (N + 72) xA xbA first p.k hk6 hr (by omega) hv4
      (fun j hj => ⟨(hk1234.1 _ (hxr j hj).2).trans (hxr j hj).1, by have := (hxr j hj).2; omega⟩)
      (fun j hj => ⟨(hk1234.1 _ (hco j hj).2).trans (hco j hj).1, by have := (hco j hj).2; omega⟩))
  rw [wpG_pure]
  refine ⟨t1 ++ (t2 ++ t3 ++ t4 ++ t5), by simp only [hs5, hs4, hs3, hs2, hs1, List.append_assoc],
    rfl, by rw [hn5, hn4, hn3], by rw [hm5, hm4, hm3, hm2, hm1], ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ (t2 ++ t3 ++ t4 ++ t5))) = afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev, hv5]
    congr 1
    rw [eqPoints_comm_len pv X.p (by rw [hp, hpv]), eqPoints_comm_len rv (X.r.take 6) (by rw [htake6, hrv]),
        ← mle_eqTab X.p pv (by rw [hp, hpv]), ← mle_eqTab (X.r.take 6) rv (by rw [htake6, hrv])]
    field_alg
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ (t2 ++ t3 ++ t4 ++ t5))) = afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hk1234 (keptOut_mono (by omega) (by omega) hk5)
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi1, hi2, hi3, hi4, hi5]; rfl

/-! ## Complete evaluation of `hashWeightsG` -/


set_option maxHeartbeats 600000 in
private theorem step_hashPhaseC (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA N : Nat)
    {b22 : Build} {s22 : VSt} {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext}
    (hbn : b22.next = N + 24 * (207 + 3 * p.k))
    (hw : 24 ≤ N ∧ (w + 24 ≤ N ∨ N + 24 * hashWeightRooms p ≤ w))
    (hin22 : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA N (N + 24 * hashWeightRooms p)
      γ X zc zw zp ki ku ke s22)
    (hgam22 : ∀ j, j < 44 → s22.elts (N + 24 * j) = some (ringPow γ j)) :
    wpG (hashPhaseC p oneA naughtA xA zhA N (N + 24 * 44) (N + 24 * 45)) (fun flagsA b' =>
      ∃ tail, b'.steps.toList = b22.steps.toList ++ tail ∧
        flagsA = N + 24 * (223 + 3 * p.k) ∧
        b'.next = N + 24 * (246 + 3 * p.k) ∧ b'.marks = b22.marks ∧
        let s' := afterSteps E I s22 (primitiveSteps tail)
        s'.elts flagsA = some (Weigh.flagsW X zw γ) ∧
        KeptH (N + 24 * 44) (N + 24 * (207 + 3 * p.k)) (N + 24 * (246 + 3 * p.k)) s22 s' ∧
        inputs E I w (primitiveSteps tail) s22 = []) b22 := by
  let H := 24 * hashWeightRooms p
  have hH_ge : 24 * (250 + 3 * p.k) ≤ H := by unfold H hashWeightRooms; split <;> omega
  have hk5 : 5 ≤ p.k := hin22.hk
  let sc := N + 24 * 44
  let fA := N + 24 * 45
  have hxp3 : (X.p.take 3).length = 3 := by rw [List.length_take, hin22.hp]; decide
  have hxp3' : (X.p.drop 3).length = 3 := by rw [List.length_drop, hin22.hp]
  unfold hashPhaseC
  rw [wpG_bind]
  refine wpG_mono (eqTableNew (xA + 24 * 5) 3)
    (fun lowA b23 ⟨t23, hs23, hlow, hn23, hm23, hlow_val, hk23, hi23⟩ => ?_) b22
    (step_eqTableNew E I w (xA + 24 * 5) 3 (s := s22) (by rw [hbn]; omega) hxp3
      (fun j hj => by rw [List.getElem_take]; exact (hin22.hxp j (by omega)).1))
  rw [hbn] at hlow hn23 hk23; subst hlow
  let lowA := N + 24 * (207 + 3 * p.k)
  let s23 := afterSteps E I s22 (primitiveSteps t23)
  have hin23 := hin22.kept (keptOut_mono (by omega) (by omega) hk23)
  have hn23' : b23.next = N + 24 * (215 + 3 * p.k) := by rw [hn23]; omega
  rw [wpG_bind]
  refine wpG_mono (eqTableNew (xA + 24 * 5 + 72) 3)
    (fun highA b24 ⟨t24, hs24, hhigh, hn24, hm24, hhigh_val, hk24', hi24⟩ => ?_) b23
    (step_eqTableNew E I w (xA + 24 * 5 + 72) 3 (s := s23) (by rw [hn23']; omega) hxp3'
      (fun j hj => by
        rw [List.getElem_drop, show xA + 24 * 5 + 72 + 24 * j = xA + 24 * 5 + 24 * (3 + j) by omega]
        exact (hin23.hxp (3 + j) (by omega)).1))
  rw [hn23'] at hhigh hn24 hk24'; subst hhigh
  let highA := N + 24 * (215 + 3 * p.k)
  let s24 := afterSteps E I s23 (primitiveSteps t24)
  have hgam24 : ∀ j, j < 44 → s24.elts (N + 24 * j) = some (ringPow γ j) := fun j hj =>
    (hk24'.1 _ (by omega)).trans ((hk23.1 _ (by omega)).trans (hgam22 j hj))
  have hin24 := hin23.kept (keptOut_mono (by omega) (by omega) hk24')
  have hn24' : b24.next = N + 24 * (223 + 3 * p.k) := by rw [hn24]; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn24']
  let flagsA := N + 24 * (223 + 3 * p.k)
  refine wpG_mono (copyTo flagsA naughtA) (fun _ b25 ⟨t25, hs25, hn25, hm25, hfl0, hk25, hi25⟩ => ?_) _
    (step_copyTo E I w flagsA naughtA (by unfold flagsA; omega) hin24.h0.1)
  let s25 := afterSteps E I s24 (primitiveSteps t25)
  rw [wpG_bind]
  refine wpG_mono (for x in [(35, 3), (36, 4), (37, 5), (38, 6)] do mulAddTo flagsA (N + 24 * x.1) (lowA + 24 * x.2))
    (fun _ b26 ⟨t26, hs26, hn26, hm26, hfl1, hk26, hi26⟩ => ?_) b25
    (step_mulAddList E I w flagsA (fun x : Nat × Nat => N + 24 * x.1) (fun x => lowA + 24 * x.2)
      [(35, 3), (36, 4), (37, 5), (38, 6)]
      (va := fun x => ringPow γ x.1) (vb := fun x => eqTab (X.p.take 3) x.2)
      (by unfold flagsA; omega) hfl0
      (fun x hx => by
        have hx1 : x.1 < 44 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hk25.1 _ (by unfold flagsA; omega)).trans (hgam24 x.1 hx1), by unfold flagsA; omega⟩)
      (fun x hx => by
        have hx2 : x.2 < 8 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hk25.1 _ (by unfold flagsA lowA; omega)).trans ((hk24'.1 _ (by unfold lowA; omega)).trans (hlow_val x.2 hx2)),
          by unfold flagsA lowA; omega⟩))
  let s26 := afterSteps E I s25 (primitiveSteps t26)
  have hh0 : s24.elts highA = some (eqTab (X.p.drop 3) 0) := by simpa [highA] using hhigh_val 0 (by decide)
  have hh3 : s24.elts (highA + 72) = some (eqTab (X.p.drop 3) 3) := by simpa [highA] using hhigh_val 3 (by decide)
  rw [wpG_bind]
  refine wpG_mono (mulTo flagsA flagsA highA) (fun _ b27 ⟨t27, hs27, hn27, hm27, hfl2, hk27, hi27⟩ => ?_) b26
    (step_mulTo E I w flagsA flagsA highA (by unfold flagsA; omega) hfl1
      ((hk26.1 _ (by unfold flagsA highA; omega)).trans ((hk25.1 _ (by unfold flagsA highA; omega)).trans hh0)))
  let s27 := afterSteps E I s26 (primitiveSteps t27)
  have hk_24_27 : KeptOut flagsA (flagsA + 24) s24 s27 := keptOut_trans hk25 (keptOut_trans hk26 hk27)
  rw [wpG_bind]
  refine wpG_mono (copyTo sc naughtA) (fun _ b28 ⟨t28, hs28, hn28, hm28, ht0, hk28, hi28⟩ => ?_) b27
    (step_copyTo E I w sc naughtA (by unfold sc; omega) ((hk_24_27.1 _ (by unfold flagsA; have := hin24.h0.2; omega)).trans hin24.h0.1))
  let s28 := afterSteps E I s27 (primitiveSteps t28)
  rw [wpG_bind]
  refine wpG_mono (for x in [(32, 1), (39, 2), (40, 3), (41, 4)] do mulAddTo sc (N + 24 * x.1) (lowA + 24 * x.2))
    (fun _ b29 ⟨t29, hs29, hn29, hm29, ht1, hk29, hi29⟩ => ?_) b28
    (step_mulAddList E I w sc (fun x : Nat × Nat => N + 24 * x.1) (fun x => lowA + 24 * x.2)
      [(32, 1), (39, 2), (40, 3), (41, 4)]
      (va := fun x => ringPow γ x.1) (vb := fun x => eqTab (X.p.take 3) x.2)
      (by unfold sc; omega) ht0
      (fun x hx => by
        have hx1 : x.1 < 44 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hk28.1 _ (by unfold sc; omega)).trans ((hk_24_27.1 _ (by unfold flagsA; omega)).trans (hgam24 x.1 hx1)),
          by unfold sc; omega⟩)
      (fun x hx => by
        have hx2 : x.2 < 8 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hk28.1 _ (by unfold sc lowA; omega)).trans ((hk_24_27.1 _ (by unfold flagsA lowA; omega)).trans
          ((hk24'.1 _ (by unfold lowA; omega)).trans (hlow_val x.2 hx2))), by unfold sc lowA; omega⟩))
  let s29 := afterSteps E I s28 (primitiveSteps t29)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo flagsA sc (highA + 72)) (fun _ b30 ⟨t30, hs30, hn30, hm30, hfl3, hk30, hi30⟩ => ?_) b29
    (step_mulAddTo E I w flagsA sc (highA + 72) (by unfold flagsA; omega)
      ((hk29.1 _ (by unfold sc flagsA; omega)).trans ((hk28.1 _ (by unfold sc flagsA; omega)).trans hfl2))
      ht1
      ((hk29.1 _ (by unfold sc highA; omega)).trans ((hk28.1 _ (by unfold sc highA; omega)).trans
        ((hk_24_27.1 _ (by unfold flagsA highA; omega)).trans hh3))))
  let s30 := afterSteps E I s29 (primitiveSteps t30)
  have hk_24_30 : KeptH sc flagsA (flagsA + 24) s24 s30 :=
    keptH_trans (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk_24_27)
      (keptH_trans (keptH_of_scratch (Nat.le_refl _) (by omega) hk28)
        (keptH_trans (keptH_of_scratch (Nat.le_refl _) (by omega) hk29)
          (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk30)))
  have hin30 := hin24.kept (keptOut_mono (Nat.le_refl _) (by unfold flagsA; omega) (keptOut_of_keptH (N := N) (by unfold sc; omega) (by unfold sc flagsA; omega) (by unfold flagsA; omega) hk_24_30))
  have hn30' : b30.next = N + 24 * (224 + 3 * p.k) := by rw [hn30, hn29, hn28, hn27, hn26, hn25]; dsimp only; omega
  rw [wpG_bind]
  refine wpG_mono (shiftTableG oneA naughtA 6 (fun i => if i < 5 then some (zhA + 24 * p.k + 24 * i) else none)
      (fun i => xA + 24 * 5 + 24 * i))
    (fun endsA b31 ⟨t31, hs31, hendsA, hn31, hm31, hends_val, hk31, hi31⟩ => ?_) b30
    (step_shiftTableG E I w oneA naughtA 6 _ _ (as := zw ++ [zero]) (cs := X.p)
      (by rw [hn30']; omega) hin30.h1.1 hin30.h0.1
      (by rw [hn30']; have := hin30.h1.2; omega) (by rw [hn30']; have := hin30.h0.2; omega)
      (by simp [hin22.hzw]) hin22.hp
      (fun i hi => by
        by_cases h5 : i < 5
        · rw [ite_eq_left h5]
          refine ⟨?_, by rw [hn30']; have := (hin30.hzhw i h5).2; omega⟩
          rw [List.getElem_append_left (by rw [hin22.hzw]; exact h5)]
          exact (hin30.hzhw i h5).1
        · rw [ite_eq_right h5]
          have : i = 5 := by omega
          subst this; simp [hin22.hzw])
      (fun i hi => ⟨(hin30.hxp i hi).1, by rw [hn30']; have := (hin30.hxp i hi).2; omega⟩))
  rw [hn30'] at hendsA hn31 hk31; subst hendsA
  let endsA := N + 24 * (224 + 3 * p.k)
  let s31 := afterSteps E I s30 (primitiveSteps t31)
  have hin31 := hin30.kept (keptOut_mono (by omega) (by omega) hk31)
  rw [wpG_bind]
  refine wpG_mono (shiftTo p oneA naughtA fA endsA 8 6)
    (fun _ b32 ⟨t32, hs32, hn32, hm32, hf_ends, _, hk32, hi32⟩ => ?_) b31
    (step_shiftTo E I w p oneA naughtA fA endsA 8 6 (as := zw ++ [zero]) (cs := X.p)
      (by unfold fA; omega) hin31.h1.1 hin31.h0.1 (by unfold fA; have := hin31.h0.2; omega)
      hends_val (fun i hi => by unfold endsA fA; omega))
  let s32 := afterSteps E I s31 (primitiveSteps t32)
  have hf_ends' : s32.elts fA = some (sumTo (fun b => CommRingOps.mul (eqTab zw b) (eqTab X.p (8 + b))) 32) := by
    rw [hf_ends]; apply congrArg some
    exact shiftFold_ends zw X.p hin22.hzw hin22.hp
  rw [wpG_bind]
  refine wpG_mono (mulAddTo flagsA (N + 24 * 33) fA)
    (fun _ b33 ⟨t33, hs33, hn33, hm33, hfl4, hk33, hi33⟩ => ?_) b32
    (step_mulAddTo E I w flagsA (N + 24 * 33) fA (by unfold flagsA; omega)
      ((hk32.1 _ (by unfold fA flagsA; omega)).trans ((hk31.1 _ (by unfold flagsA; omega)).trans hfl3))
      ((hk32.1 _ (by unfold fA; omega)).trans ((hk31.1 _ (by omega)).trans
        ((hk_24_30.1 _ (by unfold sc; omega) (by unfold flagsA; omega)).trans (hgam24 33 (by decide)))))
      hf_ends')
  let s33 := afterSteps E I s32 (primitiveSteps t33)
  have hin33 := hin31.kept (keptOut_trans (keptOut_mono (by unfold fA; omega) (by unfold fA; omega) hk32)
    (keptOut_mono (by unfold flagsA; omega) (by unfold flagsA; omega) hk33))
  have hn33' : b33.next = N + 24 * (243 + 3 * p.k) := by rw [hn33, hn32, hn31]; omega
  rw [wpG_bind]
  refine wpG_mono (eqOf oneA (zhA + 24 * p.k) (xA + 24 * 5) 5)
    (fun takenA b34 ⟨t34, hs34, htak, hn34, hm34, htak_val, hk34, hi34⟩ => ?_) b33
    (step_eqOf E I w oneA (zhA + 24 * p.k) (xA + 24 * 5) 5 (as := zw) (cs := X.p.take 5)
      (by rw [hn33']; omega) hin33.h1.1
      (by rw [hn33']; have := hin33.h1.2; omega) hin22.hzw (by rw [List.length_take, hin22.hp]; decide)
      (fun j hj => (hin33.hzhw j hj).1)
      (fun j hj => by rw [List.getElem_take]; exact (hin33.hxp j (by omega)).1)
      (fun j hj => by rw [hn33']; have := (hin33.hzhw j hj).2; omega)
      (fun j hj => by rw [hn33']; have := (hin33.hxp j (by omega)).2; omega))
  rw [hn33'] at htak hn34 hk34; subst htak
  let takA := N + 24 * (243 + 3 * p.k)
  let s34 := afterSteps E I s33 (primitiveSteps t34)
  rw [wpG_bind]
  refine wpG_mono (mulTo takA takA (xA + 24 * 5 + 24 * 5))
    (fun _ b35 ⟨t35, hs35, hn35, hm35, htak2, hk35, hi35⟩ => ?_) b34
    (step_mulTo E I w takA takA (xA + 24 * 5 + 24 * 5) (by unfold takA; omega) htak_val
      ((hk34.1 _ (by have := (hin33.hxp 5 (by decide)).2; omega)).trans (hin33.hxp 5 (by decide)).1))
  let s35 := afterSteps E I s34 (primitiveSteps t35)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo flagsA (N + 24 * 34) takA)
    (fun _ b36 ⟨t36, hs36, hn36, hm36, hfl5, hk36, hi36⟩ => ?_) b35
    (step_mulAddTo E I w flagsA (N + 24 * 34) takA (by unfold flagsA; omega)
      ((hk35.1 _ (by unfold takA flagsA; omega)).trans ((hk34.1 _ (by unfold flagsA; omega)).trans hfl4))
      ((hk35.1 _ (by unfold takA; omega)).trans ((hk34.1 _ (by omega)).trans
        ((hk33.1 _ (by unfold flagsA; omega)).trans ((hk32.1 _ (by unfold fA; omega)).trans
        ((hk31.1 _ (by omega)).trans ((hk_24_30.1 _ (by unfold sc; omega) (by unfold flagsA; omega)).trans (hgam24 34 (by decide))))))))
      htak2)
  let s36 := afterSteps E I s35 (primitiveSteps t36)
  have hk_22_36 : KeptH sc (N + 24 * (207 + 3 * p.k)) (N + 24 * (246 + 3 * p.k)) s22 s36 :=
    keptH_trans (keptH_of_out (Nat.le_refl _) (by omega) hk23)
      (keptH_trans (keptH_of_out (by omega) (by omega) hk24')
        (keptH_trans (keptH_mono (by unfold flagsA; omega) (by unfold flagsA; omega) hk_24_30)
          (keptH_trans (keptH_of_out (by omega) (by omega) hk31)
            (keptH_trans (keptH_of_scratch (by unfold sc fA; omega) (by unfold sc fA; omega) hk32)
              (keptH_trans (keptH_of_out (by unfold flagsA; omega) (by unfold flagsA; omega) hk33)
                (keptH_trans (keptH_of_out (by omega) (by omega) hk34)
                  (keptH_trans (keptH_of_out (by unfold takA; omega) (by unfold takA; omega) hk35)
                    (keptH_of_out (by unfold flagsA; omega) (by unfold flagsA; omega) hk36))))))))
  rw [wpG_pure]
  let tC := t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35 ++ t36
  have hevC : afterSteps E I s22 (primitiveSteps tC) = s36 := by
    simp only [tC, primitiveSteps_append, afterSteps_append]; rfl
  refine ⟨tC, ?_, rfl, by rw [hn36, hn35, hn34]; omega,
    by rw [hm36, hm35, hm34, hm33, hm32, hm31, hm30, hm29, hm28, hm27, hm26, hm25, hm24, hm23],
    ?_, ?_, ?_⟩
  · simp only [tC, hs36, hs35, hs34, hs33, hs32, hs31, hs30, hs29, hs28, hs27, hs26, hs25, hs24, hs23, List.append_assoc]
  · rw [hevC, hfl5]; exact congrArg some (flagsW_eq X zw hin22.hp hin22.hzw γ)
  · rw [hevC]; exact hk_22_36
  · simp only [tC, primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi23, hi24, hi25, hi26, hi27, hi28, hi29, hi30, hi31, hi32, hi33, hi34, hi35, hi36]; rfl

/-! ## Phase D proof -/

set_option maxHeartbeats 800000 in
private theorem step_hashPhaseD (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA N : Nat)
    {b36 : Build} {s36 : VSt} {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext}
    (hk6 : p.cols.isSome = true → 6 ≤ p.k)
    (hbn : b36.next = N + 24 * (246 + 3 * p.k))
    (hw : 24 ≤ N ∧ (w + 24 ≤ N ∨ N + 24 * hashWeightRooms p ≤ w))
    (hin36 : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA N (N + 24 * hashWeightRooms p)
      γ X zc zw zp ki ku ke s36)
    (hgam36 : ∀ j, j < 44 → s36.elts (N + 24 * j) = some (ringPow γ j))
    (hr0 : s36.elts (N + 24 * (48 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 0))
    (hr1 : s36.elts (N + 24 * (49 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 1))
    (hr2 : s36.elts (N + 24 * (51 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 2))
    (hew36 : s36.elts (N + 24 * (56 + 3 * p.k)) = some (mle (eqTab zw) X.w))
    (hep36 : s36.elts (N + 24 * (59 + 3 * p.k)) = some (mle (eqTab zp) X.p))
    (hplane36 : ∀ y, 1 ≤ y → y < 5 → s36.elts (N + 24 * (124 + 3 * p.k) + 24 * y) = some (Weigh.wordW X zw (fun b => b % 5 + 5 * y)))
    (hbef36 : s36.elts (N + 24 * (129 + 3 * p.k)) = some (Weigh.wordW X zw (fun b => (b + 4) % 5)))
    (haft36 : s36.elts (N + 24 * (130 + 3 * p.k)) = some (Weigh.wordW X zw (fun b => (b + 1) % 5)))
    (hone36 : s36.elts (N + 24 * (175 + 3 * p.k)) = some (Weigh.turned X.p zp 1))
    (hchi36 : s36.elts (N + 24 * (201 + 3 * p.k)) = some (Weigh.chiH X zw zp γ (fun b => b % 25)))
    (hchis36 : ∀ y, 1 ≤ y → y < 5 → s36.elts (N + 24 * (202 + 3 * p.k) + 24 * y) = some (Weigh.chiH X zw zp γ (fun b => b % 5 + 5 * y)))
    (hflags36 : s36.elts (N + 24 * (223 + 3 * p.k)) = some (Weigh.flagsW X zw γ)) :
    wpG (hashPhaseD p oneA naughtA xA xbA blocksA kappaA
      N (N + 24 * 44) (N + 24 * (48 + 3 * p.k)) (N + 24 * (49 + 3 * p.k)) (N + 24 * (51 + 3 * p.k))
      (N + 24 * (56 + 3 * p.k)) (N + 24 * (59 + 3 * p.k)) (N + 24 * (124 + 3 * p.k))
      (N + 24 * (129 + 3 * p.k)) (N + 24 * (130 + 3 * p.k)) (N + 24 * (175 + 3 * p.k))
      (N + 24 * (201 + 3 * p.k)) (N + 24 * (202 + 3 * p.k)) (N + 24 * (223 + 3 * p.k))) (fun total b' =>
      ∃ tail, b'.steps.toList = b36.steps.toList ++ tail ∧
        total = N + 24 * (249 + 3 * p.k) ∧
        b'.next = N + 24 * hashWeightRooms p ∧ b'.marks = b36.marks ∧
        let s' := afterSteps E I s36 (primitiveSteps tail)
        s'.elts total = some (hashExpected p γ X zc zw zp ki ku ke) ∧
        KeptH (N + 24 * 44) (N + 24 * (246 + 3 * p.k)) (N + 24 * hashWeightRooms p) s36 s' ∧
        inputs E I w (primitiveSteps tail) s36 = []) b36 := by
  let H := 24 * hashWeightRooms p
  have hhr : Plan.hashReads = 42 := rfl
  have hH_ge : 24 * (250 + 3 * p.k) ≤ H := by unfold H hashWeightRooms; split <;> omega
  have hk5 : 5 ≤ p.k := hin36.hk
  let sc := N + 24 * 44
  let r0A := N + 24 * (48 + 3 * p.k)
  let r1A := N + 24 * (49 + 3 * p.k)
  let r2A := N + 24 * (51 + 3 * p.k)
  let ewA := N + 24 * (56 + 3 * p.k)
  let epA := N + 24 * (59 + 3 * p.k)
  let planeA := N + 24 * (124 + 3 * p.k)
  let befA := N + 24 * (129 + 3 * p.k)
  let aftA := N + 24 * (130 + 3 * p.k)
  let one_A := N + 24 * (175 + 3 * p.k)
  let chiA := N + 24 * (201 + 3 * p.k)
  let chisA := N + 24 * (202 + 3 * p.k)
  let flagsA := N + 24 * (223 + 3 * p.k)
  unfold hashPhaseD
  rw [wpG_bind]
  refine wpG_mono (fMulNew (N + 24 * 0) ewA) (fun ownA b37 ⟨t37, hs37, hown, hn37, hm37, hown0, hk37, hi37⟩ => ?_) b36
    (step_fMulNew E I w (N + 24 * 0) ewA (by rw [hbn]; omega) (hgam36 0 (by decide)) hew36)
  rw [hbn] at hown hn37 hk37; subst hown
  let ownA := N + 24 * (246 + 3 * p.k)
  let s37 := afterSteps E I s36 (primitiveSteps t37)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA (N + 24 * 7) (planeA + 24 * 2))
    (fun _ b38 ⟨t38, hs38, hn38, hm38, hown1, hk38, hi38⟩ => ?_) b37
    (step_mulAddTo E I w ownA (N + 24 * 7) (planeA + 24 * 2) (by unfold ownA; omega) hown0
      ((hk37.1 _ (by omega)).trans (hgam36 7 (by decide)))
      ((hk37.1 _ (by unfold planeA; omega)).trans (hplane36 2 (by decide) (by decide))))
  let s38 := afterSteps E I s37 (primitiveSteps t38)
  have hk_36_38 : KeptOut ownA (ownA + 24) s36 s38 := keptOut_trans hk37 hk38
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA (N + 24 * 8) befA)
    (fun _ b39 ⟨t39, hs39, hn39, hm39, hown2, hk39, hi39⟩ => ?_) b38
    (step_mulAddTo E I w ownA (N + 24 * 8) befA (by unfold ownA; omega) hown1
      ((hk_36_38.1 _ (by unfold ownA; omega)).trans (hgam36 8 (by decide)))
      ((hk_36_38.1 _ (by unfold ownA befA; omega)).trans hbef36))
  let s39 := afterSteps E I s38 (primitiveSteps t39)
  have hk_36_39 : KeptOut ownA (ownA + 24) s36 s39 := keptOut_trans hk_36_38 hk39
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA (N + 24 * 26) (blocksA + 24 * 25))
    (fun _ b40 ⟨t40, hs40, hn40, hm40, hown3, hk40, hi40⟩ => ?_) b39
    (step_mulAddTo E I w ownA (N + 24 * 26) (blocksA + 24 * 25) (by unfold ownA; omega) hown2
      ((hk_36_39.1 _ (by unfold ownA; omega)).trans (hgam36 26 (by decide)))
      ((hk_36_39.1 _ (by unfold ownA; have := (hin36.hblk 25 (by decide)).2; omega)).trans (hin36.hblk 25 (by decide)).1))
  let s40 := afterSteps E I s39 (primitiveSteps t40)
  have hk_36_40 : KeptOut ownA (ownA + 24) s36 s40 := keptOut_trans hk_36_39 hk40
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA (N + 24 * 27) (blocksA + 24 * 27))
    (fun _ b41 ⟨t41, hs41, hn41, hm41, hown4, hk41, hi41⟩ => ?_) b40
    (step_mulAddTo E I w ownA (N + 24 * 27) (blocksA + 24 * 27) (by unfold ownA; omega) hown3
      ((hk_36_40.1 _ (by unfold ownA; omega)).trans (hgam36 27 (by decide)))
      ((hk_36_40.1 _ (by unfold ownA; have := (hin36.hblk 27 (by decide)).2; omega)).trans (hin36.hblk 27 (by decide)).1))
  let s41 := afterSteps E I s40 (primitiveSteps t41)
  have hk_36_41 : KeptOut ownA (ownA + 24) s36 s41 := keptOut_trans hk_36_40 hk41
  rw [wpG_bind]
  refine wpG_mono (mulTo ownA ownA epA)
    (fun _ b42 ⟨t42, hs42, hn42, hm42, hown5, hk42, hi42⟩ => ?_) b41
    (step_mulTo E I w ownA ownA epA (by unfold ownA; omega) hown4 ((hk_36_41.1 _ (by unfold ownA epA; omega)).trans hep36))
  let s42 := afterSteps E I s41 (primitiveSteps t42)
  have hk_36_42 : KeptOut ownA (ownA + 24) s36 s42 := keptOut_trans hk_36_41 hk42
  rw [wpG_bind]
  refine wpG_mono (mulTo sc aftA one_A)
    (fun _ b43 ⟨t43, hs43, hn43, hm43, ht_ao, hk43, hi43⟩ => ?_) b42
    (step_mulTo E I w sc aftA one_A (by unfold sc; omega)
      ((hk_36_42.1 _ (by unfold ownA aftA; omega)).trans haft36)
      ((hk_36_42.1 _ (by unfold ownA one_A; omega)).trans hone36))
  let s43 := afterSteps E I s42 (primitiveSteps t43)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA (N + 24 * 9) sc)
    (fun _ b44 ⟨t44, hs44, hn44, hm44, hown6, hk44, hi44⟩ => ?_) b43
    (step_mulAddTo E I w ownA (N + 24 * 9) sc (by unfold ownA; omega)
      ((hk43.1 _ (by unfold sc ownA; omega)).trans hown5)
      ((hk43.1 _ (by unfold sc; omega)).trans ((hk_36_42.1 _ (by unfold ownA; omega)).trans (hgam36 9 (by decide))))
      ht_ao)
  let s44 := afterSteps E I s43 (primitiveSteps t44)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ownA flagsA (blocksA + 24 * 31))
    (fun _ b45 ⟨t45, hs45, hn45, hm45, hown_fin, hk45, hi45⟩ => ?_) b44
    (step_mulAddTo E I w ownA flagsA (blocksA + 24 * 31) (by unfold ownA; omega) hown6
      ((hk44.1 _ (by unfold ownA flagsA; omega)).trans ((hk43.1 _ (by unfold sc flagsA; omega)).trans
        ((hk_36_42.1 _ (by unfold ownA flagsA; omega)).trans hflags36)))
      ((hk44.1 _ (by unfold ownA; have := (hin36.hblk 31 (by decide)).2; omega)).trans
        ((hk43.1 _ (by unfold sc; have := (hin36.hblk 31 (by decide)).2; omega)).trans
        ((hk_36_42.1 _ (by unfold ownA; have := (hin36.hblk 31 (by decide)).2; omega)).trans (hin36.hblk 31 (by decide)).1))))
  let s45 := afterSteps E I s44 (primitiveSteps t45)
  have hk_36_45 : KeptH sc ownA (ownA + 24) s36 s45 :=
    keptH_trans (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk_36_42)
      (keptH_trans (keptH_of_scratch (Nat.le_refl _) (by omega) hk43)
        (keptH_trans (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk44) (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk45)))
  have hown_eq : s45.elts ownA = some (Weigh.ownW X zw zp γ) := hown_fin
  have hn45' : b45.next = N + 24 * (247 + 3 * p.k) := by
    rw [hn45, hn44, hn43, hn42, hn41, hn40, hn39, hn38, hn37]; omega
  rw [wpG_bind]
  refine wpG_mono (fMulNew (N + 24 * 1) ewA) (fun up1A b46 ⟨t46, hs46, hup1, hn46, hm46, hup1_0, hk46, hi46⟩ => ?_) b45
    (step_fMulNew E I w (N + 24 * 1) ewA (by rw [hn45']; omega)
      ((hk_36_45.1 _ (by unfold sc; omega) (by unfold ownA; omega)).trans (hgam36 1 (by decide)))
      ((hk_36_45.1 _ (by unfold sc ewA; omega) (by unfold ownA ewA; omega)).trans hew36))
  rw [hn45'] at hup1 hn46 hk46; subst hup1
  let up1A := N + 24 * (247 + 3 * p.k)
  let s46 := afterSteps E I s45 (primitiveSteps t46)
  rw [wpG_bind]
  refine wpG_mono (addTo sc (N + 24 * 3) (N + 24 * 10))
    (fun _ b47 ⟨t47, hs47, hn47, hm47, ht310, hk47, hi47⟩ => ?_) b46
    (step_addTo E I w sc (N + 24 * 3) (N + 24 * 10) (by unfold sc; omega)
      ((hk46.1 _ (by omega)).trans ((hk_36_45.1 _ (by unfold sc; omega) (by unfold ownA; omega)).trans (hgam36 3 (by decide))))
      ((hk46.1 _ (by omega)).trans ((hk_36_45.1 _ (by unfold sc; omega) (by unfold ownA; omega)).trans (hgam36 10 (by decide)))))
  let s47 := afterSteps E I s46 (primitiveSteps t47)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo up1A sc (planeA + 24))
    (fun _ b48 ⟨t48, hs48, hn48, hm48, hup1_1, hk48, hi48⟩ => ?_) b47
    (step_mulAddTo E I w up1A sc (planeA + 24) (by unfold up1A; omega)
      ((hk47.1 _ (by unfold sc up1A; omega)).trans hup1_0) ht310
      ((hk47.1 _ (by unfold sc planeA; omega)).trans ((hk46.1 _ (by unfold planeA; omega)).trans
        ((hk_36_45.1 _ (by unfold sc planeA; omega) (by unfold ownA planeA; omega)).trans (hplane36 1 (by decide) (by decide))))))
  let s48 := afterSteps E I s47 (primitiveSteps t48)
  have hk_36_48 : KeptH sc ownA (up1A + 24) s36 s48 :=
    keptH_trans (keptH_mono (Nat.le_refl _) (by unfold ownA up1A; omega) hk_36_45)
      (keptH_trans (keptH_of_out (by unfold ownA; omega) (by unfold up1A; omega) hk46)
        (keptH_trans (keptH_of_scratch (Nat.le_refl _) (by omega) hk47)
          (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk48)))
  rw [wpG_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  refine wpG_mono _ (fun _ b49 ⟨t49, hs49, hn49, hm49, hup1_2, hk49, hi49⟩ => ?_) b48
    (step_mulAddList E I w up1A (fun y => N + 24 * (2 + y)) (fun y => planeA + 24 * y) [2, 3, 4]
      (va := fun y => ringPow γ (2 + y)) (vb := fun y => Weigh.wordW X zw (fun b => b % 5 + 5 * y))
      (by unfold up1A; omega) hup1_1
      (fun y hy => by
        have hy' : 2 + y < 44 := by simp at hy; rcases hy with rfl | rfl | rfl <;> decide
        exact ⟨(hk_36_48.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 (2 + y) hy'),
          by unfold up1A; omega⟩)
      (fun y hy => by
        have hy' : 1 ≤ y ∧ y < 5 := by simp at hy; rcases hy with rfl | rfl | rfl <;> omega
        exact ⟨(hk_36_48.1 _ (by unfold sc planeA; omega) (by unfold ownA up1A planeA; omega)).trans (hplane36 y hy'.1 hy'.2),
          by unfold up1A planeA; omega⟩))
  let s49 := afterSteps E I s48 (primitiveSteps t49)
  have hk_36_49 : KeptH sc ownA (up1A + 24) s36 s49 :=
    keptH_trans hk_36_48 (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk49)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo up1A (N + 24 * 31) (blocksA + 24 * 25))
    (fun _ b50 ⟨t50, hs50, hn50, hm50, hup1_3, hk50, hi50⟩ => ?_) b49
    (step_mulAddTo E I w up1A (N + 24 * 31) (blocksA + 24 * 25) (by unfold up1A; omega) hup1_2
      ((hk_36_49.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 31 (by decide)))
      ((hk_36_49.1 _ (by unfold sc; have := (hin36.hblk 25 (by decide)).2; omega)
        (by unfold ownA up1A; have := (hin36.hblk 25 (by decide)).2; omega)).trans (hin36.hblk 25 (by decide)).1))
  let s50 := afterSteps E I s49 (primitiveSteps t50)
  have hk_36_50 : KeptH sc ownA (up1A + 24) s36 s50 :=
    keptH_trans hk_36_49 (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk50)
  rw [wpG_bind]
  refine wpG_mono (mulTo up1A up1A epA) (fun _ b51 ⟨t51, hs51, hn51, hm51, hup1_4, hk51, hi51⟩ => ?_) b50
    (step_mulTo E I w up1A up1A epA (by unfold up1A; omega) hup1_3
      ((hk_36_50.1 _ (by unfold sc epA; omega) (by unfold ownA up1A epA; omega)).trans hep36))
  let s51 := afterSteps E I s50 (primitiveSteps t51)
  have hk_36_51 : KeptH sc ownA (up1A + 24) s36 s51 :=
    keptH_trans hk_36_50 (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk51)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo up1A (N + 24 * 11) chiA)
    (fun _ b52 ⟨t52, hs52, hn52, hm52, hup1_5, hk52, hi52⟩ => ?_) b51
    (step_mulAddTo E I w up1A (N + 24 * 11) chiA (by unfold up1A; omega) hup1_4
      ((hk_36_51.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 11 (by decide)))
      ((hk_36_51.1 _ (by unfold sc chiA; omega) (by unfold ownA up1A chiA; omega)).trans hchi36))
  let s52 := afterSteps E I s51 (primitiveSteps t52)
  have hk_36_52 : KeptH sc ownA (up1A + 24) s36 s52 :=
    keptH_trans hk_36_51 (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk52)
  rw [wpG_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  refine wpG_mono _ (fun _ b53 ⟨t53, hs53, hn53, hm53, hup1_fin, hk53, hi53⟩ => ?_) b52
    (step_mulAddList E I w up1A (fun y => N + 24 * (11 + 3 * y)) (fun y => chisA + 24 * y) [1, 2, 3, 4]
      (va := fun y => ringPow γ (11 + 3 * y)) (vb := fun y => Weigh.chiH X zw zp γ (fun b => b % 5 + 5 * y))
      (by unfold up1A; omega) hup1_5
      (fun y hy => by
        have hy' : 11 + 3 * y < 44 := by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hk_36_52.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 (11 + 3 * y) hy'),
          by unfold up1A; omega⟩)
      (fun y hy => by
        have hy' : 1 ≤ y ∧ y < 5 := by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> omega
        exact ⟨(hk_36_52.1 _ (by unfold sc chisA; omega) (by unfold ownA up1A chisA; omega)).trans (hchis36 y hy'.1 hy'.2),
          by unfold up1A chisA; omega⟩))
  let s53 := afterSteps E I s52 (primitiveSteps t53)
  have hk_36_53 : KeptH sc ownA (up1A + 24) s36 s53 :=
    keptH_trans hk_36_52 (keptH_of_out (by unfold ownA up1A; omega) (Nat.le_refl _) hk53)
  have hup1_eq : s53.elts up1A = some (Weigh.up1W X zw zp γ) := hup1_fin
  have hn53' : b53.next = N + 24 * (248 + 3 * p.k) := by
    rw [hn53, hn52, hn51, hn50, hn49, hn48, hn47, hn46]; omega
  rw [wpG_bind]
  refine wpG_mono (fMulNew (N + 24 * 2) ewA) (fun up2A b54 ⟨t54, hs54, hup2, hn54, hm54, hup2_0, hk54, hi54⟩ => ?_) b53
    (step_fMulNew E I w (N + 24 * 2) ewA (by rw [hn53']; omega)
      ((hk_36_53.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 2 (by decide)))
      ((hk_36_53.1 _ (by unfold sc ewA; omega) (by unfold ownA up1A ewA; omega)).trans hew36))
  rw [hn53'] at hup2 hn54 hk54; subst hup2
  let up2A := N + 24 * (248 + 3 * p.k)
  let s54 := afterSteps E I s53 (primitiveSteps t54)
  rw [wpG_bind]
  refine wpG_mono (mulTo up2A up2A epA) (fun _ b55 ⟨t55, hs55, hn55, hm55, hup2_1, hk55, hi55⟩ => ?_) b54
    (step_mulTo E I w up2A up2A epA (by unfold up2A; omega) hup2_0
      ((hk54.1 _ (by unfold epA; omega)).trans ((hk_36_53.1 _ (by unfold sc epA; omega) (by unfold ownA up1A epA; omega)).trans hep36)))
  let s55 := afterSteps E I s54 (primitiveSteps t55)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo up2A (N + 24 * 28) chiA)
    (fun _ b56 ⟨t56, hs56, hn56, hm56, hup2_fin, hk56, hi56⟩ => ?_) b55
    (step_mulAddTo E I w up2A (N + 24 * 28) chiA (by unfold up2A; omega) hup2_1
      ((hk55.1 _ (by unfold up2A; omega)).trans ((hk54.1 _ (by omega)).trans
        ((hk_36_53.1 _ (by unfold sc; omega) (by unfold ownA up1A; omega)).trans (hgam36 28 (by decide)))))
      ((hk55.1 _ (by unfold up2A chiA; omega)).trans ((hk54.1 _ (by unfold chiA; omega)).trans
        ((hk_36_53.1 _ (by unfold sc chiA; omega) (by unfold ownA up1A chiA; omega)).trans hchi36))))
  let s56 := afterSteps E I s55 (primitiveSteps t56)
  have hup2_eq : s56.elts up2A = some (Weigh.up2W X zw zp γ) := hup2_fin
  have hk_36_56 : KeptH sc ownA (up2A + 24) s36 s56 :=
    keptH_trans (keptH_mono (Nat.le_refl _) (by unfold up1A up2A; omega) hk_36_53)
      (keptH_trans (keptH_of_out (by unfold ownA; omega) (by unfold up2A; omega) hk54)
        (keptH_trans (keptH_of_out (by unfold ownA up2A; omega) (Nat.le_refl _) hk55)
          (keptH_of_out (by unfold ownA up2A; omega) (Nat.le_refl _) hk56)))
  have hn56' : b56.next = N + 24 * (249 + 3 * p.k) := by rw [hn56, hn55, hn54]; omega
  rw [wpG_bind]
  refine wpG_mono (fMulNew r0A ownA) (fun totA b57 ⟨t57, hs57, htot, hn57, hm57, htot0, hk57, hi57⟩ => ?_) b56
    (step_fMulNew E I w r0A ownA (by rw [hn56']; omega)
      ((hk_36_56.1 _ (by unfold sc r0A; omega) (by unfold ownA up2A r0A; omega)).trans hr0)
      ((hk56.1 _ (by unfold up2A ownA; omega)).trans ((hk55.1 _ (by unfold up2A ownA; omega)).trans
        ((hk54.1 _ (by unfold ownA; omega)).trans ((hk53.1 _ (by unfold up1A ownA; omega)).trans
        ((hk52.1 _ (by unfold up1A ownA; omega)).trans ((hk51.1 _ (by unfold up1A ownA; omega)).trans
        ((hk50.1 _ (by unfold up1A ownA; omega)).trans ((hk49.1 _ (by unfold up1A ownA; omega)).trans
        ((hk48.1 _ (by unfold up1A ownA; omega)).trans ((hk47.1 _ (by unfold sc ownA; omega)).trans
        ((hk46.1 _ (by unfold ownA; omega)).trans hown_eq))))))))))))
  rw [hn56'] at htot hn57 hk57; subst htot
  let totA := N + 24 * (249 + 3 * p.k)
  let s57 := afterSteps E I s56 (primitiveSteps t57)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo totA r1A up1A) (fun _ b58 ⟨t58, hs58, hn58, hm58, htot1, hk58, hi58⟩ => ?_) b57
    (step_mulAddTo E I w totA r1A up1A (by unfold totA; omega) htot0
      ((hk57.1 _ (by unfold r1A; omega)).trans ((hk_36_56.1 _ (by unfold sc r1A; omega) (by unfold ownA up2A r1A; omega)).trans hr1))
      ((hk57.1 _ (by unfold up1A; omega)).trans ((hk56.1 _ (by unfold up2A up1A; omega)).trans
        ((hk55.1 _ (by unfold up2A up1A; omega)).trans ((hk54.1 _ (by unfold up1A; omega)).trans hup1_eq)))))
  let s58 := afterSteps E I s57 (primitiveSteps t58)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo totA r2A up2A) (fun _ b59 ⟨t59, hs59, hn59, hm59, htot_base, hk59, hi59⟩ => ?_) b58
    (step_mulAddTo E I w totA r2A up2A (by unfold totA; omega) htot1
      ((hk58.1 _ (by unfold totA r2A; omega)).trans ((hk57.1 _ (by unfold r2A; omega)).trans
        ((hk_36_56.1 _ (by unfold sc r2A; omega) (by unfold ownA up2A r2A; omega)).trans hr2)))
      ((hk58.1 _ (by unfold totA up2A; omega)).trans ((hk57.1 _ (by unfold up2A; omega)).trans hup2_eq)))
  let s59 := afterSteps E I s58 (primitiveSteps t59)
  have hbase_eq : s59.elts totA = some (Dsig.LastProof.combine γ ((List.range Dsig.LastProof.nReads).map fun j =>
      CommRingOps.mul (Weigh.readWP X zw zp (Dsig.LastProof.hashRead j))
        (Weigh.rowsUp X.r zc.reverse (Dsig.LastProof.hashRead j).up))) := by
    rw [htot_base, Weigh.hash_group X zw zp hin36.hw hin36.hp hin36.hzw hin36.hzp γ X.r zc.reverse]
  have hk_36_59 : KeptH sc (N + 24 * (246 + 3 * p.k)) (N + 24 * (250 + 3 * p.k)) s36 s59 :=
    keptH_trans (keptH_mono (by unfold ownA; omega) (by unfold up2A; omega) hk_36_56)
      (keptH_trans (keptH_of_out (by omega) (by omega) hk57)
        (keptH_trans (keptH_of_out (by unfold totA; omega) (by unfold totA; omega) hk58)
          (keptH_of_out (by unfold totA; omega) (by unfold totA; omega) hk59)))
  have hn59' : b59.next = N + 24 * (250 + 3 * p.k) := by rw [hn59, hn58, hn57]; omega
  let tD0 := t37 ++ t38 ++ t39 ++ t40 ++ t41 ++ t42 ++ t43 ++ t44 ++ t45 ++ t46 ++
    t47 ++ t48 ++ t49 ++ t50 ++ t51 ++ t52 ++ t53 ++ t54 ++ t55 ++ t56 ++ t57 ++ t58 ++ t59
  have hs_D0 : b59.steps.toList = b36.steps.toList ++ tD0 := by
    simp only [tD0, hs59, hs58, hs57, hs56, hs55, hs54, hs53, hs52, hs51, hs50,
      hs49, hs48, hs47, hs46, hs45, hs44, hs43, hs42, hs41, hs40, hs39, hs38, hs37, List.append_assoc]
  have hm_D0 : b59.marks = b36.marks := by
    rw [hm59, hm58, hm57, hm56, hm55, hm54, hm53, hm52, hm51, hm50,
        hm49, hm48, hm47, hm46, hm45, hm44, hm43, hm42, hm41, hm40, hm39, hm38, hm37]
  have hev_D0 : afterSteps E I s36 (primitiveSteps tD0) = s59 := by
    simp only [tD0, primitiveSteps_append, afterSteps_append]; rfl
  have hi_D0 : inputs E I w (primitiveSteps tD0) s36 = [] := by
    simp only [tD0, primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi37, hi38, hi39, hi40, hi41, hi42, hi43, hi44, hi45, hi46, hi47, hi48,
        hi49, hi50, hi51, hi52, hi53, hi54, hi55, hi56, hi57, hi58, hi59]; rfl
  cases hcols : p.cols with
  | none =>
    dsimp only
    rw [wpG_pure]
    have hrooms : hashWeightRooms p = 250 + 3 * p.k := by simp [hashWeightRooms, hcols]
    refine ⟨tD0, hs_D0, rfl, by rw [hn59', hrooms], hm_D0, ?_, ?_, hi_D0⟩
    · rw [hev_D0, hbase_eq]; simp [hashExpected, hcols]
    · rw [hev_D0, hrooms]; exact hk_36_59
  | some lr =>
    rcases lr with ⟨left, right⟩
    dsimp only
    have hcol_some : p.cols.isSome = true := by simp [hcols]
    have hk6' : 6 ≤ p.k := hk6 hcol_some
    have hrooms : hashWeightRooms p = 250 + 3 * p.k + 19 := by simp [hashWeightRooms, hcols]
    have hH_eq : H = 24 * (250 + 3 * p.k + 19) := by unfold H; rw [hrooms]
    have hin59 := hin36.kept (keptOut_mono (Nat.le_refl _) (by omega) (keptOut_of_keptH (N := N) (by unfold sc; omega) (by unfold sc; omega) (by omega) hk_36_59))
    have hkap59 := hin59.hkap hcol_some
    have hgam59 : ∀ j, j < 44 → s59.elts (N + 24 * j) = some (ringPow γ j) := fun j hj =>
      (hk_36_59.1 _ (by unfold sc; omega) (by omega)).trans (hgam36 j hj)
    rw [wpG_bind]
    refine wpG_mono (eqTableNew (kappaA + 24 * 12) 2)
      (fun wordsA b60 ⟨t60, hs60, hwords, hn60, hm60, hwords_val, hk60, hi60⟩ => ?_) b59
      (step_eqTableNew E I w (kappaA + 24 * 12) 2 (by rw [hn59']; omega) hin36.hke (fun j hj => (hkap59.2.2 j hj).1))
    rw [hn59'] at hwords hn60 hk60; subst hwords
    let wordsA := N + 24 * (250 + 3 * p.k)
    let s60 := afterSteps E I s59 (primitiveSteps t60)
    have hn60' : b60.next = N + 24 * (254 + 3 * p.k) := by rw [hn60]; omega
    rw [wpG_bind, wpG_room, wpG_bind]; rw [hn60']
    let wordA := N + 24 * (254 + 3 * p.k)
    refine wpG_mono (copyTo wordA naughtA) (fun _ b61 ⟨t61, hs61, hn61, hm61, hw0, hk61, hi61⟩ => ?_) _
      (step_copyTo E I w wordA naughtA (by unfold wordA; omega)
        ((hk60.1 _ (by have := hin59.h0.2; omega)).trans hin59.h0.1))
    let s61 := afterSteps E I s60 (primitiveSteps t61)
    rw [wpG_bind, Std.Legacy.Range.forIn_eq_forIn_range']
    refine wpG_mono _ (fun _ b62 ⟨t62, hs62, hn62, hm62, hw_val, hk62, hi62⟩ => ?_) b61
      (step_mulAddList E I w wordA (fun e => wordsA + 24 * e) (fun e => blocksA + 24 * e) [0, 1, 2]
        (va := fun e => eqTab ke e) (vb := fun e => eqTab X.w e)
        (by unfold wordA; omega) hw0
        (fun e he => by
          have he' : e < 4 := by simp at he; rcases he with rfl | rfl | rfl <;> decide
          exact ⟨(hk61.1 _ (by unfold wordA wordsA; omega)).trans (hwords_val e he'), by unfold wordA wordsA; omega⟩)
        (fun e he => by
          have he' : e < 32 := by simp at he; rcases he with rfl | rfl | rfl <;> decide
          exact ⟨(hk61.1 _ (by unfold wordA; have := (hin59.hblk e he').2; omega)).trans
            ((hk60.1 _ (by have := (hin59.hblk e he').2; omega)).trans (hin59.hblk e he').1),
            by unfold wordA; have := (hin59.hblk e he').2; omega⟩))
    let s62 := afterSteps E I s61 (primitiveSteps t62)
    have hword_eq : s62.elts wordA = some (Weigh.colWords X ke) := hw_val
    have hk_59_62 : KeptOut (N + 24 * (250 + 3 * p.k)) (N + 24 * (255 + 3 * p.k)) s59 s62 :=
      keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk60)
        (keptOut_trans (keptOut_mono (by unfold wordA; omega) (by unfold wordA; omega) hk61)
          (keptOut_mono (by unfold wordA; omega) (by unfold wordA; omega) hk62))
    have hin62 := hin59.kept (keptOut_mono (by omega) (by omega) hk_59_62)
    have hkap62 := hin62.hkap hcol_some
    have hn62' : b62.next = N + 24 * (255 + 3 * p.k) := by rw [hn62, hn61]; dsimp only; omega
    rw [wpG_bind]
    refine wpG_mono _ (fun dl b63 ⟨t63, hs63, hdl, hn63, hm63, hdl_val, hk63, hi63⟩ => ?_) b62
      (step_colSide E I w p oneA xA xbA wordA left kappaA (kappaA + 24 * 6) hk6' hin36.hp hin36.hr hin36.hki hin36.hku
        (by rw [hn62']; omega) ⟨hin62.h1.1, by rw [hn62']; have := hin62.h1.2; omega⟩
        ⟨hword_eq, by rw [hn62']; unfold wordA; omega⟩
        (fun i hi => ⟨(hin62.hxp i hi).1, by rw [hn62']; have := (hin62.hxp i hi).2; omega⟩)
        (fun i hi => ⟨(hin62.hxr i hi).1, by rw [hn62']; have := (hin62.hxr i hi).2; omega⟩)
        (fun i hi => ⟨(hin62.hco i hi).1, by rw [hn62']; have := (hin62.hco i hi).2; omega⟩)
        (fun i hi => ⟨(hkap62.1 i hi).1, by rw [hn62']; have := (hkap62.1 i hi).2; omega⟩)
        (fun i hi => ⟨(hkap62.2.1 i hi).1, by rw [hn62']; have := (hkap62.2.1 i hi).2; omega⟩))
    rw [hn62'] at hdl hn63 hk63; subst hdl
    let s63 := afterSteps E I s62 (primitiveSteps t63)
    rw [wpG_bind]
    refine wpG_mono (mulAddTo totA (N + 24 * Plan.hashReads) (N + 24 * (255 + 3 * p.k) + 72))
      (fun _ b64 ⟨t64, hs64, hn64, hm64, htot_l, hk64, hi64⟩ => ?_) b63
      (step_mulAddTo E I w totA (N + 24 * Plan.hashReads) (N + 24 * (255 + 3 * p.k) + 72) (by unfold totA; omega)
        ((hk63.1 _ (by unfold totA; omega)).trans ((hk_59_62.1 _ (by unfold totA; omega)).trans hbase_eq))
        ((hk63.1 _ (by omega)).trans ((hk_59_62.1 _ (by omega)).trans (hgam59 Plan.hashReads (by decide))))
        hdl_val)
    let s64 := afterSteps E I s63 (primitiveSteps t64)
    have hk_62_64 : KeptOut totA (N + 24 * (262 + 3 * p.k)) s62 s64 :=
      keptOut_trans (keptOut_mono (by unfold totA; omega) (by omega) hk63)
        (keptOut_mono (Nat.le_refl _) (by unfold totA; omega) hk64)
    have hin64 := hin62.kept (keptOut_mono (by unfold totA; omega) (by omega) hk_62_64)
    have hkap64 := hin64.hkap hcol_some
    have hn64' : b64.next = N + 24 * (262 + 3 * p.k) := by rw [hn64, hn63]; omega
    rw [wpG_bind]
    refine wpG_mono _ (fun dr b65 ⟨t65, hs65, hdr, hn65, hm65, hdr_val, hk65, hi65⟩ => ?_) b64
      (step_colSide E I w p oneA xA xbA wordA right (kappaA + 24 * 6) kappaA hk6' hin36.hp hin36.hr hin36.hku hin36.hki
        (by rw [hn64']; omega) ⟨hin64.h1.1, by rw [hn64']; have := hin64.h1.2; omega⟩
        ⟨(hk64.1 _ (by unfold totA wordA; omega)).trans ((hk63.1 _ (by unfold wordA; omega)).trans hword_eq),
          by rw [hn64']; unfold wordA; omega⟩
        (fun i hi => ⟨(hin64.hxp i hi).1, by rw [hn64']; have := (hin64.hxp i hi).2; omega⟩)
        (fun i hi => ⟨(hin64.hxr i hi).1, by rw [hn64']; have := (hin64.hxr i hi).2; omega⟩)
        (fun i hi => ⟨(hin64.hco i hi).1, by rw [hn64']; have := (hin64.hco i hi).2; omega⟩)
        (fun i hi => ⟨(hkap64.2.1 i hi).1, by rw [hn64']; have := (hkap64.2.1 i hi).2; omega⟩)
        (fun i hi => ⟨(hkap64.1 i hi).1, by rw [hn64']; have := (hkap64.1 i hi).2; omega⟩))
    rw [hn64'] at hdr hn65 hk65; subst hdr
    let s65 := afterSteps E I s64 (primitiveSteps t65)
    rw [wpG_bind]
    refine wpG_mono (mulAddTo totA (N + 24 * (Plan.hashReads + 1)) (N + 24 * (262 + 3 * p.k) + 72))
      (fun _ b66 ⟨t66, hs66, hn66, hm66, htot_r, hk66, hi66⟩ => ?_) b65
      (step_mulAddTo E I w totA (N + 24 * (Plan.hashReads + 1)) (N + 24 * (262 + 3 * p.k) + 72) (by unfold totA; omega)
        ((hk65.1 _ (by unfold totA; omega)).trans htot_l)
        ((hk65.1 _ (by omega)).trans ((hk_62_64.1 _ (by unfold totA; omega)).trans
          ((hk_59_62.1 _ (by omega)).trans (hgam59 (Plan.hashReads + 1) (by decide)))))
        hdr_val)
    rw [wpG_pure]
    refine ⟨tD0 ++ (t60 ++ t61 ++ t62 ++ t63 ++ t64 ++ t65 ++ t66), ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hs66, hs65, hs64, hs63, hs62, hs61, hs60, hs_D0, List.append_assoc]
    · rw [hn66, hn65, hrooms]; omega
    · rw [hm66, hm65, hm64, hm63, hm62, hm61, hm60, hm_D0]
    · have hev : afterSteps E I s36 (primitiveSteps (tD0 ++ (t60 ++ t61 ++ t62 ++ t63 ++ t64 ++ t65 ++ t66))) =
          afterSteps E I s65 (primitiveSteps t66) := by
        simp only [primitiveSteps_append, afterSteps_append, hev_D0]; rfl
      rw [hev, htot_r]; simp [hashExpected, hcols]
    · have hev : afterSteps E I s36 (primitiveSteps (tD0 ++ (t60 ++ t61 ++ t62 ++ t63 ++ t64 ++ t65 ++ t66))) =
          afterSteps E I s65 (primitiveSteps t66) := by
        simp only [primitiveSteps_append, afterSteps_append, hev_D0]; rfl
      rw [hev, hrooms]
      exact keptH_trans (keptH_mono (Nat.le_refl _) (by omega) hk_36_59)
        (keptH_trans (keptH_of_out (by omega) (by omega) hk_59_62)
          (keptH_trans (keptH_of_out (by unfold totA; omega) (by omega) hk_62_64)
            (keptH_trans (keptH_of_out (by omega) (by omega) hk65)
              (keptH_of_out (by unfold totA; omega) (by unfold totA; omega) hk66))))
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append, hev_D0]
      rw [hi_D0, hi60, hi61, hi62, hi63, hi64, hi65, hi66]; rfl

/-! ## Complete evaluation of `hashWeightsG` -/

/-- Full specification of `hashWeightsG` (`Wired.lean:235-368`). -/
theorem step_hashWeightsG (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA : Nat)
    {b : Build} {s : VSt} {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext}
    (hk6 : p.cols.isSome = true → 6 ≤ p.k)
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 * hashWeightRooms p ≤ w))
    (hin : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA b.next (b.next + 24 * hashWeightRooms p)
      γ X zc zw zp ki ku ke s) :
    wpG (hashWeightsG p oneA naughtA gammaA xA xbA blocksA zhA kappaA) (fun total b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧
        total = b.next + 24 * (249 + 3 * p.k) ∧
        b'.next = b.next + 24 * hashWeightRooms p ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts total = some (hashExpected p γ X zc zw zp ki ku ke) ∧
        KeptOut b.next (b.next + 24 * hashWeightRooms p) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  let H := 24 * hashWeightRooms p
  have hH_ge : 24 * (250 + 3 * p.k) ≤ H := by unfold H hashWeightRooms; split <;> omega
  have hk5 : 5 ≤ p.k := hin.hk
  rw [hashWeightsG_eq_phases, wpG_bind]
  refine wpG_mono _ (fun rA bA ⟨tA, hsA, hrA, hnA, hmA, hgamA, hr0A, hr1A, hr2A, hkA, hiA⟩ => ?_) b
    (step_hashPhaseA E I w p oneA naughtA gammaA xA xbA blocksA zhA kappaA hw hin)
  rcases hrA with rfl
  let sA := afterSteps E I s (primitiveSteps tA)
  have hinA := hin.kept (keptOut_mono (Nat.le_refl _) (by omega) hkA)
  rw [wpG_bind]
  refine wpG_mono _ (fun rB bB ⟨tB, hsB, hrB, hnB, hmB, hewB, hepB, hplB, hbefB, haftB, honeB, hchiB, hchisB, hkB, hiB⟩ => ?_) bA
    (step_hashPhaseB E I w p oneA naughtA gammaA xA xbA blocksA zhA kappaA N hnA hw hinA hgamA)
  rcases hrB with rfl
  let sB := afterSteps E I sA (primitiveSteps tB)
  have hkB_out : KeptOut N (N + H) sA sB :=
    keptOut_mono (Nat.le_refl _) (by omega) (keptOut_of_keptH (N := N) (by omega) (by omega) (by omega) hkB)
  have hinB := hinA.kept hkB_out
  have hgamB : ∀ j, j < 44 → sB.elts (N + 24 * j) = some (ringPow γ j) := fun j hj =>
    (hkB.1 _ (by omega) (by omega)).trans (hgamA j hj)
  rw [wpG_bind]
  refine wpG_mono _ (fun flagsA bC ⟨tC, hsC, hflA, hnC, hmC, hflC, hkC, hiC⟩ => ?_) bB
    (step_hashPhaseC E I w p oneA naughtA gammaA xA xbA blocksA zhA kappaA N hnB hw hinB hgamB)
  subst hflA
  let sC := afterSteps E I sB (primitiveSteps tC)
  have hkC_out : KeptOut N (N + H) sB sC :=
    keptOut_mono (Nat.le_refl _) (by omega) (keptOut_of_keptH (N := N) (by omega) (by omega) (by omega) hkC)
  have hinC := hinB.kept hkC_out
  have hgamC : ∀ j, j < 44 → sC.elts (N + 24 * j) = some (ringPow γ j) := fun j hj =>
    (hkC.1 _ (by omega) (by omega)).trans (hgamB j hj)
  have hkBC : KeptH (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) (N + 24 * (246 + 3 * p.k)) sA sC :=
    keptH_trans (keptH_mono (Nat.le_refl _) (by omega) hkB) (keptH_mono (by omega) (Nat.le_refl _) hkC)
  refine wpG_mono _ (fun totA bD ⟨tD, hsD, htotA, hnD, hmD, htotD, hkD, hiD⟩ => ?_) bC
    (step_hashPhaseD E I w p oneA naughtA gammaA xA xbA blocksA zhA kappaA N hk6 hnC hw hinC hgamC
      ((hkBC.1 _ (by omega) (by omega)).trans hr0A)
      ((hkBC.1 _ (by omega) (by omega)).trans hr1A)
      ((hkBC.1 _ (by omega) (by omega)).trans hr2A)
      ((hkC.1 _ (by omega) (by omega)).trans hewB)
      ((hkC.1 _ (by omega) (by omega)).trans hepB)
      (fun y h1 h5 => (hkC.1 _ (by omega) (by omega)).trans (hplB y h1 h5))
      ((hkC.1 _ (by omega) (by omega)).trans hbefB)
      ((hkC.1 _ (by omega) (by omega)).trans haftB)
      ((hkC.1 _ (by omega) (by omega)).trans honeB)
      ((hkC.1 _ (by omega) (by omega)).trans hchiB)
      (fun y h1 h5 => (hkC.1 _ (by omega) (by omega)).trans (hchisB y h1 h5))
      hflC)
  refine ⟨tA ++ tB ++ tC ++ tD, ?_, htotA, hnD, by rw [hmD, hmC, hmB, hmA], ?_, ?_, ?_⟩
  · simp only [hsD, hsC, hsB, hsA, List.append_assoc]
  · simp only [primitiveSteps_append, afterSteps_append]; exact htotD
  · simp only [primitiveSteps_append, afterSteps_append]
    have hkD_out : KeptOut N (N + H) sC (afterSteps E I sC (primitiveSteps tD)) :=
      keptOut_of_keptH (N := N) (by omega) (by omega) (by omega) hkD
    exact keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hkA) (keptOut_trans hkB_out (keptOut_trans hkC_out hkD_out))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hiA, hiB, hiC, hiD]; rfl

end HashPhases

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_hashWeightsG

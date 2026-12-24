-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCCount
import Dsig.Verifier.WiringCRunSound

/-! # The wiring's count in the flat sequence's terms

`Dsig.Verifier.FlatCCount` for a run of the wiring: `WiringRun` says what the caller's layout is (the
record's kind, one claim for each touched block, with the seven words that Rust's `WiringKey::flat_run`
writes, and the run's own challenges), `wiring_accTrue` that the sequence's verdict of such a run and
the claims it collects are the receiver's, and `wiring_counted` is
`WiringCRunSound.receive_sound`' bound for it: `μ + 2 v_max` in `|S|`, for every table of bits on which
the wiring fails. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (Sh)
open Dsig.Verifier.WiringCRun (psum vB dB rOf rhoB valB selB fullB)
open Dsig.Verifier.WiringCRunSound (withCh vMax)
open Dsig.Verifier.WiringCWords (WordsOk decode)

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- A run of the wiring as its receiver's model run. -/
theorem runOf_wiring (E : FlatEnv F) (k a b : UInt64) :
    let r := WiringC.receive (H := WiringCDyn.Model (E.wi k.toNat)) (⟨[], 0, true⟩ : WiringCDyn.St F) a b
    (runOf E k 3 a b).ok = r.ok ∧ (runOf E k 3 a b).s = r.s ∧ (runOf E k 3 a b).ch = drawnOf (E.wi k.toNat).ch r.d := by
  intro r
  have W := FlatFS.wiring_st (E.wi k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (WiringCDyn.St F) F) a b
  have h0 : ¬ (3 : UInt64) = 0 := by decide
  have h1 : ¬ (3 : UInt64) = 1 := by decide
  have h2 : ¬ (3 : UInt64) = 2 := by decide
  simp only [runOf, h0, h1, h2, ↓reduceIte]
  exact ⟨congrArg WiringCDyn.St.ok W, congrArg WiringCDyn.St.s W,
    congrArg (fun t => drawnOf (E.wi k.toNat).ch (WiringCDyn.St.d t)) W⟩

/-- Blocks the wiring's receiver does not take fail its run. -/
theorem wiring_refuses (env : WiringCDyn.Env F) (bw nB : UInt64)
    (hok : ¬ WiringC.recvOk (H := WiringCDyn.Model env) bw nB = true) :
    (WiringC.receive (H := WiringCDyn.Model env) (⟨[], 0, true⟩ : WiringCDyn.St F) bw nB).ok = false := by
  unfold WiringC.receive
  have hb : (!WiringC.recvOk (H := WiringCDyn.Model env) bw nB) = true := by simpa using hok
  simp only [hb, ↓reduceIte, WiringCDyn.assertZero_def, WiringCDyn.one_def, Bool.true_and]
  exact WiringCRun.isZeroB_one

/-- The receiver's environment `e` with the strategy `P` after the earlier challenges `p`. -/
def stratWi (e : WiringCDyn.Env F) (P : List F → List F → Nat → List F) (p : List F) : WiringCDyn.Env F :=
  { e with P := P p }

variable [DecidableEq F]

/-- The claims at the indices below `n` are true together. -/
theorem holdsAll_idx (T : Nat → F) (n : UInt64) (f : UInt64 → List F × F) :
    holdsAll T ((idx 0 n).map f) = true ↔
      ∀ j, j < n.toNat → Twist.mle T (f (UInt64.ofNat j)).1 = (f (UInt64.ofNat j)).2 := by
  unfold holdsAll
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    refine of_decide_eq_true (h _ (List.mem_map.2 ⟨UInt64.ofNat j, ?_, rfl⟩))
    rw [idx_eq]
    exact List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨Nat.zero_le _, by simpa using hj⟩, rfl⟩
  · intro h cl hcl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hcl
    rw [idx_eq] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj' := (List.mem_range'_1.1 hj).2
    exact decide_eq_true (h j (by simpa using hj'))

/-- **A run of the wiring, as the caller lays it out.** `o` is run `j`'s record; the receiver's
statement is `e`'s words with the `nB` blocks after word `bw`, its messages the strategy `P`'s. -/
structure WiringRun (G : Game F) (a n j : Nat) (e : WiringCDyn.Env F) (P : List F → List F → Nat → List F)
    (bw nB : UInt64) : Prop where
  /-- The record is of kind `3`, its operands the blocks' place and number. -/
  kind : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) →
    (G.E []).w o = 3 ∧ (G.E []).w (o + 1) = bw ∧ (G.E []).w (o + 2) = nB ∧
      (G.E []).w (o + 7 + (G.E []).w (o + 6)) = nB
  /-- Block `i`'s claim, its seven words those of `WiringKey::flat_run`: the values are the last
  entries, in block order, and the block's challenges the ones before the later blocks'. -/
  claims : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → ∀ i, i < nB.toNat →
    ∀ q, q = o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i →
      ((G.E []).w q).toNat = nB.toNat - 1 - i ∧
      ((G.E []).w (q + 1)).toNat = psum (vB e bw) nB.toNat - psum (vB e bw) i ∧
      ((G.E []).w (q + 2)).toNat = vB e bw i ∧ (G.E []).w (q + 4) = 0 ∧
      (G.E []).w (q + 5) = selB e bw i ∧ ((G.E []).w (q + 6)).toNat = (decode e.w).bitVars - vB e bw i
  /-- The run's own challenges are as many as the receiver draws. -/
  own : n = dB e bw (decode e.w).mu nB.toNat
  /-- The run is given its own challenges, and a strategy that depends on the earlier ones. -/
  env : ∀ p x y, p.length = a → x.length = n →
    (G.E (p ++ x ++ y)).wi (UInt64.ofNat j).toNat = withCh (stratWi e P p) x

/-- **The sequence's verdict of a run of the wiring is its receiver's**: the run accepts with every
collected claim true of `T` exactly when the receiver's model run accepts and every value it returns is
`T`'s at the point of its block. `hw` and `hok` are the checks that Rust makes of the words
(`Wiring::check_evaluable`, `Wiring::validate_bounds`). -/
theorem wiring_accTrue (h2 : Char2 F) (G : Game F) (T : Nat → F) {a n j : Nat} {e : WiringCDyn.Env F}
    {P : List F → List F → Nat → List F} {bw nB : UInt64} (hw : WordsOk e.w) (hok : (decode e.w).ok)
    (hj : j < G.nRuns) (h : WiringRun G a n j e P bw nB) (p x y : List F) (hp : p.length = a) (hx : x.length = n) :
    runAccTrue G T (p ++ x ++ y) j =
      ((WiringC.receive (H := WiringCDyn.Model (withCh (stratWi e P p) x)) (⟨[], 0, true⟩ : WiringCDyn.St F) bw nB).ok &&
        decide (∀ i, i < nB.toNat → valB (withCh (stratWi e P p) x) bw (decode e.w).mu i =
          Twist.mle T (fullB (withCh (stratWi e P p) x) bw (decode e.w).bitVars (decode e.w).mu i))) := by
  have hwG := G.hw (p ++ x ++ y)
  have hr := run_at (G.E (p ++ x ++ y)) j (by rw [hwG]; exact hj)
  unfold runAccTrue
  rw [hr, hwG]
  simp only
  generalize ho : (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) = o
  obtain ⟨k0, k1, k2, k3⟩ := h.kind o ho.symm
  have hcl := h.claims o ho.symm
  obtain ⟨r1, r2, r3⟩ := runOf_wiring (G.E (p ++ x ++ y)) (UInt64.ofNat j) bw nB
  rw [h.env p x y hp hx] at r1 r2 r3
  simp only [runRes, hwG, k0, k1, k2, k3]
  rw [r1, r2, r3]
  generalize hE : withCh (stratWi e P p) x = env
  have ew : env.w = e.w := by rw [← hE]; rfl
  have ech : env.ch = x := by rw [← hE]; rfl
  have ev : vB env bw = vB e bw := by rw [← hE]; rfl
  have es : selB env bw = selB e bw := by rw [← hE]; rfl
  by_cases hrecv : WiringC.recvOk (H := WiringCDyn.Model env) bw nB = true
  case neg =>
    rw [wiring_refuses _ _ _ hrecv, Bool.false_and, Bool.false_and]
  have hdB : dB env bw (decode env.w).mu nB.toNat = x.length := by
    rw [hx, h.own, ew]; unfold dB; rw [ev]
  obtain ⟨⟨⟨mid, hs⟩, -⟩, hd⟩ := WiringCRun.receive_model_out h2 env (ew ▸ hw) (ew ▸ hok) bw nB hrecv
    (by rw [hdB, ech]; exact Nat.le_refl _)
  congr 1
  rw [Bool.eq_iff_iff, holdsAll_idx, decide_eq_true_iff]
  rw [hd, hdB, ech, drawnOf_full x _ rfl, hs, ew]
  have hv63 := WiringCRun.blocksOk_model env (env.w 0) bw nB nB.toNat 0 (by simp) (by
    have hr' := hrecv
    simp only [WiringC.recvOk, Bool.and_eq_true] at hr'
    exact hr'.2)
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨c0, c1, c2, c4, c5, c6⟩ := hcl i hi _ rfl
  have hmono : psum (vB e bw) (i + 1) ≤ psum (vB e bw) nB.toNat := WiringCRun.psum_mono _ hi
  have hlen : x.length = (decode e.w).mu + psum (vB e bw) nB.toNat := by rw [hx, h.own]; rfl
  -- the value
  have hval : ((mid ++ (List.range nB.toNat).map (valB env bw (decode e.w).mu)).getD
      ((mid ++ (List.range nB.toNat).map (valB env bw (decode e.w).mu)).length - 1 - (nB.toNat - 1 - i)) zero) =
      valB env bw (decode e.w).mu i := by
    rw [List.length_append, List.length_map, List.length_range,
      show mid.length + nB.toNat - 1 - (nB.toNat - 1 - i) = mid.length + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [hi]
  -- the point
  have hpt : pointOf x ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 1))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 2))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 3))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 4))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 5))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat i + 6)) =
      fullB env bw (decode e.w).bitVars (decode e.w).mu i := by
    have hsub : x.length - (psum (vB e bw) nB.toNat - psum (vB e bw) i) = (decode e.w).mu + psum (vB e bw) i := by
      simp only [psum] at hmono; omega
    unfold pointOf rangeOf fullB rhoB dB
    rw [c1, c2, c4, c5, c6, hsub, ech, ev, es]
    simp only [UInt64.toNat_zero, List.range_zero, List.map_nil, List.append_nil]
    rfl
  simp only [claimAt, claimOf, hwG, c0]
  rw [hval, hpt]
  exact ⟨Eq.symm, Eq.symm⟩

/-- **A run of the wiring is counted**, for every table of bits on which the wiring fails, with the
receiver's bound (`WiringCRunSound.receive_sound`, whose hypotheses on the layout `L` and the blocks
these are): `μ + 2 v_max`. -/
theorem wiring_counted (h2 : Char2 F) (G : Game F) {a n j : Nat} {e : WiringCDyn.Env F}
    {P : List F → List F → Nat → List F} {bw nB : UInt64} (hw : WordsOk e.w) (hok : (decode e.w).ok)
    (hj : j < G.nRuns) (h : WiringRun G a n j e P bw nB)
    (L : WiringCover.Layout) (hL : L.ok) (hbits : L.bitVars = (decode e.w).bitVars)
    (hnB : nB.toNat = ((decode e.w).blocks L).length)
    (hblk : ∀ i, i < nB.toNat →
      (WiringC.blkOff (H := WiringCDyn.Model e) bw (UInt64.ofNat i)).toNat = (((decode e.w).blocks L).getD i (0, 0)).1 ∧
      vB e bw i = (((decode e.w).blocks L).getD i (0, 0)).2)
    (S : List F) (hS : S.Nodup) (m : Nat → Bool) (hfail : ¬ (decode e.w).Holds m) :
    RunCounted G (fun x => bitVal (m x)) S j a n ((decode e.w).mu + 2 * vMax (vB e bw) nB.toNat) := by
  have key := fun p x y hp hx => wiring_accTrue h2 G (fun x => bitVal (m x)) hw hok hj h p x y hp hx
  refine ⟨fun p x y hp hx => ?_, fun p hp => ?_⟩
  · have h0 := key p x [] hp hx
    rw [List.append_nil] at h0
    rw [key p x y hp hx, h0]
  · have hpl := tuples_length S _ p hp
    have hf : ((tuples S n).filter fun x => runAccTrue G (fun x => bitVal (m x)) (p ++ x) j) =
        (tuples S n).filter fun x =>
          (WiringC.receive (H := WiringCDyn.Model (withCh (stratWi e P p) x)) (⟨[], 0, true⟩ : WiringCDyn.St F) bw nB).ok &&
            decide (∀ i, i < nB.toNat → valB (withCh (stratWi e P p) x) bw (decode e.w).mu i =
              Twist.mle (fun x => bitVal (m x))
                (fullB (withCh (stratWi e P p) x) bw (decode e.w).bitVars (decode e.w).mu i)) := by
      apply List.filter_congr
      intro x hx
      have h0 := key p x [] hpl (tuples_length S _ x hx)
      rwa [List.append_nil] at h0
    rw [hf]
    by_cases hrecv : WiringC.recvOk (H := WiringCDyn.Model (stratWi e P p)) bw nB = true
    · have hc := WiringCRunSound.receive_sound h2 (stratWi e P p) hw hok bw nB hrecv L hL hbits hnB hblk S hS m hfail
      rw [h.own]
      exact hc
    · have hnil : ((tuples S n).filter fun x =>
          (WiringC.receive (H := WiringCDyn.Model (withCh (stratWi e P p) x)) (⟨[], 0, true⟩ : WiringCDyn.St F) bw nB).ok &&
            decide (∀ i, i < nB.toNat → valB (withCh (stratWi e P p) x) bw (decode e.w).mu i =
              Twist.mle (fun x => bitVal (m x))
                (fullB (withCh (stratWi e P p) x) bw (decode e.w).bitVars (decode e.w).mu i))) = [] := by
        refine List.filter_eq_nil_iff.2 fun x _ => ?_
        rw [wiring_refuses _ _ _ (by
          rw [WiringCRunSound.recvOk_ch (stratWi e P p) hw hok x bw nB]
          exact hrecv)]
        simp
      rw [hnil]; simp

#assert_std_axioms runOf_wiring holdsAll_idx wiring_accTrue wiring_counted

end Dsig.Verifier.FlatCSound

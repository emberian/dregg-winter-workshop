-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCCountIntMul
import Dsig.Verifier.FlatCCountWiring
import Dsig.Verifier.ArxCPosSound

/-! # The hash prover's count in the flat sequence's terms

`Dsig.Verifier.FlatCCount` for a run of the hash prover: `ArxRun` says what the caller's layout is (the
record's kind, one claim for each part's sub-slot A and, when the slot is split, one for its sub-slot B,
with the words that Rust's `ArxCo::flat_run` writes, and the run's own challenges), `arx_accTrue` that
the sequence's verdict of such a run and the claims it collects are the receiver's verdict and the claims
that it returns (`ArxCPosRun.retOk`), and `arx_counted` is `ArxCPosSound.receive_sound_full`'s bound for
it. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (Sh)
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
open Dsig.Verifier.ArxCSlotsRun (vec_prefix)
open Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel Dsig.Verifier.ArxCPosVal Dsig.Verifier.ArxCPosSound
open Dsig.Compiler.ArxSkipSound (regOk rv skipPt)

set_option autoImplicit false

section run

variable {F : Type} [LawfulField F]

/-- A run of the hash prover as its receiver's model run. -/
theorem runOf_arx (E : FlatEnv F) (k a b : UInt64) :
    let r := ArxC.receive (H := ArxCSound.Model (E.ax k.toNat)) (⟨[], 0, 0, true⟩ : ArxCSound.St F)
    (runOf E k 2 a b).ok = r.ok ∧ (runOf E k 2 a b).s = r.s ∧ (runOf E k 2 a b).ch = drawnOf (E.ax k.toNat).ch r.d := by
  intro r
  have W := FlatFS.arx_st (E.ax k.toNat) E.lim (⟨⟨[], 0, 0, true⟩, []⟩ : Sh (ArxCSound.St F) F)
  have h0 : ¬ (2 : UInt64) = 0 := by decide
  have h1 : ¬ (2 : UInt64) = 1 := by decide
  simp only [runOf, h0, h1, ↓reduceIte]
  exact ⟨congrArg ArxCSound.St.ok W, congrArg ArxCSound.St.s W,
    congrArg (fun t => drawnOf (E.ax k.toNat).ch (ArxCSound.St.d t)) W⟩

end run

variable {CF : Dsig.BinField.ChallengeField}

/-- The receiver's environment at the words `w`, the strategy `P` after the earlier challenges `p` and
the run's challenges `x`; the skip domain's points are the ones the Lean soundness names. -/
def envAx (node pin : Nat → CF.E) (w : UInt64 → UInt64) (P : List CF.E → List CF.E → Nat → List CF.E) (p x : List CF.E) :
    ArxCSound.Env CF.E :=
  ⟨node, skipPt CF, pin, w, P p, x⟩

/-- `retOk` of a list that ends in the row point, the positions point and the values. -/
theorem retOk_eq (pins : Dsig.Compiler.ArxPinned.Pinned CF) (w : UInt64 → UInt64) (A B : Nat → Nat → Bool)
    (pre s ρ v : List CF.E) (hs : s.length = nV w) (hρ : ρ.length = PP w)
    (hv : v.length = ArxCPos.per (cfgOf pins w A B) * nM w) :
    retOk pins w A B (pre ++ s ++ ρ ++ v) = true ↔ ∀ m, m < nM w →
      v.getD (ArxCPos.per (cfgOf pins w A B) * m) zero =
          Twist.mle (fun i => bitVal (A m i)) (ρ ++ ArxCPos.instPt (cfgOf pins w A B) s m) ∧
        ((cfgOf pins w A B).sp = true → v.getD (ArxCPos.per (cfgOf pins w A B) * m + 1) zero =
          Twist.mle (fun i => bitVal (B m i))
            (ρ.take ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv) ++ ArxCPos.instPt (cfgOf pins w A B) s m)) := by
  have hP : (cfgOf pins w A B).sa + (cfgOf pins w A B).hv = PP w := rfl
  have e1 : vec (pre ++ s ++ ρ ++ v) ((pre ++ s ++ ρ ++ v).length - ArxCPos.per (cfgOf pins w A B) * nM w)
      (ArxCPos.per (cfgOf pins w A B) * nM w) = v := by
    rw [List.length_append (as := pre ++ s ++ ρ), hv, Nat.add_sub_cancel, ← hv, vec_app]
  have e2 : vec (pre ++ s ++ ρ ++ v) ((pre ++ s ++ ρ ++ v).length - ArxCPos.per (cfgOf pins w A B) * nM w - PP w)
      (PP w) = ρ := by
    rw [List.length_append (as := pre ++ s ++ ρ), hv, Nat.add_sub_cancel, List.length_append (as := pre ++ s), hρ,
      Nat.add_sub_cancel, vec_prefix _ _ _ _ (by rw [List.length_append (as := pre ++ s), hρ]; exact Nat.le_refl _), ← hρ, vec_app]
  have e3 : vec (pre ++ s ++ ρ ++ v) ((pre ++ s ++ ρ ++ v).length - ArxCPos.per (cfgOf pins w A B) * nM w - PP w - nV w)
      (nV w) = s := by
    rw [List.length_append (as := pre ++ s ++ ρ), hv, Nat.add_sub_cancel, List.length_append (as := pre ++ s), hρ,
      Nat.add_sub_cancel, List.length_append (as := pre), hs, Nat.add_sub_cancel,
      vec_prefix _ _ _ _ (by simp only [List.length_append, hs]; omega),
      vec_prefix _ _ _ _ (by simp only [List.length_append, hs]; omega), ← hs, vec_app]
  unfold retOk
  simp only [hP, e1, e2, e3, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine forall_congr' fun m => imp_congr_right fun _ => and_congr_right fun _ => ?_
  cases (cfgOf pins w A B).sp <;> simp

variable [DecidableEq CF.E]

/-- **A run of the hash prover, as the caller lays it out.** `o` is run `j`'s record; part `i`'s sub-slot
A is the table at selector `selA i` of `mA i` bits, its sub-slot B's at `selB i` of `mB i`. -/
structure ArxRun (pins : Dsig.Compiler.ArxPinned.Pinned CF) (A B : Nat → Nat → Bool) (G : Game CF.E) (a n j : Nat)
    (node pin : Nat → CF.E) (w : UInt64 → UInt64) (P : List CF.E → List CF.E → Nat → List CF.E) (selA mA selB mB : Nat → Nat) :
    Prop where
  /-- The record is of kind `2`, with a claim for each value. -/
  kind : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → (G.E []).w o = 2 ∧
    ((G.E []).w (o + 7 + (G.E []).w (o + 6))).toNat = ArxCPos.per (cfgOf pins w A B) * nM w
  /-- Part `i`'s claim on sub-slot A, its seven words those of `ArxCo::flat_run`: at the positions'
  challenges, then the row rounds' from the coordinate `kv - 1` on. -/
  claimA : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → ∀ i, i < nM w →
    ∀ q, q = o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i) →
      ((G.E []).w q).toNat = ArxCPos.per (cfgOf pins w A B) * nM w - 1 - ArxCPos.per (cfgOf pins w A B) * i ∧
      ((G.E []).w (q + 1)).toNat = PP w ∧ ((G.E []).w (q + 2)).toNat = PP w ∧
      ((G.E []).w (q + 3)).toNat = PP w + 1 + nV w - (cfgOf pins w A B).kv1 ∧
      ((G.E []).w (q + 4)).toNat = vmOf w i - (cfgOf pins w A B).kv1 ∧
      ((G.E []).w (q + 5)).toNat = selA i ∧ ((G.E []).w (q + 6)).toNat = mA i
  /-- Part `i`'s claim on sub-slot B, at the first `sb + hv` of the positions' challenges. -/
  claimB : (cfgOf pins w A B).sp = true → ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → ∀ i, i < nM w →
    ∀ q, q = o + 7 + (G.E []).w (o + 6) + 1 + 7 * UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i + 1) →
      ((G.E []).w q).toNat = ArxCPos.per (cfgOf pins w A B) * nM w - 1 - (ArxCPos.per (cfgOf pins w A B) * i + 1) ∧
      ((G.E []).w (q + 1)).toNat = PP w ∧ ((G.E []).w (q + 2)).toNat = (cfgOf pins w A B).sbv + (cfgOf pins w A B).hv ∧
      ((G.E []).w (q + 3)).toNat = PP w + 1 + nV w - (cfgOf pins w A B).kv1 ∧
      ((G.E []).w (q + 4)).toNat = vmOf w i - (cfgOf pins w A B).kv1 ∧
      ((G.E []).w (q + 5)).toNat = selB i ∧ ((G.E []).w (q + 6)).toNat = mB i
  selA_lt : ∀ i, i < nM w → selA i < 2 ^ mA i
  selB_lt : ∀ i, i < nM w → selB i < 2 ^ mB i
  /-- The run's own challenges are as many as the receiver draws. -/
  own : n = nOuter w + 1 + PP w
  /-- The run is given its own challenges, and a strategy that depends on the earlier ones. -/
  env : ∀ p x y, p.length = a → x.length = n → (G.E (p ++ x ++ y)).ax (UInt64.ofNat j).toNat = envAx node pin w P p x

/-- **The sequence's verdict of a run of the hash prover is its receiver's**: the run accepts with every
collected claim true of `T` exactly when the receiver's model run accepts and the claims it returns hold
on the committed tables `A`, `B` (`retOk`), which are the segments of `T` that the claims name (`hA`,
`hB`). `hok` is the receiver's own check of the words. -/
theorem arx_accTrue (pins : Dsig.Compiler.ArxPinned.Pinned CF) (A B : Nat → Nat → Bool) (G : Game CF.E) (T : Nat → CF.E)
    {a n j : Nat} {node pin : Nat → CF.E} {w : UInt64 → UInt64} {P : List CF.E → List CF.E → Nat → List CF.E}
    {selA mA selB mB : Nat → Nat} (hok : ArxC.wordsOk (Wd w) = true) (hj : j < G.nRuns)
    (h : ArxRun pins A B G a n j node pin w P selA mA selB mB)
    (hA : ∀ i, i < nM w → ∀ x, x < 2 ^ (PP w + (vmOf w i - (cfgOf pins w A B).kv1)) →
      segOf T (PP w + (vmOf w i - (cfgOf pins w A B).kv1)) (selA i) x = bitVal (A i x))
    (hB : (cfgOf pins w A B).sp = true → ∀ i, i < nM w →
      ∀ x, x < 2 ^ ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv + (vmOf w i - (cfgOf pins w A B).kv1)) →
      segOf T ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv + (vmOf w i - (cfgOf pins w A B).kv1)) (selB i) x =
        bitVal (B i x))
    (p x y : List CF.E) (hp : p.length = a) (hx : x.length = n) :
    runAccTrue G T (p ++ x ++ y) j =
      ((ArxC.receive (H := ArxCSound.Model (envAx node pin w P p x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).ok &&
        retOk pins w A B
          (ArxC.receive (H := ArxCSound.Model (envAx node pin w P p x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).s) := by
  have hwG := G.hw (p ++ x ++ y)
  have hr := run_at (G.E (p ++ x ++ y)) j (by rw [hwG]; exact hj)
  unfold runAccTrue
  rw [hr, hwG]
  simp only
  generalize ho : (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) = o
  obtain ⟨k0, k1⟩ := h.kind o ho.symm
  have cA := h.claimA o ho.symm
  have cB := fun hsp => h.claimB hsp o ho.symm
  obtain ⟨r1, r2, r3⟩ := runOf_arx (G.E (p ++ x ++ y)) (UInt64.ofNat j) ((G.E []).w (o + 1)) ((G.E []).w (o + 2))
  rw [h.env p x y hp hx] at r1 r2 r3
  simp only [runRes, hwG, k0]
  rw [r1, r2, r3]
  obtain ⟨-, hd, pre, hs⟩ := receive_val (pins := pins) (envAx node pin w P p x) A B hok rfl
    (by show nOuter w + 1 + PP w ≤ x.length; rw [hx, h.own]; exact Nat.le_refl _)
  have hxl : x.length = nOuter w + 1 + PP w := by rw [hx, h.own]
  congr 1
  rw [hd, hs, show (envAx node pin w P p x).ch = x from rfl, show (envAx node pin w P p x).w = w from rfl,
    drawnOf_full x _ hxl]
  have hls : (ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8)).length = nV w := by simp [ptsL]
  have hlρ : (rhoL (envAx node pin w P p x)).length = PP w := by simp [rhoL]; rfl
  have hlv : (valsL pins (envAx node pin w P p x) A B).length = ArxCPos.per (cfgOf pins w A B) * nM w := by
    simp [valsL]; rfl
  have hρ : rhoL (envAx node pin w P p x) = (x.drop (nOuter w + 1)).take (PP w) := by
    refine List.ext_getElem (by simp [hlρ]; omega) fun i h1 h2 => ?_
    have hi : i < PP w := by rw [hlρ] at h1; exact h1
    simp only [rhoL, List.getElem_map, List.getElem_range, chAt, List.getElem_take, List.getElem_drop]
    show x.getD (nOuter w + 1 + i) zero = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have wf := cfg_wf pins w hok A B
  have hkv : ∀ i, i < nM w → (cfgOf pins w A B).kv1 ≤ vmOf w i := fun i hi => by
    have := wf.hkv i (by simp [cfgOf, vsOf_length]; omega)
    rwa [show rv (cfgOf pins w A B).vs i = vmOf w i from rv_vsOf w i hi] at this
  obtain ⟨-, -, -, hvm, -⟩ := words_facts w hok
  have hsb : (cfgOf pins w A B).sbv + (cfgOf pins w A B).hv ≤ PP w := Nat.add_le_add_right wf.hsb _
  -- the parts' instance coordinates
  have hinst : ∀ i, i < nM w → ∀ b' n' : UInt64, b'.toNat = PP w + 1 + nV w - (cfgOf pins w A B).kv1 →
      n'.toNat = vmOf w i - (cfgOf pins w A B).kv1 →
      rangeOf x b' n' = ArxCPos.instPt (cfgOf pins w A B) (ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8)) i := by
    intro i hi b' n' hb hn
    have h1 := hkv i hi
    have h2 := hvm i hi
    have hrv : rv (cfgOf pins w A B).vs i = vmOf w i := rv_vsOf w i hi
    unfold ArxCPos.instPt
    rw [hrv]
    refine List.ext_getElem ?_ fun u h3 h4 => ?_
    · simp only [rangeOf, List.length_map, List.length_range, hn, List.length_drop, List.length_take, hls]
      omega
    have hu : u < vmOf w i - (cfgOf pins w A B).kv1 := by simpa [rangeOf, hn] using h3
    simp only [rangeOf, List.getElem_map, List.getElem_range, List.getElem_drop, List.getElem_take, ptsL, chAt]
    show x.getD _ zero = x.getD _ zero
    congr 1
    rw [hb, hxl]; unfold nOuter; omega
  have hrho : ∀ b n' : UInt64, b.toNat = PP w → n'.toNat ≤ PP w →
      rangeOf x b n' = (rhoL (envAx node pin w P p x)).take n'.toNat := by
    intro b n' hb hn
    rw [rangeOf_eq _ _ _ (by omega) (by omega), hb, hρ, List.take_take, Nat.min_eq_left hn, hxl]
    congr 2; omega
  -- the values
  have hval : ∀ c, c < ArxCPos.per (cfgOf pins w A B) * nM w → ∀ X : List CF.E, (X ++ valsL pins (envAx node pin w P p x) A B).getD
      ((X ++ valsL pins (envAx node pin w P p x) A B).length - 1 - (ArxCPos.per (cfgOf pins w A B) * nM w - 1 - c)) zero =
      (valsL pins (envAx node pin w P p x) A B).getD c zero := by
    intro c hc X
    rw [List.length_append, hlv, show X.length + ArxCPos.per (cfgOf pins w A B) * nM w - 1 -
      (ArxCPos.per (cfgOf pins w A B) * nM w - 1 - c) = X.length + c by omega, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  have hilen : ∀ i, i < nM w → (ArxCPos.instPt (cfgOf pins w A B) (ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8)) i).length =
      vmOf w i - (cfgOf pins w A B).kv1 := fun i hi => by
    unfold ArxCPos.instPt
    rw [show rv (cfgOf pins w A B).vs i = vmOf w i from rv_vsOf w i hi, List.length_drop, List.length_take, hls,
      Nat.min_eq_left (hvm i hi)]
  rw [Bool.eq_iff_iff, holdsAll_idx, k1, retOk_eq pins w A B _ _ _ _ hls hlρ hlv]
  -- one claim on A, one on B
  have eA : ∀ i, i < nM w → (Twist.mle T (claimAt (G.E (p ++ x ++ y)) (pre ++ ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8) ++
        rhoL (envAx node pin w P p x) ++ valsL pins (envAx node pin w P p x) A B) x (o + 7 + (G.E []).w (o + 6) + 1)
        (UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i))).1 =
      (claimAt (G.E (p ++ x ++ y)) (pre ++ ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8) ++
        rhoL (envAx node pin w P p x) ++ valsL pins (envAx node pin w P p x) A B) x (o + 7 + (G.E []).w (o + 6) + 1)
        (UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i))).2 ↔
      (valsL pins (envAx node pin w P p x) A B).getD (ArxCPos.per (cfgOf pins w A B) * i) zero =
        Twist.mle (fun u => bitVal (A i u)) (rhoL (envAx node pin w P p x) ++
          ArxCPos.instPt (cfgOf pins w A B) (ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8)) i)) := by
    intro i hi
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cA i hi _ rfl
    have hc : ArxCPos.per (cfgOf pins w A B) * i < ArxCPos.per (cfgOf pins w A B) * nM w :=
      Nat.mul_lt_mul_of_pos_left hi (by unfold ArxCPos.per; split <;> omega)
    simp only [claimAt, claimOf, hwG]
    rw [c0, hval _ hc]
    unfold pointOf
    rw [hrho _ _ c1 (by omega), hinst i hi _ _ c3 c4, c2, c5, c6, List.take_of_length_le (Nat.le_of_eq hlρ),
      mle_segOf T _ (selA i) (mA i) (h.selA_lt i hi)]
    rw [mle_congr _ fun u hu => (by
      rw [List.length_append, hlρ, hilen i hi] at hu ⊢
      exact hA i hi u hu : segOf T _ (selA i) u = bitVal (A i u))]
    exact ⟨Eq.symm, Eq.symm⟩
  have eB : (cfgOf pins w A B).sp = true → ∀ i, i < nM w →
      (Twist.mle T (claimAt (G.E (p ++ x ++ y)) (pre ++ ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8) ++
        rhoL (envAx node pin w P p x) ++ valsL pins (envAx node pin w P p x) A B) x (o + 7 + (G.E []).w (o + 6) + 1)
        (UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i + 1))).1 =
      (claimAt (G.E (p ++ x ++ y)) (pre ++ ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8) ++
        rhoL (envAx node pin w P p x) ++ valsL pins (envAx node pin w P p x) A B) x (o + 7 + (G.E []).w (o + 6) + 1)
        (UInt64.ofNat (ArxCPos.per (cfgOf pins w A B) * i + 1))).2 ↔
      (valsL pins (envAx node pin w P p x) A B).getD (ArxCPos.per (cfgOf pins w A B) * i + 1) zero =
        Twist.mle (fun u => bitVal (B i u)) ((rhoL (envAx node pin w P p x)).take
            ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv) ++
          ArxCPos.instPt (cfgOf pins w A B) (ptsL (envAx node pin w P p x) (nV w) (min (nV w) 8)) i)) := by
    intro hsp i hi
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cB hsp i hi _ rfl
    have hper : ArxCPos.per (cfgOf pins w A B) = 2 := by unfold ArxCPos.per; rw [hsp]; rfl
    have hc : ArxCPos.per (cfgOf pins w A B) * i + 1 < ArxCPos.per (cfgOf pins w A B) * nM w := by rw [hper]; omega
    simp only [claimAt, claimOf, hwG]
    rw [c0, hval _ hc]
    unfold pointOf
    rw [hrho _ _ c1 (by omega), hinst i hi _ _ c3 c4, c2, c5, c6, mle_segOf T _ (selB i) (mB i) (h.selB_lt i hi)]
    rw [mle_congr _ fun u hu => (by
      rw [List.length_append, List.length_take, hlρ, hilen i hi, Nat.min_eq_left hsb] at hu ⊢
      exact hB hsp i hi u hu : segOf T _ (selB i) u = bitVal (B i u))]
    exact ⟨Eq.symm, Eq.symm⟩
  constructor
  · intro H i hi
    refine ⟨(eA i hi).1 (H _ (Nat.mul_lt_mul_of_pos_left hi (by unfold ArxCPos.per; split <;> omega))), fun hsp => ?_⟩
    have hper : ArxCPos.per (cfgOf pins w A B) = 2 := by unfold ArxCPos.per; rw [hsp]; rfl
    exact (eB hsp i hi).1 (H _ (by rw [hper]; omega))
  · intro H c hc
    cases hsp : (cfgOf pins w A B).sp with
    | false =>
      have hper : ArxCPos.per (cfgOf pins w A B) = 1 := by unfold ArxCPos.per; rw [hsp]; rfl
      rw [hper, Nat.one_mul] at hc
      have := (eA c hc).2 (H c hc).1
      rwa [hper, Nat.one_mul] at this
    | true =>
      have hper : ArxCPos.per (cfgOf pins w A B) = 2 := by unfold ArxCPos.per; rw [hsp]; rfl
      rw [hper] at hc
      have hi : c / 2 < nM w := by omega
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h0
      · have := (eA _ hi).2 (H _ hi).1
        rwa [hper, show 2 * (c / 2) = c by omega] at this
      · have := (eB hsp _ hi).2 ((H _ hi).2 hsp)
        rwa [hper, show 2 * (c / 2) + 1 = c by omega] at this

/-- **A run of the hash prover is counted**, for every table whose segments hold sub-slots `A`, `B` with a
row on which some constraint fails (`regOk … = false`; `ArxCPosSound.regOk_tabC` says what that is of each
instance), with the receiver's bound (`ArxCPosSound.receive_sound_full`, whose hypotheses on the kernel's
constants `hp`, `hc`, `hn0`, `hn1`, `hnd` these are). -/
theorem arx_counted (pins : Dsig.Compiler.ArxPinned.Pinned CF) (A B : Nat → Nat → Bool) (G : Game CF.E) (T : Nat → CF.E)
    {a n j : Nat} {node pin : Nat → CF.E} {w : UInt64 → UInt64} {P : List CF.E → List CF.E → Nat → List CF.E}
    {selA mA selB mB : Nat → Nat}
    (hp : ∀ i, i < 8 → pin i = pins.point.getD i zero) (hc : pins.count = 8) (hn0 : node 0 = zero) (hn1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true) (hj : j < G.nRuns)
    (h : ArxRun pins A B G a n j node pin w P selA mA selB mB)
    (hA : ∀ i, i < nM w → ∀ x, x < 2 ^ (PP w + (vmOf w i - (cfgOf pins w A B).kv1)) →
      segOf T (PP w + (vmOf w i - (cfgOf pins w A B).kv1)) (selA i) x = bitVal (A i x))
    (hB : (cfgOf pins w A B).sp = true → ∀ i, i < nM w →
      ∀ x, x < 2 ^ ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv + (vmOf w i - (cfgOf pins w A B).kv1)) →
      segOf T ((cfgOf pins w A B).sbv + (cfgOf pins w A B).hv + (vmOf w i - (cfgOf pins w A B).kv1)) (selB i) x =
        bitVal (B i x))
    (S : List CF.E) (hS : S.Nodup) (ht : regOk (vsOf w) (ArxCPos.tabC (cfgOf pins w A B)) = false) :
    RunCounted G T S j a n (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
      ((3 * nM w - 1) + 2 * ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv))) := by
  have key := fun p x y hp hx => arx_accTrue pins A B G T hok hj h hA hB p x y hp hx
  refine ⟨fun p x y hp hx => ?_, fun q hq => ?_⟩
  · have h0 := key p x [] hp hx
    rw [List.append_nil] at h0
    rw [key p x y hp hx, h0]
  · have hql := tuples_length S _ q hq
    have hf : ((tuples S n).filter fun x => runAccTrue G T (q ++ x) j) =
        (tuples S n).filter fun x =>
          (ArxC.receive (H := ArxCSound.Model (envAx node pin w P q x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).ok &&
            retOk pins w A B
              (ArxC.receive (H := ArxCSound.Model (envAx node pin w P q x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).s := by
      apply List.filter_congr
      intro x hx
      have h0 := key q x [] hql (tuples_length S _ x hx)
      rwa [List.append_nil] at h0
    have hcount := receive_sound_full node pin w (P q) [] A B hp hc hn0 hn1 hnd hok S hS ht
    have hown : nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)) = n := by
      rw [h.own, Nat.add_assoc]; rfl
    rw [hown] at hcount
    rw [hf]
    have e : ∀ x : List CF.E,
        ((ArxC.receive (H := ArxCSound.Model (⟨node, skipPt CF, pin, w, P q, x ++ []⟩ : ArxCSound.Env CF.E)) ⟨[], 0, 0, true⟩).ok &&
          retOk pins w A B
            (ArxC.receive (H := ArxCSound.Model (⟨node, skipPt CF, pin, w, P q, x ++ []⟩ : ArxCSound.Env CF.E)) ⟨[], 0, 0, true⟩).s) =
        ((ArxC.receive (H := ArxCSound.Model (envAx node pin w P q x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).ok &&
          retOk pins w A B
            (ArxC.receive (H := ArxCSound.Model (envAx node pin w P q x)) (⟨[], 0, 0, true⟩ : ArxCSound.St CF.E)).s) := by
      intro x; rw [List.append_nil]; rfl
    rw [List.filter_congr fun x _ => e x] at hcount
    exact hcount

#assert_std_axioms runOf_arx retOk_eq arx_accTrue arx_counted

end Dsig.Verifier.FlatCSound

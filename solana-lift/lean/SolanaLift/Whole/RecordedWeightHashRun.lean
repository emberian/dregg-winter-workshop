-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightHash

/-!
# Full `wpG` evaluation of `hashWeightsG` (`Wired.lean`)

Uses `KeptH scratch lo hi` (preserving everything outside the 3-slot scratch
block `[t, f+48)` and the newly allocated region `[lo, hi)`) to step cleanly
through all 135 lines of `hashWeightsG` and prove its return room equals
`hashExpected p γ X zc zw zp ki ku ke`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- Exact number of 24-byte rooms allocated by `hashWeightsG`. -/
def hashWeightRooms (p : Plan) : Nat :=
  250 + 3 * p.k + if p.cols.isSome then 19 else 0

/-- The expected algebraic value returned by `hashWeightsG`. -/
def hashExpected (p : Plan) (γ : Ext) (X : Weigh.Pt Ext)
    (zc zw zp ki ku ke : List Ext) : Ext :=
  let base := Dsig.LastProof.combine γ ((List.range Dsig.LastProof.nReads).map fun j =>
    CommRingOps.mul (Weigh.readWP X zw zp (Dsig.LastProof.hashRead j))
      (Weigh.rowsUp X.r zc.reverse (Dsig.LastProof.hashRead j).up))
  match p.cols with
  | none => base
  | some (D, R) =>
    let l := CommRingOps.mul (CommRingOps.mul (Weigh.colWords X ke) (mle (eqTab X.p) ku))
      (CommRingOps.mul (mle (eqTab (X.r.take 6)) ki) (eqTab (X.r.drop 6) (D / 64)))
    let r := CommRingOps.mul (CommRingOps.mul (Weigh.colWords X ke) (mle (eqTab X.p) ki))
      (CommRingOps.mul (mle (eqTab (X.r.take 6)) ku) (eqTab (X.r.drop 6) (R / 64)))
    add (add base (CommRingOps.mul (ringPow γ Plan.hashReads) l))
      (CommRingOps.mul (ringPow γ (Plan.hashReads + 1)) r)

/-- Memory outside `[scratch, scratch + 72) ∪ [lo, hi)` is untouched. -/
def KeptH (scratch lo hi : Nat) (s s' : VSt) : Prop :=
  (∀ z, (z + 24 ≤ scratch ∨ scratch + 72 ≤ z) → (z + 24 ≤ lo ∨ hi ≤ z) → s'.elts z = s.elts z) ∧
  (∀ z, (z + 8 ≤ scratch ∨ scratch + 72 ≤ z) → (z + 8 ≤ lo ∨ hi ≤ z) → s'.wds z = s.wds z)

theorem keptH_refl (sc lo hi : Nat) (s : VSt) : KeptH sc lo hi s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem keptH_trans {sc lo hi : Nat} {s₁ s₂ s₃ : VSt}
    (h₁ : KeptH sc lo hi s₁ s₂) (h₂ : KeptH sc lo hi s₂ s₃) : KeptH sc lo hi s₁ s₃ :=
  ⟨fun z h1 h2 => (h₂.1 z h1 h2).trans (h₁.1 z h1 h2),
   fun z h1 h2 => (h₂.2 z h1 h2).trans (h₁.2 z h1 h2)⟩

theorem keptH_of_out {sc lo hi a b : Nat} {s s' : VSt}
    (ha : lo ≤ a) (hb : b ≤ hi) (h : KeptOut a b s s') : KeptH sc lo hi s s' :=
  ⟨fun z _ hz => h.1 z (by omega), fun z _ hz => h.2 z (by omega)⟩

theorem keptH_of_scratch {sc lo hi a b : Nat} {s s' : VSt}
    (ha : sc ≤ a) (hb : b ≤ sc + 72) (h : KeptOut a b s s') : KeptH sc lo hi s s' :=
  ⟨fun z hz _ => h.1 z (by omega), fun z hz _ => h.2 z (by omega)⟩

theorem keptH_mono {sc lo₁ hi₁ lo₂ hi₂ : Nat} {s s' : VSt}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) (h : KeptH sc lo₁ hi₁ s s') : KeptH sc lo₂ hi₂ s s' :=
  ⟨fun z h1 h2 => h.1 z h1 (by omega), fun z h1 h2 => h.2 z h1 (by omega)⟩

theorem keptOut_of_keptH {N sc lo hi : Nat} {s s' : VSt}
    (h1 : N ≤ sc) (h2 : sc + 72 ≤ lo) (h3 : lo ≤ hi) (h : KeptH sc lo hi s s') : KeptOut N hi s s' :=
  ⟨fun z hz => h.1 z (by omega) (by omega), fun z hz => h.2 z (by omega) (by omega)⟩

/-- All read-only inputs to `hashWeightsG`, disjoint from `[lo, hi)`. -/
structure HashInputs (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA lo hi : Nat)
    (γ : Ext) (X : Weigh.Pt Ext) (zc zw zp ki ku ke : List Ext) (s : VSt) : Prop where
  hk : 5 ≤ p.k
  hw : X.w.length = 5
  hp : X.p.length = 6
  hr : X.r.length = p.k
  hzc : zc.length = p.k
  hzw : zw.length = 5
  hzp : zp.length = 6
  hki : ki.length = 6
  hku : ku.length = 6
  hke : ke.length = 2
  h1 : s.elts oneA = some one ∧ (oneA + 24 ≤ lo ∨ hi ≤ oneA)
  h0 : s.elts naughtA = some zero ∧ (naughtA + 24 ≤ lo ∨ hi ≤ naughtA)
  hg : s.elts gammaA = some γ ∧ (gammaA + 24 ≤ lo ∨ hi ≤ gammaA)
  hxw : ∀ i, ∀ h : i < 5, s.elts (xA + 24 * i) = some (X.w[i]'(by omega)) ∧
    (xA + 24 * i + 24 ≤ lo ∨ hi ≤ xA + 24 * i)
  hxp : ∀ i, ∀ h : i < 6, s.elts (xA + 24 * 5 + 24 * i) = some (X.p[i]'(by omega)) ∧
    (xA + 24 * 5 + 24 * i + 24 ≤ lo ∨ hi ≤ xA + 24 * 5 + 24 * i)
  hxr : ∀ i, ∀ h : i < p.k, s.elts (xA + 24 * 11 + 24 * i) = some (X.r[i]'(by omega)) ∧
    (xA + 24 * 11 + 24 * i + 24 ≤ lo ∨ hi ≤ xA + 24 * 11 + 24 * i)
  hco : ∀ i, ∀ h : i < p.k, s.elts (xbA + 48 * (11 + i)) = some (CommRingOps.sub one (X.r[i]'(by omega))) ∧
    (xbA + 48 * (11 + i) + 24 ≤ lo ∨ hi ≤ xbA + 48 * (11 + i))
  hblk : ∀ b, b < 32 → s.elts (blocksA + 24 * b) = some (eqTab X.w b) ∧
    (blocksA + 24 * b + 24 ≤ lo ∨ hi ≤ blocksA + 24 * b)
  hzhc : ∀ i, ∀ h : i < p.k, s.elts (zhA + 24 * i) = some (zc[i]'(by omega)) ∧
    (zhA + 24 * i + 24 ≤ lo ∨ hi ≤ zhA + 24 * i)
  hzhw : ∀ i, ∀ h : i < 5, s.elts (zhA + 24 * p.k + 24 * i) = some (zw[i]'(by omega)) ∧
    (zhA + 24 * p.k + 24 * i + 24 ≤ lo ∨ hi ≤ zhA + 24 * p.k + 24 * i)
  hzhp : ∀ i, ∀ h : i < 6, s.elts (zhA + 24 * (p.k + 5) + 24 * i) = some (zp[i]'(by omega)) ∧
    (zhA + 24 * (p.k + 5) + 24 * i + 24 ≤ lo ∨ hi ≤ zhA + 24 * (p.k + 5) + 24 * i)
  hkap : p.cols.isSome = true →
    (∀ i, ∀ h : i < 6, s.elts (kappaA + 24 * i) = some (ki[i]'(by omega)) ∧
      (kappaA + 24 * i + 24 ≤ lo ∨ hi ≤ kappaA + 24 * i)) ∧
    (∀ i, ∀ h : i < 6, s.elts (kappaA + 24 * 6 + 24 * i) = some (ku[i]'(by omega)) ∧
      (kappaA + 24 * 6 + 24 * i + 24 ≤ lo ∨ hi ≤ kappaA + 24 * 6 + 24 * i)) ∧
    (∀ i, ∀ h : i < 2, s.elts (kappaA + 24 * 12 + 24 * i) = some (ke[i]'(by omega)) ∧
      (kappaA + 24 * 12 + 24 * i + 24 ≤ lo ∨ hi ≤ kappaA + 24 * 12 + 24 * i))

theorem HashInputs.kept {p : Plan} {oneA naughtA gammaA xA xbA blocksA zhA kappaA lo hi : Nat}
    {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext} {s s' : VSt}
    (h : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA lo hi γ X zc zw zp ki ku ke s)
    (hk : KeptOut lo hi s s') :
    HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA lo hi γ X zc zw zp ki ku ke s' where
  hk := h.hk; hw := h.hw; hp := h.hp; hr := h.hr
  hzc := h.hzc; hzw := h.hzw; hzp := h.hzp; hki := h.hki; hku := h.hku; hke := h.hke
  h1 := ⟨(hk.1 _ h.h1.2).trans h.h1.1, h.h1.2⟩
  h0 := ⟨(hk.1 _ h.h0.2).trans h.h0.1, h.h0.2⟩
  hg := ⟨(hk.1 _ h.hg.2).trans h.hg.1, h.hg.2⟩
  hxw i hi' := ⟨(hk.1 _ (h.hxw i hi').2).trans (h.hxw i hi').1, (h.hxw i hi').2⟩
  hxp i hi' := ⟨(hk.1 _ (h.hxp i hi').2).trans (h.hxp i hi').1, (h.hxp i hi').2⟩
  hxr i hi' := ⟨(hk.1 _ (h.hxr i hi').2).trans (h.hxr i hi').1, (h.hxr i hi').2⟩
  hco i hi' := ⟨(hk.1 _ (h.hco i hi').2).trans (h.hco i hi').1, (h.hco i hi').2⟩
  hblk b hb := ⟨(hk.1 _ (h.hblk b hb).2).trans (h.hblk b hb).1, (h.hblk b hb).2⟩
  hzhc i hi' := ⟨(hk.1 _ (h.hzhc i hi').2).trans (h.hzhc i hi').1, (h.hzhc i hi').2⟩
  hzhw i hi' := ⟨(hk.1 _ (h.hzhw i hi').2).trans (h.hzhw i hi').1, (h.hzhw i hi').2⟩
  hzhp i hi' := ⟨(hk.1 _ (h.hzhp i hi').2).trans (h.hzhp i hi').1, (h.hzhp i hi').2⟩
  hkap hcol :=
    ⟨fun i hi' => ⟨(hk.1 _ ((h.hkap hcol).1 i hi').2).trans ((h.hkap hcol).1 i hi').1, ((h.hkap hcol).1 i hi').2⟩,
     fun i hi' => ⟨(hk.1 _ ((h.hkap hcol).2.1 i hi').2).trans ((h.hkap hcol).2.1 i hi').1, ((h.hkap hcol).2.1 i hi').2⟩,
     fun i hi' => ⟨(hk.1 _ ((h.hkap hcol).2.2 i hi').2).trans ((h.hkap hcol).2.2 i hi').1, ((h.hkap hcol).2.2 i hi').2⟩⟩

/-- Single `put (.dot dst a c count)` step. -/
theorem step_dot (E : Env) (I : Bytes) (w dst a c count : Nat)
    {b : Build} {s : VSt} {av cv : Nat → Ext}
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 24 ≤ w))
    (ha : ∀ j, j < count → s.elts (a + 24 * j) = some (av j))
    (hc : ∀ j, j < count → s.elts (c + 24 * j) = some (cv j)) :
    wpG (put (.dot dst a c count)) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts dst = some (sumTo (fun j => CommRingOps.mul (av j) (cv j)) count) ∧
        KeptOut dst (dst + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  rw [wpG_put]
  refine ⟨[.dot dst a c count], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ dst _,
    inputs_flat_single E I w _ s (away_flat_dot hw)⟩
  change (Step.val1 E I (.dot dst a c count) s).elts dst = some _
  simp only [Step.val1, VSt.put_self]
  congr 1
  exact sumTo_congr count fun j hj => by rw [VSt.val_of _ (ha j hj), VSt.val_of _ (hc j hj)]

/-- `below` loop in `hashWeightsG`: computes `prodTo (fun i => 1 - zc[i]) (k - 1)` and `t = 1 - zc[k-1]`. -/
theorem step_below (E : Env) (I : Bytes) (w oneA zhA t : Nat) (k : Nat) (hk : 2 ≤ k)
    {b : Build} {s : VSt} {zc : List Ext} (hzc : zc.length = k)
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (hwt : 24 ≤ t ∧ (w + 24 ≤ t ∨ t + 24 ≤ w))
    (hone : s.elts oneA = some one)
    (h1sep : (oneA + 24 ≤ t ∨ t + 72 ≤ oneA) ∧ (oneA + 24 ≤ b.next ∨ b.next + 24 ≤ oneA))
    (htb : t + 72 ≤ b.next)
    (hzh : ∀ i, ∀ h : i < k, s.elts (zhA + 24 * i) = some (zc[i]'(by omega)) ∧
      (zhA + 24 * i + 24 ≤ t ∨ t + 72 ≤ zhA + 24 * i) ∧
      (zhA + 24 * i + 24 ≤ b.next ∨ b.next + 24 ≤ zhA + 24 * i)) :
    wpG (do
        let below ← fSubNew oneA zhA
        for i in [1 : k - 1] do
          subTo t oneA (zhA + 24 * i)
          mulTo below below t
        subTo t oneA (zhA + 24 * (k - 1))
        return below)
      (fun below b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ below = b.next ∧
          b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts below = some (Dsig.LastProof.prodTo (fun i => CommRingOps.sub one (zc.getD i zero)) (k - 1)) ∧
          s'.elts t = some (CommRingOps.sub one (zc.getD (k - 1) zero)) ∧
          KeptH t b.next (b.next + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  have hz0 : s.elts zhA = some (zc[0]'(by omega)) := by simpa using (hzh 0 (by omega)).1
  rw [wpG_bind]
  refine wpG_mono (fSubNew oneA zhA) (fun below b0 ⟨t0, hs0, hbel, hn0, hm0, hv0, hk0, hi0⟩ => ?_) b
    (step_fSubNew E I w oneA zhA hw hone hz0)
  subst hbel
  rw [wpG_bind]
  let fv := fun i => CommRingOps.sub one (zc.getD i zero)
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = N + 24 ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts N = some (Dsig.LastProof.prodTo fv (i + 1)) ∧
      KeptH t N (N + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  have h0_val : (afterSteps E I s (primitiveSteps t0)).elts N = some (Dsig.LastProof.prodTo fv 1) := by
    rw [hv0]
    show some (CommRingOps.sub one (zc[0]'(by omega))) = some (CommRingOps.mul one (CommRingOps.sub one (zc.getD 0 zero)))
    rw [one_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine wpG_forIn_range 1 (k - 1) () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    b0 ⟨t0, hs0, hn0, hm0, h0_val, keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk0, hi0⟩
  · -- Loop body at index 1 + i (< k - 1)
    let sx := afterSteps E I s (primitiveSteps tx)
    have hox : sx.elts oneA = some one := (hkx.1 _ h1sep.1 h1sep.2).trans hone
    have hz_i : sx.elts (zhA + 24 * (1 + i)) = some (zc[1 + i]'(by omega)) :=
      (hkx.1 _ (hzh (1 + i) (by omega)).2.1 (hzh (1 + i) (by omega)).2.2).trans (hzh (1 + i) (by omega)).1
    rw [wpG_bind]
    refine wpG_mono (subTo t oneA (zhA + 24 * (1 + i))) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_subTo E I w t oneA (zhA + 24 * (1 + i)) hwt hox hz_i)
    let s1 := afterSteps E I sx (primitiveSteps t1)
    have hN1 : s1.elts N = some (Dsig.LastProof.prodTo fv (i + 1)) := (hk1.1 _ (by omega)).trans hdx
    rw [wpG_bind]
    refine wpG_mono (mulTo N N t) (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
      (step_mulTo E I w N N t hw hN1 hv1)
    rw [wpG_pure]
    refine ⟨tx ++ (t1 ++ t2), by simp only [hs2, hs1, hsx, List.append_assoc],
      by rw [hn2, hn1, hnx], by rw [hm2, hm1, hmx], ?_, ?_, ?_⟩
    · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2))) = afterSteps E I s1 (primitiveSteps t2) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev, hv2]
      show some (CommRingOps.mul (Dsig.LastProof.prodTo fv (i + 1)) (CommRingOps.sub one (zc[1 + i]'(by omega)))) =
        some (CommRingOps.mul (Dsig.LastProof.prodTo fv (i + 1)) (CommRingOps.sub one (zc.getD (i + 1) zero)))
      have hidx : zc[1 + i]'(by omega) = zc[i + 1]'(by omega) := by congr 1; omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2))) = afterSteps E I s1 (primitiveSteps t2) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]
      exact keptH_trans hkx (keptH_trans (keptH_of_scratch (Nat.le_refl _) (by omega) hk1)
        (keptH_of_out (Nat.le_refl _) (Nat.le_refl _) hk2))
    · simp only [primitiveSteps_append, inputs_append']
      rw [hix, hi1, hi2]; rfl
  · -- After loop: subTo t oneA (zhA + 24 * (k - 1)); return N
    let sx := afterSteps E I s (primitiveSteps tx)
    have hox : sx.elts oneA = some one := (hkx.1 _ h1sep.1 h1sep.2).trans hone
    have hz_last : sx.elts (zhA + 24 * (k - 1)) = some (zc[k - 1]'(by omega)) :=
      (hkx.1 _ (hzh (k - 1) (by omega)).2.1 (hzh (k - 1) (by omega)).2.2).trans (hzh (k - 1) (by omega)).1
    rw [wpG_bind]
    refine wpG_mono (subTo t oneA (zhA + 24 * (k - 1))) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_subTo E I w t oneA (zhA + 24 * (k - 1)) hwt hox hz_last)
    rw [wpG_pure]
    refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], rfl, hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_, ?_⟩
    · rw [primitiveSteps_append, afterSteps_append, (hk1.1 _ (by omega)).trans hdx, show k - 1 - 1 + 1 = k - 1 by omega]
    · rw [primitiveSteps_append, afterSteps_append, hv1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptH_trans hkx (keptH_of_scratch (Nat.le_refl _) (by omega) hk1)
    · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Column sums `for c in [0:5] do copyTo (columns + 24*c) (ezw + 24*c); for b in [c+5 : 32 : 5] do ...`. -/
theorem step_colSums (E : Env) (I : Bytes) (w columns ezw : Nat)
    {b : Build} {s : VSt} {zw : List Ext}
    (hw : 24 ≤ columns ∧ (w + 24 ≤ columns ∨ columns + 120 ≤ w))
    (hezw : ∀ j, j < 32 → s.elts (ezw + 24 * j) = some (eqTab zw j))
    (hsep : ezw + 24 * 32 ≤ columns ∨ columns + 120 ≤ ezw) :
    wpG (for c in [0:5] do
          copyTo (columns + 24 * c) (ezw + 24 * c)
          for b in [c + 5 : 32 : 5] do addTo (columns + 24 * c) (columns + 24 * c) (ezw + 24 * b))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ c, c < 5 → s'.elts (columns + 24 * c) = some (colSum zw c)) ∧
          KeptOut columns (columns + 120) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  have hcol := colSum_explicit zw
  have oneCol : ∀ (c : Nat) (hc : c < 5) (bx : Build) (sx : VSt),
      (∀ j, j < 32 → sx.elts (ezw + 24 * j) = some (eqTab zw j)) →
      wpG (do
            copyTo (columns + 24 * c) (ezw + 24 * c)
            for b in [c + 5 : 32 : 5] do addTo (columns + 24 * c) (columns + 24 * c) (ezw + 24 * b))
        (fun _ b' =>
          ∃ tail, b'.steps.toList = bx.steps.toList ++ tail ∧ b'.next = bx.next ∧ b'.marks = bx.marks ∧
            let s' := afterSteps E I sx (primitiveSteps tail)
            s'.elts (columns + 24 * c) = some (colSum zw c) ∧
            KeptOut (columns + 24 * c) (columns + 24 * c + 24) sx s' ∧
            inputs E I w (primitiveSteps tail) sx = []) bx := by
    intro c hc bx sx hse
    rw [wpG_bind]
    refine wpG_mono (copyTo (columns + 24 * c) (ezw + 24 * c))
      (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ => ?_) bx
      (step_copyTo E I w (columns + 24 * c) (ezw + 24 * c) (by omega) (hse c (by omega)))
    let s0 := afterSteps E I sx (primitiveSteps t0)
    have hse0 : ∀ j, j < 32 → s0.elts (ezw + 24 * j) = some (eqTab zw j) := fun j hj =>
      (hk0.1 _ (by omega)).trans (hse j hj)
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlist : ∀ (l : List Nat), (∀ j ∈ l, j < 32) →
        wpG (for x in l do addTo (columns + 24 * c) (columns + 24 * c) (ezw + 24 * x))
          (fun _ b1 =>
            ∃ tail, b1.steps.toList = bx.steps.toList ++ tail ∧ b1.next = bx.next ∧ b1.marks = bx.marks ∧
              let s' := afterSteps E I sx (primitiveSteps tail)
              s'.elts (columns + 24 * c) = some (l.foldl (fun acc x => add acc (eqTab zw x)) (eqTab zw c)) ∧
              KeptOut (columns + 24 * c) (columns + 24 * c + 24) sx s' ∧
              inputs E I w (primitiveSteps tail) sx = []) b0 := by
      intro l hl
      refine wpG_mono _ (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b0
        (step_addList E I w (columns + 24 * c) (fun x => ezw + 24 * x) l (by omega) hv0
          (fun x hx => ⟨hse0 x (hl x hx), by have := hl x hx; omega⟩))
      refine ⟨t0 ++ t1, by rw [hs1, hs0, List.append_assoc], hn1.trans hn0, hm1.trans hm0, ?_, ?_, ?_⟩
      · rw [primitiveSteps_append, afterSteps_append]; exact hv1
      · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hk0 hk1
      · rw [primitiveSteps_append, inputs_append', hi0, hi1]; rfl
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · refine wpG_mono _ (fun _ b1 ⟨t, hs, hn, hm, hv, hk, hi⟩ => ⟨t, hs, hn, hm, hv.trans (congrArg some hcol.1.symm), hk, hi⟩) b0
        (hlist _ (by decide))
    · refine wpG_mono _ (fun _ b1 ⟨t, hs, hn, hm, hv, hk, hi⟩ => ⟨t, hs, hn, hm, hv.trans (congrArg some hcol.2.1.symm), hk, hi⟩) b0
        (hlist _ (by decide))
    · refine wpG_mono _ (fun _ b1 ⟨t, hs, hn, hm, hv, hk, hi⟩ => ⟨t, hs, hn, hm, hv.trans (congrArg some hcol.2.2.1.symm), hk, hi⟩) b0
        (hlist _ (by decide))
    · refine wpG_mono _ (fun _ b1 ⟨t, hs, hn, hm, hv, hk, hi⟩ => ⟨t, hs, hn, hm, hv.trans (congrArg some hcol.2.2.2.1.symm), hk, hi⟩) b0
        (hlist _ (by decide))
    · refine wpG_mono _ (fun _ b1 ⟨t, hs, hn, hm, hv, hk, hi⟩ => ⟨t, hs, hn, hm, hv.trans (congrArg some hcol.2.2.2.2.symm), hk, hi⟩) b0
        (hlist _ (by decide))
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ c, c < i → sx.elts (columns + 24 * c) = some (colSum zw c)) ∧
      KeptOut columns (columns + 120) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 5 () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hcx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hcx, hkx, hix⟩ => ⟨tx, hsx, hnx, hmx, fun c hc => hcx c (by omega), hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hse : ∀ j, j < 32 → sx.elts (ezw + 24 * j) = some (eqTab zw j) := fun j hj =>
    (hkx.1 _ (by omega)).trans (hezw j hj)
  have hassoc : ∀ (m1 m2 : Gen Unit) (m3 : Gen (ForInStep Unit)) (Q : ForInStep Unit → Build → Prop) (by_ : Build),
      wpG (do m1; m2; m3) Q by_ ↔ wpG ((do m1; m2; pure ()) >>= fun _ => m3) Q by_ := fun _ _ _ _ _ => by
    simp [wpG_bind]
  rw [hassoc, wpG_bind]
  refine wpG_mono _ (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx (oneCol i (by omega) bx sx hse)
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · intro c hc
    rw [primitiveSteps_append, afterSteps_append]
    by_cases hci : c < i
    · exact (hk1.1 _ (by omega)).trans (hcx c hci)
    · have : c = i := by omega
      subst this; exact hv1
  · rw [primitiveSteps_append, afterSteps_append]
    exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hk1)
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Lane sums `for l in [0:25] do copyTo (lanes + 24*l) (ezw + 24*l); if l < 7 then addTo ...`. -/
theorem step_laneSums (E : Env) (I : Bytes) (w lanes ezw : Nat)
    {b : Build} {s : VSt} {zw : List Ext}
    (hw : 24 ≤ lanes ∧ (w + 24 ≤ lanes ∨ lanes + 24 * 25 ≤ w))
    (hezw : ∀ j, j < 32 → s.elts (ezw + 24 * j) = some (eqTab zw j))
    (hsep : ezw + 24 * 32 ≤ lanes ∨ lanes + 24 * 25 ≤ ezw) :
    wpG (for l in [0:25] do
          copyTo (lanes + 24 * l) (ezw + 24 * l)
          if l < 7 then addTo (lanes + 24 * l) (lanes + 24 * l) (ezw + 24 * (25 + l)))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ l, l < 25 → s'.elts (lanes + 24 * l) = some (laneSum zw l)) ∧
          KeptOut lanes (lanes + 24 * 25) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ l, l < i → sx.elts (lanes + 24 * l) = some (laneSum zw l)) ∧
      KeptOut lanes (lanes + 24 * 25) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 25 () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hlx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hlx, hkx, hix⟩ => ⟨tx, hsx, hnx, hmx, fun l hl => hlx l (by omega), hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hse : ∀ j, j < 32 → sx.elts (ezw + 24 * j) = some (eqTab zw j) := fun j hj =>
    (hkx.1 _ (by omega)).trans (hezw j hj)
  rw [wpG_bind]
  refine wpG_mono (copyTo (lanes + 24 * i) (ezw + 24 * i))
    (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ => ?_) bx
    (step_copyTo E I w (lanes + 24 * i) (ezw + 24 * i) (by omega) (hse i (by omega)))
  let s0 := afterSteps E I sx (primitiveSteps t0)
  rw [wpG_ite]
  by_cases hlt : i < 7
  · rw [ite_eq_left hlt, wpG_bind]
    refine wpG_mono (addTo (lanes + 24 * i) (lanes + 24 * i) (ezw + 24 * (25 + i)))
      (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b0
      (step_addTo E I w (lanes + 24 * i) (lanes + 24 * i) (ezw + 24 * (25 + i)) (by omega)
        hv0 ((hk0.1 _ (by omega)).trans (hse (25 + i) (by omega))))
    rw [wpG_pure]
    refine ⟨tx ++ (t0 ++ t1), by simp only [hs1, hs0, hsx, List.append_assoc],
      by rw [hn1, hn0, hnx], by rw [hm1, hm0, hmx], ?_, ?_, ?_⟩
    · intro l hl
      have hev : afterSteps E I s (primitiveSteps (tx ++ (t0 ++ t1))) = afterSteps E I s0 (primitiveSteps t1) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]
      by_cases hli : l < i
      · exact (hk1.1 _ (by omega)).trans ((hk0.1 _ (by omega)).trans (hlx l hli))
      · have : l = i := by omega
        subst this; rw [hv1]; unfold laneSum; rw [ite_eq_left hlt]
    · have hev : afterSteps E I s (primitiveSteps (tx ++ (t0 ++ t1))) = afterSteps E I s0 (primitiveSteps t1) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]
      exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (by omega) hk0)
        (keptOut_mono (by omega) (by omega) hk1))
    · simp only [primitiveSteps_append, inputs_append']; rw [hix, hi0, hi1]; rfl
  · rw [ite_eq_right hlt, wpG_pure]
    refine ⟨tx ++ t0, by rw [hs0, hsx, List.append_assoc], hn0.trans hnx, hm0.trans hmx, ?_, ?_, ?_⟩
    · intro l hl
      rw [primitiveSteps_append, afterSteps_append]
      by_cases hli : l < i
      · exact (hk0.1 _ (by omega)).trans (hlx l hli)
      · have : l = i := by omega
        subst this; rw [hv0]; unfold laneSum; rw [ite_eq_right hlt]
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hk0)
    · rw [primitiveSteps_append, inputs_append', hix, hi0]; rfl

/-- Rho-turned lanes loop (`gs[s]` and `one_`). -/
theorem step_rhoTurns (E : Env) (I : Bytes) (w : Nat) (p : Plan)
    (oneA naughtA sc f placeTable blocksA ep gs one_ : Nat)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext} {zp : List Ext}
    (hp : X.p.length = 6) (hzp : zp.length = 6)
    (hscf : f = sc + 24)
    (hwf : 24 ≤ f ∧ (w + 24 ≤ f ∨ f + 48 ≤ w))
    (hwg : 24 ≤ gs ∧ (w + 24 ≤ gs ∨ gs + 24 * 25 ≤ w))
    (hwo : 24 ≤ one_ ∧ (w + 24 ≤ one_ ∨ one_ + 24 ≤ w))
    (hone : s.elts oneA = some one) (hnaught : s.elts naughtA = some zero)
    (hep : s.elts ep = some (mle (eqTab zp) X.p))
    (hblk : ∀ j, j < 25 → s.elts (blocksA + 24 * j) = some (eqTab X.w j))
    (hpt : ∀ i, i < 6 →
      s.elts (placeTable + 72 * i) = some (shiftS X.p zp i) ∧
      s.elts (placeTable + 72 * i + 24) = some (shiftU X.p zp i) ∧
      s.elts (placeTable + 72 * i + 48) = some (shiftD X.p zp i))
    (hsep_f : sc + 72 ≤ gs ∧ gs + 24 * 25 = one_)
    (hsep_1 : (oneA + 24 ≤ sc ∨ sc + 72 ≤ oneA) ∧ (oneA + 24 ≤ gs ∨ one_ + 24 ≤ oneA))
    (hsep_0 : (naughtA + 24 ≤ sc ∨ sc + 72 ≤ naughtA) ∧ (naughtA + 24 ≤ gs ∨ one_ + 24 ≤ naughtA))
    (hsep_ep : (ep + 24 ≤ sc ∨ sc + 72 ≤ ep) ∧ (ep + 24 ≤ gs ∨ one_ + 24 ≤ ep))
    (hsep_blk : ∀ j, j < 25 → (blocksA + 24 * j + 24 ≤ sc ∨ sc + 72 ≤ blocksA + 24 * j) ∧
      (blocksA + 24 * j + 24 ≤ gs ∨ one_ + 24 ≤ blocksA + 24 * j))
    (hsep_pt : ∀ i, i < 6 → (placeTable + 72 * i + 72 ≤ sc ∨ sc + 72 ≤ placeTable + 72 * i) ∧
      (placeTable + 72 * i + 72 ≤ gs ∨ one_ + 24 ≤ placeTable + 72 * i)) :
    wpG (for (turn, idx) in rhoTurns.zipIdx do
          if turn = 0 then mulTo (gs + 24 * idx) (blocksA + 24 * idx) ep
          else
            shiftTo p oneA naughtA f placeTable turn 6
            addTo f f (f + 24)
            if turn = 1 then copyTo one_ f
            mulTo (gs + 24 * idx) (blocksA + 24 * idx) f)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ j, j < 25 → s'.elts (gs + 24 * j) = some (Weigh.laneG X zp j)) ∧
          s'.elts one_ = some (Weigh.turned X.p zp 1) ∧
          KeptH sc gs (one_ + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  have hlen : rhoTurns.zipIdx.length = 25 := by decide
  have hget : ∀ i (hi : i < 25),
      rhoTurns.zipIdx[i]'(by rw [hlen]; exact hi) = (rhoTurns.getD i 0, i) := by
    intro i hi
    have : ∀ j ∈ List.range 25,
        rhoTurns.zipIdx.getD j (0, 0) = (rhoTurns.getD j 0, j) := by decide
    have h1 := this i (List.mem_range.mpr hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)] at h1
    exact h1
  have hturn_lt : ∀ i, i < 25 → rhoTurns.getD i 0 < 64 := by
    have : ∀ j ∈ List.range 25, rhoTurns.getD j 0 < 64 := by decide
    exact fun i hi => this i (List.mem_range.mpr hi)
  have hturn1 : rhoTurns.getD 1 0 = 1 := by decide
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ j, j < i → sx.elts (gs + 24 * j) = some (Weigh.laneG X zp j)) ∧
      (1 < i → sx.elts one_ = some (Weigh.turned X.p zp 1)) ∧
      KeptH sc gs (one_ + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  have hfor_pure : ∀ (m : Gen Unit) (Q : Unit → Build → Prop) (by_ : Build),
      wpG (do m; pure ()) Q by_ ↔ wpG m Q by_ := fun _ _ _ => by simp [wpG_bind]
  try rw [hfor_pure]
  refine wpG_forIn_list rhoTurns.zipIdx () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hgx, h1x, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hgx, h1x, hkx, hix⟩ => by
      rw [hlen] at hgx h1x
      exact ⟨tx, hsx, hnx, hmx, hgx, h1x (by decide), hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun h => (Nat.not_lt_zero _ (Nat.lt_of_le_of_lt (by decide : 0 ≤ 1) h)).elim,
      keptH_refl _ _ _ _, rfl⟩
  have hi25 : i < 25 := by rwa [hlen] at hi
  rw [hget i hi25]
  dsimp only
  let turn := rhoTurns.getD i 0
  let sx := afterSteps E I s (primitiveSteps tx)
  have hblk_i : sx.elts (blocksA + 24 * i) = some (eqTab X.w i) :=
    (hkx.1 _ (hsep_blk i hi25).1 (hsep_blk i hi25).2).trans (hblk i hi25)
  have hrho : turn = Weigh.rhoT i := rhoTurns_eq_rhoT i hi25
  by_cases ht0 : turn = 0
  · rw [wpG_ite, ite_eq_left ht0, wpG_bind]
    have hep_x : sx.elts ep = some (mle (eqTab zp) X.p) := (hkx.1 _ hsep_ep.1 hsep_ep.2).trans hep
    refine wpG_mono (mulTo (gs + 24 * i) (blocksA + 24 * i) ep)
      (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_mulTo E I w (gs + 24 * i) (blocksA + 24 * i) ep (by omega) hblk_i hep_x)
    rw [wpG_pure]
    refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [primitiveSteps_append, afterSteps_append]
      by_cases hji : j < i
      · exact (hk1.1 _ (by omega)).trans (hgx j hji)
      · have : j = i := by omega
        subst this
        rw [hv1]; unfold Weigh.laneG; rw [← hrho, ht0, Weigh.turned_zero X.p zp hp]
    · intro h1i
      rw [primitiveSteps_append, afterSteps_append]
      have hne1 : i ≠ 1 := by intro h; subst h; unfold turn at ht0; rw [hturn1] at ht0; cases ht0
      exact (hk1.1 _ (by omega)).trans (h1x (by omega))
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptH_trans hkx (keptH_of_out (by omega) (by omega) hk1)
    · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl
  · rw [wpG_ite, ite_eq_right ht0, wpG_bind]
    have hone_x : sx.elts oneA = some one := (hkx.1 _ hsep_1.1 hsep_1.2).trans hone
    have hnaught_x : sx.elts naughtA = some zero := (hkx.1 _ hsep_0.1 hsep_0.2).trans hnaught
    have hpt_x : ∀ j, j < 6 → sx.elts (placeTable + 72 * j) = some (shiftS X.p zp j) ∧
        sx.elts (placeTable + 72 * j + 24) = some (shiftU X.p zp j) ∧
        sx.elts (placeTable + 72 * j + 48) = some (shiftD X.p zp j) := fun j hj =>
      ⟨(hkx.1 _ (by have := (hsep_pt j hj).1; omega) (by have := (hsep_pt j hj).2; omega)).trans (hpt j hj).1,
       (hkx.1 _ (by have := (hsep_pt j hj).1; omega) (by have := (hsep_pt j hj).2; omega)).trans (hpt j hj).2.1,
       (hkx.1 _ (by have := (hsep_pt j hj).1; omega) (by have := (hsep_pt j hj).2; omega)).trans (hpt j hj).2.2⟩
    refine wpG_mono (shiftTo p oneA naughtA f placeTable turn 6)
      (fun _ b1 ⟨t1, hs1, hn1, hm1, hf1, hf2, hk1, hi1⟩ => ?_) bx
      (step_shiftTo E I w p oneA naughtA f placeTable turn 6 hwf hone_x hnaught_x
        (by omega) hpt_x (fun j hj => by have := (hsep_pt j hj).1; omega))
    let s1 := afterSteps E I sx (primitiveSteps t1)
    rw [wpG_bind]
    refine wpG_mono (addTo f f (f + 24))
      (fun _ b2 ⟨t2, hs2, hn2, hm2, hsum, hk2, hi2⟩ => ?_) b1
      (step_addTo E I w f f (f + 24) (by omega) hf1 hf2)
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    have hturned : s2.elts f = some (Weigh.turned X.p zp turn) := by
      rw [hsum]; congr 1; exact shiftFold_turned X.p zp hp hzp turn (hturn_lt i hi25)
    have hk12 : KeptOut f (f + 48) sx s2 := keptOut_trans hk1 (keptOut_mono (Nat.le_refl _) (by omega) hk2)
    have hblk_2 : s2.elts (blocksA + 24 * i) = some (eqTab X.w i) :=
      (hk12.1 _ (by have := (hsep_blk i hi25).1; omega)).trans hblk_i
    rw [wpG_ite]
    by_cases ht1 : turn = 1
    · rw [ite_eq_left ht1, wpG_bind]
      refine wpG_mono (copyTo one_ f)
        (fun _ b3 ⟨t3, hs3, hn3, hm3, ho3, hk3, hi3⟩ => ?_) b2
        (step_copyTo E I w one_ f hwo hturned)
      let s3 := afterSteps E I s2 (primitiveSteps t3)
      have hf3 : s3.elts f = some (Weigh.turned X.p zp turn) := (hk3.1 _ (by omega)).trans hturned
      have hblk_3 : s3.elts (blocksA + 24 * i) = some (eqTab X.w i) :=
        (hk3.1 _ (by have := (hsep_blk i hi25).2; omega)).trans hblk_2
      rw [wpG_bind]
      refine wpG_mono (mulTo (gs + 24 * i) (blocksA + 24 * i) f)
        (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3
        (step_mulTo E I w (gs + 24 * i) (blocksA + 24 * i) f (by omega) hblk_3 hf3)
      rw [wpG_pure]
      refine ⟨tx ++ (t1 ++ t2 ++ t3 ++ t4), by simp only [hs4, hs3, hs2, hs1, hsx, List.append_assoc],
        by rw [hn4, hn3, hn2, hn1, hnx], by rw [hm4, hm3, hm2, hm1, hmx], ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4))) = afterSteps E I s3 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        by_cases hji : j < i
        · exact (hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans (hgx j hji)))
        · have : j = i := by omega
          subst this; rw [hv4]; unfold Weigh.laneG; rw [← hrho]
      · intro _
        have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4))) = afterSteps E I s3 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev, (hk4.1 _ (by omega)).trans ho3, ht1]
      · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4))) = afterSteps E I s3 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        exact keptH_trans hkx (keptH_trans (keptH_of_scratch (by omega) (by omega) hk12)
          (keptH_trans (keptH_of_out (by omega) (by omega) hk3) (keptH_of_out (by omega) (by omega) hk4)))
      · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
        rw [hix, hi1, hi2, hi3, hi4]; rfl
    · rw [ite_eq_right ht1, wpG_bind]
      refine wpG_mono (mulTo (gs + 24 * i) (blocksA + 24 * i) f)
        (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b2
        (step_mulTo E I w (gs + 24 * i) (blocksA + 24 * i) f (by omega) hblk_2 hturned)
      rw [wpG_pure]
      refine ⟨tx ++ (t1 ++ t2 ++ t4), by simp only [hs4, hs2, hs1, hsx, List.append_assoc],
        by rw [hn4, hn2, hn1, hnx], by rw [hm4, hm2, hm1, hmx], ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t4))) = afterSteps E I s2 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        by_cases hji : j < i
        · exact (hk4.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans (hgx j hji))
        · have : j = i := by omega
          subst this; rw [hv4]; unfold Weigh.laneG; rw [← hrho]
      · intro h1i
        have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t4))) = afterSteps E I s2 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        have hne1 : i ≠ 1 := by intro h; subst h; unfold turn at ht1; exact ht1 hturn1
        exact (hk4.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans (h1x (by omega)))
      · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t4))) = afterSteps E I s2 (primitiveSteps t4) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        exact keptH_trans hkx (keptH_trans (keptH_of_scratch (by omega) (by omega) hk12)
          (keptH_of_out (by omega) (by omega) hk4))
      · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
        rw [hix, hi1, hi2, hi4]; rfl

/-- Chi lane combination `hs[l] = lane 0 + γ * lane 1 + γ^2 * lane 2`. -/
theorem step_hsLoop (E : Env) (I : Bytes) (w hs gs g : Nat)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext} {zp : List Ext} {γ : Ext}
    (hw : 24 ≤ hs ∧ (w + 24 ≤ hs ∨ hs + 24 * 25 ≤ w))
    (hgs : ∀ j, j < 25 → s.elts (gs + 24 * j) = some (Weigh.laneG X zp j))
    (hgam1 : s.elts (g + 24) = some (ringPow γ 1))
    (hgam2 : s.elts (g + 48) = some (ringPow γ 2))
    (hsep_gs : gs + 24 * 25 ≤ hs ∨ hs + 24 * 25 ≤ gs)
    (hsep_g1 : g + 48 ≤ hs ∨ hs + 24 * 25 ≤ g + 24)
    (hsep_g2 : g + 72 ≤ hs ∨ hs + 24 * 25 ≤ g + 48) :
    wpG (for l in [0:25] do
          let lane (i : Nat) : Nat := gs + 24 * piSource ((l + i) % 5 + 5 * (l / 5))
          copyTo (hs + 24 * l) (lane 0)
          mulAddTo (hs + 24 * l) (g + 24 * 1) (lane 1)
          mulAddTo (hs + 24 * l) (g + 24 * 2) (lane 2))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ l, l < 25 → s'.elts (hs + 24 * l) = some (laneH X zp γ l)) ∧
          KeptOut hs (hs + 24 * 25) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  have hpi_lt : ∀ j, j < 25 → piSource j < 25 := by
    have : ∀ j ∈ List.range 25, piSource j < 25 := by decide
    exact fun j hj => this j (List.mem_range.mpr hj)
  have hchi : ∀ l i, l < 25 → i < 3 → (l + i) % 5 + 5 * (l / 5) = Dsig.LastProof.chiLane i l := by
    have : ∀ l ∈ List.range 25, ∀ i ∈ List.range 3, (l + i) % 5 + 5 * (l / 5) = Dsig.LastProof.chiLane i l := by decide
    exact fun l i hl hi => this l (List.mem_range.mpr hl) i (List.mem_range.mpr hi)
  let Inv : Nat → Unit → Build → Prop := fun k _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ l, l < k → sx.elts (hs + 24 * l) = some (laneH X zp γ l)) ∧
      KeptOut hs (hs + 24 * 25) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 25 () _ Inv _ (fun l hl _ bx ⟨tx, hsx, hnx, hmx, hlx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hlx, hkx, hix⟩ => ⟨tx, hsx, hnx, hmx, fun l hl => hlx l (by omega), hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  have hl25 : l < 25 := by omega
  let sx := afterSteps E I s (primitiveSteps tx)
  have hlane : ∀ k, k < 3 → let idx := (l + k) % 5 + 5 * (l / 5)
      idx < 25 ∧ piSource idx < 25 ∧
      sx.elts (gs + 24 * piSource idx) = some (Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane k l))) := by
    intro k hk
    have hi : (l + k) % 5 + 5 * (l / 5) < 25 := by omega
    refine ⟨hi, hpi_lt _ hi, ?_⟩
    have hv := (hkx.1 _ (by have := hpi_lt _ hi; omega)).trans (hgs _ (hpi_lt _ hi))
    rw [hv]
    apply congrArg some
    apply congrArg (Weigh.laneG X zp)
    rw [piSource_eq_piSrc _ hi, hchi l k hl25 hk]
  rw [wpG_bind]
  refine wpG_mono (copyTo (hs + 24 * l) (gs + 24 * piSource ((l + 0) % 5 + 5 * (l / 5))))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_copyTo E I w (hs + 24 * l) _ (by omega) (hlane 0 (by decide)).2.2)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo (hs + 24 * l) (g + 24 * 1) (gs + 24 * piSource ((l + 1) % 5 + 5 * (l / 5))))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_mulAddTo E I w (hs + 24 * l) (g + 24 * 1) _ (by omega) hv1
      ((hk1.1 _ (by omega)).trans ((hkx.1 _ (by omega)).trans hgam1))
      ((hk1.1 _ (by have := (hlane 1 (by decide)).2.1; omega)).trans (hlane 1 (by decide)).2.2))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo (hs + 24 * l) (g + 24 * 2) (gs + 24 * piSource ((l + 2) % 5 + 5 * (l / 5))))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_mulAddTo E I w (hs + 24 * l) (g + 24 * 2) _ (by omega) hv2
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans ((hkx.1 _ (by omega)).trans hgam2)))
      ((hk2.1 _ (by have := (hlane 2 (by decide)).2.1; omega)).trans ((hk1.1 _ (by have := (hlane 2 (by decide)).2.1; omega)).trans (hlane 2 (by decide)).2.2)))
  rw [wpG_pure]
  have hstep_k : KeptOut (hs + 24 * l) (hs + 24 * l + 24) sx (afterSteps E I s2 (primitiveSteps t3)) :=
    keptOut_trans hk1 (keptOut_trans hk2 hk3)
  refine ⟨tx ++ (t1 ++ t2 ++ t3), by simp only [hs3, hs2, hs1, hsx, List.append_assoc],
    by rw [hn3, hn2, hn1, hnx], by rw [hm3, hm2, hm1, hmx], ?_, ?_, ?_⟩
  · intro j hj
    have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    by_cases hjl : j < l
    · exact (hstep_k.1 _ (by omega)).trans (hlx j hjl)
    · have : j = l := by omega
      subst this; exact hv3
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hstep_k)
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hix, hi1, hi2, hi3]; rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_below
  SolanaLift.LastProof.OpeningRun.Weight.step_colSums
  SolanaLift.LastProof.OpeningRun.Weight.step_laneSums
  SolanaLift.LastProof.OpeningRun.Weight.step_rhoTurns
  SolanaLift.LastProof.OpeningRun.Weight.step_hsLoop


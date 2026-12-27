-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightHashRun

/-!
# Complete `wpG` specification of `hashWeightsG` (`Wired.lean`)

Composes the helpers from `RecordedWeightHashRun` across the four phases of
`hashWeightsG` (rows, words/chi, flags/own/up1/up2/total, optional column
sides) to prove that `hashWeightsG` returns `hashExpected p γ X zc zw zp ki ku ke`,
allocates `hashWeightRooms p` rooms, leaves everything outside `[N, N + 24 * hashWeightRooms p)`
untouched, and emits zero `Weight.inputs` terms.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Small helper loops used inside `hashWeightsG` -/

private theorem eqPoints_comm_len (xs ys : List Ext) (h : xs.length = ys.length) :
    eqPoints xs ys = eqPoints ys xs := by
  rw [← mle_eqTab _ _ h, mle_eqTab_comm _ _ h, mle_eqTab _ _ h.symm]

private theorem map_getD_eq_self (xs : List Ext) :
    (List.range xs.length).map (fun i => xs.getD i zero) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  rfl

private theorem prodTo_shiftS_eq (xs ys : List Ext) (h : xs.length = ys.length) :
    Dsig.LastProof.prodTo (shiftS xs ys) xs.length = eqPoints xs ys := by
  have h1 := Weigh.eqPoints_range (fun i => xs.getD i zero) (fun i => ys.getD i zero) xs.length
  rw [map_getD_eq_self xs, h, map_getD_eq_self ys] at h1
  unfold shiftS; rw [h, ← h1]

private theorem prodTo_one_sub_eq (xs : List Ext) :
    Dsig.LastProof.prodTo (fun j => CommRingOps.sub one (xs.getD j zero)) xs.length = eqTab xs 0 := by
  have h := Weigh.eqTab_range_zero (fun j => xs.getD j zero) xs.length
  rw [map_getD_eq_self xs] at h
  exact h.symm

section HashPhases
variable (E : Env) (I : Bytes) (w : Nat)

private theorem wpG_drop_pure {m : Gen PUnit} {Q : PUnit → Build → Prop} {b : Build}
    (h : wpG (do let _ ← m; pure ()) Q b) : wpG m Q b := by
  unfold wpG at h ⊢
  rcases hm : m.run b with ⟨⟨⟩, b'⟩
  simpa [StateT.run_bind, StateT.run_pure, hm] using h

/-- Helper for `for y in [1:5] do put (.dot (dst + 24 * y) cols (srcAt y) 5)`. -/
private theorem step_dotPlanes (dst cols : Nat) (srcAt : Nat → Nat)
    {b : Build} {s : VSt} {cv : Nat → Ext} {sv : Nat → Nat → Ext}
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 120 ≤ w))
    (hcv : ∀ c, c < 5 → s.elts (cols + 24 * c) = some (cv c) ∧ (cols + 24 * c + 24 ≤ dst ∨ dst + 120 ≤ cols + 24 * c))
    (hsv : ∀ y, 1 ≤ y → y < 5 → ∀ c, c < 5 →
      s.elts (srcAt y + 24 * c) = some (sv y c) ∧
      (srcAt y + 24 * c + 24 ≤ dst ∨ dst + 120 ≤ srcAt y + 24 * c)) :
    wpG (forIn [1:5] PUnit.unit fun y _ => do put (.dot (dst + 24 * y) cols (srcAt y) 5); pure (.yield PUnit.unit))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ y, 1 ≤ y → y < 5 → s'.elts (dst + 24 * y) = some (sumTo (fun c => CommRingOps.mul (cv c) (sv y c)) 5)) ∧
          KeptOut dst (dst + 120) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ y, 1 ≤ y → y < 1 + i → sx.elts (dst + 24 * y) = some (sumTo (fun c => CommRingOps.mul (cv c) (sv y c)) 5)) ∧
      KeptOut dst (dst + 120) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 1 5 () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hyx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hyx, hkx, hix⟩ => ⟨tx, hsx, hnx, hmx, fun y h1 h2 => hyx y h1 (by omega), hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, fun _ h1 h2 => (by omega), keptOut_refl _ _ _, rfl⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  rw [wpG_bind]
  refine wpG_mono (put (.dot (dst + 24 * (1 + i)) cols (srcAt (1 + i)) 5))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_dot E I w (dst + 24 * (1 + i)) cols (srcAt (1 + i)) 5 (by omega)
      (fun c hc => (hkx.1 _ (hcv c hc).2).trans (hcv c hc).1)
      (fun c hc => (hkx.1 _ (hsv (1 + i) (by omega) (by omega) c hc).2).trans (hsv (1 + i) (by omega) (by omega) c hc).1))
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · intro y h1 h2
    rw [primitiveSteps_append, afterSteps_append]
    by_cases hlt : y < 1 + i
    · exact (hk1.1 _ (by omega)).trans (hyx y h1 hlt)
    · have : y = 1 + i := by omega
      subst this; exact hv1
  · rw [primitiveSteps_append, afterSteps_append]
    exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hk1)
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Helper for the `before`/`after` 5-column loop in `hashWeightsG`. -/
private theorem step_beforeAfter (before after naughtA columns blocksA : Nat)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext} {zw : List Ext} (hzw : zw.length = 5)
    (hw1 : 24 ≤ before ∧ (w + 24 ≤ before ∨ before + 48 ≤ w))
    (haf : after = before + 24)
    (h0 : s.elts naughtA = some zero ∧ (naughtA + 24 ≤ before ∨ before + 48 ≤ naughtA))
    (hcol : ∀ c, c < 5 → s.elts (columns + 24 * c) = some (colSum zw c) ∧
      (columns + 24 * c + 24 ≤ before ∨ before + 48 ≤ columns + 24 * c))
    (hblk : ∀ j, j < 5 → s.elts (blocksA + 24 * j) = some (eqTab X.w j) ∧
      (blocksA + 24 * j + 24 ≤ before ∨ before + 48 ≤ blocksA + 24 * j)) :
    wpG (do
          copyTo before naughtA
          copyTo after naughtA
          forIn [:5] PUnit.unit fun c _ => do
            mulAddTo before (columns + 24 * c) (blocksA + 24 * ((c + 4) % 5))
            mulAddTo after (columns + 24 * c) (blocksA + 24 * ((c + 1) % 5))
            pure (.yield PUnit.unit))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts before = some (Weigh.wordW X zw (fun b => (b + 4) % 5)) ∧
          s'.elts after = some (Weigh.wordW X zw (fun b => (b + 1) % 5)) ∧
          KeptOut before (before + 48) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  subst haf
  rw [wpG_bind]
  refine wpG_mono (copyTo before naughtA) (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ => ?_) b
    (step_copyTo E I w before naughtA (by omega) h0.1)
  rw [wpG_bind]
  refine wpG_mono (copyTo (before + 24) naughtA) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b0
    (step_copyTo E I w (before + 24) naughtA (by omega) ((hk0.1 _ (by omega)).trans h0.1))
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts before = some (sumTo (fun c => CommRingOps.mul (colSum zw c) (eqTab X.w ((c + 4) % 5))) i) ∧
      sx.elts (before + 24) = some (sumTo (fun c => CommRingOps.mul (colSum zw c) (eqTab X.w ((c + 1) % 5))) i) ∧
      KeptOut before (before + 48) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  have hinit : Inv 0 () b1 := by
    refine ⟨t0 ++ t1, by rw [hs1, hs0, List.append_assoc], hn1.trans hn0, hm1.trans hm0, ?_, ?_, ?_, ?_⟩
    · rw [primitiveSteps_append, afterSteps_append]; exact (hk1.1 _ (by omega)).trans hv0
    · rw [primitiveSteps_append, afterSteps_append]; exact hv1
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk0) (keptOut_mono (by omega) (Nat.le_refl _) hk1)
    · rw [primitiveSteps_append, inputs_append', hi0, hi1]; rfl
  refine wpG_forIn_range 0 5 () _ Inv _ (fun c hc _ bx ⟨tx, hsx, hnx, hmx, hbx, hax, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hbx, hax, hkx, hix⟩ => by
      rw [show (5 - 0 : Nat) = 5 from rfl, wordW_before_eq X zw hzw] at hbx
      rw [show (5 - 0 : Nat) = 5 from rfl, wordW_after_eq X zw hzw] at hax
      exact ⟨tx, hsx, hnx, hmx, hbx, hax, hkx, hix⟩)
    b1 hinit
  simp only [Nat.zero_add]
  have hc5 : c < 5 := by omega
  let sx := afterSteps E I s (primitiveSteps tx)
  have hcol_c : sx.elts (columns + 24 * c) = some (colSum zw c) := (hkx.1 _ (hcol c hc5).2).trans (hcol c hc5).1
  have hb4 : sx.elts (blocksA + 24 * ((c + 4) % 5)) = some (eqTab X.w ((c + 4) % 5)) :=
    (hkx.1 _ (hblk _ (Nat.mod_lt _ (by decide))).2).trans (hblk _ (Nat.mod_lt _ (by decide))).1
  have hb1 : sx.elts (blocksA + 24 * ((c + 1) % 5)) = some (eqTab X.w ((c + 1) % 5)) :=
    (hkx.1 _ (hblk _ (Nat.mod_lt _ (by decide))).2).trans (hblk _ (Nat.mod_lt _ (by decide))).1
  rw [wpG_bind]
  refine wpG_mono (mulAddTo before (columns + 24 * c) (blocksA + 24 * ((c + 4) % 5)))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) bx
    (step_mulAddTo E I w before (columns + 24 * c) (blocksA + 24 * ((c + 4) % 5)) (by omega) hbx hcol_c hb4)
  let s2 := afterSteps E I sx (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo (before + 24) (columns + 24 * c) (blocksA + 24 * ((c + 1) % 5)))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_mulAddTo E I w (before + 24) (columns + 24 * c) (blocksA + 24 * ((c + 1) % 5)) (by omega)
      ((hk2.1 _ (by omega)).trans hax)
      ((hk2.1 _ (by have := (hcol c hc5).2; omega)).trans hcol_c)
      ((hk2.1 _ (by have := (hblk _ (Nat.mod_lt (c + 1) (by decide))).2; omega)).trans hb1))
  rw [wpG_pure]
  refine ⟨tx ++ (t2 ++ t3), by simp only [hs3, hs2, hsx, List.append_assoc],
    by rw [hn3, hn2, hnx], by rw [hm3, hm2, hmx], ?_, ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact (hk3.1 _ (by omega)).trans hv2
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hv3
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk2)
      (keptOut_mono (by omega) (Nat.le_refl _) hk3))
  · simp only [primitiveSteps_append, inputs_append']; rw [hix, hi2, hi3]; rfl


/-! ## Four-phase decomposition of `hashWeightsG` -/

def hashPhaseA (p : Plan) (oneA naughtA gammaA xA xbA zhA : Nat) :
    Gen (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let k := p.k
  let co (i : Nat) : Nat := xbA + 48 * i
  let xr := xA + 24 * 11
  let g ← room (Plan.hashReads + 2)
  copyTo g oneA
  for i in [1 : Plan.hashReads + 2] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gammaA
  let t ← room 1
  let f ← room 2
  let rowTable ← shiftTableG oneA naughtA k (fun j => some (xr + 24 * j)) (fun j => zhA + 24 * (k - 1 - j))
  let row0 ← room 1
  copyTo row0 rowTable
  for j in [1:k] do mulTo row0 row0 (rowTable + 72 * j)
  let row1 ← room 2
  shiftTo p oneA naughtA row1 rowTable 1 k
  let row2 ← room 2
  shiftTo p oneA naughtA row2 rowTable 2 k
  let first ← room 1
  copyTo first (co 11)
  for j in [1:k] do mulTo first first (co (11 + j))
  let below ← fSubNew oneA zhA
  for i in [1 : k - 1] do
    subTo t oneA (zhA + 24 * i)
    mulTo below below t
  subTo t oneA (zhA + 24 * (k - 1))
  mulAddTo row1 first (← fMulNew below t)
  mulAddTo row2 first below
  return (g, t, f, row0, row1, row2)

def hashPhaseB (p : Plan) (oneA naughtA xA blocksA zhA g f : Nat) :
    Gen (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let k := p.k
  let block (b : Nat) : Nat := blocksA + 24 * b
  let xp := xA + 24 * 5
  let zw := zhA + 24 * k
  let zp := zhA + 24 * (k + 5)
  let gam (j : Nat) : Nat := g + 24 * j
  let ew ← eqOf oneA zw xA 5
  let ep ← eqOf oneA zp xp 6
  let ezw ← eqTableNew zw 5
  let columns ← room 5
  for c in [0:5] do
    copyTo (columns + 24 * c) (ezw + 24 * c)
    for b in [c + 5 : 32 : 5] do addTo (columns + 24 * c) (columns + 24 * c) (ezw + 24 * b)
  let lanes ← room 25
  for l in [0:25] do
    copyTo (lanes + 24 * l) (ezw + 24 * l)
    if l < 7 then addTo (lanes + 24 * l) (lanes + 24 * l) (ezw + 24 * (25 + l))
  let plane ← room 5
  for y in [1:5] do
    put (.dot (plane + 24 * y) columns (block (5 * y)) 5)
  let before ← room 1
  let after ← room 1
  copyTo before naughtA
  copyTo after naughtA
  for c in [0:5] do
    mulAddTo before (columns + 24 * c) (block ((c + 4) % 5))
    mulAddTo after (columns + 24 * c) (block ((c + 1) % 5))
  let placeTable ← shiftTableG oneA naughtA 6 (fun i => some (xp + 24 * i)) (fun i => zp + 24 * i)
  let gs ← room 25
  let one_ ← room 1
  for (turn, s) in rhoTurns.zipIdx do
    if turn = 0 then mulTo (gs + 24 * s) (block s) ep
    else
      shiftTo p oneA naughtA f placeTable turn 6
      addTo f f (f + 24)
      if turn = 1 then copyTo one_ f
      mulTo (gs + 24 * s) (block s) f
  let hs ← room 25
  for l in [0:25] do
    let lane (i : Nat) : Nat := gs + 24 * piSource ((l + i) % 5 + 5 * (l / 5))
    copyTo (hs + 24 * l) (lane 0)
    mulAddTo (hs + 24 * l) (gam 1) (lane 1)
    mulAddTo (hs + 24 * l) (gam 2) (lane 2)
  let chi ← dotNew lanes hs 25
  let chis ← room 5
  for y in [1:5] do
    put (.dot (chis + 24 * y) columns (hs + 24 * 5 * y) 5)
  return (ew, ep, plane, before, after, one_, chi, chis)

def hashPhaseC (p : Plan) (oneA naughtA xA zhA g t f : Nat) : Gen Nat := do
  let k := p.k
  let xp := xA + 24 * 5
  let zw := zhA + 24 * k
  let gam (j : Nat) : Nat := g + 24 * j
  let low ← eqTableNew xp 3
  let high ← eqTableNew (xp + 72) 3
  let flags ← room 1
  copyTo flags naughtA
  for (j, at_) in [(35, 3), (36, 4), (37, 5), (38, 6)] do mulAddTo flags (gam j) (low + 24 * at_)
  mulTo flags flags high
  copyTo t naughtA
  for (j, at_) in [(32, 1), (39, 2), (40, 3), (41, 4)] do mulAddTo t (gam j) (low + 24 * at_)
  mulAddTo flags t (high + 72)
  let ends ← shiftTableG oneA naughtA 6 (fun i => if i < 5 then some (zw + 24 * i) else none) (fun i => xp + 24 * i)
  shiftTo p oneA naughtA f ends 8 6
  mulAddTo flags (gam 33) f
  let taken ← eqOf oneA zw xp 5
  mulTo taken taken (xp + 24 * 5)
  mulAddTo flags (gam 34) taken
  return flags

def hashPhaseD (p : Plan) (oneA naughtA xA xbA blocksA kappaA
    g t row0 row1 row2 ew ep plane before after one_ chi chis flags : Nat) : Gen Nat := do
  let k := p.k
  let co (i : Nat) : Nat := xbA + 48 * i
  let block (b : Nat) : Nat := blocksA + 24 * b
  let xp := xA + 24 * 5
  let xr := xA + 24 * 11
  let gam (j : Nat) : Nat := g + 24 * j
  let own ← fMulNew (gam 0) ew
  mulAddTo own (gam 7) (plane + 24 * 2)
  mulAddTo own (gam 8) before
  mulAddTo own (gam 26) (block 25)
  mulAddTo own (gam 27) (block 27)
  mulTo own own ep
  mulTo t after one_
  mulAddTo own (gam 9) t
  mulAddTo own flags (block 31)
  let up1 ← fMulNew (gam 1) ew
  addTo t (gam 3) (gam 10)
  mulAddTo up1 t (plane + 24)
  for y in [2:5] do mulAddTo up1 (gam (2 + y)) (plane + 24 * y)
  mulAddTo up1 (gam 31) (block 25)
  mulTo up1 up1 ep
  mulAddTo up1 (gam 11) chi
  for y in [1:5] do mulAddTo up1 (gam (11 + 3 * y)) (chis + 24 * y)
  let up2 ← fMulNew (gam 2) ew
  mulTo up2 up2 ep
  mulAddTo up2 (gam 28) chi
  let total ← fMulNew row0 own
  mulAddTo total row1 up1
  mulAddTo total row2 up2
  if let some (left, right) := p.cols then
    let words ← eqTableNew (kappaA + 24 * 12) 2
    let word ← room 1
    copyTo word naughtA
    for e in [0:3] do mulAddTo word (words + 24 * e) (block e)
    let side (first rows places : Nat) : Gen Nat := do
      let d ← fMulNew word (← eqOf oneA places xp 6)
      mulTo d d (← eqOf oneA rows xr 6)
      for j in [6:k] do mulTo d d (if (first >>> j) % 2 = 1 then xr + 24 * j else co (11 + j))
      return d
    mulAddTo total (gam Plan.hashReads) (← side left kappaA (kappaA + 24 * 6))
    mulAddTo total (gam (Plan.hashReads + 1)) (← side right (kappaA + 24 * 6) kappaA)
  return total

theorem hashWeightsG_eq_phases (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA : Nat) :
    hashWeightsG p oneA naughtA gammaA xA xbA blocksA zhA kappaA = (do
      let (g, t, f, row0, row1, row2) ← hashPhaseA p oneA naughtA gammaA xA xbA zhA
      let (ew, ep, plane, before, after, one_, chi, chis) ← hashPhaseB p oneA naughtA xA blocksA zhA g f
      let flags ← hashPhaseC p oneA naughtA xA zhA g t f
      hashPhaseD p oneA naughtA xA xbA blocksA kappaA g t row0 row1 row2 ew ep plane before after one_ chi chis flags) := by
  unfold hashWeightsG hashPhaseA hashPhaseB hashPhaseC hashPhaseD
  cases h : p.cols with
  | none => simp only [bind_assoc, pure_bind]
  | some lr => rcases lr with ⟨left, right⟩; simp only [bind_assoc, pure_bind]

/-! ## Phase A proof -/

set_option maxHeartbeats 600000 in
theorem step_hashPhaseA (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA : Nat)
    {b : Build} {s : VSt} {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 * hashWeightRooms p ≤ w))
    (hin : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA b.next (b.next + 24 * hashWeightRooms p)
      γ X zc zw zp ki ku ke s) :
    wpG (hashPhaseA p oneA naughtA gammaA xA xbA zhA) (fun r b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧
        r = (b.next, b.next + 24 * 44, b.next + 24 * 45,
             b.next + 24 * (48 + 3 * p.k), b.next + 24 * (49 + 3 * p.k), b.next + 24 * (51 + 3 * p.k)) ∧
        b'.next = b.next + 24 * (56 + 3 * p.k) ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        (∀ j, j < 44 → s'.elts (b.next + 24 * j) = some (ringPow γ j)) ∧
        s'.elts (b.next + 24 * (48 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 0) ∧
        s'.elts (b.next + 24 * (49 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 1) ∧
        s'.elts (b.next + 24 * (51 + 3 * p.k)) = some (Weigh.rowsUp X.r zc.reverse 2) ∧
        KeptOut b.next (b.next + 24 * (56 + 3 * p.k)) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  let H := 24 * hashWeightRooms p
  have hhr : Plan.hashReads = 42 := rfl
  have hH_ge : 24 * (250 + 3 * p.k) ≤ H := by unfold H hashWeightRooms; split <;> omega
  have hk5 : 5 ≤ p.k := hin.hk
  have h2k : 2 < 2 ^ p.k := by
    have : 2 ^ 5 ≤ 2 ^ p.k := Nat.pow_le_pow_right (by decide) hk5
    omega
  unfold hashPhaseA
  have hgam_assoc : ∀ {α : Type} (m1 : Gen Unit) (m2 : Gen Unit) (m3 : Gen α) (Q : α → Build → Prop) (bx : Build),
      wpG (do m1; m2; m3) Q bx ↔ wpG ((do m1; m2) >>= fun _ => m3) Q bx := fun _ _ _ _ _ => by
    simp [wpG_bind]
  rw [wpG_bind, wpG_room, hgam_assoc, wpG_bind]
  refine wpG_mono (do copyTo N oneA; for i in [1:Plan.hashReads + 2] do mulTo (N + 24 * i) (N + 24 * (i - 1)) gammaA)
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hg_vals, hk1, hi1⟩ => ?_) _
    (step_gammaPowers E I w N oneA gammaA (Plan.hashReads + 2) (by decide) (by omega) hin.h1.1 hin.hg.1 (by have := hin.hg.2; omega))
  let s1 := afterSteps E I s (primitiveSteps t1)
  have hn1' : b1.next = N + 24 * 44 := by rw [hn1]; rfl
  have hin1 := hin.kept (keptOut_mono (Nat.le_refl _) (by omega) hk1)
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only; rw [hn1']
  let sc := N + 24 * 44
  let fA := N + 24 * 45
  have hzc_rev_len : zc.reverse.length = p.k := by simp [hin.hzc]
  refine wpG_mono (shiftTableG oneA naughtA p.k (fun j => some (xA + 24 * 11 + 24 * j)) (fun j => zhA + 24 * (p.k - 1 - j)))
    (fun rowTable b2 ⟨t2, hs2, hrt, hn2, hm2, hrt_vals, hk2, hi2⟩ => ?_) _
    (step_shiftTableG E I w oneA naughtA p.k _ _ (as := X.r) (cs := zc.reverse)
      (by dsimp only; omega) hin1.h1.1 hin1.h0.1 (by dsimp only; have := hin1.h1.2; omega)
      (by dsimp only; have := hin1.h0.2; omega) hin1.hr hzc_rev_len
      (fun i hi => ⟨(hin1.hxr i hi).1, by dsimp only; have := (hin1.hxr i hi).2; omega⟩)
      (fun i hi => ⟨by
        rw [List.getElem_reverse]
        have := (hin1.hzhc (p.k - 1 - i) (by omega)).1
        simpa [hin.hzc] using this,
        by dsimp only; have := (hin1.hzhc (p.k - 1 - i) (by omega)).2; omega⟩))
  dsimp only at hrt hn2 hk2
  have hrt' : rowTable = N + 24 * 47 := hrt
  have hn2' : b2.next = N + 24 * (48 + 3 * p.k) := by rw [hn2]; omega
  subst hrt'
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk12 : KeptOut N (N + H) s s2 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1) (keptOut_mono (by omega) (by omega) hk2)
  have hin2 := hin.kept hk12
  rw [wpG_bind, wpG_room, hgam_assoc, wpG_bind]; rw [hn2']
  let r0A := N + 24 * (48 + 3 * p.k)
  refine wpG_mono (do copyTo r0A (N + 24 * 47); for j in [1:p.k] do mulTo r0A r0A (N + 24 * 47 + 72 * j))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hr0_val, hk3, hi3⟩ => ?_) _
    (step_prodLoop E I w r0A (fun j => N + 24 * 47 + 72 * j) p.k (by omega) (s := s2) (fv := shiftS X.r zc.reverse)
      (by unfold r0A; omega) (fun j hj => (hrt_vals j hj).1) (fun j _ hj => by unfold r0A; omega))
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  have hr0_eq : s3.elts r0A = some (Weigh.rowsUp X.r zc.reverse 0) := by
    rw [hr0_val]; congr 1
    rw [← hin.hr, prodTo_shiftS_eq X.r zc.reverse (by rw [hin.hr, hzc_rev_len]),
        rowsUp_zero X.r zc.reverse (by rw [hin.hr, hzc_rev_len])]
  have hn3' : b3.next = N + 24 * (49 + 3 * p.k) := by rw [hn3]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn3']
  let r1A := N + 24 * (49 + 3 * p.k)
  refine wpG_mono (shiftTo p oneA naughtA r1A (N + 24 * 47) 1 p.k)
    (fun _ b4 ⟨t4, hs4, hn4, hm4, hr1_val, _, hk4, hi4⟩ => ?_) _
    (step_shiftTo E I w p oneA naughtA r1A (N + 24 * 47) 1 p.k (as := X.r) (cs := zc.reverse)
      (by unfold r1A; omega) ((hk3.1 _ (by unfold r0A; have := hin2.h1.2; omega)).trans hin2.h1.1)
      ((hk3.1 _ (by unfold r0A; have := hin2.h0.2; omega)).trans hin2.h0.1)
      (by unfold r1A; have := hin2.h0.2; omega)
      (fun i hi => ⟨(hk3.1 _ (by unfold r0A; omega)).trans (hrt_vals i hi).1,
                    (hk3.1 _ (by unfold r0A; omega)).trans (hrt_vals i hi).2.1,
                    (hk3.1 _ (by unfold r0A; omega)).trans (hrt_vals i hi).2.2⟩)
      (fun i hi => by unfold r1A; omega))
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  have hn4' : b4.next = N + 24 * (51 + 3 * p.k) := by rw [hn4]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn4']
  let r2A := N + 24 * (51 + 3 * p.k)
  have hk24 : KeptOut (N + 24 * (48 + 3 * p.k)) (N + 24 * (51 + 3 * p.k)) s2 s4 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by unfold r0A; omega) hk3)
      (keptOut_mono (by unfold r1A; omega) (by unfold r1A; omega) hk4)
  refine wpG_mono (shiftTo p oneA naughtA r2A (N + 24 * 47) 2 p.k)
    (fun _ b5 ⟨t5, hs5, hn5, hm5, hr2_val, _, hk5, hi5⟩ => ?_) _
    (step_shiftTo E I w p oneA naughtA r2A (N + 24 * 47) 2 p.k (as := X.r) (cs := zc.reverse)
      (by unfold r2A; omega) ((hk24.1 _ (by have := hin2.h1.2; omega)).trans hin2.h1.1)
      ((hk24.1 _ (by have := hin2.h0.2; omega)).trans hin2.h0.1)
      (by unfold r2A; have := hin2.h0.2; omega)
      (fun i hi => ⟨(hk24.1 _ (by omega)).trans (hrt_vals i hi).1,
                    (hk24.1 _ (by omega)).trans (hrt_vals i hi).2.1,
                    (hk24.1 _ (by omega)).trans (hrt_vals i hi).2.2⟩)
      (fun i hi => by unfold r2A; omega))
  let s5 := afterSteps E I s4 (primitiveSteps t5)
  have hn5' : b5.next = N + 24 * (53 + 3 * p.k) := by rw [hn5]; dsimp only; omega
  rw [wpG_bind, wpG_room, hgam_assoc, wpG_bind]; rw [hn5']
  let firstA := N + 24 * (53 + 3 * p.k)
  have hk15 : KeptOut N (N + H) s s5 :=
    keptOut_trans hk12 (keptOut_trans (keptOut_mono (by omega) (by omega) hk24)
      (keptOut_mono (by unfold r2A; omega) (by unfold r2A; omega) hk5))
  have hin5 := hin.kept hk15
  refine wpG_mono (do copyTo firstA (xbA + 48 * 11); for j in [1:p.k] do mulTo firstA firstA (xbA + 48 * (11 + j)))
    (fun _ b6 ⟨t6, hs6, hn6, hm6, hfirst_val, hk6', hi6⟩ => ?_) _
    (step_prodLoop E I w firstA (fun j => xbA + 48 * (11 + j)) p.k (by omega) (s := s5)
      (fv := fun j => CommRingOps.sub one (X.r.getD j zero))
      (by unfold firstA; omega)
      (fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hin.hr]; exact hj)]
        exact (hin5.hco j hj).1)
      (fun j _ hj => by unfold firstA; have := (hin5.hco j hj).2; omega))
  let s6 := afterSteps E I s5 (primitiveSteps t6)
  have hfirst_eq : s6.elts firstA = some (eqTab X.r 0) := by
    rw [hfirst_val]; congr 1; rw [← hin.hr, prodTo_one_sub_eq]
  have hk16 : KeptOut N (N + H) s s6 := keptOut_trans hk15 (keptOut_mono (by unfold firstA; omega) (by unfold firstA; omega) hk6')
  have hin6 := hin.kept hk16
  have hbel_assoc : ∀ {α : Type} (m1 : Gen Nat) (m2 : Nat → Gen Unit) (m3 : Gen Unit) (m4 : Nat → Gen α) (Q : α → Build → Prop) (bx : Build),
      wpG (do let bel ← m1; m2 bel; m3; m4 bel) Q bx ↔
      wpG ((do let bel ← m1; m2 bel; m3; return bel) >>= m4) Q bx := fun _ _ _ _ _ _ => by
    simp [wpG_bind]
  rw [hbel_assoc, wpG_bind]
  refine wpG_mono _ (fun below b7 ⟨t7, hs7, hbel, hn7, hm7, hbel_val, ht_val, hk7, hi7⟩ => ?_) b6
    (step_below E I w oneA zhA sc p.k (by omega) hin.hzc
      (by rw [hn6]; dsimp only; omega) (by unfold sc; omega) hin6.h1.1
      ⟨by unfold sc; have := hin6.h1.2; omega, by rw [hn6]; dsimp only; have := hin6.h1.2; omega⟩
      (by rw [hn6]; dsimp only; unfold sc; omega)
      (fun i hi => ⟨(hin6.hzhc i hi).1, by unfold sc; have := (hin6.hzhc i hi).2; omega,
        by rw [hn6]; dsimp only; have := (hin6.hzhc i hi).2; omega⟩))
  rw [hn6] at hbel hn7 hk7
  dsimp only at hbel hn7 hk7
  have hbel' : below = N + 24 * (54 + 3 * p.k) := by rw [hbel]; omega
  have hn7' : b7.next = N + 24 * (55 + 3 * p.k) := by rw [hn7]; omega
  subst hbel'
  let belA := N + 24 * (54 + 3 * p.k)
  let s7 := afterSteps E I s6 (primitiveSteps t7)
  rw [wpG_bind]
  refine wpG_mono (fMulNew belA sc) (fun bt b8 ⟨t8, hs8, hbt, hn8, hm8, hbt_val, hk8, hi8⟩ => ?_) b7
    (step_fMulNew E I w belA sc (by rw [hn7']; omega) hbel_val ht_val)
  have hbt' : bt = N + 24 * (55 + 3 * p.k) := by rw [hbt, hn7']
  rw [hn7'] at hn8 hk8
  subst hbt'
  let s8 := afterSteps E I s7 (primitiveSteps t8)
  have hrow1_pre : s8.elts r1A = some (sumTo (fun i => CommRingOps.mul (eqTab X.r i) (eqTab zc.reverse (i + 1))) (2 ^ p.k - 1)) := by
    have h1 := (hk8.1 _ (by unfold r1A; omega)).trans ((hk7.1 _ (by unfold sc r1A; omega) (by unfold r1A; omega)).trans
      ((hk6'.1 _ (by unfold firstA r1A; omega)).trans ((hk5.1 _ (by unfold r2A r1A; omega)).trans hr1_val)))
    rw [h1, shiftFold_eq p.k X.r zc.reverse hin.hr hzc_rev_len 1 (by omega)]
  have hrow2_pre : s8.elts r2A = some (sumTo (fun i => CommRingOps.mul (eqTab X.r i) (eqTab zc.reverse (i + 2))) (2 ^ p.k - 2)) := by
    have h2 := (hk8.1 _ (by unfold r2A; omega)).trans ((hk7.1 _ (by unfold sc r2A; omega) (by unfold r2A; omega)).trans
      ((hk6'.1 _ (by unfold firstA r2A; omega)).trans hr2_val))
    rw [h2, shiftFold_eq p.k X.r zc.reverse hin.hr hzc_rev_len 2 h2k]
  have hfirst8 : s8.elts firstA = some (eqTab X.r 0) :=
    (hk8.1 _ (by unfold firstA; omega)).trans ((hk7.1 _ (by unfold sc firstA; omega) (by unfold firstA; omega)).trans hfirst_eq)
  have hbel8 : s8.elts belA = some (Dsig.LastProof.prodTo (fun i => CommRingOps.sub one (zc.getD i zero)) (p.k - 1)) :=
    (hk8.1 _ (by unfold belA; omega)).trans hbel_val
  rw [wpG_bind]
  refine wpG_mono (mulAddTo r1A firstA (N + 24 * (55 + 3 * p.k)))
    (fun _ b9 ⟨t9, hs9, hn9, hm9, hr1_fin, hk9, hi9⟩ => ?_) b8
    (step_mulAddTo E I w r1A firstA (N + 24 * (55 + 3 * p.k)) (by unfold r1A; omega) hrow1_pre hfirst8 hbt_val)
  let s9 := afterSteps E I s8 (primitiveSteps t9)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo r2A firstA belA)
    (fun _ b10 ⟨t10, hs10, hn10, hm10, hr2_fin, hk10, hi10⟩ => ?_) b9
    (step_mulAddTo E I w r2A firstA belA (by unfold r2A; omega)
      ((hk9.1 _ (by unfold r1A r2A; omega)).trans hrow2_pre)
      ((hk9.1 _ (by unfold r1A firstA; omega)).trans hfirst8)
      ((hk9.1 _ (by unfold r1A belA; omega)).trans hbel8))
  let s10 := afterSteps E I s9 (primitiveSteps t10)
  have hbel_sums := below_eq_sums zc (by rw [hin.hzc]; omega)
  have hr0_10 : s10.elts r0A = some (Weigh.rowsUp X.r zc.reverse 0) :=
    (hk10.1 _ (by unfold r2A r0A; omega)).trans ((hk9.1 _ (by unfold r1A r0A; omega)).trans
      ((hk8.1 _ (by unfold r0A; omega)).trans ((hk7.1 _ (by unfold sc r0A; omega) (by unfold r0A; omega)).trans
      ((hk6'.1 _ (by unfold firstA r0A; omega)).trans ((hk5.1 _ (by unfold r2A r0A; omega)).trans
      ((hk4.1 _ (by unfold r1A r0A; omega)).trans hr0_eq))))))
  have hr1_10 : s10.elts r1A = some (Weigh.rowsUp X.r zc.reverse 1) := by
    rw [(hk10.1 _ (by unfold r2A r1A; omega)).trans hr1_fin]
    congr 1
    have hs1' := hbel_sums.1; rw [hin.hzc] at hs1'
    rw [hs1', Weigh.rowsUp_split X.r zc.reverse (by rw [hin.hr, hzc_rev_len]) 1 (by rw [hin.hr]; omega), hin.hr]
  have hr2_10 : s10.elts r2A = some (Weigh.rowsUp X.r zc.reverse 2) := by
    rw [hr2_fin]; congr 1
    have hs2' := hbel_sums.2; rw [hin.hzc] at hs2'
    rw [hs2', Weigh.rowsUp_split X.r zc.reverse (by rw [hin.hr, hzc_rev_len]) 2 (by rw [hin.hr]; omega), hin.hr]
  have hk_1_10 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s1 s10 := by
    have m2 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s1 s2 := keptOut_mono (by omega) (by omega) hk2
    have m3 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s2 s4 := keptOut_mono (by omega) (by omega) hk24
    have m5 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s4 s5 := keptOut_mono (by unfold r2A; omega) (by unfold r2A; omega) hk5
    have m6 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s5 s6 := keptOut_mono (by unfold firstA; omega) (by unfold firstA; omega) hk6'
    have m7 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s6 s7 :=
      keptOut_mono (Nat.le_refl _) (by omega) (keptOut_of_keptH (by unfold sc; omega) (by unfold sc; omega) (by omega) hk7)
    have m8 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s7 s8 := keptOut_mono (by omega) (by omega) hk8
    have m9 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s8 s9 := keptOut_mono (by unfold r1A; omega) (by unfold r1A; omega) hk9
    have m10 : KeptOut (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) s9 s10 := keptOut_mono (by unfold r2A; omega) (by unfold r2A; omega) hk10
    exact keptOut_trans m2 (keptOut_trans m3 (keptOut_trans m5 (keptOut_trans m6 (keptOut_trans m7 (keptOut_trans m8 (keptOut_trans m9 m10))))))
  rw [wpG_pure]
  let tA := t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10
  have hevA : afterSteps E I s (primitiveSteps tA) = s10 := by
    simp only [tA, primitiveSteps_append, afterSteps_append]; rfl
  refine ⟨tA, ?_, rfl, by rw [hn10, hn9, hn8]; omega,
    by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tA, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, List.append_assoc]
  · rw [hevA]; exact fun j hj => (hk_1_10.1 _ (by omega)).trans (hg_vals j hj)
  · rw [hevA]; exact hr0_10
  · rw [hevA]; exact hr1_10
  · rw [hevA]; exact hr2_10
  · rw [hevA]; exact keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1) (keptOut_mono (by omega) (Nat.le_refl _) hk_1_10)
  · simp only [tA, primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10]; rfl

/-! ## Phase B proof -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem step_hashPhaseB (p : Plan) (oneA naughtA gammaA xA xbA blocksA zhA kappaA N : Nat)
    {b10 : Build} {s10 : VSt} {γ : Ext} {X : Weigh.Pt Ext} {zc zw zp ki ku ke : List Ext}
    (hbn : b10.next = N + 24 * (56 + 3 * p.k))
    (hw : 24 ≤ N ∧ (w + 24 ≤ N ∨ N + 24 * hashWeightRooms p ≤ w))
    (hin10 : HashInputs p oneA naughtA gammaA xA xbA blocksA zhA kappaA N (N + 24 * hashWeightRooms p)
      γ X zc zw zp ki ku ke s10)
    (hgam10 : ∀ j, j < 44 → s10.elts (N + 24 * j) = some (ringPow γ j)) :
    wpG (hashPhaseB p oneA naughtA xA blocksA zhA N (N + 24 * 45)) (fun r b' =>
      ∃ tail, b'.steps.toList = b10.steps.toList ++ tail ∧
        r = (N + 24 * (56 + 3 * p.k), N + 24 * (59 + 3 * p.k), N + 24 * (124 + 3 * p.k),
             N + 24 * (129 + 3 * p.k), N + 24 * (130 + 3 * p.k), N + 24 * (175 + 3 * p.k),
             N + 24 * (201 + 3 * p.k), N + 24 * (202 + 3 * p.k)) ∧
        b'.next = N + 24 * (207 + 3 * p.k) ∧ b'.marks = b10.marks ∧
        let s' := afterSteps E I s10 (primitiveSteps tail)
        s'.elts (N + 24 * (56 + 3 * p.k)) = some (mle (eqTab zw) X.w) ∧
        s'.elts (N + 24 * (59 + 3 * p.k)) = some (mle (eqTab zp) X.p) ∧
        (∀ y, 1 ≤ y → y < 5 → s'.elts (N + 24 * (124 + 3 * p.k) + 24 * y) = some (Weigh.wordW X zw (fun b => b % 5 + 5 * y))) ∧
        s'.elts (N + 24 * (129 + 3 * p.k)) = some (Weigh.wordW X zw (fun b => (b + 4) % 5)) ∧
        s'.elts (N + 24 * (130 + 3 * p.k)) = some (Weigh.wordW X zw (fun b => (b + 1) % 5)) ∧
        s'.elts (N + 24 * (175 + 3 * p.k)) = some (Weigh.turned X.p zp 1) ∧
        s'.elts (N + 24 * (201 + 3 * p.k)) = some (Weigh.chiH X zw zp γ (fun b => b % 25)) ∧
        (∀ y, 1 ≤ y → y < 5 → s'.elts (N + 24 * (202 + 3 * p.k) + 24 * y) = some (Weigh.chiH X zw zp γ (fun b => b % 5 + 5 * y))) ∧
        KeptH (N + 24 * 44) (N + 24 * (56 + 3 * p.k)) (N + 24 * (207 + 3 * p.k)) s10 s' ∧
        inputs E I w (primitiveSteps tail) s10 = []) b10 := by
  let H := 24 * hashWeightRooms p
  have hhr : Plan.hashReads = 42 := rfl
  have hH_ge : 24 * (250 + 3 * p.k) ≤ H := by unfold H hashWeightRooms; split <;> omega
  have hk5 : 5 ≤ p.k := hin10.hk
  let sc := N + 24 * 44
  let fA := N + 24 * 45
  unfold hashPhaseB
  rw [wpG_bind]
  refine wpG_mono (eqOf oneA (zhA + 24 * p.k) xA 5)
    (fun ew b11 ⟨t11, hs11, hew, hn11, hm11, hew_val, hk11, hi11⟩ => ?_) b10
    (step_eqOf E I w oneA (zhA + 24 * p.k) xA 5 (by rw [hbn]; omega) hin10.h1.1
      (by rw [hbn]; have := hin10.h1.2; omega) hin10.hzw hin10.hw
      (fun j hj => (hin10.hzhw j hj).1) (fun j hj => (hin10.hxw j hj).1)
      (fun j hj => by rw [hbn]; have := (hin10.hzhw j hj).2; omega)
      (fun j hj => by rw [hbn]; have := (hin10.hxw j hj).2; omega))
  rw [hbn] at hew hn11 hk11; subst hew
  let ewA := N + 24 * (56 + 3 * p.k)
  let s11 := afterSteps E I s10 (primitiveSteps t11)
  have hin11 := hin10.kept (keptOut_mono (by omega) (by omega) hk11)
  have hn11' : b11.next = N + 24 * (59 + 3 * p.k) := by rw [hn11]; omega
  rw [wpG_bind]
  refine wpG_mono (eqOf oneA (zhA + 24 * (p.k + 5)) (xA + 24 * 5) 6)
    (fun ep b12 ⟨t12, hs12, hep, hn12, hm12, hep_val, hk12', hi12⟩ => ?_) b11
    (step_eqOf E I w oneA (zhA + 24 * (p.k + 5)) (xA + 24 * 5) 6 (by rw [hn11']; omega) hin11.h1.1
      (by rw [hn11']; have := hin11.h1.2; omega) hin10.hzp hin10.hp
      (fun j hj => (hin11.hzhp j hj).1) (fun j hj => (hin11.hxp j hj).1)
      (fun j hj => by rw [hn11']; have := (hin11.hzhp j hj).2; omega)
      (fun j hj => by rw [hn11']; have := (hin11.hxp j hj).2; omega))
  rw [hn11'] at hep hn12 hk12'; subst hep
  let epA := N + 24 * (59 + 3 * p.k)
  let s12 := afterSteps E I s11 (primitiveSteps t12)
  have hin12 := hin11.kept (keptOut_mono (by omega) (by omega) hk12')
  have hn12' : b12.next = N + 24 * (62 + 3 * p.k) := by rw [hn12]; omega
  rw [wpG_bind]
  refine wpG_mono (eqTableNew (zhA + 24 * p.k) 5)
    (fun ezw b13 ⟨t13, hs13, hezw, hn13, hm13, hezw_val, hk13, hi13⟩ => ?_) b12
    (step_eqTableNew E I w (zhA + 24 * p.k) 5 (by rw [hn12']; omega) hin10.hzw (fun j hj => (hin12.hzhw j hj).1))
  rw [hn12'] at hezw hn13 hk13; subst hezw
  let ezwA := N + 24 * (62 + 3 * p.k)
  let s13 := afterSteps E I s12 (primitiveSteps t13)
  have hn13' : b13.next = N + 24 * (94 + 3 * p.k) := by rw [hn13]; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn13']
  let colA := N + 24 * (94 + 3 * p.k)
  refine wpG_mono _ (fun _ b14 ⟨t14, hs14, hn14, hm14, hcol_val, hk14, hi14⟩ => ?_) _
    (wpG_drop_pure (step_colSums E I w colA ezwA (s := s13) (zw := zw) (by unfold colA; omega)
      (fun j hj => by simpa [ezwA] using hezw_val j hj) (by unfold colA ezwA; omega)))
  let s14 := afterSteps E I s13 (primitiveSteps t14)
  have hn14' : b14.next = N + 24 * (99 + 3 * p.k) := by rw [hn14]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn14']
  let laneA := N + 24 * (99 + 3 * p.k)
  refine wpG_mono _ (fun _ b15 ⟨t15, hs15, hn15, hm15, hlane_val, hk15', hi15⟩ => ?_) _
    (wpG_drop_pure (step_laneSums E I w laneA ezwA (s := s14) (zw := zw) (by unfold laneA; omega)
      (fun j hj => (hk14.1 _ (by unfold colA ezwA; omega)).trans (by simpa [ezwA] using hezw_val j hj))
      (by unfold laneA ezwA; omega)))
  let s15 := afterSteps E I s14 (primitiveSteps t15)
  have hk_10_15 : KeptOut (N + 24 * (56 + 3 * p.k)) (N + 24 * (124 + 3 * p.k)) s10 s15 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk11)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk12')
        (keptOut_trans (keptOut_mono (by omega) (by omega) hk13)
          (keptOut_trans (keptOut_mono (by unfold colA; omega) (by unfold colA; omega) hk14)
            (keptOut_mono (by unfold laneA; omega) (by unfold laneA; omega) hk15'))))
  have hin15 := hin10.kept (keptOut_mono (by omega) (by omega) hk_10_15)
  have hn15' : b15.next = N + 24 * (124 + 3 * p.k) := by rw [hn15]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn15']
  let planeA := N + 24 * (124 + 3 * p.k)
  refine wpG_mono _ (fun _ b16 ⟨t16, hs16, hn16, hm16, hplane_val, hk16, hi16⟩ => ?_) _
    (step_dotPlanes E I w planeA colA (fun y => blocksA + 24 * (5 * y)) (s := s15) (cv := colSum zw) (sv := fun y c => eqTab X.w (5 * y + c))
      (by unfold planeA; omega)
      (fun c hc => ⟨(hk15'.1 _ (by unfold laneA colA; omega)).trans (hcol_val c hc), by unfold colA planeA; omega⟩)
      (fun y hy1 hy5 c hc => by
        rw [show blocksA + 24 * (5 * y) + 24 * c = blocksA + 24 * (5 * y + c) by omega]
        exact ⟨(hin15.hblk (5 * y + c) (by omega)).1, by unfold planeA; have := (hin15.hblk (5 * y + c) (by omega)).2; omega⟩))
  let s16 := afterSteps E I s15 (primitiveSteps t16)
  have hba_assoc : ∀ {α : Type} (m1 m2 m3 : Gen Unit) (m4 : Gen α) (Q : α → Build → Prop) (bx : Build),
      wpG (do m1; m2; m3; m4) Q bx ↔ wpG ((do m1; m2; m3) >>= fun _ => m4) Q bx := fun _ _ _ _ _ _ => by
    simp [wpG_bind]
  have hn16' : b16.next = N + 24 * (129 + 3 * p.k) := by rw [hn16]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, hba_assoc, wpG_bind]
  dsimp only; rw [hn16']
  have haft_eq : N + 24 * (129 + 3 * p.k) + 24 * 1 = N + 24 * (130 + 3 * p.k) := by omega
  rw [haft_eq]
  let befA := N + 24 * (129 + 3 * p.k)
  let aftA := N + 24 * (130 + 3 * p.k)
  have hin16 := hin15.kept (keptOut_mono (by unfold planeA; omega) (by unfold planeA; omega) hk16)
  refine wpG_mono _ (fun _ b17 ⟨t17, hs17, hn17, hm17, hbef_val, haft_val, hk17, hi17⟩ => ?_) _
    (step_beforeAfter E I w befA aftA naughtA colA blocksA (s := s16) hin10.hzw
      (by unfold befA; omega) (by unfold aftA befA; omega)
      ⟨hin16.h0.1, by unfold befA; have := hin16.h0.2; omega⟩
      (fun c hc => ⟨(hk16.1 _ (by unfold planeA colA; omega)).trans ((hk15'.1 _ (by unfold laneA colA; omega)).trans (hcol_val c hc)),
        by unfold colA befA; omega⟩)
      (fun j hj => ⟨(hin16.hblk j (by omega)).1, by unfold befA; have := (hin16.hblk j (by omega)).2; omega⟩))
  let s17 := afterSteps E I s16 (primitiveSteps t17)
  have hin17 := hin16.kept (keptOut_mono (by unfold befA; omega) (by unfold befA; omega) hk17)
  have hn17' : b17.next = N + 24 * (131 + 3 * p.k) := by rw [hn17]; dsimp only; omega
  rw [wpG_bind]
  refine wpG_mono (shiftTableG oneA naughtA 6 (fun i => some (xA + 24 * 5 + 24 * i)) (fun i => zhA + 24 * (p.k + 5) + 24 * i))
    (fun ptA b18 ⟨t18, hs18, hptA, hn18, hm18, hpt_val, hk18, hi18⟩ => ?_) b17
    (step_shiftTableG E I w oneA naughtA 6 _ _ (as := X.p) (cs := zp)
      (by rw [hn17']; omega) hin17.h1.1 hin17.h0.1
      (by rw [hn17']; have := hin17.h1.2; omega)
      (by rw [hn17']; have := hin17.h0.2; omega) hin10.hp hin10.hzp
      (fun i hi => ⟨(hin17.hxp i hi).1, by rw [hn17']; have := (hin17.hxp i hi).2; omega⟩)
      (fun i hi => ⟨(hin17.hzhp i hi).1, by rw [hn17']; have := (hin17.hzhp i hi).2; omega⟩))
  rw [hn17'] at hptA hn18 hk18; subst hptA
  let ptA := N + 24 * (131 + 3 * p.k)
  let s18 := afterSteps E I s17 (primitiveSteps t18)
  have hk_10_18 : KeptOut (N + 24 * (56 + 3 * p.k)) (N + 24 * (150 + 3 * p.k)) s10 s18 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_10_15)
      (keptOut_trans (keptOut_mono (by unfold planeA; omega) (by unfold planeA; omega) hk16)
        (keptOut_trans (keptOut_mono (by unfold befA; omega) (by unfold befA; omega) hk17)
          (keptOut_mono (by omega) (by omega) hk18)))
  have hin18 := hin10.kept (keptOut_mono (by omega) (by omega) hk_10_18)
  have hep18 : s18.elts epA = some (mle (eqTab zp) X.p) := by
    have h1 := (hk18.1 _ (by omega)).trans ((hk17.1 _ (by unfold befA; omega)).trans
      ((hk16.1 _ (by unfold planeA; omega)).trans ((hk15'.1 _ (by unfold laneA; omega)).trans
      ((hk14.1 _ (by unfold colA; omega)).trans ((hk13.1 _ (by omega)).trans hep_val)))))
    rw [h1, mle_eqTab zp X.p (by rw [hin10.hzp, hin10.hp])]
  have hn18' : b18.next = N + 24 * (150 + 3 * p.k) := by rw [hn18]; omega
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only; rw [hn18']
  have hone_eq : N + 24 * (150 + 3 * p.k) + 24 * 25 = N + 24 * (175 + 3 * p.k) := by omega
  rw [hone_eq]
  let gsA := N + 24 * (150 + 3 * p.k)
  let one_A := N + 24 * (175 + 3 * p.k)
  refine wpG_mono _ (fun _ b19 ⟨t19, hs19, hn19, hm19, hgs_val, hone_val, hk19, hi19⟩ => ?_) _
    (wpG_drop_pure (step_rhoTurns E I w p oneA naughtA sc fA ptA blocksA epA gsA one_A (s := s18) hin10.hp hin10.hzp
      (by unfold sc fA; omega) (by unfold fA; omega) (by unfold gsA; omega) (by unfold one_A; omega)
      hin18.h1.1 hin18.h0.1 hep18 (fun j hj => (hin18.hblk j (by omega)).1) hpt_val
      ⟨by unfold sc gsA; omega, by unfold gsA one_A; omega⟩
      ⟨by unfold sc; have := hin18.h1.2; omega, by unfold gsA one_A; have := hin18.h1.2; omega⟩
      ⟨by unfold sc; have := hin18.h0.2; omega, by unfold gsA one_A; have := hin18.h0.2; omega⟩
      ⟨by unfold sc epA; omega, by unfold gsA one_A epA; omega⟩
      (fun j hj => ⟨by unfold sc; have := (hin18.hblk j (by omega)).2; omega,
                    by unfold gsA one_A; have := (hin18.hblk j (by omega)).2; omega⟩)
      (fun i hi => ⟨by unfold sc ptA; omega, by unfold gsA one_A ptA; omega⟩)))
  let s19 := afterSteps E I s18 (primitiveSteps t19)
  have hgam19 : ∀ j, j < 44 → s19.elts (N + 24 * j) = some (ringPow γ j) := fun j hj =>
    (hk19.1 _ (by unfold sc; omega) (by unfold gsA one_A; omega)).trans ((hk_10_18.1 _ (by omega)).trans (hgam10 j hj))
  have hn19' : b19.next = N + 24 * (176 + 3 * p.k) := by rw [hn19]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn19']
  let hsA := N + 24 * (176 + 3 * p.k)
  refine wpG_mono _ (fun _ b20 ⟨t20, hs20, hn20, hm20, hhs_val, hk20, hi20⟩ => ?_) _
    (wpG_drop_pure (step_hsLoop E I w hsA gsA N (s := s19) (by unfold hsA; omega) hgs_val
      (hgam19 1 (by decide)) (hgam19 2 (by decide))
      (by unfold gsA hsA; omega) (by unfold hsA; omega) (by unfold hsA; omega)))
  let s20 := afterSteps E I s19 (primitiveSteps t20)
  have hn20' : b20.next = N + 24 * (201 + 3 * p.k) := by rw [hn20]; dsimp only; omega
  rw [wpG_bind]
  refine wpG_mono (dotNew laneA hsA 25) (fun chi b21 ⟨t21, hs21, hchi, hn21, hm21, hchi_val, hk21, hi21⟩ => ?_) b20
    (step_dotNew E I w laneA hsA 25 (by rw [hn20']; omega)
      (fun l hl => (hk20.1 _ (by unfold hsA laneA; omega)).trans
        ((hk19.1 _ (by unfold sc laneA; omega) (by unfold gsA one_A laneA; omega)).trans
        ((hk18.1 _ (by unfold laneA; omega)).trans ((hk17.1 _ (by unfold befA laneA; omega)).trans
        ((hk16.1 _ (by unfold planeA laneA; omega)).trans (hlane_val l hl))))))
      hhs_val)
  rw [hn20'] at hchi hn21 hk21; subst hchi
  let chiA := N + 24 * (201 + 3 * p.k)
  let s21 := afterSteps E I s20 (primitiveSteps t21)
  have hchi_eq : s21.elts chiA = some (Weigh.chiH X zw zp γ (fun b => b % 25)) := by
    rw [hchi_val, chiH_lanes_eq X zw zp hin10.hzw γ]
  have hn21' : b21.next = N + 24 * (202 + 3 * p.k) := by rw [hn21]; omega
  rw [wpG_bind, wpG_room, wpG_bind]; rw [hn21']
  let chisA := N + 24 * (202 + 3 * p.k)
  refine wpG_mono _ (fun _ b22 ⟨t22, hs22, hn22, hm22, hchis_val, hk22, hi22⟩ => ?_) _
    (step_dotPlanes E I w chisA colA (fun y => hsA + 24 * 5 * y) (s := s21) (cv := colSum zw) (sv := fun y c => laneH X zp γ (5 * y + c))
      (by unfold chisA; omega)
      (fun c hc => ⟨(hk21.1 _ (by unfold colA; omega)).trans ((hk20.1 _ (by unfold hsA colA; omega)).trans
        ((hk19.1 _ (by unfold sc colA; omega) (by unfold gsA one_A colA; omega)).trans
        ((hk18.1 _ (by unfold colA; omega)).trans ((hk17.1 _ (by unfold befA colA; omega)).trans
        ((hk16.1 _ (by unfold planeA colA; omega)).trans ((hk15'.1 _ (by unfold laneA colA; omega)).trans (hcol_val c hc))))))),
        by unfold colA chisA; omega⟩)
      (fun y hy1 hy5 c hc => by
        rw [show hsA + 24 * 5 * y + 24 * c = hsA + 24 * (5 * y + c) by omega]
        exact ⟨(hk21.1 _ (by unfold hsA; omega)).trans (hhs_val (5 * y + c) (by omega)), by unfold hsA chisA; omega⟩))
  let s22 := afterSteps E I s21 (primitiveSteps t22)
  have hk_10_22 : KeptH sc (N + 24 * (56 + 3 * p.k)) (N + 24 * (207 + 3 * p.k)) s10 s22 :=
    keptH_trans (keptH_of_out (Nat.le_refl _) (by omega) hk_10_18)
      (keptH_trans (keptH_mono (by unfold gsA; omega) (by unfold one_A; omega) hk19)
        (keptH_trans (keptH_of_out (by unfold hsA; omega) (by unfold hsA; omega) hk20)
          (keptH_trans (keptH_of_out (by omega) (by omega) hk21)
            (keptH_of_out (by unfold chisA; omega) (by unfold chisA; omega) hk22))))
  rw [wpG_pure]
  let tB := t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
  have hevB : afterSteps E I s10 (primitiveSteps tB) = s22 := by
    simp only [tB, primitiveSteps_append, afterSteps_append]; rfl
  refine ⟨tB, ?_, rfl, by rw [hn22]; dsimp only; omega,
    by rw [hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tB, hs22, hs21, hs20, hs19, hs18, hs17, hs16, hs15, hs14, hs13, hs12, hs11, List.append_assoc]
  · rw [hevB]
    have h1 := (hk22.1 _ (by dsimp only [chisA]; omega)).trans ((hk21.1 _ (by omega)).trans
      ((hk20.1 _ (by dsimp only [hsA]; omega)).trans ((hk19.1 _ (by dsimp only [sc]; omega) (by dsimp only [gsA, one_A]; omega)).trans
      ((hk18.1 _ (by omega)).trans ((hk17.1 _ (by dsimp only [befA]; omega)).trans
      ((hk16.1 _ (by dsimp only [planeA]; omega)).trans ((hk15'.1 _ (by dsimp only [laneA]; omega)).trans
      ((hk14.1 _ (by dsimp only [colA]; omega)).trans ((hk13.1 _ (by omega)).trans
      ((hk12'.1 _ (by omega)).trans hew_val))))))))))
    rw [h1, mle_eqTab zw X.w (by rw [hin10.hzw, hin10.hw])]
  · rw [hevB]
    exact (hk22.1 _ (by dsimp only [chisA]; omega)).trans ((hk21.1 _ (by omega)).trans
      ((hk20.1 _ (by dsimp only [hsA]; omega)).trans ((hk19.1 _ (by dsimp only [sc]; omega) (by dsimp only [gsA, one_A]; omega)).trans hep18)))
  · rw [hevB]; intro y h1 h5
    have h := (hk22.1 _ (by dsimp only [chisA, planeA]; omega)).trans ((hk21.1 _ (by dsimp only [planeA]; omega)).trans
      ((hk20.1 _ (by dsimp only [hsA, planeA]; omega)).trans ((hk19.1 _ (by dsimp only [sc, planeA]; omega) (by dsimp only [gsA, one_A, planeA]; omega)).trans
      ((hk18.1 _ (by dsimp only [planeA]; omega)).trans ((hk17.1 _ (by dsimp only [befA, planeA]; omega)).trans (hplane_val y h1 h5))))))
    rw [h, wordW_plane_eq X zw hin10.hzw y]
  · rw [hevB]
    exact (hk22.1 _ (by dsimp only [chisA]; omega)).trans ((hk21.1 _ (by omega)).trans
      ((hk20.1 _ (by dsimp only [hsA]; omega)).trans ((hk19.1 _ (by dsimp only [sc]; omega) (by dsimp only [gsA, one_A]; omega)).trans
      ((hk18.1 _ (by omega)).trans hbef_val))))
  · rw [hevB]
    exact (hk22.1 _ (by dsimp only [chisA]; omega)).trans ((hk21.1 _ (by omega)).trans
      ((hk20.1 _ (by dsimp only [hsA]; omega)).trans ((hk19.1 _ (by dsimp only [sc]; omega) (by dsimp only [gsA, one_A]; omega)).trans
      ((hk18.1 _ (by omega)).trans haft_val))))
  · rw [hevB]
    exact (hk22.1 _ (by dsimp only [chisA]; omega)).trans ((hk21.1 _ (by omega)).trans
      ((hk20.1 _ (by dsimp only [hsA]; omega)).trans hone_val))
  · rw [hevB]
    exact (hk22.1 _ (by dsimp only [chisA]; omega)).trans hchi_eq
  · rw [hevB]; intro y h1 h5
    rw [hchis_val y h1 h5, chiH_plane_eq X zw zp hin10.hzw γ y]
  · rw [hevB]; exact hk_10_22
  · simp only [tB, primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi11, hi12, hi13, hi14, hi15, hi16, hi17, hi18, hi19, hi20, hi21, hi22]; rfl

/-! ## Phase C proof -/


end HashPhases

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_hashPhaseA
  SolanaLift.LastProof.OpeningRun.Weight.step_hashPhaseB

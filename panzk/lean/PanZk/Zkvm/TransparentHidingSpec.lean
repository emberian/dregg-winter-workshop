-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHiding
import PanZk.Zkvm.TransparentTables
import PanZk.Zkvm.TransparentHidingBlocksSpec

/-! # What the masked families of a hiding slab compute

`TransparentHiding` carries a claim of the masked transcript as registers: a public part and coefficients of pads that the prover committed. `Hid S s h f` says what such a claim is: at every
choice `m` of the pads its value is `f m`. So `f` is the claim of the transcript with the pads taken off, and each family's theorem names the transparent verifier's function (`Dsig.Spine.Sumcheck`) that
`f` is of the messages with their pads added:

* `cubic_spec`: a round of degree three is `Sumcheck.reduceRound` on `[p(0) + m b, p(2) + m (b+1), p(3) + m (b+2)]` (`cubic_model`).
* `quads_spec`: `n` rounds of degree two are `Sumcheck.quadRounds` on the padded messages.
* `foldBank_spec`: the queries' fold is `Σ λ^i q_i`, so its value at the committed pads is that combination of what the checks would have been zero.

None of them checks anything: the checks are the bank's (`foldBank`), whose value the opening ties to the committed pads. -/

namespace PanZk.Zkvm.TransparentHidingSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling PanZk.Zkvm.TransparentTables PanZk.Zkvm.TransparentHiding
open PanZk.Zkvm.TransparentShift (total)
open Dsig.BinField Dsig.Spine

set_option autoImplicit false


variable {F : ChallengeField} {S : Streams}

/-- The committed pads, by slot. -/
abbrev Pads (F : ChallengeField) := Nat → F.E

/-- `c + Σ a · m slot` over the terms, `x` the registers. -/
def evalT (x : V → F.E) (m : Pads F) (c : F.E) (ts : List (Nat × V)) : F.E := ts.foldl (fun a t => a + x t.2 * m t.1) c

theorem evalT_start (x : V → F.E) (m : Pads F) : ∀ (ts : List (Nat × V)) (c : F.E), evalT x m c ts = c + evalT x m 0 ts
  | [], c => by show c = c + 0; grind
  | t :: ts, c => by
    show evalT x m (c + x t.2 * m t.1) ts = c + evalT x m (0 + x t.2 * m t.1) ts
    rw [evalT_start x m ts, evalT_start x m ts (0 + _)]; grind

theorem evalT_append (x : V → F.E) (m : Pads F) (c : F.E) (ts us : List (Nat × V)) : evalT x m c (ts ++ us) = evalT x m c ts + evalT x m 0 us := by
  rw [show evalT x m c (ts ++ us) = evalT x m (evalT x m c ts) us from List.foldl_append .., evalT_start]

theorem evalT_congr {x y : V → F.E} (m : Pads F) : ∀ (ts : List (Nat × V)) (c : F.E), (∀ t ∈ ts, x t.2 = y t.2) → evalT x m c ts = evalT y m c ts
  | [], _, _ => rfl
  | t :: ts, c, h => by
    show evalT x m (c + x t.2 * m t.1) ts = evalT y m (c + y t.2 * m t.1) ts
    rw [h t (List.mem_cons_self ..)]
    exact evalT_congr m ts _ fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- **The claim `h` is `f` of the pads**, in the program built so far. -/
structure Hid (S : Streams) (s : St F) (h : H) (f : Pads F → F.E) : Prop where
  c : h.c < s.nreg
  terms : ∀ t ∈ h.terms, t.2 < s.nreg
  val : ∀ m, evalT (den S s).x m ((den S s).x h.c) h.terms = f m

theorem Hid.mono {s s' : St F} {c : Prop} {h : H} {f : Pads F → F.E} (hE : Ext S s s' c) (hh : Hid S s h f) : Hid S s' h f where
  c := Nat.lt_of_lt_of_le hh.c hE.mono
  terms t ht := Nat.lt_of_lt_of_le (hh.terms t ht) hE.mono
  val m := by
    rw [hE.frame _ hh.c, evalT_congr m h.terms _ fun t ht => hE.frame _ (hh.terms t ht)]
    exact hh.val m

theorem Hid.congr {s : St F} {h : H} {f g : Pads F → F.E} (hh : Hid S s h f) (e : ∀ m, f m = g m) : Hid S s h g :=
  ⟨hh.c, hh.terms, fun m => (hh.val m).trans (e m)⟩

/-- What a step on claims gives: the claim `f`, at the same positions. -/
def HVal (S : Streams) (s : St F) (f : Pads F → F.E) (h : H) (s' : St F) : Prop := Hid S s' h f ∧ Same s s'

/-- A register that holds `x` is the claim `x` at all pads. -/
theorem Hid.public {s : St F} {v : V} {x : F.E} (hv : Holds S s v x) : Hid S s ⟨v, []⟩ fun _ => x :=
  ⟨hv.1, fun _ ht => (List.not_mem_nil ht).elim, fun _ => hv.2⟩

theorem plus_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {h k : H} {f g : Pads F → F.E} (hf : Hid S s h f) (hg : Hid S s k g) :
    Spec S s (h.plus k) True (HVal S s fun m => f m + g m) := by
  unfold H.plus
  refine Spec.bindT (add_spec hs ⟨hf.c, rfl⟩ ⟨hg.c, rfl⟩) ?_
  rintro v s1 hE ⟨hv, hc, he⟩
  refine Spec.pure hE.inv _ ⟨⟨hv.1, fun t ht => ?_, fun m => ?_⟩, hc, he⟩
  · rcases List.mem_append.1 ht with ht | ht
    · exact Nat.lt_of_lt_of_le (hf.terms t ht) hE.mono
    · exact Nat.lt_of_lt_of_le (hg.terms t ht) hE.mono
  · show evalT _ m _ (h.terms ++ k.terms) = _
    rw [evalT_append, hv.2, evalT_start, ← (hf.mono hE).val m, ← (hg.mono hE).val m, hE.frame _ hf.c, hE.frame _ hg.c,
      evalT_start _ m h.terms ((den S s).x h.c), evalT_start _ m k.terms ((den S s).x k.c)]
    grind

theorem timesTerms_spec {r : V} {x : F.E} : ∀ (ts : List (Nat × V)) (s : St F), TransparentVmSpec.Inv S s → (∀ t ∈ ts, t.2 < s.nreg) → Holds S s r x →
    Spec S s (ts.mapM fun (i, a) => do return (i, ← mul a r)) True fun us s' =>
      (∀ u ∈ us, u.2 < s'.nreg) ∧ (∀ m, evalT (den S s').x m 0 us = evalT (den S s).x m 0 ts * x) ∧ Same s s'
  | [], s, hs, _, _ => by
    rw [List.mapM_nil]
    exact Spec.pure hs [] ⟨fun _ hu => (List.not_mem_nil hu).elim, fun m => by show (0 : F.E) = 0 * x; grind, rfl, rfl⟩
  | (i, a) :: ts, s, hs, ht, hr => by
    rw [List.mapM_cons]
    have ha : Holds S s a ((den S s).x a) := ⟨ht (i, a) (List.mem_cons_self ..), rfl⟩
    refine Spec.bindT (Q₁ := fun u s' => u.1 = i ∧ Holds S s' u.2 ((den S s).x a * x) ∧ Same s s') ?_ ?_
    · refine Spec.bindT (mul_spec hs ha hr) ?_
      rintro v s1 hE ⟨hv, hc⟩
      exact Spec.pure hE.inv _ ⟨rfl, hv, hc⟩
    · rintro ⟨_, v⟩ s1 hE ⟨rfl, hv, hc, he⟩
      refine Spec.bindT (timesTerms_spec ts s1 hE.inv (fun t h => Nat.lt_of_lt_of_le (ht t (List.mem_cons_of_mem _ h)) hE.mono) (hr.mono hE)) ?_
      rintro us s2 hE2 ⟨hu, hval, hc2, he2⟩
      refine Spec.pure hE2.inv _ ⟨fun u h => ?_, fun m => ?_, hc2.trans hc, he2.trans he⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact (hv.mono hE2).1
        · exact hu u h
      · show evalT _ m (0 + (den S s2).x v * m _) us = evalT _ m (0 + (den S s).x a * m _) ts * x
        rw [evalT_start, hval, (hv.mono hE2).2, evalT_start _ m ts (0 + _), evalT_congr m ts 0 fun t h => hE.frame _ (ht t (List.mem_cons_of_mem _ h))]
        grind

theorem times_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {h : H} {f : Pads F → F.E} {r : V} {x : F.E} (hf : Hid S s h f) (hr : Holds S s r x) :
    Spec S s (h.times r) True (HVal S s fun m => f m * x) := by
  unfold H.times
  refine Spec.bindT (mul_spec hs ⟨hf.c, rfl⟩ hr) ?_
  rintro v s1 hE ⟨hv, hc, he⟩
  refine Spec.bindT (timesTerms_spec h.terms s1 hE.inv (hf.mono hE).terms (hr.mono hE)) ?_
  rintro us s2 hE2 ⟨hu, hval, hc2, he2⟩
  refine Spec.pure hE2.inv _ ⟨⟨(hv.mono hE2).1, hu, fun m => ?_⟩, hc2.trans hc, he2.trans he⟩
  show evalT _ m _ us = _
  rw [evalT_start, hval, (hv.mono hE2).2, ← (hf.mono hE).val m, evalT_start _ m h.terms ((den S s1).x h.c), hE.frame _ hf.c]
  grind

theorem padded_spec {s : St F} (hs : TransparentVmSpec.Inv S s) (b : Nat) {v : V} {x : F.E} (hv : Holds S s v x) :
    Spec S s (padded b v) True (HVal S s fun m => x + m b) := by
  unfold padded
  refine Spec.bindT (const_spec hs 1) ?_
  rintro o s1 hE ⟨ho, hc, he⟩
  refine Spec.pure hE.inv _ ⟨⟨(hv.mono hE).1, fun t ht => ?_, fun m => ?_⟩, hc, he⟩
  · rw [List.mem_singleton.1 ht]; exact ho.1
  · show (den S s1).x v + (den S s1).x o * m b = _
    rw [(hv.mono hE).2, ho.2]; grind

/-- Where a step leaves the duplex: `a` more absorbed words and `b` more drawn-from calls. -/
def Moved (s : St F) (a b : Nat) (s' : St F) : Prop :=
  s'.cur.apos = s.cur.apos + a ∧ s'.cur.sblocks = s.cur.sblocks + b ∧ s'.epos = s.epos

theorem Same.moved {s s' : St F} (h : Same s s') : Moved s 0 0 s' := ⟨by rw [h.1]; rfl, by rw [h.1]; rfl, h.2⟩

theorem Moved.trans {s s1 s2 : St F} {a b a' b' : Nat} (h : Moved s a b s1) (h' : Moved s1 a' b' s2) : Moved s (a + a') (b + b') s2 :=
  ⟨by rw [h'.1, h.1, Nat.add_assoc], by rw [h'.2.1, h.2.1, Nat.add_assoc], h'.2.2.trans h.2.2⟩

/-- **A padded value of the transcript**: the absorbed value with the pad of its slot. -/
theorem takeH_spec {s : St F} (hs : TransparentVmSpec.Inv S s) (b : Nat) :
    Spec S s (takeH b) True fun h s' => Hid S s' h (fun m => extAt S 0 s.cur.apos + m b) ∧ Moved s F.words 0 s' ∧ s'.cur.squeezing = false := by
  unfold takeH
  refine Spec.bindT (recv1_at hs) ?_
  rintro v s1 hE ⟨hv, ha, hb, hq, he⟩
  refine (padded_spec hE.inv b hv).conseq Iff.rfl ?_
  rintro h s2 _ ⟨hh, hc, he2⟩
  exact ⟨hh, ⟨by rw [hc, ha], by rw [hc, hb]; rfl, he2.trans he⟩, by rw [hc, hq]⟩

/-! ## Rounds -/

/-- The messages of `n` rounds of degree two from absorbed word `a`, with the pads of the slots from `b`. -/
def quadPadded (S : Streams) (a b n : Nat) (m : Pads F) : List (F.E × F.E) :=
  (List.range n).map fun i => (extAt S 0 (a + 2 * F.words * i) + m (b + 2 * i), extAt S 0 (a + 2 * F.words * i + F.words) + m (b + 2 * i + 1))

theorem quadPadded_succ (a b n : Nat) (m : Pads F) : quadPadded S a b (n + 1) m =
    quadPadded S a b n m ++ [(extAt S 0 (a + 2 * F.words * n) + m (b + 2 * n), extAt S 0 (a + 2 * F.words * n + F.words) + m (b + 2 * n + 1))] := by
  unfold quadPadded; rw [List.range_succ, List.map_append]; rfl

/-- **`n` masked rounds of degree two**: the challenges, and the claim that the transparent verifier has after the padded messages (`Sumcheck.verifyQuad`). -/
theorem quads_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) {start : H} {f : Pads F → F.E} (hf : Hid S s start f) (b n : Nat) :
    Spec S s (quads start b n) True fun r s' =>
      HoldsL S s' r.1 ((List.range n).map (roundCh S s.cur.sblocks)) ∧
      Hid S s' r.2 (fun m => Sumcheck.quadRounds (roundCh S s.cur.sblocks) 0 (f m) (quadPadded S s.cur.apos b n m)) ∧ Moved s (2 * F.words * n) n s' := by
  unfold quads
  refine Spec.bindT ((Spec.forIn _ (List.range n) (fun i (g : H × List V) s' =>
      Hid S s' g.1 (fun m => Sumcheck.quadRounds (roundCh S s.cur.sblocks) 0 (f m) (quadPadded S s.cur.apos b i m)) ∧
      HoldsL S s' g.2 ((List.range i).map (roundCh S s.cur.sblocks)) ∧ Moved s (2 * F.words * i) i s')
    (fun _ => True) ?step (start, []) s hs ⟨hf, All₂.nil, rfl, rfl, rfl⟩).conseq (by simp) fun _ _ _ hq => hq) ?fin
  case fin =>
    rintro ⟨cl, pt⟩ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨hI.2.1, hI.1, hI.2.2⟩
  case step =>
    rintro i hi ⟨cl, pt⟩ s1 h1 ⟨hcl, hpt, ha, hb, he⟩
    rw [List.getElem_range]
    refine Spec.bindT (takeH_spec h1 _) ?_
    rintro x s2 hE2 ⟨hx, ⟨ha2, hb2, he2⟩, -⟩
    refine Spec.bindT (takeH_spec hE2.inv _) ?_
    rintro y s3 hE3 ⟨hy, ⟨ha3, hb3, he3⟩, hq3⟩
    refine Spec.bindT (challenge_at hE3.inv hq3) ?_
    rintro r s4 hE4 ⟨hr, ha4, hb4, -, he4⟩
    refine Spec.bindT (times_spec hE4.inv (((hcl.mono hE2).mono hE3).mono hE4) hr) ?_
    rintro t s5 hE5 ⟨ht, hc5, he5⟩
    refine Spec.bindT (plus_spec hE5.inv (((hx.mono hE3).mono hE4).mono hE5) ht) ?_
    rintro u s6 hE6 ⟨hu, hc6, he6⟩
    refine Spec.bindT (mul_spec hE6.inv ((hr.mono hE5).mono hE6) ((hr.mono hE5).mono hE6)) ?_
    rintro rr s7 hE7 ⟨hrr, hc7, he7⟩
    refine Spec.bindT (add_spec hE7.inv (((hr.mono hE5).mono hE6).mono hE7) hrr) ?_
    rintro k s8 hE8 ⟨hk, hc8, he8⟩
    refine Spec.bindT (times_spec hE8.inv ((((hy.mono hE4).mono hE5).mono hE6).mono hE7 |>.mono hE8) hk) ?_
    rintro w s9 hE9 ⟨hw, hc9, he9⟩
    refine Spec.bindT (plus_spec hE9.inv ((hu.mono hE7).mono hE8 |>.mono hE9) hw) ?_
    rintro cl' s10 hE10 ⟨hcl', hc10, he10⟩
    have hcur : s10.cur = s4.cur := by rw [hc10, hc9, hc8, hc7, hc6, hc5]
    have hep : s10.epos = s.epos := by rw [he10, he9, he8, he7, he6, he5, he4, he3, he2, he]
    refine Spec.pure hE10.inv _ ⟨(cl', pt ++ [r]), rfl, ?_, ?_, ?_, ?_, hep⟩
    · refine hcl'.congr fun m => ?_
      have hl : (quadPadded S s.cur.apos b i m).length = i := by simp [quadPadded]
      rw [quadPadded_succ, quadRounds_snoc, hl, Dsig.Crypto.HiddenAlgebra.quadNext, ha2, hb3, hb2, ha, hb, Nat.zero_add]
      show _ = _ + (_ + _ + _ * extAt S 1 (17 * (s.cur.sblocks + i))) * extAt S 1 (17 * (s.cur.sblocks + i))
      simp only [Nat.add_zero]
      grind
    · have hp := (((((((hpt.mono hE2).mono hE3).mono hE4).mono hE5).mono hE6).mono hE7).mono hE8).mono hE9 |>.mono hE10
      have hr' := (((((hr.mono hE5).mono hE6).mono hE7).mono hE8).mono hE9).mono hE10
      rw [List.range_succ, List.map_append]
      refine hp.snoc ?_
      show Holds S s10 r (extAt S 1 (17 * (s.cur.sblocks + i)))
      rw [show s.cur.sblocks + i = s3.cur.sblocks by omega]; exact hr'
    · rw [hcur, ha4, ha3, ha2, ha, Nat.mul_succ]; omega
    · rw [hcur]; omega

/-- The message of a masked round of degree three at absorbed word `a`, with the pads of the slots from `b`. -/
def cubicPadded (S : Streams) (a b : Nat) (m : Pads F) : List F.E :=
  (List.range 3).map fun k => extAt S 0 (a + F.words * k) + m (b + k)

/-- `d_j = node j + r`. -/
def dn (r : F.E) (j : Nat) : F.E := node j + 1 * r

theorem rrVal_three (c a0 a1 a2 r : F.E) : rrVal 3 c [a0, a1, a2] r =
    0 + (cachedWeights F 3).getD 0 0 * (a0 * dn r 1 * dn r 2 * dn r 3) + (cachedWeights F 3).getD 1 0 * ((c + a0) * dn r 0 * dn r 2 * dn r 3) +
      (cachedWeights F 3).getD 2 0 * (a1 * dn r 0 * dn r 1 * dn r 3) + (cachedWeights F 3).getD 3 0 * (a2 * dn r 0 * dn r 1 * dn r 2) := rfl

/-- The coefficient of the value at node `i`. -/
def wn (r : F.E) (i : Nat) : F.E := (cachedWeights F 3).getD i 0 * prodL (((List.range 4).filter (· != i)).map (dn r))

theorem four {α : Type} : ∀ {l : List α}, l.length = 4 → ∃ a b c d, l = [a, b, c, d]
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩

/-- **A masked round of degree three**: its challenge, and the claim that the transparent verifier has after the padded message. -/
theorem cubic_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) {claim : H} {f : Pads F → F.E} (hf : Hid S s claim f) (b : Nat) :
    Spec S s (cubic claim b) True fun r s' => Holds S s' r.1 (roundCh S s.cur.sblocks 0) ∧
      Hid S s' r.2 (fun m => rrVal 3 (f m) (cubicPadded S s.cur.apos b m) (roundCh S s.cur.sblocks 0)) ∧ Moved s (F.words * 3) 1 s' := by
  unfold cubic
  refine Spec.bindT (recv_at hs 3 (by decide)) ?_
  rintro msg s1 hE1 ⟨hmsg, -, ha1, hb1, hq1, he1⟩
  refine Spec.bindT (challenge_at hE1.inv hq1) ?_
  rintro r s2 hE2 ⟨hr, ha2, hb2, -, he2⟩
  rw [hb1] at hr
  generalize hR : (extAt S 1 (17 * s.cur.sblocks) : F.E) = R at hr
  refine Spec.bindT ((Spec.mapM _ (List.range 4) (fun j g s' => Holds S s' g (dn R j)) (fun _ s' => Same s2 s' ∧ Holds S s' r R) (fun _ => True)
    (fun i g s s' c hE hg => hg.mono hE) ?dstep s2 hE2.inv ⟨⟨rfl, rfl⟩, hr⟩).conseq (by simp) fun _ _ _ hq => hq) ?_
  case dstep =>
    rintro j hj s3 h3 ⟨⟨hc3, he3⟩, hr3⟩
    rw [List.getElem_range]
    refine (lin_spec' h3 (node j) (.cons hr3 .nil)).conseq Iff.rfl ?_
    rintro g s4 hE4 ⟨hg, hc4, he4⟩
    exact ⟨hg, ⟨hc4.trans hc3, he4.trans he3⟩, hr3.mono hE4⟩
  rintro ds s3 hE3 ⟨hdl, hds, ⟨hc3, he3⟩, -⟩
  obtain ⟨d0, d1, d2, d3, rfl⟩ := four hdl
  have h0 := hds 0 (by simp)
  have h1 := hds 1 (by simp)
  have h2 := hds 2 (by simp)
  have h3 := hds 3 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  refine Spec.bindT ((Spec.mapM _ (List.range 4) (fun i g s' => Holds S s' g (wn R i))
    (fun _ s' => Same s3 s' ∧ Holds S s' d0 (dn R 0) ∧ Holds S s' d1 (dn R 1) ∧ Holds S s' d2 (dn R 2) ∧ Holds S s' d3 (dn R 3)) (fun _ => True)
    (fun i g s s' c hE hg => hg.mono hE) ?wstep s3 hE3.inv ⟨⟨rfl, rfl⟩, h0, h1, h2, h3⟩).conseq (by simp) fun _ _ _ hq => hq) ?_
  case wstep =>
    rintro i hi s4 h4 ⟨⟨hc4, he4⟩, k0, k1, k2, k3⟩
    rw [List.getElem_range]
    have ho : HoldsL S s4 (([d0, d1, d2, d3].zipIdx.filter fun (_, j) => j != i).map Prod.fst) (((List.range 4).filter (· != i)).map (dn R)) := by
      match i, hi with
      | 0, _ => exact .cons k1 (.cons k2 (.cons k3 .nil))
      | 1, _ => exact .cons k0 (.cons k2 (.cons k3 .nil))
      | 2, _ => exact .cons k0 (.cons k1 (.cons k3 .nil))
      | 3, _ => exact .cons k0 (.cons k1 (.cons k2 .nil))
    refine Spec.bindT (prod_spec h4 ho) ?_
    rintro v s5 hE5 ⟨hv, hc5, he5⟩
    refine (scale_spec hE5.inv _ hv).conseq Iff.rfl ?_
    rintro w s6 hE6 ⟨hw, hc6, he6⟩
    exact ⟨hw, ⟨hc6.trans (hc5.trans hc4), he6.trans (he5.trans he4)⟩, (k0.mono hE5).mono hE6, (k1.mono hE5).mono hE6, (k2.mono hE5).mono hE6, (k3.mono hE5).mono hE6⟩
  rintro ws s4 hE4 ⟨hwl, hws, ⟨hc4, he4⟩, -⟩
  obtain ⟨w0, w1, w2, w3, rfl⟩ := four hwl
  have g0 := hws 0 (by simp)
  have g1 := hws 1 (by simp)
  have g2 := hws 2 (by simp)
  have g3 := hws 3 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3
  refine Spec.bindT (times_spec hE4.inv (((hf.mono hE1).mono hE2).mono hE3 |>.mono hE4) g1) ?_
  rintro a s5 hE5 ⟨ha, hc5, he5⟩
  refine Spec.bindT (add_spec hE5.inv (g0.mono hE5) (g1.mono hE5)) ?_
  rintro m0 s6 hE6 ⟨hm0, hc6, he6⟩
  have hmsg6 := HoldsL.mono hE6 (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 hmsg))))
  have g2' := (g2.mono hE5).mono hE6
  have g3' := (g3.mono hE5).mono hE6
  refine Spec.bindT (dot_spec hE6.inv hmsg6 (.cons hm0 (.cons g2' (.cons g3' .nil)))) ?_
  rintro v s7 hE7 ⟨hv, hc7, he7⟩
  have hm : Hid S s7 ⟨v, [(b + 0, m0), (b + 1, w2), (b + 2, w3)]⟩ _ := ⟨hv.1, fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hm0.mono hE7).1
    · exact (g2'.mono hE7).1
    · exact (g3'.mono hE7).1, fun m => rfl⟩
  refine Spec.bindT (plus_spec hE7.inv ((ha.mono hE6).mono hE7) hm) ?_
  rintro h s8 hE8 ⟨hh, hc8, he8⟩
  have hcur : s8.cur = s2.cur := by rw [hc8, hc7, hc6, hc5, hc4, hc3]
  refine Spec.pure hE8.inv _ ⟨?_, hh.congr fun m => ?_, ?_⟩
  · show Holds S s8 r (extAt S 1 (17 * s.cur.sblocks))
    rw [hR]
    exact ((((((hr.mono hE3).mono hE4).mono hE5).mono hE6).mono hE7).mono hE8)
  · show f m * wn R 1 + ((den S s7).x v + (den S s7).x m0 * m (b + 0) + (den S s7).x w2 * m (b + 1) + (den S s7).x w3 * m (b + 2)) =
      rrVal 3 (f m) [extAt S 0 (s.cur.apos + F.words * 0) + m (b + 0), extAt S 0 (s.cur.apos + F.words * 1) + m (b + 1),
        extAt S 0 (s.cur.apos + F.words * 2) + m (b + 2)] (extAt S 1 (17 * s.cur.sblocks))
    rw [hv.2, (hm0.mono hE7).2, (g2'.mono hE7).2, (g3'.mono hE7).2, hR, rrVal_three]
    show _ + ((extAt S 0 (s.cur.apos + F.words * 0) * (wn R 0 + wn R 1) + (extAt S 0 (s.cur.apos + F.words * 1) * wn R 2 + (extAt S 0 (s.cur.apos + F.words * 2) * wn R 3 + 0))) + _ + _ + _) = _
    rw [show wn R 0 = (cachedWeights F 3).getD 0 0 * (dn R 1 * (dn R 2 * (dn R 3 * 1))) from rfl,
      show wn R 1 = (cachedWeights F 3).getD 1 0 * (dn R 0 * (dn R 2 * (dn R 3 * 1))) from rfl,
      show wn R 2 = (cachedWeights F 3).getD 2 0 * (dn R 0 * (dn R 1 * (dn R 3 * 1))) from rfl,
      show wn R 3 = (cachedWeights F 3).getD 3 0 * (dn R 0 * (dn R 1 * (dn R 2 * 1))) from rfl]
    generalize (cachedWeights F 3).getD 0 0 = k0
    generalize (cachedWeights F 3).getD 1 0 = k1
    generalize (cachedWeights F 3).getD 2 0 = k2
    generalize (cachedWeights F 3).getD 3 0 = k3
    generalize dn R 0 = e0
    generalize dn R 1 = e1
    generalize dn R 2 = e2
    generalize dn R 3 = e3
    grind
  · exact ⟨by rw [hcur, ha2, ha1], by rw [hcur, hb2, hb1], by rw [he8, he7, he6, he5, he4, he3, he2, he1]⟩

/-- That claim is `Sumcheck.reduceRound`'s (Rust `sumcheck::reduce_round`). -/
theorem cubic_model (a b : Nat) (m : Pads F) (c r : F.E) :
    Sumcheck.reduceRound node F.inv c (cubicPadded S a b m) 3 r = some (rrVal 3 c (cubicPadded S a b m) r) :=
  reduceRound_model 3 (by decide) (by decide) c _ (by simp [cubicPadded]) r

/-! ## The queries on the bank -/

/-- `Σ_i λ^i q_i`. -/
def foldQ (l : F.E) : List F.E → F.E
  | [] => 0
  | q :: qs => foldQ l qs * l + q

theorem foldBank_loop {r : V} {x : F.E} : ∀ (qs : List H) (fs : List (Pads F → F.E)) (acc : H) (g : Pads F → F.E) (s : St F), TransparentVmSpec.Inv S s →
    All₂ (fun q f => Hid S s q f) qs fs → Hid S s acc g → Holds S s r x →
    Spec S s (forIn qs acc fun q acc => do return .yield (← (← acc.times r).plus q)) True
      (HVal S s fun m => fs.foldl (fun a f => a * x + f m) (g m))
  | [], _, acc, g, s, hs, hq, ha, _ => by
    cases hq
    rw [List.forIn_nil]
    exact Spec.pure hs acc ⟨ha, rfl, rfl⟩
  | q :: qs, _, acc, g, s, hs, hq, ha, hr => by
    cases hq with
    | cons h1 hqs =>
    rename_i f fs
    rw [List.forIn_cons]
    refine Spec.bindT (Q₁ := fun o s' => ∃ a, o = .yield a ∧ HVal S s (fun m => g m * x + f m) a s') ?_ ?_
    · refine Spec.bindT (times_spec hs ha hr) ?_
      rintro a s1 hE ⟨ha1, hc, he⟩
      refine Spec.bindT (plus_spec hE.inv ha1 (h1.mono hE)) ?_
      rintro b s2 hE2 ⟨hb, hc2, he2⟩
      exact Spec.pure hE2.inv _ ⟨b, rfl, hb, hc2.trans hc, he2.trans he⟩
    · rintro _ s1 hE ⟨a, rfl, ha1, hc, he⟩
      refine (foldBank_loop qs fs a _ s1 hE.inv (hqs.imp fun _ _ h => h.mono hE) ha1 (hr.mono hE)).conseq Iff.rfl ?_
      rintro o s2 _ ⟨ho, hc2, he2⟩
      exact ⟨ho, hc2.trans hc, he2.trans he⟩

theorem foldl_foldQ (x : F.E) (qs : List F.E) : qs.reverse.foldl (fun a f => a * x + f) 0 = foldQ x qs := by
  rw [List.foldl_reverse]
  induction qs with
  | nil => rfl
  | cons q qs ih => show List.foldr _ _ qs * x + q = _; rw [ih]; rfl

theorem All₂.rev {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) : All₂ R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.snoc h1

/-- **The bank's query is the fold of the checks' queries**, at a `λ` drawn after all of them. At the committed pads each `q_i` is a check's defect, so `foldQ_zero` says what one opening of the bank shows. -/
theorem foldBank_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) (hsq : s.cur.squeezing = false) {qs : List H} {fs : List (Pads F → F.E)} (hq : All₂ (fun q f => Hid S s q f) qs fs) :
    Spec S s (foldBank qs) True fun h s' => Hid S s' h (fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m))) ∧ s'.epos = s.epos := by
  unfold foldBank
  refine Spec.bindT (challenge_at hs hsq) ?_
  rintro r s1 hE ⟨hr, -, -, -, he⟩
  refine Spec.bindT (const_spec hE.inv 0) ?_
  rintro z s2 hE2 ⟨hz, -, he2⟩
  refine Spec.bindT (foldBank_loop qs.reverse fs.reverse ⟨z, []⟩ (fun _ => 0) s2 hE2.inv ((All₂.rev hq).imp fun _ _ h => (h.mono hE).mono hE2) (Hid.public hz) (hr.mono hE2)) ?_
  rintro o s3 hE3 ⟨ho, -, he3⟩
  have ho' : Hid S s3 o fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m)) := ho.congr fun m => by
    rw [← foldl_foldQ, ← List.map_reverse, List.foldl_map]
  obtain ⟨hA, -, -, hep⟩ := align_ext hE3.inv
  exact Spec.bindT (Q₁ := fun _ s' => Hid S s' o (fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m))) ∧ s'.epos = s.epos)
    ⟨hA, ho'.mono hA, by rw [hep, he3, he2, he]⟩ fun _ _ hE4 h4 => Spec.pure hE4.inv o h4

/-! ## The rows -/

theorem eqTabL_length : ∀ ρ : List F.E, (eqTabL ρ).length = 2 ^ ρ.length
  | [] => rfl
  | r0 :: rest => by
    have key : ∀ (l : List F.E) (T : List F.E), (l.foldl tabStep T).length = T.length * 2 ^ l.length := by
      intro l
      induction l with
      | nil => intro T; simp
      | cons r l ih =>
        intro T
        rw [List.foldl_cons, ih, List.length_cons, Nat.pow_succ]
        have e : (tabStep T r).length = T.length * 2 := by unfold tabStep; simp only [List.length_append, List.length_zipWith, List.length_map, Nat.min_self]; omega
        rw [e, Nat.mul_assoc, Nat.mul_comm 2]
    show (rest.foldl tabStep [1 + r0, r0]).length = _
    rw [key, show (r0 :: rest).length = rest.length + 1 from rfl, Nat.pow_succ, Nat.mul_comm]; rfl

/-- The registers of a table, read as an array, hold its values. -/
theorem table_at {s : St F} {vs : List V} {xs : List F.E} (h : HoldsL S s vs xs) {i : Nat} (hi : i < xs.length) : Holds S s (vs.toArray.getD i 0) (xs.getD i 0) := by
  have hv := All₂.getD h 0 0 i (by rw [All₂.length h]; exact hi)
  simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using hv

/-- Grouping loses no key. -/
theorem key_put {β : Type} (k : Nat) (v : β) : ∀ (l : List (Nat × List β)) (j : Nat), (j = k ∨ j ∈ l.map Prod.fst) → j ∈ (TransparentRows.put k v l).map Prod.fst
  | [], j, h => by
    rcases h with rfl | h
    · exact List.mem_singleton.2 rfl
    · exact (List.not_mem_nil h).elim
  | (i, us) :: l, j, h => by
    unfold TransparentRows.put
    split
    · next e =>
      rcases h with rfl | h
      · rw [← e]; exact List.mem_cons_self ..
      · exact h
    · rcases h with rfl | h
      · exact List.mem_cons_of_mem _ (key_put _ v l _ (.inl rfl))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (key_put k v l j (.inr h))

theorem key_group {β : Type} : ∀ {xs : List (Nat × β)} {x : Nat × β}, x ∈ xs → x.1 ∈ (TransparentRows.group xs).map Prod.fst
  | y :: xs, x, h => key_put y.1 y.2 _ _ ((List.mem_cons.1 h).imp (fun e => by rw [e]) key_group)

/-- The weight of a side: `1`, `γ`, `γ²`. -/
def sideVal (g g2 : F.E) (k : Nat) : F.E := if k = 0 then 1 else if k = 1 then g else g2

/-- What `readRows` checks of the rows it returns. -/
structure RowsOk (rows : TransparentHiding.Rows) (words : Nat) : Prop where
  term : ∀ t ∈ rows.terms, t.1 < words ∧ t.2.2.2 < 2 ^ rows.vars
  const : ∀ c ∈ rows.constants, c.2.2 < 2 ^ rows.vars

/-- The constants of the rows at the row point `r`: `Σ_x eq(r, x) (A + γ B + γ² C)(x)`, of the constant bits. -/
def constVal (rows : TransparentHiding.Rows) (r : List F.E) (g g2 : F.E) : F.E :=
  total (rows.constants.map fun c => (eqTabL (r.drop 6)).getD c.2.2 0 * total ((TransparentRows.bitsOf c.2.1).map fun j => (eqTabL (r.take 6)).getD j 0) * sideVal g g2 c.1)

/-- The weight of the committed words at the word point `rho`, whose `eq` table is `w`: a term for each word that a row reads through a shift. -/
def weightVal (rows : TransparentHiding.Rows) (r rho w : List F.E) (g g2 : F.E) : F.E :=
  total (rows.terms.map fun t => (eqTabL (r.drop 6)).getD t.2.2.2 0 * w.getD t.1 0 * sideVal g g2 t.2.2.1 * shiftVal (r.take 6) (rho.take 6) t.2.1)

/-- **`rowTerms`**: the rows' constants and their weight, at the points the registers hold. It checks nothing. -/
theorem rowTerms_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {rows : TransparentHiding.Rows} {r rho words : List V} {rv rhov wv : List F.E} {γ γ2 : V} {g g2 : F.E}
    (hr : HoldsL S s r rv) (hrho : HoldsL S s rho rhov) (hw : HoldsL S s words wv) (hg : Holds S s γ g) (hg2 : Holds S s γ2 g2) (lr : r.length = rows.vars + 6) (lrho : 6 ≤ rho.length) (ok : RowsOk rows wv.length) :
    Spec S s (rowTerms rows r rho words.toArray γ γ2) True (fun o s' => Holds S s' o.1 (constVal rows rv g g2) ∧ Holds S s' o.2 (weightVal rows rv rhov wv g g2) ∧ Same s s') := by
  have lrv := All₂.length hr
  unfold rowTerms
  refine Spec.bindT (eqTable_spec hs (All₂.takeN 6 hr)) ?_
  rintro eqJ s1 hE1 ⟨hJ, hc1, he1⟩
  refine Spec.bindT (eqTable_spec hE1.inv (HoldsL.mono hE1 (All₂.dropN 6 hr))) ?_
  rintro eqI s2 hE2 ⟨hI, hc2, he2⟩
  have lJ : (eqTabL (rv.take 6)).length = 64 := by rw [eqTabL_length, List.length_take, show min 6 rv.length = 6 by omega]
  have lI : (eqTabL (rv.drop 6)).length = 2 ^ rows.vars := by rw [eqTabL_length, List.length_drop, show rv.length - 6 = rows.vars by omega]
  have side : ∀ {s' : St F} {c : Prop}, Ext S s s' c → ∀ k, k ≠ 0 → Holds S s' (TransparentWords.sideWeight γ γ2 k) (sideVal g g2 k) := fun hE k hk => by
    unfold TransparentWords.sideWeight sideVal
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    split
    · exact hg.mono hE
    · exact hg2.mono hE
  have h12 := hE1.trans hE2
  refine Spec.bindT (TransparentRows.constants_spec hE2.inv (eqJ.toArray.getD · 0) (eqI.toArray.getD · 0) _ (fun j => (eqTabL (rv.take 6)).getD j 0) (fun j => (eqTabL (rv.drop 6)).getD j 0) (sideVal g g2) rfl rows.constants
    (fun j hj => table_at (HoldsL.mono hE2 hJ) (by omega)) (fun c hc => table_at hI (by rw [lI]; exact ok.const c hc)) (fun c _ hk => side h12 _ hk)) ?_
  rintro k s3 hE3 ⟨hk, hc3, he3⟩
  have h13 := h12.trans hE3
  have lrt : 6 ≤ (r.take 6).length := by rw [List.length_take]; omega
  have lrhot : 6 ≤ (rho.take 6).length := by rw [List.length_take]; omega
  refine Spec.bindT (shiftForms_spec hE3.inv ((TransparentRows.byShift rows.terms).map Prod.fst) (HoldsL.mono h13 (All₂.takeN 6 hr)) (HoldsL.mono h13 (All₂.takeN 6 hrho)) lrt lrhot) ?_
  rintro l s4 hE4 ⟨hl, hf, hc4, he4⟩
  refine Spec.bindT (TransparentRows.weight_spec hE4.inv (eqI.toArray.getD · 0) (words.toArray.getD · 0) (fun op => (l.lookup op).getD 0) _ (fun j => (eqTabL (rv.drop 6)).getD j 0) (fun j => wv.getD j 0)
    (shiftVal (rv.take 6) (rhov.take 6)) (sideVal g g2) rfl rows.terms (fun t ht => table_at (HoldsL.mono (hE3.trans hE4) hI) (by rw [lI]; exact (ok.term t ht).2))
    (fun t ht => table_at (HoldsL.mono (h13.trans hE4) hw) (ok.term t ht).1) (fun t ht => hf.lookup ?_) (fun t _ hk => side (h13.trans hE4) _ hk)) ?_
  · rw [hl]
    refine mem_eraseDups ?_
    have m := key_group (List.mem_map_of_mem (f := fun t : TransparentRows.Term => (t.2.1, t.2.2.1, t.2.2.2, t.1)) ht)
    unfold TransparentRows.byShift
    rw [List.map_map]
    exact m
  rintro w s5 hE5 ⟨hwt, hc5, he5⟩
  exact Spec.pure hE5.inv _ ⟨(hk.mono hE4).mono hE5, hwt, by rw [hc5, hc4, hc3, hc2, hc1], by rw [he5, he4, he3, he2, he1]⟩

open TransparentHidingBlocks (atomVal atomVal_split run_spec plan eqAt)
open TransparentRows (bitsOf sided_spec sumAt_spec)

set_option maxHeartbeats 3000000 in
theorem evaluate_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {rows : TransparentHiding.Rows}
    {r rho : List V} {rv rhov : List F.E} {γ γ2 : V} {g g2 : F.E}
    (hr : HoldsL S s r rv) (hrho : HoldsL S s rho rhov) (hg : Holds S s γ g) (hg2 : Holds S s γ2 g2)
    (lr : r.length = rows.vars + 6) (lrho : 6 ≤ rho.length) (ok : RowsOk rows (eqTabL (rhov.drop 6)).length) :
    Spec S s (TransparentHidingBlocks.evaluate rows.terms rows.constants r rho γ γ2) True
      (fun o s' => Holds S s' o.1 (constVal rows rv g g2) ∧
        Holds S s' o.2 (weightVal rows rv rhov (eqTabL (rhov.drop 6)) g g2) ∧ Same s s') := by
  have lrv := All₂.length hr
  have lJ : (eqTabL (rv.take 6)).length = 64 := by
    rw [eqTabL_length, List.length_take, show min 6 rv.length = 6 by omega]
  have li : (rv.drop 6).length = rows.vars := by rw [List.length_drop]; omega
  have side : ∀ {s' : St F} {c : Prop}, Ext S s s' c → ∀ k, k ≠ 0 →
      Holds S s' (TransparentWords.sideWeight γ γ2 k) (sideVal g g2 k) := fun hE k hk => by
    unfold TransparentWords.sideWeight sideVal
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    split
    · exact hg.mono hE
    · exact hg2.mono hE
  unfold TransparentHidingBlocks.evaluate
  refine Spec.bindT (eqTable_spec hs (All₂.takeN 6 hr)) ?_
  rintro bits s1 h1 ⟨hb,c1,e1⟩
  let bv := fun j => (eqTabL (rv.take 6)).getD j 0
  let kv := fun p : Nat × Nat => total ((bitsOf p.1).map bv) * sideVal g g2 p.2
  have kc : total ((rows.constants.map TransparentHidingBlocks.konst).map (atomVal (rv.drop 6) [] kv)) =
      constVal rows rv g g2 := by
    unfold constVal
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp_apply, TransparentHidingBlocks.konst]
    rw [atomVal_split _ _ _ _ _ _ (by rw [li]; exact ok.const c hc) (by simp)]
    rw [show eqAt ([] : List F.E) 0 = 1 by rfl]
    unfold kv bv eqAt
    grind
  refine Spec.bindT (run_spec h1.inv (HoldsL.mono h1 (All₂.dropN 6 hr))
    (wv := []) .nil _ kv (rows.constants.map TransparentHidingBlocks.konst) ?_) ?_
  · intro p _ t ht
    refine Spec.bindT (sumAt_spec ht.inv (bits.toArray.getD · 0) bv (bitsOf p.1.1) ?_) ?_
    · intro j hj
      exact table_at (HoldsL.mono ht hb) (by rw [lJ]; exact List.mem_range.mp (List.mem_filter.mp hj).1)
    rintro v u hu ⟨hv,cv,ev⟩
    exact (sided_spec hu _ (sideVal g g2) rfl p.1.2 hv (side (h1.trans ht) _)).conseq Iff.rfl
      fun _ _ _ h => ⟨h.1,h.2.1.trans cv,h.2.2.trans ev⟩
  rintro k s2 h2 ⟨hk,c2,e2⟩
  rw [kc] at hk
  have h12 := h1.trans h2
  let ps := plan (rows.terms.map TransparentHidingBlocks.term)
  refine Spec.bindT (shiftForms_spec h2.inv (ps.map fun x => x.1.1)
    (HoldsL.mono h12 (All₂.takeN 6 hr)) (HoldsL.mono h12 (All₂.takeN 6 hrho))
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)) ?_
  rintro l s3 h3 ⟨hl,hf,c3,e3⟩
  let wv := fun p : Nat × Nat => shiftVal (rv.take 6) (rhov.take 6) p.1 * sideVal g g2 p.2
  have wt : total ((rows.terms.map TransparentHidingBlocks.term).map
      (atomVal (rv.drop 6) (rhov.drop 6) wv)) = weightVal rows rv rhov (eqTabL (rhov.drop 6)) g g2 := by
    unfold weightVal
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply, TransparentHidingBlocks.term]
    rw [atomVal_split _ _ _ _ _ _ (by rw [li]; exact (ok.term t ht).2)
      (by rw [← eqTabL_length]; exact (ok.term t ht).1)]
    unfold wv eqAt
    grind
  have h13 := h12.trans h3
  refine Spec.bindT (run_spec h3.inv (HoldsL.mono h13 (All₂.dropN 6 hr))
    (HoldsL.mono h13 (All₂.dropN 6 hrho)) _ wv (rows.terms.map TransparentHidingBlocks.term) ?_) ?_
  · intro p hp t ht
    exact sided_spec ht _ (sideVal g g2) rfl p.1.2 ((hf.lookup (op := p.1.1)
      (by rw [hl]; exact mem_eraseDups (List.mem_map.mpr ⟨p,hp,rfl⟩))).mono ht) (side h13 _)
  rintro w s4 h4 ⟨hw,c4,e4⟩
  rw [wt] at hw
  exact Spec.pure h4.inv _ ⟨(hk.mono h3).mono h4,hw,by rw [c4,c3,c2,c1],by rw [e4,e3,e2,e1]⟩

theorem wordTable_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {rho : List V} {rhov : List F.E}
    (hrho : HoldsL S s rho rhov) :
    Spec S s (wordTable rho) True (fun w s' => (rho.length < 24 → HoldsL S s' w (eqTabL (rhov.drop 6))) ∧ Same s s') := by
  unfold wordTable
  split
  · exact Spec.pure hs _ ⟨fun h => by omega,rfl,rfl⟩
  · exact (eqTable_spec hs (All₂.dropN 6 hrho)).conseq Iff.rfl fun _ _ _ h => ⟨fun _ => h.1,h.2⟩

theorem selectedRows_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {rows : TransparentHiding.Rows}
    {r rho words : List V} {rv rhov : List F.E} {γ γ2 : V} {g g2 : F.E}
    (hr : HoldsL S s r rv) (hrho : HoldsL S s rho rhov)
    (hw : rho.length < 24 → HoldsL S s words (eqTabL (rhov.drop 6)))
    (hg : Holds S s γ g) (hg2 : Holds S s γ2 g2) (lr : r.length = rows.vars + 6)
    (lrho : 6 ≤ rho.length) (ok : RowsOk rows (eqTabL (rhov.drop 6)).length) :
    Spec S s (selectedRows rows r rho words γ γ2) True (fun o s' => Holds S s' o.1 (constVal rows rv g g2) ∧
      Holds S s' o.2 (weightVal rows rv rhov (eqTabL (rhov.drop 6)) g g2) ∧ Same s s') := by
  unfold selectedRows
  split
  · exact evaluate_spec hs hr hrho hg hg2 lr lrho ok
  · exact rowTerms_spec hs hr hrho (hw (by omega)) hg hg2 lr lrho ok

#assert_std_axioms evaluate_spec wordTable_spec selectedRows_spec

/-! ## The word system -/

/-- The claim after `i` masked rounds of degree three from zero: the messages from absorbed word `a` with the pads of the slots from `0`, the challenges from block `b`. -/
def outerAt (S : Streams) (a b : Nat) (m : Pads F) : Nat → F.E
  | 0 => 0
  | i + 1 => rrVal 3 (outerAt S a b m i) (cubicPadded S (a + F.words * 3 * i) (3 * i) m) (roundCh S b i)

/-- A word run's place: the absorbed word and the drawn-from call it starts at, the coordinates of its three points. -/
structure WordAt (F : ChallengeField) where
  a : Nat
  b : Nat
  outer : Nat
  nu : Nat
  n : Nat

namespace WordAt
variable (W : WordAt F) (S : Streams) (m : Pads F)

/-- The blocks the outer rounds, the second point with `γ`, the inner rounds and `e` are drawn from. -/
def b1 : Nat := W.b + (F.words * W.outer + 16) / 17
def b2 : Nat := W.b1 + W.outer
def b3 : Nat := W.b2 + (F.words * W.nu + F.words + 16) / 17
def b4 : Nat := W.b3 + W.n
/-- The absorbed words of the values after the outer rounds, and of those after the inner. -/
def fin : Nat := W.a + 2 + F.words * 3 * W.outer
def last : Nat := W.fin + F.words * 3 + 2 * F.words * W.n
/-- The slots of the finals and of the products. -/
def slot : Nat := 3 * W.outer
def sends : Nat := W.slot + 4 + 2 * W.n

def tau : List F.E := (List.range W.outer).map fun j => extAt S 1 (17 * W.b + (0 + F.words * j))
def r : List F.E := (List.range W.outer).map (roundCh S W.b1)
def u : List F.E := (List.range W.nu).map fun j => extAt S 1 (17 * W.b2 + (0 + F.words * j))
def gamma : F.E := extAt S 1 (17 * W.b2 + (0 + F.words * W.nu))
def rho : List F.E := (List.range W.n).map (roundCh S W.b3)
def e : F.E := extAt S 1 (17 * W.b4)

/-- The operands at the outer point, the segment's value and the product, with their pads. -/
def av : F.E := extAt S 0 W.fin + m W.slot
def bv : F.E := extAt S 0 (W.fin + F.words) + m (W.slot + 1)
def cv : F.E := extAt S 0 (W.fin + F.words + F.words) + m (W.slot + 2)
def v : F.E := extAt S 0 W.last + m (W.slot + 3 + 2 * W.n)
def ab : F.E := extAt S 0 (W.last + F.words) + m W.sends
def cross : F.E := extAt S 0 (W.last + F.words + F.words) + m (W.sends + 2)
def z : F.E := extAt S 0 (W.last + F.words + F.words + F.words)

def outerClaim : F.E := outerAt S (W.a + 2) W.b1 m W.outer
def innerClaim : F.E := Sumcheck.quadRounds (roundCh S W.b3) 0 (W.av S m + W.bv S m * W.gamma S + W.cv S m * (W.gamma S * W.gamma S)) (quadPadded S (W.fin + F.words * 3) (W.slot + 3) W.n m)

/-- The constants and the weight of both systems of rows; the linear one is at its own point and by `γ³`. -/
def konst (prod linear : TransparentHiding.Rows) : F.E :=
  constVal prod (W.r S) (W.gamma S) (W.gamma S * W.gamma S) + if linear.count = 0 then 0 else W.gamma S * (W.gamma S * W.gamma S) * constVal linear (W.u S) (W.gamma S) (W.gamma S * W.gamma S)
def weight (prod linear : TransparentHiding.Rows) : F.E :=
  weightVal prod (W.r S) (W.rho S) (eqTabL ((W.rho S).drop 6)) (W.gamma S) (W.gamma S * W.gamma S) +
    if linear.count = 0 then 0 else W.gamma S * (W.gamma S * W.gamma S) * weightVal linear (W.u S) (W.rho S) (eqTabL ((W.rho S).drop 6)) (W.gamma S) (W.gamma S * W.gamma S)

/-- The four queries, as functions of the pads. -/
def queries (prod linear : TransparentHiding.Rows) : List (Pads F → F.E) :=
  [fun m => W.outerClaim S m + (W.ab S m + W.cv S m) * Sumcheck.eqEval (W.tau S) (W.r S),
   fun m => W.innerClaim S m + W.konst S prod linear * prodL (W.rho S) + W.v S m * W.weight S prod linear,
   fun m => W.av S m * W.e S + (W.z S + m (W.sends + 1)),
   fun m => W.bv S m * W.z S + W.ab S m * W.e S + W.cross S m]

end WordAt

theorem outer_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) (o : V) (ho : Holds S s o 0) (n : Nat) (body : Nat → List V × H → VM F (ForInStep (List V × H)))
    (hb : ∀ i r c, body i (r, c) = do let (x, next) ← cubic c (3 * i); return .yield (r ++ [x], next)) :
    Spec S s (forIn (List.range n) (([] : List V), (⟨o, []⟩ : H)) body) True fun g s' =>
      HoldsL S s' g.1 ((List.range n).map (roundCh S s.cur.sblocks)) ∧ Hid S s' g.2 (fun m => outerAt S s.cur.apos s.cur.sblocks m n) ∧ Moved s (F.words * 3 * n) n s' := by
  refine (Spec.forIn _ (List.range n) (fun i (g : List V × H) s' => HoldsL S s' g.1 ((List.range i).map (roundCh S s.cur.sblocks)) ∧
      Hid S s' g.2 (fun m => outerAt S s.cur.apos s.cur.sblocks m i) ∧ Moved s (F.words * 3 * i) i s')
    (fun _ => True) ?step ([], ⟨o, []⟩) s hs ⟨.nil, Hid.public ho, rfl, rfl, rfl⟩).conseq (by simp) fun g s' _ hq => by rwa [List.length_range] at hq
  rintro i hi ⟨r, c⟩ s1 h1 ⟨hr, hc, ha, hbl, he⟩
  rw [List.getElem_range, hb]
  refine Spec.bindT (cubic_spec h1 hc (3 * i)) ?_
  rintro ⟨x, next⟩ s2 hE2 ⟨hx, hn, ha2, hb2, he2⟩
  refine Spec.pure hE2.inv _ ⟨(r ++ [x], next), rfl, ?_, hn.congr fun m => ?_, ?_, ?_, he2.trans he⟩
  · rw [List.range_succ, List.map_append]
    refine (HoldsL.mono hE2 hr).snoc ?_
    have hx : Holds S s2 x (extAt S 1 (17 * (s1.cur.sblocks + 0))) := hx
    rw [hbl] at hx; exact hx
  · show rrVal 3 _ (cubicPadded S s1.cur.apos _ m) (extAt S 1 (17 * (s1.cur.sblocks + 0))) = _
    rw [ha, hbl]; rfl
  · rw [ha2, ha, Nat.mul_succ (F.words * 3) i, Nat.add_assoc]
  · rw [hb2, hbl, Nat.add_assoc]

theorem foldlM_prod {s : St F} (hs : TransparentVmSpec.Inv S s) {vs : List V} {xs : List F.E} {k : V} {x : F.E} (hv : HoldsL S s vs xs) (hk : Holds S s k x) :
    Spec S s (vs.foldlM TransparentVm.mul k) True (Val S s (x * prodL xs)) := foldlM_mul_spec vs xs k x hs hv hk

/-- A fact about a register holds in every later state of the program. -/
syntax "up" : tactic
macro_rules | `(tactic| up) => `(tactic| first
  | assumption
  | (apply Holds.mono; (· assumption); up)
  | (apply Hid.mono; (· assumption); up)
  | (apply HoldsL.mono; (· assumption); up))

/-- The place of the word run that starts at `s`. -/
def wordAt (s : St F) (prod linear : TransparentHiding.Rows) (n : Nat) : WordAt F :=
  { a := s.cur.apos, b := s.cur.sblocks, outer := prod.vars + 6, nu := if linear.count = 0 then 0 else linear.vars + 6, n }

theorem absorb0 {s : St F} (hs : TransparentVmSpec.Inv S s) (w : BitVec 64) :
    Spec S s (absorbConst w) (S 0 s.cur.apos = w) fun _ s' => Moved s 1 0 s' ∧ s'.cur.squeezing = false :=
  (absorbConst_spec hs w).conseq Iff.rfl fun _ _ _ h => ⟨⟨by rw [h.1, absorb_apos], by rw [h.1, absorb_sblocks]; rfl, h.2⟩, by rw [h.1, absorb_squeezing]⟩

set_option maxHeartbeats 4000000 in
/-- **The word system as the receiver runs it.** It checks the run's two header words, and returns the segment's claim at the inner point and the four queries of `WordAt.queries`. -/
theorem wordRun_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) (prod linear : TransparentHiding.Rows) (n : Nat) (hn : 6 ≤ n) (okp : RowsOk prod (2 ^ (n - 6)))
    (okl : linear.count ≠ 0 → RowsOk linear (2 ^ (n - 6))) :
    let W := wordAt s prod linear n
    Spec S s (wordRun prod linear n) (S 0 s.cur.apos = 0 ∧ S 0 (s.cur.apos + 1) = 0) fun o s' =>
      HoldsL S s' o.1.1 (W.rho S) ∧ Hid S s' o.1.2 (W.v S) ∧ All₂ (fun q f => Hid S s' q f) o.2.1 (W.queries S prod linear) ∧ o.2.2 = W.sends + 3 ∧
      s'.cur.apos = W.last + F.words * 4 ∧ s'.cur.sblocks = W.b4 + 1 ∧ s'.epos = s.epos := by
  intro W
  unfold wordRun
  refine (Spec.bind (absorb0 hs 0) (c₂ := S 0 (s.cur.apos + 1) = 0) ?_)
  rintro _ s1 hE1 ⟨⟨a1, b1, e1⟩, q1⟩
  refine Spec.bind_T ((absorb0 hE1.inv 0).conseq (by rw [a1]) fun _ _ _ h => h) ?_
  rintro _ s2 hE2 ⟨⟨a2, b2, e2⟩, q2⟩
  dsimp only
  have pa2 : s2.cur.apos = W.a + 2 := by rw [a2, a1]; rfl
  have pb2 : s2.cur.sblocks = W.b := by rw [b2, b1]; rfl
  refine Spec.bindT (challenges_dr hE2.inv (drawAt_start q2) (prod.vars + 6)) ?_
  rintro τ s3 hE3 ⟨hτ, d3, a3, e3⟩
  have b3 := d3.sblocks
  refine Spec.bindT (const_spec hE3.inv 0) ?_
  rintro o s4 hE4 ⟨ho, c4, e4⟩
  refine Spec.bindT (outer_spec hE4.inv o ho (prod.vars + 6) _ (fun _ _ _ => rfl)) ?_
  rintro ⟨r, claim⟩ s5 hE5 ⟨hr, hclaim, a5, b5, e5⟩
  dsimp only at hr hclaim ⊢
  have pa4 : s4.cur.apos = W.a + 2 := by rw [c4, a3, pa2]
  have pb4 : s4.cur.sblocks = W.b1 := by rw [c4, b3, pb2, Nat.zero_add]; rfl
  have pa5 : s5.cur.apos = W.fin := by rw [a5, pa4]; rfl
  have pb5 : s5.cur.sblocks = W.b2 := by rw [b5, pb4]; rfl
  rw [pb2] at hτ
  rw [pb4] at hr
  rw [pa4, pb4] at hclaim
  refine Spec.bindT (takeH_spec hE5.inv _) ?_
  rintro a s6 hE6 ⟨ha, ⟨a6, b6, e6⟩, -⟩
  refine Spec.bindT (takeH_spec hE6.inv _) ?_
  rintro b s7 hE7 ⟨hb, ⟨a7, b7, e7⟩, -⟩
  refine Spec.bindT (takeH_spec hE7.inv _) ?_
  rintro c s8 hE8 ⟨hc, ⟨a8, b8, e8⟩, q8⟩
  have pb8 : s8.cur.sblocks = W.b2 := by rw [b8, b7, b6, pb5]; rfl
  have pa8 : s8.cur.apos = W.fin + F.words * 3 := by rw [a8, a7, a6, pa5]; omega
  rw [pa5] at ha
  rw [a6, pa5] at hb
  rw [a7, a6, pa5] at hc
  refine Spec.bindT (challenges_dr hE8.inv (drawAt_start q8) _) ?_
  rintro u s9 hE9 ⟨hu, d9, a9, e9⟩
  refine Spec.bindT (challenge_dr hE9.inv d9) ?_
  rintro γ s10 hE10 ⟨hγ, d10, a10, e10⟩
  have b10 := d10.sblocks
  have hnu : (if linear.count == 0 then 0 else linear.vars + 6) = W.nu := by
    show _ = if linear.count = 0 then 0 else linear.vars + 6
    by_cases h0 : linear.count = 0 <;> simp [h0]
  rw [hnu, pb8] at hu hγ b10
  have pb10 : s10.cur.sblocks = W.b3 := by rw [b10, Nat.zero_add]; rfl
  have pa10 : s10.cur.apos = W.fin + F.words * 3 := by rw [a10, a9, pa8]
  refine Spec.bindT (mul_spec hE10.inv hγ hγ) ?_
  rintro γ2 s11 hE11 ⟨hγ2, c11, e11⟩
  refine Spec.bindT (times_spec (r := γ) hE11.inv (h := b) (by up) (by up)) ?_
  rintro t1 s12 hE12 ⟨ht1, c12, e12⟩
  refine Spec.bindT (plus_spec hE12.inv (h := a) (k := t1) (by up) (by up)) ?_
  rintro t2 s13 hE13 ⟨ht2, c13, e13⟩
  refine Spec.bindT (times_spec (r := γ2) hE13.inv (h := c) (by up) (by up)) ?_
  rintro t3 s14 hE14 ⟨ht3, c14, e14⟩
  refine Spec.bindT (plus_spec hE14.inv (h := t2) (k := t3) (by up) (by up)) ?_
  rintro abc s15 hE15 ⟨habc, c15, e15⟩
  refine Spec.bindT (quads_spec hE15.inv habc _ n) ?_
  rintro ⟨rho, inner⟩ s16 hE16 ⟨hrho, hinner, a16, b16, e16⟩
  dsimp only at hrho hinner ⊢
  have p15 : s15.cur = s10.cur := by rw [c15, c14, c13, c12, c11]
  have pa16 : s16.cur.apos = W.last := by rw [a16, p15, pa10]; rfl
  have pb16 : s16.cur.sblocks = W.b4 := by rw [b16, p15, pb10]; rfl
  rw [p15, pb10] at hrho
  rw [p15, pb10, pa10] at hinner
  refine Spec.bindT (takeH_spec hE16.inv _) ?_
  rintro v s17 hE17 ⟨hv, ⟨a17, b17, e17⟩, -⟩
  refine Spec.bindT (takeH_spec hE17.inv _) ?_
  rintro ab s18 hE18 ⟨hab, ⟨a18, b18, e18⟩, -⟩
  refine Spec.bindT (takeH_spec hE18.inv _) ?_
  rintro cross s19 hE19 ⟨hcross, ⟨a19, b19, e19⟩, q19⟩
  refine Spec.bindT (challenge_at hE19.inv q19) ?_
  rintro e s20 hE20 ⟨he, a20, b20, -, e20⟩
  refine Spec.bindT (recv1_at hE20.inv) ?_
  rintro z s21 hE21 ⟨hz, a21, b21, -, e21⟩
  rw [pa16] at hv
  rw [a17, pa16] at hab
  rw [a18, a17, pa16] at hcross
  have pb19 : s19.cur.sblocks = W.b4 := by rw [b19, b18, b17, pb16]; rfl
  rw [pb19] at he
  rw [a20, a19, a18, a17, pa16] at hz
  refine Spec.bindT (eqEval_spec (xs := τ) (ys := r) hE21.inv (by up) (by up)) ?_
  rintro eq s22 hE22 ⟨heq, c22, e22⟩
  refine Spec.bindT (plus_spec (h := ab) (k := c) hE22.inv (by up) (by up)) ?_
  rintro t4 s23 hE23 ⟨ht4, c23, e23⟩
  refine Spec.bindT (times_spec (h := t4) (r := eq) hE23.inv (by up) (by up)) ?_
  rintro t5 s24 hE24 ⟨ht5, c24, e24⟩
  refine Spec.bindT (plus_spec (h := claim) (k := t5) hE24.inv (by up) (by up)) ?_
  rintro oq s25 hE25 ⟨hoq, c25, e25⟩
  have hrho25 : HoldsL S s25 rho (W.rho S) := by up
  have lrho : (W.rho S).length = n := by simp [WordAt.rho, W, wordAt]
  have lrho' : rho.length = n := (All₂.length hrho25).trans lrho
  refine Spec.bindT (wordTable_spec hE25.inv hrho25) ?_
  rintro words s26 hE26 ⟨hwords, c26, e26⟩
  have lw : (eqTabL ((W.rho S).drop 6)).length = 2 ^ (n - 6) := by rw [eqTabL_length, List.length_drop, lrho]
  have hr26 : HoldsL S s26 r (W.r S) := by up
  have lr : r.length = prod.vars + 6 := (All₂.length hr26).trans (by simp [WordAt.r, W, wordAt])
  refine Spec.bindT (selectedRows_spec (γ := γ) (γ2 := γ2) hE26.inv hr26 (rhov := W.rho S) (by up) hwords (by up) (by up) lr (by omega) (by rw [lw]; exact okp)) ?_
  rintro ⟨k, w⟩ s27 hE27 ⟨hk, hw, c27, e27⟩
  dsimp only at hk hw ⊢
  have add0 : ∀ x : F.E, x + 0 = x := fun x => by grind
  by_cases h0 : linear.count = 0
  rw [show (linear.count == 0) = true by simp [h0]]
  rw [ite_eq_left rfl, pure_bind]
  have hI28 := hE27.inv
  have c28 : s27.cur = s27.cur := rfl
  have e28 : s27.epos = s27.epos := rfl
  have hk' : Holds S s27 k (W.konst S prod linear) := by unfold WordAt.konst; rw [ite_eq_left h0, add0]; exact hk
  have hw' : Holds S s27 w (W.weight S prod linear) := by unfold WordAt.weight; rw [ite_eq_left h0, add0]; exact hw
  clear hk hw
  generalize k = k' at hk' ⊢
  generalize w = w' at hw' ⊢
  rotate_left
  rw [show (linear.count == 0) = false by simp [h0]]
  rw [ite_eq_right Bool.false_ne_true]
  have hu27 : HoldsL S s27 u (W.u S) := by up
  have lu : u.length = linear.vars + 6 := (All₂.length hu27).trans (by simp [WordAt.u, W, wordAt, h0])
  refine Spec.bindT (mul_spec (a := γ) (b := γ2) hE27.inv (by up) (by up)) ?_
  rintro γ3 u1 hU1 ⟨hγ3, m1, n1⟩
  refine Spec.bindT (selectedRows_spec (γ := γ) (γ2 := γ2) hU1.inv (HoldsL.mono hU1 hu27) (rho := rho) (rhov := W.rho S) (by up) (words := words) (fun h => HoldsL.mono (hE27.trans hU1) (hwords h)) (by up) (by up) lu (by omega) (by rw [lw]; exact okl h0)) ?_
  rintro ⟨l, t⟩ u2 hU2 ⟨hl, ht, m2, n2⟩
  dsimp only at hl ht ⊢
  refine Spec.bindT (mul_spec (a := γ3) (b := l) hU2.inv (by up) hl) ?_
  rintro x1 u3 hU3 ⟨hx1, m3, n3⟩
  refine Spec.bindT (add_spec (a := k) (b := x1) hU3.inv (by up) (by up)) ?_
  rintro k' u4 hU4 ⟨hx2, m4, n4⟩
  refine Spec.bindT (mul_spec (a := γ3) (b := t) hU4.inv (by up) (by up)) ?_
  rintro x3 u5 hU5 ⟨hx3, m5, n5⟩
  refine Spec.bindT (add_spec (a := w) (b := x3) hU5.inv (by up) (by up)) ?_
  rintro w' s28 hU6 ⟨hx4, m6, n6⟩
  try rw [pure_bind]
  have hI28 := hU6.inv
  have c28 : s28.cur = s27.cur := by rw [m6, m5, m4, m3, m2, m1]
  have e28 : s28.epos = s27.epos := by rw [n6, n5, n4, n3, n2, n1]
  have hk' : Holds S s28 k' (W.konst S prod linear) := by unfold WordAt.konst; rw [ite_eq_right h0]; up
  have hw' : Holds S s28 w' (W.weight S prod linear) := by unfold WordAt.weight; rw [ite_eq_right h0]; exact hx4
  all_goals
    refine Spec.bindT (foldlM_prod (vs := rho) (k := k') hI28 (by up) (by up)) ?_
    rintro corr s29 hE29 ⟨hcorr, c29, e29⟩
    refine Spec.bindT (plus_spec (h := inner) hE29.inv (by up) (Hid.public hcorr)) ?_
    rintro t6 s30 hE30 ⟨ht6, c30, e30⟩
    refine Spec.bindT (times_spec (h := v) (r := w') hE30.inv (by up) (by up)) ?_
    rintro t7 s31 hE31 ⟨ht7, c31, e31⟩
    refine Spec.bindT (plus_spec (h := t6) (k := t7) hE31.inv (by up) (by up)) ?_
    rintro iq s32 hE32 ⟨hiq, c32, e32⟩
    refine Spec.bindT (times_spec (h := a) (r := e) hE32.inv (by up) (by up)) ?_
    rintro t8 s33 hE33 ⟨ht8, c33, e33⟩
    refine Spec.bindT (padded_spec (v := z) hE33.inv _ (by up)) ?_
    rintro t9 s34 hE34 ⟨ht9, c34, e34⟩
    refine Spec.bindT (plus_spec (h := t8) (k := t9) hE34.inv (by up) (by up)) ?_
    rintro op s35 hE35 ⟨hop, c35, e35⟩
    refine Spec.bindT (times_spec (h := b) (r := z) hE35.inv (by up) (by up)) ?_
    rintro t10 s36 hE36 ⟨ht10, c36, e36⟩
    refine Spec.bindT (times_spec (h := ab) (r := e) hE36.inv (by up) (by up)) ?_
    rintro t11 s37 hE37 ⟨ht11, c37, e37⟩
    refine Spec.bindT (plus_spec (h := t10) (k := t11) hE37.inv (by up) (by up)) ?_
    rintro t12 s38 hE38 ⟨ht12, c38, e38⟩
    refine Spec.bindT (plus_spec (h := t12) (k := cross) hE38.inv (by up) (by up)) ?_
    rintro ti s39 hE39 ⟨hti, c39, e39⟩
    have c : s39.cur = s21.cur := by rw [c39, c38, c37, c36, c35, c34, c33, c32, c31, c30, c29, c28, c27, c26, c25, c24, c23, c22]
    have ep : s39.epos = s.epos := by
      rw [e39, e38, e37, e36, e35, e34, e33, e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    refine Spec.pure hE39.inv _ ⟨by up, by up, .cons (by up) (.cons (by up) (.cons (by up) (.cons hti .nil))), rfl, ?_, ?_, ep⟩
    · rw [c, a21, a20, a19, a18, a17, pa16]; omega
    · rw [c, b21, b20, pb19]

/-! ## The claim batch -/

/-- At no pads a claim is its public part, which the register `h.c` holds. -/
theorem Hid.pub {s : St F} {h : H} {f : Pads F → F.E} (hh : Hid S s h f) : Holds S s h.c (f fun _ => 0) := by
  refine ⟨hh.c, ?_⟩
  rw [← hh.val]
  generalize (den S s).x h.c = c
  generalize h.terms = ts
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    show c = evalT (den S s).x (fun _ => 0) (c + (den S s).x t.2 * (0 : F.E)) ts
    rw [show c + (den S s).x t.2 * 0 = c by grind]; exact ih c

/-- A claim of the batch: its point, and its value at the pads. -/
def IsClaim (S : Streams) (s : St F) (c : TransparentHiding.Claim) (x : List F.E × (Pads F → F.E)) : Prop := HoldsL S s c.1 x.1 ∧ Hid S s c.2 x.2

theorem IsClaim.mono {s s' : St F} {c : Prop} (hE : Ext S s s' c) {a : TransparentHiding.Claim} {x : List F.E × (Pads F → F.E)} (h : IsClaim S s a x) : IsClaim S s' a x :=
  ⟨HoldsL.mono hE h.1, h.2.mono hE⟩

theorem toV_spec {s : St F} (h : TransparentVmSpec.Inv S s) {c : TransparentClosing.Co} {x : F.E} (hc : CoHolds S s c x) : Spec S s c.toV True (Val S s x) := by
  cases c with
  | bit b => rw [show x = if b then 1 else 0 from hc]; exact const_spec h _
  | val v => exact Spec.pure h v ⟨hc, rfl, rfl⟩

/-- The values the batch absorbs are the claims' public parts. -/
theorem absorbed_spec : ∀ (cs : List TransparentHiding.Claim) (xs : List (List F.E × (Pads F → F.E))) (s : St F), TransparentVmSpec.Inv S s → s.cur.squeezing = false → All₂ (IsClaim S s) cs xs →
    Spec S s (forIn cs PUnit.unit fun c _ => do assertEq (← recv1) c.2.c; return .yield PUnit.unit)
      (∀ k (hk : k < xs.length), extAt S 0 (s.cur.apos + F.words * k) = xs[k].2 fun _ => 0) fun _ s' => Moved s (F.words * cs.length) 0 s' ∧ s'.cur.squeezing = false
  | [], _, s, hs, hq, h => by
    cases h
    rw [List.forIn_nil]
    exact (Spec.pure hs PUnit.unit (Q := fun _ s' => Moved s (F.words * 0) 0 s' ∧ s'.cur.squeezing = false) ⟨⟨rfl, rfl, rfl⟩, hq⟩).conseq
      ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => trivial⟩ fun _ _ _ h => h
  | c :: cs, _, s, hs, hq, h => by
    cases h with
    | cons h1 hcs =>
    rename_i x xs
    rw [List.forIn_cons]
    refine (Spec.bind (c₁ := extAt S 0 s.cur.apos = x.2 fun _ => 0) (Q₁ := fun o s' => o = .yield PUnit.unit ∧ Moved s F.words 0 s' ∧ s'.cur.squeezing = false) ?_
      (c₂ := ∀ k (hk : k < xs.length), extAt S 0 (s.cur.apos + F.words + F.words * k) = xs[k].2 fun _ => 0) (Q := fun _ s' => Moved s (F.words * (cs.length + 1)) 0 s' ∧ s'.cur.squeezing = false) ?_).conseq ?_ fun _ _ _ h => h
    · refine Spec.bindT (recv1_at hs) ?_
      rintro v s1 hE ⟨hv, a1, b1, q1, e1⟩
      refine Spec.bind_T (assertEq_spec hE.inv hv (h1.2.pub.mono hE)) ?_
      rintro _ s2 hE2 ⟨hc, he⟩
      exact Spec.pure hE2.inv _ ⟨rfl, ⟨by rw [hc, a1], by rw [hc, b1]; rfl, he.trans e1⟩, by rw [hc, q1]⟩
    · rintro _ s1 hE ⟨rfl, ⟨a1, b1, e1⟩, q1⟩
      refine (absorbed_spec cs xs s1 hE.inv q1 (hcs.imp fun _ _ h => h.mono hE)).conseq (by rw [a1]) ?_
      rintro _ s2 hE2 ⟨⟨a2, b2, e2⟩, q2⟩
      exact ⟨⟨by rw [a2, a1, Nat.mul_succ]; omega, by rw [b2, b1], e2.trans e1⟩, q2⟩
    · constructor
      · rintro ⟨h0, hr⟩ k hk
        cases k with
        | zero => exact h0
        | succ k => rw [Nat.mul_succ, Nat.add_comm (F.words * k), ← Nat.add_assoc]; exact hr k (Nat.lt_of_succ_lt_succ hk)
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun k hk => by have := h (k + 1) (Nat.succ_lt_succ hk); rw [Nat.mul_succ, Nat.add_comm (F.words * k), ← Nat.add_assoc] at this; exact this⟩

/-- The weights' sum by Horner's rule, as the batch takes it. -/
theorem weights_loop (tiling : List TransparentClosing.TSeg) {sels : List (List V)} {r : List V} {ρ : List F.E} {γ : V} {g : F.E} : ∀ (cs : List TransparentHiding.Claim) (xs : List (List F.E × (Pads F → F.E))) (acc : V) (a : F.E) (s : St F),
    TransparentVmSpec.Inv S s → All₂ (IsClaim S s) cs xs → Holds S s acc a → HoldsL S s r ρ → Sels S tiling ρ sels s → Holds S s γ g →
    Spec S s (forIn cs acc fun c w => do
      let t ← TransparentClosing.tilingWeightSteps (some tiling) sels (c.1.map .val) r
      return .yield (← add (← mul w γ) (← t.toV))) True (Val S s (xs.foldl (fun a x => a * g + twVal x.1 ρ (some tiling)) a))
  | [], _, acc, a, s, hs, h, ha, _, _, _ => by cases h; rw [List.forIn_nil]; exact Spec.pure hs acc ⟨ha, rfl, rfl⟩
  | c :: cs, _, acc, a, s, hs, h, ha, hr, hsel, hg => by
    cases h with
    | cons h1 hcs =>
    rename_i x xs
    rw [List.forIn_cons]
    refine Spec.bindT (Q₁ := fun o s' => ∃ w, o = .yield w ∧ Val S s (a * g + twVal x.1 ρ (some tiling)) w s') ?_ ?_
    · have hz : ∀ {zs : List V} {zv : List F.E}, HoldsL S s zs zv → All₂ (CoHolds S s) (zs.map .val) zv := fun h => by
        induction h with
        | nil => exact .nil
        | cons h1 _ ih => exact .cons h1 ih
      refine Spec.bindT (tilingWeightSteps_spec hs (some tiling) (hz h1.1) hr hsel) ?_
      rintro t s1 hE1 ⟨ht, c1, e1⟩
      refine Spec.bindT (mul_spec hE1.inv (ha.mono hE1) (hg.mono hE1)) ?_
      rintro p s2 hE2 ⟨hp, c2, e2⟩
      refine Spec.bindT (toV_spec hE2.inv (ht.mono hE2)) ?_
      rintro t' s3 hE3 ⟨ht', c3, e3⟩
      refine Spec.bindT (add_spec hE3.inv (hp.mono hE3) ht') ?_
      rintro w s4 hE4 ⟨hw, c4, e4⟩
      exact Spec.pure hE4.inv _ ⟨w, rfl, hw, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩
    · rintro _ s1 hE ⟨w, rfl, hw, hc, he⟩
      refine (weights_loop tiling cs xs w _ s1 hE.inv (hcs.imp fun _ _ h => h.mono hE) hw (HoldsL.mono hE hr) (hsel.mono hE) (hg.mono hE)).conseq Iff.rfl ?_
      rintro o s2 _ ⟨ho, hc2, he2⟩
      exact ⟨ho, hc2.trans hc, he2.trans he⟩

/-- **The masked claim batch.** The streams have the number of the claims and their public parts; the batch's query at the pads `m` is the defect of the transparent claim batch on the padded values and messages:
the reduced claim of `Σ γ^k f_k(m)`, against the value `v` sent in the clear by `Σ γ^k` of the claims' weights at the batch's point. -/
theorem batch_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) {claims : List TransparentHiding.Claim} {xs : List (List F.E × (Pads F → F.E))} (hc : All₂ (IsClaim S s) claims xs) (base n : Nat) (tiling : List TransparentClosing.TSeg) :
    let A := s.cur.apos + 1 + F.words * claims.length
    let γ : F.E := extAt S 1 (17 * s.cur.sblocks)
    let ρ : List F.E := (List.range n).map (roundCh S (s.cur.sblocks + 1))
    let v : F.E := extAt S 0 (A + 2 * F.words * n)
    Spec S s (batch claims base n tiling)
      (S 0 s.cur.apos = BitVec.ofNat 64 claims.length ∧ ∀ k (hk : k < xs.length), extAt S 0 (s.cur.apos + 1 + F.words * k) = xs[k].2 fun _ => 0) fun o s' =>
      HoldsL S s' o.1 ρ ∧ Holds S s' o.2.1 v ∧
      Hid S s' o.2.2 (fun m => Sumcheck.quadRounds (roundCh S (s.cur.sblocks + 1)) 0 (foldQ γ (xs.map fun x => x.2 m)) (quadPadded S A base n m) + foldQ γ (xs.map fun x => twVal x.1 ρ (some tiling)) * v) ∧
      Moved s (1 + F.words * claims.length + 2 * F.words * n + F.words) (1 + n) s' ∧ s'.cur.squeezing = false := by
  intro A γ ρ v
  unfold batch
  refine Spec.bind (absorb0 hs _) ?_
  rintro _ s1 hE1 ⟨⟨a1, b1, e1⟩, q1⟩
  refine Spec.bind_T ((absorbed_spec claims xs s1 hE1.inv q1 (hc.imp fun _ _ h => h.mono hE1)).conseq (by rw [a1]) fun _ _ _ h => h) ?_
  rintro _ s2 hE2 ⟨⟨a2, b2, e2⟩, q2⟩
  refine Spec.bindT (challenge_at hE2.inv q2) ?_
  rintro g s3 hE3 ⟨hg, a3, b3, -, e3⟩
  have pb2 : s2.cur.sblocks = s.cur.sblocks := by rw [b2, b1]; rfl
  have pa3 : s3.cur.apos = A := by rw [a3, a2, a1]
  have pb3 : s3.cur.sblocks = s.cur.sblocks + 1 := by rw [b3, pb2]
  rw [pb2] at hg
  refine Spec.bindT (const_spec hE3.inv 0) ?_
  rintro z s4 hE4 ⟨hz, c4, e4⟩
  have hc4 := ((hc.imp fun _ _ h => h.mono hE1).imp fun _ _ h => h.mono hE2).imp fun _ _ h => (h.mono hE3).mono hE4
  have hf4 : All₂ (fun q f => Hid S s4 q f) (claims.reverse.map Prod.snd) (xs.reverse.map Prod.snd) := by
    have h := All₂.rev hc4
    generalize claims.reverse = cs at h ⊢
    generalize xs.reverse = ys at h ⊢
    induction h with
    | nil => exact .nil
    | cons h1 _ ih => exact .cons h1.2 ih
  refine Spec.bindT (Q₁ := HVal S s4 fun m => foldQ γ (xs.map fun x => x.2 m)) ?_ ?_
  · have h := foldBank_loop _ _ ⟨z, []⟩ (fun _ => 0) s4 hE4.inv hf4 (Hid.public hz) (hg.mono hE4)
    rw [List.forIn_map] at h
    refine h.conseq Iff.rfl fun o s' _ hq => ⟨hq.1.congr fun m => ?_, hq.2⟩
    rw [← foldl_foldQ, ← List.map_reverse, List.foldl_map, List.foldl_map]
  rintro initial s5 hE5 ⟨hi, c5, e5⟩
  refine Spec.bindT (quads_spec hE5.inv hi base n) ?_
  rintro ⟨r, q⟩ s6 hE6 ⟨hr, hq, a6, b6, e6⟩
  dsimp only at hr hq ⊢
  have p5 : s5.cur = s3.cur := by rw [c5, c4]
  rw [p5, pb3] at hr
  rw [p5, pb3, pa3] at hq
  refine Spec.bindT (recv1_at hE6.inv) ?_
  rintro w s7 hE7 ⟨hw, a7, b7, q7, e7⟩
  have pa6 : s6.cur.apos = A + 2 * F.words * n := by rw [a6, p5, pa3]
  rw [pa6] at hw
  refine Spec.bindT (pieceSelectorsSteps_spec hE7.inv tiling (HoldsL.mono hE7 hr)) ?_
  rintro sels s8 hE8 ⟨hsel, c8, e8⟩
  refine Spec.bindT (const_spec hE8.inv 0) ?_
  rintro o s9 hE9 ⟨ho, c9, e9⟩
  refine Spec.bindT (Q₁ := Val S s9 (foldQ γ (xs.map fun x => twVal x.1 ρ (some tiling)))) ?_ ?_
  · refine (weights_loop tiling claims.reverse xs.reverse o 0 s9 hE9.inv (All₂.rev (hc4.imp fun _ _ h => (((h.mono hE5).mono hE6).mono hE7).mono hE8 |>.mono hE9)) ho (by up) (hsel.mono hE9) (by up)).conseq Iff.rfl fun o s' _ hq => ?_
    rw [← foldl_foldQ, ← List.map_reverse, List.foldl_map]; exact hq
  rintro wt s10 hE10 ⟨hwt, c10, e10⟩
  refine Spec.bindT (mul_spec (a := wt) (b := w) hE10.inv hwt (by up)) ?_
  rintro p s11 hE11 ⟨hp, c11, e11⟩
  refine Spec.bindT (plus_spec (h := q) hE11.inv (by up) (Hid.public hp)) ?_
  rintro qq s12 hE12 ⟨hqq, c12, e12⟩
  have cc : s12.cur = s7.cur := by rw [c12, c11, c10, c9, c8]
  refine Spec.pure hE12.inv _ ⟨by up, by up, hqq, ⟨?_, ?_, ?_⟩, by rw [cc, q7]⟩
  · rw [cc, a7, pa6]; show s.cur.apos + 1 + F.words * claims.length + _ + _ = _; omega
  · rw [cc, b7, b6, p5, pb3]; omega
  · rw [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]

/-! ## What the word system's queries say -/

/-- **The four queries of the word system, at pads that make them zero, are the transparent verifier's checks** on the values with their pads added: `o` and `i` the last claims of the outer and the inner
rounds, `eq` the zero-check's factor, `k` and `w` the rows' constants and weight, and `ab` the committed value of the product, which the other two queries tie to `a b` at the drawn `e`. -/
theorem word_queries {o i eq a b c ab v k w e z p q : F.E} (h1 : o + (ab + c) * eq = 0) (h2 : i + k + v * w = 0) (h3 : a * e + (z + p) = 0) (h4 : b * z + ab * e + q = 0) :
    o = eq * (ab + c) ∧ i + k = v * w ∧ e * (a * b + ab) = b * p + q := by
  refine ⟨by grind, by grind, by grind⟩

/-- **So the product is `a b`** unless `e` is the one value that the pads committed before it allow. -/
theorem product_or_guess {a b ab e e' p q : F.E} (h : e * (a * b + ab) = b * p + q) (h' : e' * (a * b + ab) = b * p + q) : a * b = ab ∨ e = e' := by
  by_cases h0 : a * b + ab = 0
  · exact .inl (by grind)
  · refine .inr ?_
    have hm : (e + e') * (a * b + ab) = 0 := by grind
    by_cases hd : e + e' = 0
    · grind
    · exact absurd hm (mul_ne_zero' hd h0)

#assert_std_axioms plus_spec times_spec takeH_spec quads_spec cubic_spec cubic_model foldBank_spec rowTerms_spec wordRun_spec batch_spec word_queries product_or_guess

end PanZk.Zkvm.TransparentHidingSpec

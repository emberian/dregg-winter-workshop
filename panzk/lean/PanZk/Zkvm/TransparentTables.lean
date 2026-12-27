-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentLinks
import PanZk.Zkvm.TransparentMults
import PanZk.Zkvm.TransparentClosingTiling
import PanZk.Zkvm.TransparentWords

/-! # Runs of draws, `eq` tables and rows over any challenge field

`TransparentLinksSpec` states these over `GF(2^320)`. The hiding slab's receiver runs over `GF(2^192)`, whose values are three words: a run of them crosses a block's edge inside a value, and the words still
follow one another in the drawn stream (`challenge_dr`). -/

namespace PanZk.Zkvm.TransparentTables

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open PanZk.Zkvm.TransparentShift (HoldsAll total block rows shift_spec Known)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-! ## Draws -/

/-- The position `t` words into a run of draws that started after an absorb,
with `b` drawn-from calls before it. -/
def DrawAt (c : Cursor) (b t : Nat) : Prop :=
  (t = 0 ∧ c.squeezing = false ∧ c.sblocks = b) ∨
  (0 < t ∧ c.squeezing = true ∧ 1 ≤ c.spos ∧ c.spos ≤ 17 ∧ 1 ≤ c.sblocks ∧
    17 * (c.sblocks - 1) + c.spos = 17 * b + t)

theorem drawAt_start {c : Cursor} (h : c.squeezing = false) : DrawAt c c.sblocks 0 := Or.inl ⟨rfl, h, rfl⟩

theorem draw_at {c : Cursor} {b t : Nat} (h : DrawAt c b t) :
    c.draw.1 = 17 * b + t ∧ DrawAt c.draw.2.1 b (t + 1) ∧ c.draw.2.1.apos = c.apos := by
  obtain ⟨apos, pend, sq, spos, sb⟩ := c
  rcases h with ⟨rfl, hq, hb⟩ | ⟨ht, hq, h1, h2, h3, h4⟩
  · dsimp only at hq hb
    subst hq hb
    exact ⟨by simp [Cursor.draw], Or.inr ⟨by omega, rfl, by simp [Cursor.draw], by simp [Cursor.draw],
      by simp [Cursor.draw], by simp [Cursor.draw]⟩, rfl⟩
  · dsimp only at hq h1 h2 h3 h4
    subst hq
    by_cases h17 : spos = 17
    · subst h17
      refine ⟨?_, Or.inr ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp [Cursor.draw] <;> omega
    · refine ⟨?_, Or.inr ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [Cursor.draw, h17] <;> omega

theorem drawN_at : ∀ (k : Nat) {c : Cursor} {b t : Nat}, DrawAt c b t →
    DrawAt (drawN k c) b (t + k) ∧ (drawN k c).apos = c.apos
  | 0, _, _, _, h => ⟨h, rfl⟩
  | k + 1, c, b, t, h => by
    obtain ⟨h1, h2⟩ := drawN_at k h
    obtain ⟨-, h3, h4⟩ := draw_at h1
    exact ⟨by rw [show t + (k + 1) = t + k + 1 by omega]; exact h3, h4.trans h2⟩

/-- After a run of `t` drawn words the drawn-from calls are `b + ⌈t / 17⌉`. -/
theorem DrawAt.sblocks {c : Cursor} {b t : Nat} (h : DrawAt c b t) : c.sblocks = b + (t + 16) / 17 := by
  rcases h with ⟨rfl, -, hb⟩ | ⟨-, -, h1, h2, h3, h4⟩ <;> omega

/-- **A drawn value in a run of draws**: its words follow the last one's, in the same block or over the edge of it. -/
theorem challenge_dr {s : St F} (h : Inv S s) {b t : Nat} (hd : DrawAt s.cur b t) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt S 1 (17 * b + t)) ∧ DrawAt s'.cur b (t + F.words) ∧
      s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  obtain ⟨d1, d2, d3⟩ := draw_at hd
  obtain ⟨d4, d5⟩ := drawN_at (F.words - 1) d2
  have hw : 0 < F.words := words_pos F
  refine (challenge_spec h).conseq Iff.rfl fun _ _ _ hq => ⟨d1 ▸ hq.1, ?_, ?_, hq.2.2⟩
  · rw [hq.2.1, show t + F.words = t + 1 + (F.words - 1) by omega]; exact d4
  · rw [hq.2.1, d5, d3]

/-- **`challenges n`**: `n` values from consecutive words of the drawn stream. -/
theorem challenges_dr {s : St F} (h : Inv S s) {b t : Nat} (hd : DrawAt s.cur b t) (n : Nat) :
    Spec S s (challenges n) True (fun gs s' =>
      HoldsL S s' gs ((List.range n).map fun j => extAt S 1 (17 * b + (t + F.words * j))) ∧
      DrawAt s'.cur b (t + F.words * n) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  unfold challenges
  refine (Spec.mapM _ (List.range n) (fun j g s' => Holds S s' g (extAt S 1 (17 * b + (t + F.words * j))))
    (fun j s' => DrawAt s'.cur b (t + F.words * j) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) (fun _ => True)
    (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ s h ⟨hd, rfl, rfl⟩).conseq (by simp) ?_
  · rintro j hj s1 h1 ⟨hd1, ha1, he1⟩
    refine (challenge_dr h1 hd1).conseq Iff.rfl ?_
    rintro g s2 _ ⟨hg, hd2, ha2, he2⟩
    exact ⟨hg, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact hd2, ha2.trans ha1, he2.trans he1⟩
  · rintro gs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl hI
    exact ⟨hl ▸ All₂.of_index gs _ hP, hI⟩

/-! ## `eq` tables -/

/-- `ts.mapM (mul · r)`. -/
theorem mulBy_spec : ∀ {s : St F} (ts : List V) (tv : List F.E) (r : V) (rv : F.E), Inv S s →
    HoldsL S s ts tv → Holds S s r rv →
    Spec S s (ts.mapM fun t => TransparentVm.mul t r) True (fun hs s' => HoldsL S s' hs (tv.map (· * rv)) ∧ Same s s')
  | s, [], _, _, _, h, ht, _ => by
    cases ht
    rw [List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, t :: ts, _, r, rv, h, ht, hr => by
    cases ht with
    | cons h1 hts =>
    rw [List.mapM_cons]
    refine Spec.bindT (mul_spec h h1 hr) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine Spec.bindT (mulBy_spec ts _ r rv hE.inv (HoldsL.mono hE hts) (hr.mono hE)) ?_
    rintro ms s2 hE2 ⟨hms, hc2, he2⟩
    exact Spec.pure hE2.inv (m :: ms) ⟨.cons (hm.mono hE2) hms, hc2.trans hc, he2.trans he⟩

/-- `(ts.zip hs).mapM add`. -/
theorem addZip_spec : ∀ {s : St F} (ts hs : List V) (tv hv : List F.E), Inv S s → HoldsL S s ts tv →
    HoldsL S s hs hv →
    Spec S s ((ts.zip hs).mapM fun (t, h) => TransparentVm.add t h) True
      (fun ls s' => HoldsL S s' ls (List.zipWith (· + ·) tv hv) ∧ Same s s')
  | s, [], _, _, _, h, ht, _ => by
    cases ht
    rw [List.zip_nil_left, List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, _ :: _, [], _, _, h, _, hh => by
    cases hh
    rw [List.zip_nil_right, List.mapM_nil, List.zipWith_nil_right]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, t :: ts, x :: xs, _, _, h, ht, hh => by
    cases ht with
    | cons ht1 hts =>
    cases hh with
    | cons hh1 hhs =>
    rw [List.zip_cons_cons, List.mapM_cons]
    refine Spec.bindT (add_spec h ht1 hh1) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine Spec.bindT (addZip_spec ts xs _ _ hE.inv (HoldsL.mono hE hts) (HoldsL.mono hE hhs)) ?_
    rintro ms s2 hE2 ⟨hms, hc2, he2⟩
    exact Spec.pure hE2.inv (m :: ms) ⟨.cons (hm.mono hE2) hms, hc2.trans hc, he2.trans he⟩

/-- One variable of `eqTable`: the old table times `1 + r`, then times `r`. -/
def tabStep (T : List F.E) (r : F.E) : List F.E :=
  List.zipWith (· + ·) T (T.map (· * r)) ++ T.map (· * r)

/-- The values `eqTable` computes. -/
def eqTabL : List F.E → List F.E
  | [] => [1]
  | r0 :: rest => rest.foldl tabStep [1 + r0, r0]

theorem eqTable_spec {s : St F} (h : Inv S s) {pt : List V} {ρ : List F.E} (hp : HoldsL S s pt ρ) :
    Spec S s (TransparentMults.eqTable pt) True (fun t s' => HoldsL S s' t (eqTabL ρ) ∧ Same s s') := by
  cases hp with
  | nil =>
    show Spec S s (TransparentVm.const 1 >>= fun x => pure [x]) _ _
    refine Spec.bindT (const_spec h 1) ?_
    rintro v s1 hE ⟨hv, hc, he⟩
    exact Spec.pure hE.inv _ ⟨.cons hv .nil, hc, he⟩
  | cons h0 hrest =>
    rename_i r0 x0 rest xs
    unfold TransparentMults.eqTable
    refine Spec.bindT (lin1_spec h 1 h0) ?_
    rintro v s1 hE ⟨hv, hc, he⟩
    refine Spec.bindT ((Spec.forIn _ rest (fun i T s' => HoldsL S s' T ((xs.take i).foldl tabStep [1 + x0, x0]) ∧
        HoldsL S s' rest xs ∧ Same s s') (fun _ => True) ?_ [v, r0] s1 hE.inv
        ⟨.cons hv (.cons (h0.mono hE) .nil), HoldsL.mono hE hrest, hc, he⟩).conseq (by simp) fun _ _ _ hq => hq) ?_
    · rintro i hi T s2 h2 ⟨hT, hR, hc2, he2⟩
      have hri : Holds S s2 rest[i] (xs.getD i 0) := by
        have := All₂.getD hR 0 0 i hi
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      refine Spec.bindT (mulBy_spec T _ rest[i] _ h2 hT hri) ?_
      rintro hs s3 hE3 ⟨hhs, hc3, he3⟩
      refine Spec.bindT (addZip_spec T hs _ _ hE3.inv (HoldsL.mono hE3 hT) hhs) ?_
      rintro ls s4 hE4 ⟨hls, hc4, he4⟩
      refine Spec.pure hE4.inv _ ⟨_, rfl, ?_, HoldsL.mono hE4 (HoldsL.mono hE3 hR), ?_, ?_⟩
      · have hlen : i < xs.length := by rw [← All₂.length hR]; exact hi
        rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        have e : xs[i] = xs.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
        rw [tabStep, e]
        exact All₂.append hls (HoldsL.mono hE4 hhs)
      · exact hc4.trans (hc3.trans hc2)
      · exact he4.trans (he3.trans he2)
    · rintro T s2 hE2 ⟨hT, -, hc2, he2⟩
      have hl : rest.length = xs.length := All₂.length hrest
      rw [hl, List.take_length] at hT
      exact Spec.pure hE2.inv _ ⟨hT, hc2, he2⟩

theorem eqFactors_spec : ∀ {s : St F} (xs ys : List V) (xv yv : List F.E), Inv S s → HoldsL S s xs xv →
    HoldsL S s ys yv →
    Spec S s (TransparentLinks.eqFactors xs ys) True (fun fs s' => HoldsL S s' fs (List.zipWith (fun a b => 1 + a + b) xv yv) ∧ Same s s')
  | s, [], _, _, _, h, hx, _ => by
    cases hx
    show Spec S s (([] : List (V × V)).mapM _) _ _
    rw [List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, _ :: _, [], _, _, h, _, hy => by
    cases hy
    show Spec S s ((List.zip _ ([] : List V)).mapM _) _ _
    rw [List.zip_nil_right, List.mapM_nil, List.zipWith_nil_right]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, x :: xs, y :: ys, _, _, h, hx, hy => by
    cases hx with
    | cons hx1 hxs =>
    cases hy with
    | cons hy1 hys =>
    show Spec S s (((x :: xs).zip (y :: ys)).mapM _) _ _
    rw [List.zip_cons_cons, List.mapM_cons]
    refine Spec.bindT (lin2_spec h 1 hx1 hy1) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine Spec.bindT (eqFactors_spec xs ys _ _ hE.inv (HoldsL.mono hE hxs) (HoldsL.mono hE hys)) ?_
    rintro ms s2 hE2 ⟨hms, hc2, he2⟩
    exact Spec.pure hE2.inv (m :: ms) ⟨.cons (hm.mono hE2) hms, hc2.trans hc, he2.trans he⟩

theorem facs_append (k : Nat) : ∀ (xs ys : List F.E) (j : Nat),
    facs k (xs ++ ys) j = facs k xs j ++ facs k ys (j + xs.length)
  | [], ys, j => by simp [facs]
  | x :: xs, ys, j => by
    show _ :: facs k (xs ++ ys) (j + 1) = _ :: _
    rw [facs_append k xs ys (j + 1), List.length_cons, show j + 1 + xs.length = j + (xs.length + 1) by omega]
    rfl

theorem facs_congr {a b : Nat} : ∀ (xs : List F.E) (j : Nat),
    (∀ i, i < xs.length → a.testBit (j + i) = b.testBit (j + i)) → facs a xs j = facs b xs j
  | [], _, _ => rfl
  | x :: xs, j, h => by
    have h0 : a.testBit j = b.testBit j := by simpa using h 0 (by rw [List.length_cons]; omega)
    have ih := facs_congr (a := a) (b := b) xs (j + 1) fun i hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by rw [List.length_cons]; omega)
    show (if a.testBit j then x else 1 + x) :: facs a xs (j + 1) = (if b.testBit j then x else 1 + x) :: facs b xs (j + 1)
    rw [h0, ih]

theorem facs_length (k : Nat) : ∀ (xs : List F.E) (j : Nat), (facs k xs j).length = xs.length
  | [], _ => rfl
  | _ :: xs, j => by simp [facs, facs_length k xs (j + 1)]

theorem prodL_append (xs ys : List F.E) : prodL (xs ++ ys) = prodL xs * prodL ys := by
  induction xs with
  | nil => show prodL ys = 1 * prodL ys; grind
  | cons x xs ih => show x * prodL (xs ++ ys) = x * prodL xs * prodL ys; rw [ih]; grind

theorem tabStep_length (T : List F.E) (r : F.E) : (tabStep T r).length = 2 * T.length := by
  simp [tabStep]; omega

/-- **`eqTable`'s entry `x`** is `Π_i (τ_i if bit i of x, else 1 + τ_i)`. -/
theorem eqTabL_getD : ∀ (τ : List F.E), (eqTabL τ).length = 2 ^ τ.length ∧
    ∀ x, x < 2 ^ τ.length → (eqTabL τ).getD x 0 = prodL (facs x τ 0) := by
  intro τ0
  suffices H : ∀ ρ : List F.E, (eqTabL ρ.reverse).length = 2 ^ ρ.reverse.length ∧
      ∀ x, x < 2 ^ ρ.reverse.length → (eqTabL ρ.reverse).getD x 0 = prodL (facs x ρ.reverse 0) by
    simpa using H τ0.reverse
  intro ρ
  induction ρ with
  | nil => exact ⟨rfl, fun x hx => by
      have : x = 0 := by simpa using hx
      subst this; rfl⟩
  | cons r ρ ih =>
    rw [List.reverse_cons]
    generalize ρ.reverse = τ at ih ⊢
    obtain ⟨hl, hv⟩ := ih
    have hstep : eqTabL (τ ++ [r]) = if τ = [] then [1 + r, r] else tabStep (eqTabL τ) r := by
      cases τ with
      | nil => rfl
      | cons r0 rest =>
        show (rest ++ [r]).foldl tabStep [1 + r0, r0] = _
        rw [List.foldl_append]; rfl
    rw [List.length_append, List.length_singleton]
    by_cases h0 : τ = []
    · subst h0
      rw [hstep, ite_eq_left rfl]
      refine ⟨rfl, fun x hx => ?_⟩
      rcases (show x = 0 ∨ x = 1 by simp at hx; omega) with rfl | rfl
      · show 1 + r = (1 + r) * 1; grind
      · show r = r * 1; grind
    · rw [hstep, ite_eq_right h0]
      refine ⟨by rw [tabStep_length, hl, Nat.pow_succ]; omega, fun x hx => ?_⟩
      rw [facs_append, prodL_append, Nat.zero_add]
      have hk : τ.length = τ.length := rfl
      by_cases hlt : x < 2 ^ τ.length
      · have hb : x.testBit τ.length = false := Nat.testBit_lt_two_pow hlt
        unfold tabStep
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hl]; exact hlt)]
        rw [List.getElem?_zipWith]
        have e1 : (eqTabL τ)[x]? = some ((eqTabL τ).getD x 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hlt)]; rfl
        rw [List.getElem?_map, e1]
        simp only [Option.map_some, Option.getD_some]
        rw [hv x hlt]
        show prodL (facs x τ 0) + prodL (facs x τ 0) * r = prodL (facs x τ 0) * ((if x.testBit τ.length then r else 1 + r) * 1)
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · have hge : 2 ^ τ.length ≤ x := Nat.le_of_not_lt hlt
        have hx2 : x - 2 ^ τ.length < 2 ^ τ.length := by rw [Nat.pow_succ] at hx; omega
        have hb : x.testBit τ.length = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : x / 2 ^ τ.length = 1 := by
            apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] at hx <;> omega
          simp [this]
        have hcg : facs x τ 0 = facs (x - 2 ^ τ.length) τ 0 := facs_congr τ 0 fun i hi => by
          rw [Nat.zero_add]
          have e : x = (x - 2 ^ τ.length) + 2 ^ τ.length := by omega
          conv => lhs; rw [e]
          rw [Nat.add_comm _ (2 ^ τ.length), Nat.testBit_two_pow_add_gt hi]
        unfold tabStep
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hl]; omega)]
        simp only [List.length_zipWith, List.length_map, Nat.min_self, hl]
        rw [List.getElem?_map]
        have e1 : (eqTabL τ)[x - 2 ^ τ.length]? = some ((eqTabL τ).getD (x - 2 ^ τ.length) 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hx2)]; rfl
        rw [e1]
        simp only [Option.map_some, Option.getD_some]
        rw [hv _ hx2, hcg]
        show _ = prodL (facs (x - 2 ^ τ.length) τ 0) * ((if x.testBit τ.length then r else 1 + r) * 1)
        rw [hb]; simp only [↓reduceIte]; grind

/-- A lookup in a list of words with registers, each holding the value of its word. -/
theorem lookup_holds {s : St F} (f : Nat → F.E) : ∀ (we : List (Nat × V)), (∀ q ∈ we, Holds S s q.2 (f q.1)) →
    ∀ w, w ∈ we.map Prod.fst → Holds S s ((we.lookup w).getD 0) (f w)
  | [], _, w, hw => by simp at hw
  | q :: we, hq, w, hw => by
    by_cases e : w = q.1
    · subst e
      have : (q :: we).lookup q.1 = some q.2 := by simp [List.lookup]
      rw [this]; exact hq q (List.mem_cons_self ..)
    · have : (q :: we).lookup w = we.lookup w := by
        obtain ⟨a, b⟩ := q
        simp only [List.lookup]
        have : (w == a) = false := by simpa using e
        rw [this]
      rw [this]
      exact lookup_holds f we (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) w
        (by simp only [List.map_cons, List.mem_cons] at hw; rcases hw with h' | h'
            · exact absurd h' e
            · exact h')

/-- The field constants of the low `k` bits of `v`. -/
def bitsV (v k : Nat) : List F.E := (List.range k).map fun i => if v.testBit i then 1 else 0

theorem bitsPoint_spec {s : St F} (h : Inv S s) (v k : Nat) :
    Spec S s (TransparentLinks.bitsPoint v k) True (fun ps s' => HoldsL S s' ps (bitsV v k) ∧ Same s s') := by
  unfold TransparentLinks.bitsPoint
  refine (Spec.mapM _ (List.range k) (fun i g s' => Holds S s' g (if v.testBit i then 1 else 0))
    (fun _ s' => Same s s') (fun _ => True) (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ s h ⟨rfl, rfl⟩).conseq
    (by simp) ?_
  · rintro i hi s1 h1 ⟨hc, he⟩
    rw [List.getElem_range]
    refine (const_spec h1 _).conseq Iff.rfl ?_
    rintro g s2 _ ⟨hg, hc2, he2⟩
    exact ⟨hg, hc2.trans hc, he2.trans he⟩
  · rintro gs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl
    exact ⟨hl ▸ All₂.of_index gs _ hP, hI⟩

theorem lift_spec {s : St F} (h : Inv S s) (bitVars : Nat) (sg : TransparentLinks.Seg) {pt : List V} {ptv : List F.E}
    (hp : HoldsL S s pt ptv) :
    Spec S s (TransparentLinks.lift bitVars sg pt) True
      (fun out s' => HoldsL S s' out (ptv ++ bitsV sg.sel (bitVars - sg.vars)) ∧ Same s s') := by
  show Spec S s (TransparentLinks.bitsPoint sg.sel (bitVars - sg.vars) >>= fun b => pure (pt ++ b)) _ _
  refine Spec.bindT (bitsPoint_spec h _ _) ?_
  rintro b s1 hE ⟨hb, hc, he⟩
  exact Spec.pure hE.inv _ ⟨All₂.append (HoldsL.mono hE hp) hb, hc, he⟩

/-! ## Rows -/

/-- The form of the shift `op` at the points `x` and `y`: `Σ_d eq(x, d) eq(y, src(d))`. -/
def shiftVal (x y : List F.E) (op : Nat) : F.E := rows (x.getD · 0) (y.getD · 0) 6 0 (block op)

/-- What a table of forms holds: the form of every shift it lists. -/
def Forms (S : Streams) (s : St F) (x y : List F.E) (l : List (Nat × V)) : Prop := ∀ p ∈ l, Holds S s p.2 (shiftVal x y p.1)

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} (h : a ∈ l) : a ∈ l.eraseDups := List.mem_eraseDups.2 h

/-- **`shiftForms`** holds the form of each of the shifts, and checks nothing. -/
theorem shiftForms_spec {s : St F} (h : Inv S s) (ops : List Nat) {rx ry : List V} {x y : List F.E} (hx : HoldsL S s rx x) (hy : HoldsL S s ry y) (lx : 6 ≤ rx.length) (ly : 6 ≤ ry.length) :
    Spec S s (TransparentWords.shiftForms ops rx ry) True (fun l s' => l.map Prod.fst = ops.eraseDups ∧ Forms S s' x y l ∧ Same s s') := by
  unfold TransparentWords.shiftForms
  refine Spec.bindT (mulZip_spec rx ry x y h hx hy) ?_
  rintro both s1 hE1 ⟨hb, hc1, he1⟩
  have reg : ∀ k, k < 6 → Holds S s1 (rx.getD k 0) (x.getD k 0) ∧ Holds S s1 (ry.getD k 0) (y.getD k 0) ∧ Holds S s1 (both.getD k 0) (x.getD k 0 * y.getD k 0) := fun k hk => by
    have hbl : both.length = min x.length y.length := by rw [All₂.length hb, List.length_zipWith]
    have lx' := All₂.length hx
    have ly' := All₂.length hy
    refine ⟨All₂.getD (HoldsL.mono hE1 hx) 0 0 k (by omega), All₂.getD (HoldsL.mono hE1 hy) 0 0 k (by omega), ?_⟩
    have e := All₂.getD hb 0 0 k (by omega)
    have e2 : (List.zipWith (· * ·) x y).getD k 0 = x.getD k 0 * y.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (show k < x.length by omega), List.getElem?_eq_getElem (show k < y.length by omega), Option.getD_some]
    rwa [e2] at e
  refine Spec.bindT ((Spec.forIn _ ops.eraseDups (fun i (g : Known × List (Nat × V)) s' => g.1.Ok S s' (x.getD · 0) (y.getD · 0) ∧ g.2.map Prod.fst = ops.eraseDups.take i ∧ Forms S s' x y g.2 ∧
      (∀ k, k < 6 → Holds S s' (rx.getD k 0) (x.getD k 0) ∧ Holds S s' (ry.getD k 0) (y.getD k 0) ∧ Holds S s' (both.getD k 0) (x.getD k 0 * y.getD k 0)) ∧ Same s s')
    (fun _ => True) ?step ([], []) s1 hE1.inv ⟨TransparentShift.Known.ok_nil _ _ _, rfl, fun _ h => (List.not_mem_nil h).elim, reg, hc1, he1⟩).conseq (by simp) fun _ _ _ hq => hq) ?fin
  case step =>
    rintro i hi ⟨known, l⟩ s2 h2 ⟨hk, hl, hf, hr, hc2, he2⟩
    refine Spec.bindT (shift_spec (ops.eraseDups[i]) known h2 hr hk) ?_
    rintro ⟨v, k'⟩ s3 hE3 ⟨⟨hv, hk'⟩, hc3, he3⟩
    refine Spec.pure hE3.inv _ ⟨(k', l ++ [(ops.eraseDups[i], v)]), rfl, hk', ?_, ?_, fun k hk => ?_, hc3.trans hc2, he3.trans he2⟩
    · show (l ++ [(ops.eraseDups[i], v)]).map Prod.fst = _
      rw [List.map_append, hl, List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (hf p hp).mono hE3
      · rw [List.mem_singleton.1 hp]; exact hv
    · obtain ⟨a, b, c⟩ := hr k hk
      exact ⟨a.mono hE3, b.mono hE3, c.mono hE3⟩
  case fin =>
    rintro ⟨known, l⟩ s2 hE2 ⟨-, hl, hf, -, hs⟩
    rw [List.take_length] at hl
    exact Spec.pure hE2.inv _ ⟨hl, hf, hs⟩

/-- A listed shift's register holds its form. -/
theorem Forms.lookup {s : St F} {x y : List F.E} {l : List (Nat × V)} (h : Forms S s x y l) {op : Nat} (m : op ∈ l.map Prod.fst) : Holds S s ((l.lookup op).getD 0) (shiftVal x y op) := by
  induction l with
  | nil => exact (List.not_mem_nil m).elim
  | cons p l ih =>
    obtain ⟨o, v⟩ := p
    rw [List.lookup_cons]
    by_cases e : op = o
    · subst e; rw [beq_self_eq_true]; exact h (op, v) (List.mem_cons_self ..)
    · rw [beq_eq_false_iff_ne.2 e]
      exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) ((List.mem_cons.1 m).resolve_left e)

#assert_std_axioms challenge_dr challenges_dr eqTable_spec shiftForms_spec

end PanZk.Zkvm.TransparentTables

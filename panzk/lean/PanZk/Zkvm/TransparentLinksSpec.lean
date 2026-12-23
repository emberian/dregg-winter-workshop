import PanZk.Zkvm.TransparentLinks
import PanZk.Zkvm.TransparentVmFive
import PanZk.Zkvm.TransparentClosingTiling

/-! # What the pointer link's verifier operations compute

`TransparentLinks` writes `PointerLinkCo::verify_in` as a `TransparentVm.VM`
program. This file states, for each of its operations, the values its result
registers hold and the checks it adds, in the style of `TransparentVmSpec`:
each value is a pure function of the values its inputs hold, written the way
the program computes it (`eqTabL` for `eqTable`, Horner's rule for
`SegClaims.target`, the factors `1 + x + y` of `eqFactors`).

* `DrawAt`, `challenge_dr`, `challenges_dr`: consecutive draws are
  consecutive words of the drawn stream from `17 b`, `b` the drawn-from calls
  before the first.
* `eqTable_spec`, `eqFactors_spec`, `eqIndexFactors_spec`, `sum_spec`.
* `target_spec`, `weightEval_spec`: `Σ_i β^i v_i` (`Spine.rlc`).
* `verifyBatch_spec`: a claim batch's draw, rounds, value and check.
* `chunkPis_spec`, `rowTarget_spec`, `rowSummand_spec`, `entryEval_spec` and
  the weights of `targetClaims` and `rowClaims` (`columnsWeight_spec`,
  `hostWeights_spec`, `pWeights_spec`) at the consumers' shape (one part, one
  host): a part's one claim weighs its columns by the powers of `γ`, and a host's
  two weigh the ports' `en` words and their coordinates by those powers.
* **`verify_accepts_iff`**: at one indexed part, one host and separate
  batches, the program `verify L` built from a position after an absorb
  accepts the streams exactly when `VChecks` holds: the index sum-check's end,
  the target batch, the two shares, the row sum-check's end, the host and
  pointer batches, and the three exported claims, on the stream values at
  the offsets `pos` and `run` name. -/

namespace PanZk.Zkvm.TransparentLinksSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentVmSpec hiding challenge_spec export_spec
open PanZk.Zkvm.TransparentVmSumcheck hiding recv1_at challenge_at recv_at verifyRounds_spec
open PanZk.Zkvm.TransparentVmFive
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open PanZk.Zkvm.TransparentLinks
open Dsig.BinField

set_option autoImplicit false

variable {S : Streams}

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

/-- **A drawn value in a run of draws.** -/
theorem challenge_dr {s : St bin320} (h : Inv S s) {b t : Nat} (hd : DrawAt s.cur b t) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt (F := bin320) S 1 (17 * b + t)) ∧ DrawAt s'.cur b (t + 5) ∧
      s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  obtain ⟨d1, d2, d3⟩ := draw_at hd
  obtain ⟨d4, d5⟩ := drawN_at 4 d2
  refine (challenge_spec h).conseq Iff.rfl fun _ _ _ hq => ⟨d1 ▸ hq.1, ?_, ?_, hq.2.2⟩
  · rw [hq.2.1]; exact d4
  · rw [hq.2.1, d5, d3]

/-- **`challenges n`**: `n` values from consecutive words of the drawn stream. -/
theorem challenges_dr {s : St bin320} (h : Inv S s) {b t : Nat} (hd : DrawAt s.cur b t) (n : Nat) :
    Spec S s (challenges n) True (fun gs s' =>
      HoldsL S s' gs ((List.range n).map fun j => extAt (F := bin320) S 1 (17 * b + (t + 5 * j))) ∧
      DrawAt s'.cur b (t + 5 * n) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  unfold challenges
  refine (Spec.mapM _ (List.range n) (fun j g s' => Holds S s' g (extAt (F := bin320) S 1 (17 * b + (t + 5 * j))))
    (fun j s' => DrawAt s'.cur b (t + 5 * j) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) (fun _ => True)
    (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ s h ⟨hd, rfl, rfl⟩).conseq (by simp) ?_
  · rintro j hj s1 h1 ⟨hd1, ha1, he1⟩
    refine (challenge_dr h1 hd1).conseq Iff.rfl ?_
    rintro g s2 _ ⟨hg, hd2, ha2, he2⟩
    exact ⟨hg, by rw [show t + 5 * (j + 1) = t + 5 * j + 5 by omega]; exact hd2, ha2.trans ha1, he2.trans he1⟩
  · rintro gs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl hI
    exact ⟨hl ▸ All₂.of_index gs _ hP, hI⟩

#assert_std_axioms draw_at drawN_at challenge_dr challenges_dr

/-! ## Sums, products and `eq` factors -/

theorem sum_spec {s : St bin320} (h : Inv S s) {xs : List V} {ys : List BinExt320} (hx : HoldsL S s xs ys) :
    Spec S s (TransparentVm.sum xs) True (Val S s (sumL ys)) := by
  show Spec S s (TransparentVm.lin 0 (xs.map fun x => (x, 1))) _ _
  refine (lin_spec' h 0 (pairs_holds hx)).conseq Iff.rfl ?_
  rintro v s' _ ⟨hv, hc, he⟩
  refine ⟨?_, hc, he⟩
  rw [sum_val hx, show ∀ y : BinExt320, (0 : BinExt320) + y = y from fun y => by grind] at hv
  exact hv

theorem ldot_spec {s : St bin320} (h : Inv S s) {ps xs : List V} {as bs : List BinExt320} (hp : HoldsL S s ps as)
    (hx : HoldsL S s xs bs) : Spec S s (TransparentLinks.dot ps xs) True (Val S s (wsum as bs)) :=
  marked_spec _ _ _ _ (dot_spec h hp hx) fun _ _ _ h => h

theorem lmul_spec {s : St bin320} (h : Inv S s) {a b : V} {x y : BinExt320} (ha : Holds S s a x) (hb : Holds S s b y) :
    Spec S s (TransparentVm.mul a b) True (Val S s (x * y)) := mul_spec h ha hb

/-- `ts.mapM (mul · r)`. -/
theorem mulBy_spec : ∀ {s : St bin320} (ts : List V) (tv : List BinExt320) (r : V) (rv : BinExt320), Inv S s →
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
theorem addZip_spec : ∀ {s : St bin320} (ts hs : List V) (tv hv : List BinExt320), Inv S s → HoldsL S s ts tv →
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
def tabStep (T : List BinExt320) (r : BinExt320) : List BinExt320 :=
  List.zipWith (· + ·) T (T.map (· * r)) ++ T.map (· * r)

/-- The values `eqTable` computes. -/
def eqTabL : List BinExt320 → List BinExt320
  | [] => [1]
  | r0 :: rest => rest.foldl tabStep [1 + r0, r0]

theorem eqTableSteps_spec {s : St bin320} (h : Inv S s) {pt : List V} {ρ : List BinExt320} (hp : HoldsL S s pt ρ) :
    Spec S s (eqTableSteps pt) True (fun t s' => HoldsL S s' t (eqTabL ρ) ∧ Same s s') := by
  cases hp with
  | nil =>
    show Spec S s (TransparentVm.const 1 >>= fun x => pure [x]) _ _
    refine Spec.bindT (const_spec h 1) ?_
    rintro v s1 hE ⟨hv, hc, he⟩
    exact Spec.pure hE.inv _ ⟨.cons hv .nil, hc, he⟩
  | cons h0 hrest =>
    rename_i r0 x0 rest xs
    unfold eqTableSteps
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

theorem eqTable_spec {s : St bin320} (h : Inv S s) {pt : List V} {ρ : List BinExt320} (hp : HoldsL S s pt ρ) :
    Spec S s (eqTable pt) True (fun t s' => HoldsL S s' t (eqTabL ρ) ∧ Same s s') :=
  marked_spec _ _ _ _ (eqTableSteps_spec h hp) fun _ _ _ h => h

#assert_std_axioms sum_spec mulBy_spec addZip_spec eqTable_spec

/-- `eqFactors xs ys`: the factors `1 + x_i + y_i`. -/
theorem eqFactors_spec : ∀ {s : St bin320} (xs ys : List V) (xv yv : List BinExt320), Inv S s → HoldsL S s xs xv →
    HoldsL S s ys yv →
    Spec S s (eqFactors xs ys) True (fun fs s' => HoldsL S s' fs (List.zipWith (fun a b => 1 + a + b) xv yv) ∧ Same s s')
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

/-- `eqIndexFactors pt k`: `x_i` where bit `i` of `k` is set, `1 + x_i` where it is not. -/
theorem eqIdx_spec {s : St bin320} (h : Inv S s) {pt : List V} {ρ : List BinExt320} (hp : HoldsL S s pt ρ) (k : Nat) :
    Spec S s (eqIndexFactors pt k) True (fun fs s' => HoldsL S s' fs (facs k ρ 0) ∧ Same s s') := by
  refine idxFactors_loop k _ ?_ pt ρ 0 s h hp
  intro r i x s' h' hr
  by_cases hb : k.testBit i = true
  · simp only [hb, ↓reduceIte]; exact Spec.pure h' r ⟨hr, rfl, rfl⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact lin1_spec h' 1 hr

/-! ## Claim batches -/

/-- The value of `SegClaims.target`: Horner's rule from the last value. -/
def hornerV (β : BinExt320) (l : List BinExt320) : BinExt320 :=
  match l.reverse with
  | [] => 0
  | v :: vs => vs.foldl (fun acc v => acc * β + v) v

theorem All₂.reverse' {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) :
    All₂ R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => rw [List.reverse_cons, List.reverse_cons]; exact All₂.snoc ih h1

theorem horner_loop : ∀ {s : St bin320} (xs : List V) (xv : List BinExt320) (acc : V) (a : BinExt320) (beta : V)
    (β : BinExt320), Inv S s → HoldsL S s xs xv → Holds S s acc a → Holds S s beta β →
    Spec S s (xs.foldlM (fun acc v => do TransparentVm.add (← TransparentVm.mul acc beta) v) acc) True
      (Val S s (xv.foldl (fun acc v => acc * β + v) a))
  | s, [], _, acc, a, _, _, h, hx, ha, _ => by
    cases hx
    rw [List.foldlM_nil]
    exact Spec.pure h acc ⟨ha, rfl, rfl⟩
  | s, x :: xs, _, acc, a, beta, β, h, hx, ha, hb => by
    cases hx with
    | cons h1 hxs =>
    rename_i y ys
    rw [List.foldlM_cons]
    have hstep : Spec S s (do TransparentVm.add (← TransparentVm.mul acc beta) x) True (Val S s (a * β + y)) := by
      refine Spec.bindT (mul_spec h ha hb) ?_
      rintro m s1 hE ⟨hm, hc1, he1⟩
      refine (add_spec hE.inv hm (h1.mono hE)).conseq Iff.rfl ?_
      rintro v s2 _ ⟨hv, hc2, he2⟩
      exact ⟨hv, hc2.trans hc1, he2.trans he1⟩
    refine Spec.bindT hstep ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine (horner_loop xs ys m _ beta β hE.inv (HoldsL.mono hE hxs) hm (hb.mono hE)).conseq Iff.rfl ?_
    rintro r s2 _ ⟨hr, hc2, he2⟩
    exact ⟨hr, hc2.trans hc, he2.trans he⟩

/-- **`horner`** holds Horner's rule over the values. -/
theorem horner_spec {s : St bin320} (h : Inv S s) {xs : List V} {vs : List BinExt320} (hv : HoldsL S s xs vs)
    {beta : V} {β : BinExt320} (hb : Holds S s beta β) :
    Spec S s (horner xs beta) True (Val S s (hornerV β vs)) := by
  refine marked_spec _ _ _ _ ?_ fun _ _ _ h => h
  have hR := All₂.reverse' hv
  unfold hornerV
  generalize xs.reverse = rl at hR ⊢
  generalize vs.reverse = rv at hR ⊢
  cases hR with
  | nil => exact const_spec h 0
  | cons h1 hrest => exact horner_loop _ _ _ _ beta β h hrest h1 hb

theorem target_spec {s : St bin320} (h : Inv S s) (g : SegClaims bin320) {vs : List BinExt320} (hv : HoldsL S s g.values vs)
    {beta : V} {β : BinExt320} (hb : Holds S s beta β) :
    Spec S s (g.target beta) True (Val S s (hornerV β vs)) := horner_spec h hv hb

theorem rlc_snoc2 (β a x : BinExt320) : ∀ (p : List BinExt320),
    Dsig.Spine.rlc β (p ++ [a * β + x]) = Dsig.Spine.rlc β (p ++ [x, a])
  | [] => by
    show a * β + x + β * 0 = x + β * (a + β * 0)
    grind
  | c :: p => by
    show c + β * Dsig.Spine.rlc β (p ++ [a * β + x]) = c + β * Dsig.Spine.rlc β (p ++ [x, a])
    rw [rlc_snoc2 β a x p]

theorem horner_foldl (β : BinExt320) : ∀ (vs : List BinExt320) (a : BinExt320),
    vs.foldl (fun acc v => acc * β + v) a = Dsig.Spine.rlc β (vs.reverse ++ [a])
  | [], a => by
    show a = a + β * 0
    grind
  | x :: vs, a => by
    rw [List.foldl_cons, horner_foldl β vs, rlc_snoc2, List.reverse_cons, List.append_assoc]
    rfl

/-- **Horner's rule is `Spine.rlc`**: `Σ_i β^i v_i`. -/
theorem hornerV_eq (β : BinExt320) (l : List BinExt320) : hornerV β l = Dsig.Spine.rlc β l := by
  unfold hornerV
  rcases hl : l.reverse with _ | ⟨v, vs⟩
  · rw [List.reverse_eq_nil_iff] at hl
    subst hl; rfl
  · show List.foldl (fun acc v => acc * β + v) v vs = _
    rw [horner_foldl]
    have : l = (v :: vs).reverse := by rw [← hl, List.reverse_reverse]
    rw [this, List.reverse_cons]

/-- **`SegClaims.weightEval`** holds `Σ_i β^i L_i` over the weights' values. -/
theorem weightEval_spec {s : St bin320} (g : SegClaims bin320) {beta : V} {β : BinExt320} (hb : Holds S s beta β)
    {x : List V} {lv : List BinExt320}
    (hw : Spec S s (g.weights x) True (fun ls s' => HoldsL S s' ls lv ∧ Same s s')) :
    Spec S s (g.weightEval beta x) True (Val S s (Dsig.Spine.rlc β lv)) := by
  have steps : Spec S s (do horner (← g.weights x) beta) True (Val S s (Dsig.Spine.rlc β lv)) := by
    refine Spec.bindT hw ?_
    rintro ls s1 hE ⟨hls, hc, he⟩
    rw [← hornerV_eq]
    exact (horner_spec hE.inv hls (hb.mono hE)).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans hc, hq.2.2.trans he⟩
  unfold SegClaims.weightEval
  dsimp only
  split
  · exact steps
  · exact marked_spec _ _ _ _ steps fun _ _ _ h => h

#assert_std_axioms eqFactors_spec eqIdx_spec target_spec hornerV_eq weightEval_spec

/-- The field constants of the low `k` bits of `v`. -/
def bitsV (v k : Nat) : List BinExt320 := (List.range k).map fun i => if v.testBit i then 1 else 0

theorem bitsPoint_spec {s : St bin320} (h : Inv S s) (v k : Nat) :
    Spec S s (bitsPoint v k) True (fun ps s' => HoldsL S s' ps (bitsV v k) ∧ Same s s') := by
  unfold bitsPoint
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

theorem lift_spec {s : St bin320} (h : Inv S s) (bitVars : Nat) (sg : Seg) {pt : List V} {ptv : List BinExt320}
    (hp : HoldsL S s pt ptv) :
    Spec S s (lift bitVars sg pt) True
      (fun out s' => HoldsL S s' out (ptv ++ bitsV sg.sel (bitVars - sg.vars)) ∧ Same s s') := by
  show Spec S s (bitsPoint sg.sel (bitVars - sg.vars) >>= fun b => pure (pt ++ b)) _ _
  refine Spec.bindT (bitsPoint_spec h _ _) ?_
  rintro b s1 hE ⟨hb, hc, he⟩
  exact Spec.pure hE.inv _ ⟨All₂.append (HoldsL.mono hE hp) hb, hc, he⟩

/-- The point of a batch's claim: the free point with the shared block spliced in at `lo`. -/
def pointV (lo : Nat) (sh xs : List BinExt320) : List BinExt320 := xs.take lo ++ sh ++ xs.drop lo

/-- **A claim batch** (`PointerLinkCo::verify_batch_in`), from a position after an absorb with `a`
absorbed words and `b` drawn-from calls: `β` is drawn at word `17 b`, the `fv` degree-two rounds
read their messages from word `a` and their challenges from the calls after it, the value is
read after them, and the check is `reduced + value · Σ_i β^i W_i(x) = 0`. It returns the lifted
point and the value. -/
theorem verifyBatch_spec {s : St bin320} (h : Inv S s) (bitVars : Nat) (g : SegClaims bin320)
    {vs sh : List BinExt320} (hv : HoldsL S s g.values vs) (hsh : HoldsL S s g.shared sh)
    (hq : s.cur.squeezing = false) (W : List BinExt320 → List BinExt320)
    (hw : ∀ (x : List V) (xv : List BinExt320) (s' : St bin320) (c : Prop), Ext S s s' c → HoldsL S s' x xv →
      xv.length = g.freeVars → Spec S s' (g.weights x) True (fun ls s'' => HoldsL S s'' ls (W xv) ∧ Same s' s'')) :
    Spec S s (verifyBatch bitVars g)
      (rndClaim S s.cur.apos (s.cur.sblocks + 1) 2 (Dsig.Spine.rlc (extAt (F := bin320) S 1 (17 * s.cur.sblocks)) vs) g.freeVars +
        extAt (F := bin320) S 0 (s.cur.apos + 10 * g.freeVars) *
          Dsig.Spine.rlc (extAt (F := bin320) S 1 (17 * s.cur.sblocks))
            (W ((List.range g.freeVars).map (roundCh S (s.cur.sblocks + 1)))) = 0)
      (fun r s' => HoldsL S s' r.1 (pointV g.lo sh ((List.range g.freeVars).map (roundCh S (s.cur.sblocks + 1))) ++
          bitsV g.seg.sel (bitVars - g.seg.vars)) ∧
        Holds S s' r.2 (extAt (F := bin320) S 0 (s.cur.apos + 10 * g.freeVars)) ∧
        s'.cur.apos = s.cur.apos + 10 * g.freeVars + 5 ∧ s'.cur.sblocks = s.cur.sblocks + 1 + g.freeVars ∧
        s'.cur.squeezing = false ∧ s'.epos = s.epos) := by
  unfold verifyBatch
  refine Spec.bindT (challenge_at h hq) ?_
  rintro beta s1 hE1 ⟨hbeta, ha1, hb1, -, he1⟩
  refine Spec.bindT (target_spec hE1.inv g (HoldsL.mono hE1 hv) hbeta) ?_
  rintro tg s2 hE2 ⟨htg, hc2, he2⟩
  refine Spec.bindT (verifyRounds_spec hE2.inv htg g.freeVars 2 (by decide)) ?_
  rintro ⟨x, reduced⟩ s3 hE3 ⟨hx, hred, ha3, hb3, -, -, he3⟩
  dsimp only at hx hred ⊢
  simp only [hc2, ha1, hb1] at ha3 hb3 hred hx
  have ha3' : s3.cur.apos = s.cur.apos + 10 * g.freeVars := by rw [ha3]
  refine Spec.bindT (recv1_at hE3.inv) ?_
  rintro value s4 hE4 ⟨hval, ha4, hb4, hq4, he4⟩
  have hE14 := (hE2.trans hE3).trans hE4
  refine Spec.bindT (weightEval_spec g ((hbeta.mono hE2).mono hE3 |>.mono hE4)
    (hw x _ s4 _ ((hE1.trans hE2).trans hE3 |>.trans hE4) (HoldsL.mono hE4 hx) (by simp))) ?_
  rintro we s5 hE5 ⟨hwe, hc5, he5⟩
  refine Spec.bindT (mul_spec hE5.inv (hval.mono hE5) hwe) ?_
  rintro m s6 hE6 ⟨hm, hc6, he6⟩
  refine Spec.bindT (add_spec hE6.inv (((hred.mono hE4).mono hE5).mono hE6) hm) ?_
  rintro z s7 hE7 ⟨hz, hc7, he7⟩
  rw [hornerV_eq, ha3'] at hz
  refine Spec.bind_T (assertZero_spec hE7.inv hz) ?_
  rintro _ s8 hE8 ⟨hc8, he8⟩
  have hsh8 : HoldsL S s8 g.shared sh :=
    HoldsL.mono hE8 (HoldsL.mono hE7 (HoldsL.mono hE6 (HoldsL.mono hE5 (HoldsL.mono hE4
      (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hsh)))))))
  have hx8 : HoldsL S s8 x ((List.range g.freeVars).map (roundCh S (s.cur.sblocks + 1))) :=
    HoldsL.mono hE8 (HoldsL.mono hE7 (HoldsL.mono hE6 (HoldsL.mono hE5 (HoldsL.mono hE4 hx))))
  refine Spec.bindT (lift_spec hE8.inv bitVars g.seg
    (All₂.append (All₂.append (All₂.takeN g.lo hx8) hsh8) (All₂.dropN g.lo hx8))) ?_
  rintro pt s9 hE9 ⟨hpt, hc9, he9⟩
  refine Spec.pure hE9.inv _ ⟨hpt, by rw [← ha3']; exact (((((hval.mono hE5).mono hE6).mono hE7).mono hE8).mono hE9),
    ?_, ?_, ?_, ?_⟩
  · rw [hc9, hc8, hc7, hc6, hc5, ha4, ha3']
  · rw [hc9, hc8, hc7, hc6, hc5, hb4, hb3]
  · rw [hc9, hc8, hc7, hc6, hc5]; exact hq4
  · rw [he9, he8, he7, he6, he5, he4, he3, he2, he1]

#assert_std_axioms bitsPoint_spec lift_spec verifyBatch_spec

/-! ## The row side -/

/-- `mapM` of a computation that checks nothing and keeps the positions, for the list's members. -/
theorem mapM_mem {β γ : Type} (f : β → VM bin320 γ) (R : γ → β → St bin320 → Prop) (P : St bin320 → Prop)
    (hR : ∀ g b s s' c, Ext S s s' c → R g b s → R g b s') (hP : ∀ s s' c, Ext S s s' c → P s → P s') :
    ∀ (l : List β), (∀ b ∈ l, ∀ s, Inv S s → P s → Spec S s (f b) True (fun g s' => R g b s' ∧ Same s s')) →
      ∀ (s : St bin320), Inv S s → P s →
      Spec S s (l.mapM f) True (fun gs s' => All₂ (fun g b => R g b s') gs l ∧ Same s s')
  | [], _, s, h, _ => by
    rw [List.mapM_nil]; exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | b :: l, hf, s, h, hp => by
    rw [List.mapM_cons]
    refine Spec.bindT (hf b (List.mem_cons_self ..) s h hp) ?_
    rintro g s1 hE ⟨hg, hc, he⟩
    refine Spec.bindT (mapM_mem f R P hR hP l (fun b' hb' => hf b' (List.mem_cons_of_mem _ hb')) s1 hE.inv
      (hP _ _ _ hE hp)) ?_
    rintro gs s2 hE2 ⟨hgs, hc2, he2⟩
    exact Spec.pure hE2.inv (g :: gs) ⟨.cons (hR _ _ _ _ _ hE2 hg) hgs, hc2.trans hc, he2.trans he⟩

/-- `mapM` of a register map whose value is a function of its argument's. -/
theorem mapV_spec (f : V → VM bin320 V) (F : BinExt320 → BinExt320)
    (hf : ∀ (v : V) (x : BinExt320) (s : St bin320), Inv S s → Holds S s v x → Spec S s (f v) True (Val S s (F x))) :
    ∀ {s : St bin320} (vs : List V) (xv : List BinExt320), Inv S s → HoldsL S s vs xv →
      Spec S s (vs.mapM f) True (fun out s' => HoldsL S s' out (xv.map F) ∧ Same s s')
  | s, [], _, h, hx => by
    cases hx
    rw [List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | s, v :: vs, _, h, hx => by
    cases hx with
    | cons h1 hvs =>
    rw [List.mapM_cons]
    refine Spec.bindT (hf v _ s h h1) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine Spec.bindT (mapV_spec f F hf vs _ hE.inv (HoldsL.mono hE hvs)) ?_
    rintro ms s2 hE2 ⟨hms, hc2, he2⟩
    exact Spec.pure hE2.inv (m :: ms) ⟨.cons (hm.mono hE2) hms, hc2.trans hc, he2.trans he⟩

theorem All₂.map_of {β : Type} {gs : List V} {l : List β} {F : β → BinExt320}
    {S' : Streams} {s : St bin320} (h : All₂ (fun g b => Holds S' s g (F b)) gs l) : HoldsL S' s gs (l.map F) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem HoldsL.getD {s : St bin320} {vs : List V} {xs : List BinExt320} (h : HoldsL S s vs xs) (i : Nat)
    (hi : i < vs.length) : Holds S s (vs.getD i 0) (xs.getD i 0) := All₂.getD h 0 0 i hi

/-- The slice of chunk `i` of the index point. -/
def sliceV (L : Link) (rv : List BinExt320) (wi i : Nat) : List BinExt320 := (rv.drop (L.chunkShift i)).take wi

/-- **`chunkPis`**: per chunk, `Π_h x_h (1 + x_h)` over its slice of the index point. -/
theorem chunkPis_spec {s : St bin320} (h : Inv S s) (L : Link) {r : List V} {rv : List BinExt320} (hr : HoldsL S s r rv) :
    Spec S s (chunkPis L r) True (fun out s' =>
      HoldsL S s' out (L.widths.zipIdx.map fun q => prodL ((sliceV L rv q.1 q.2).map fun x => x * (1 + x))) ∧
      Same s s') := by
  unfold chunkPis
  refine (mapM_all _ (fun g (b : Nat × Nat) s' => Holds S s' g (prodL ((sliceV L rv b.1 b.2).map fun x => x * (1 + x))))
    (fun s' => HoldsL S s' r rv) (fun _ _ _ _ _ hE hg => Holds.mono hE hg)
    (fun _ _ _ hE hp => HoldsL.mono hE hp) ?_
    L.widths.zipIdx s h hr).conseq Iff.rfl ?_
  · rintro ⟨wi, i⟩ s1 h1 hr1
    dsimp only
    refine Spec.bindT (mapV_spec _ (fun x => x * (1 + x)) ?_ _ _ h1
      (All₂.takeN wi (All₂.dropN (L.chunkShift i) hr1))) ?_
    · intro v x s2 h2 hv
      refine Spec.bindT (lin1_spec h2 1 hv) ?_
      rintro l s3 hE3 ⟨hl, hc3, he3⟩
      refine (mul_spec hE3.inv (hv.mono hE3) hl).conseq Iff.rfl ?_
      rintro m s4 _ ⟨hm, hc4, he4⟩
      exact ⟨hm, hc4.trans hc3, he4.trans he3⟩
    · rintro fs s2 hE2 ⟨hfs, hc2, he2⟩
      refine (prod_spec hE2.inv hfs).conseq Iff.rfl ?_
      rintro v s3 _ ⟨hv, hc3, he3⟩
      exact ⟨hv, hc3.trans hc2, he3.trans he2⟩
  · rintro out s' _ ⟨hout, hc, he⟩
    exact ⟨All₂.map_of hout, hc, he⟩

theorem lin3_spec {s : St bin320} (h : Inv S s) {u v w : V} {x y z : BinExt320} (hu : Holds S s u x)
    (hv : Holds S s v y) (hw : Holds S s w z) :
    Spec S s (TransparentVm.lin 0 [(u, 1), (v, 1), (w, 1)]) True (Val S s (x + y + z)) := by
  refine (lin_spec' h 0 (.cons hu (.cons hv (.cons hw .nil)))).conseq Iff.rfl fun _ _ _ hq => ?_
  have e : ([(u, (1 : BinExt320)), (v, 1), (w, 1)].zip [x, y, z]).foldl (fun acc p => acc + p.1.2 * p.2) 0 =
      x + y + z := by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]; grind
  rw [e] at hq; exact hq

/-- **`rowTarget`**: `access + rv λ₂ + (λ live) Σ_i α_i π_i` with `live` the sum of the first
`P` entries of the `eq` table of the row point's port variables. -/
theorem rowTarget_spec {s : St bin320} (h : Inv S s) (hs : Host) {tau alpha pis : List V}
    {τv αv πv : List BinExt320} (htau : HoldsL S s tau τv) (hal : HoldsL S s alpha αv) (hpi : HoldsL S s pis πv)
    {lam lam2 access rv : V} {l l2 ac r : BinExt320} (hl : Holds S s lam l) (hl2 : Holds S s lam2 l2)
    (hac : Holds S s access ac) (hrv : Holds S s rv r) :
    Spec S s (rowTarget hs tau alpha pis lam lam2 access rv) True
      (Val S s (ac + r * l2 + l * sumL ((eqTabL (τv.take hs.portVars)).take hs.ports.length) * wsum αv πv)) := by
  unfold rowTarget
  refine Spec.bindT (eqTable_spec h (All₂.takeN hs.portVars htau)) ?_
  rintro T s1 hE1 ⟨hT, hc1, he1⟩
  refine Spec.bindT (sum_spec hE1.inv (All₂.takeN hs.ports.length hT)) ?_
  rintro live s2 hE2 ⟨hlive, hc2, he2⟩
  have hE12 := hE1.trans hE2
  refine Spec.bindT (ldot_spec hE2.inv (HoldsL.mono hE12 hal) (HoldsL.mono hE12 hpi)) ?_
  rintro oh s3 hE3 ⟨hoh, hc3, he3⟩
  have hE13 := hE12.trans hE3
  refine Spec.bindT (mul_spec hE3.inv (hrv.mono hE13) (hl2.mono hE13)) ?_
  rintro m1 s4 hE4 ⟨hm1, hc4, he4⟩
  refine Spec.bindT (mul_spec hE4.inv ((hl.mono hE13).mono hE4) ((hlive.mono hE3).mono hE4)) ?_
  rintro m2 s5 hE5 ⟨hm2, hc5, he5⟩
  refine Spec.bindT (mul_spec hE5.inv hm2 (((hoh.mono hE4).mono hE5))) ?_
  rintro m3 s6 hE6 ⟨hm3, hc6, he6⟩
  have hE46 := hE4.trans (hE5.trans hE6)
  refine (lin3_spec hE6.inv ((hac.mono hE13).mono hE46) ((hm1.mono hE5).mono hE6) hm3).conseq Iff.rfl ?_
  rintro v s7 _ ⟨hv, hc7, he7⟩
  exact ⟨hv, by rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1], by rw [he7, he6, he5, he4, he3, he2, he1]⟩

/-- **`rowSummand`**: `(en (Π chunk + val λ₂)) μ + (Σ_i chunk_i mirror_i α_i) λ`, `val` the second of the row's
values: the coordinates combined by the powers of `γ`. -/
theorem rowSummand_spec {s : St bin320} (h : Inv S s) (L : Link) {mu lam lam2 : V} {μ l l2 : BinExt320} (hmu : Holds S s mu μ)
    (hl : Holds S s lam l) (hl2 : Holds S s lam2 l2) {alpha v : List V} {αv vv : List BinExt320}
    (hal : HoldsL S s alpha αv) (hv : HoldsL S s v vv) (hv1 : 1 < v.length) :
    Spec S s (rowSummand L mu alpha lam lam2 v) True
      (Val S s (vv.getD 0 0 * (prodL ((vv.drop 2).take L.widths.length) + vv.getD 1 0 * l2) * μ +
        wsum (List.zipWith (· * ·) ((vv.drop 2).take L.widths.length)
          (vv.drop (2 + L.widths.length))) αv * l)) := by
  unfold rowSummand
  dsimp only
  refine Spec.bindT (mulZip_spec _ _ _ _ h (All₂.takeN L.widths.length (All₂.dropN 2 hv))
    (All₂.dropN (2 + L.widths.length) hv)) ?_
  rintro pr s2 hE2 ⟨hpr, hc2, he2⟩
  refine Spec.bindT (ldot_spec hE2.inv hpr (HoldsL.mono hE2 hal)) ?_
  rintro oh s3 hE3 ⟨hoh, hc3, he3⟩
  have hE13 := hE2.trans hE3
  have hv3 := HoldsL.mono hE13 hv
  refine Spec.bindT (prod_spec hE3.inv (All₂.takeN L.widths.length (All₂.dropN 2 hv3))) ?_
  rintro pp s4 hE4 ⟨hpp, hc4, he4⟩
  refine Spec.bindT (mul_spec hE4.inv ((HoldsL.getD hv3 1 hv1).mono hE4) ((hl2.mono hE13).mono hE4)) ?_
  rintro m1 s5 hE5 ⟨hm1, hc5, he5⟩
  refine Spec.bindT (add_spec hE5.inv (hpp.mono hE5) hm1) ?_
  rintro inner s6 hE6 ⟨hinner, hc6, he6⟩
  have hE46 := (hE4.trans hE5).trans hE6
  refine Spec.bindT (mul_spec hE6.inv ((HoldsL.getD hv3 0 (by omega)).mono hE46) hinner) ?_
  rintro m2 s7 hE7 ⟨hm2, hc7, he7⟩
  have hE17 := (hE13.trans hE46).trans hE7
  refine Spec.bindT (mul_spec hE7.inv hm2 (hmu.mono hE17)) ?_
  rintro m3 s8 hE8 ⟨hm3, hc8, he8⟩
  have hE48 := (hE46.trans hE7).trans hE8
  refine Spec.bindT (mul_spec hE8.inv (hoh.mono hE48) (((hl.mono hE17).mono hE8))) ?_
  rintro m4 s9 hE9 ⟨hm4, hc9, he9⟩
  refine (add_spec hE9.inv (hm3.mono hE9) hm4).conseq Iff.rfl ?_
  rintro r s10 _ ⟨hr, hc10, he10⟩
  exact ⟨hr, by rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2],
    by rw [he10, he9, he8, he7, he6, he5, he4, he3, he2]⟩

#assert_std_axioms mapV_spec chunkPis_spec rowTarget_spec rowSummand_spec

/-! ## The verifier's pieces at one part and one host -/

/-- The value of `power`: `x` times itself `n - 1` times, `x^n` for `n` at least one. -/
def powV (x : BinExt320) (n : Nat) : BinExt320 := (List.range (n - 1)).foldl (fun acc _ => acc * x) x

theorem power_loop : ∀ {s : St bin320} (l : List Nat) (acc x : V) (a xv : BinExt320), Inv S s → Holds S s acc a →
    Holds S s x xv →
    Spec S s (l.foldlM (fun acc _ => TransparentVm.mul acc x) acc) True (Val S s (l.foldl (fun acc _ => acc * xv) a))
  | s, [], acc, _, _, _, h, ha, _ => by
    rw [List.foldlM_nil]
    exact Spec.pure h acc ⟨ha, rfl, rfl⟩
  | s, _ :: l, acc, x, a, xv, h, ha, hx => by
    rw [List.foldlM_cons]
    refine Spec.bindT (mul_spec h ha hx) ?_
    rintro m s1 hE ⟨hm, hc, he⟩
    refine (power_loop l m x _ xv hE.inv hm (hx.mono hE)).conseq Iff.rfl ?_
    rintro r s2 _ ⟨hr, hc2, he2⟩
    exact ⟨hr, hc2.trans hc, he2.trans he⟩

/-- **`power`** holds `powV`. -/
theorem power_spec {s : St bin320} (h : Inv S s) {x : V} {xv : BinExt320} (hx : Holds S s x xv) (n : Nat) :
    Spec S s (power x n) True (Val S s (powV xv n)) := power_loop _ x x xv xv h hx hx

/-- **`entryEval`** for one part placed at entry `0` of an indexed target: the part's selector
`Π (1 + r_i)` over the index point above its entries times the part's value, plus `γ^C` times the
index point against the `eq` table of `τ_b`. -/
theorem entryEval_spec {s : St bin320} (h : Inv S s) (L : Link) (p : Part) (hp : L.parts = [p])
    (hpl : L.placement.2 = [0]) (hix : L.indexed = true) (c : Coins) {γ t : BinExt320} {τv rv : List BinExt320}
    (hg : Holds S s c.gamma γ) (htau : HoldsL S s c.tauB τv)
    {tVals r : List V} (ht : Holds S s (tVals.getD 0 0) t) (hr : HoldsL S s r rv) :
    Spec S s (entryEval L c tVals r) True
      (Val S s (sumL [prodL (t :: facs 0 (rv.drop p.entryVars) 0),
        powV γ L.ncols * wsum (eqTabL τv) rv])) := by
  unfold entryEval
  simp only [hp, hpl, hix, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil,
    List.forIn_cons, List.forIn_nil, Nat.zero_shiftRight, bind_assoc, pure_bind,
    ite_true, List.nil_append]
  refine Spec.bindT (eqIdx_spec h (All₂.dropN p.entryVars hr) 0) ?_
  rintro sel s1 hE1 ⟨hsel, hc1, he1⟩
  refine Spec.bindT (prod_spec hE1.inv (.cons (ht.mono hE1) hsel)) ?_
  rintro t1 s3 hE3 ⟨ht1, hc3, he3⟩
  have hE13 := hE1.trans hE3
  refine Spec.bindT (eqTable_spec hE3.inv (HoldsL.mono hE13 htau)) ?_
  rintro eqB s4 hE4 ⟨heqB, hc4, he4⟩
  refine Spec.bindT (power_spec hE4.inv ((hg.mono hE13).mono hE4) L.ncols) ?_
  rintro pw s5 hE5 ⟨hpw, hc5, he5⟩
  refine Spec.bindT (ldot_spec hE5.inv (HoldsL.mono hE5 heqB)
    (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE13 hr)))) ?_
  rintro dI s6 hE6 ⟨hdI, hc6, he6⟩
  refine Spec.bindT (mul_spec hE6.inv (hpw.mono hE6) hdI) ?_
  rintro t2 s7 hE7 ⟨ht2, hc7, he7⟩
  refine (sum_spec hE7.inv (.cons ((((ht1.mono hE4).mono hE5).mono hE6).mono hE7) (.cons ht2 .nil))).conseq Iff.rfl ?_
  rintro v s8 _ ⟨hv, hc8, he8⟩
  exact ⟨hv, by rw [hc8, hc7, hc6, hc5, hc4, hc3, hc1], by rw [he8, he7, he6, he5, he4, he3, he1]⟩

#assert_std_axioms power_spec entryEval_spec

/-- The weight of the target part's one claim (`targetClaims`). -/
def tWeights (c : Coins) (p : Part) (x : List V) : VM bin320 (List V) := do return [← columnsWeight c p x]

theorem targetClaims_one (L : Link) (p : Part) (hp : L.parts = [p]) (c : Coins) (r tVals : List V) :
    targetClaims L c r tVals =
      [{ seg := p.seg, lo := p.slotVars, shared := r.take p.entryVars, values := [tVals.getD 0 0],
         weights := tWeights c p }] := by
  unfold targetClaims; rw [hp]
  rfl

/-- The weights of the host segment's two claims (`rowClaims`): the `Gather` of the ports' `en` words, and that of their
coordinates' words combined by the powers of `γ`. -/
def hWeights (c : Coins) (h : Host) (eqPi : List V) (x : List V) : VM bin320 (List V) := do
  return [← portsWeight c true (h.ports.map fun p => [p.enWord]) eqPi x, ← portsWeight c false (h.ports.map Port.coordWords) eqPi x]

/-- The weights of the pointer segment's claims (`rowClaims`): per chunk its two forms. -/
def pWeights (L : Link) (r : List V) (x : List V) : VM bin320 (List V) := do
  let mut out := []
  for (wi, i) in L.widths.zipIdx do
    let ri := (r.drop (L.chunkShift i)).take wi
    let tail ← eqIndexFactors (x.drop wi) (L.chunkOffset i >>> wi)
    let tail ← if tail.isEmpty then pure [] else do pure [← prod tail]
    let direct ← prod ((← eqFactors ri (x.take wi)) ++ tail)
    let mirrored ← prod ((← (ri.zip (x.take wi)).mapM fun (a, b) => add a b) ++ tail)
    out := out ++ [direct, mirrored]
  return out

/-! ### `eq` tables and factors as values -/

theorem facs_append (k : Nat) : ∀ (xs ys : List BinExt320) (j : Nat),
    facs k (xs ++ ys) j = facs k xs j ++ facs k ys (j + xs.length)
  | [], ys, j => by simp [facs]
  | x :: xs, ys, j => by
    show _ :: facs k (xs ++ ys) (j + 1) = _ :: _
    rw [facs_append k xs ys (j + 1), List.length_cons, show j + 1 + xs.length = j + (xs.length + 1) by omega]
    rfl

theorem facs_congr {a b : Nat} : ∀ (xs : List BinExt320) (j : Nat),
    (∀ i, i < xs.length → a.testBit (j + i) = b.testBit (j + i)) → facs a xs j = facs b xs j
  | [], _, _ => rfl
  | x :: xs, j, h => by
    have h0 : a.testBit j = b.testBit j := by simpa using h 0 (by rw [List.length_cons]; omega)
    have ih := facs_congr (a := a) (b := b) xs (j + 1) fun i hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by rw [List.length_cons]; omega)
    show (if a.testBit j then x else 1 + x) :: facs a xs (j + 1) = (if b.testBit j then x else 1 + x) :: facs b xs (j + 1)
    rw [h0, ih]

theorem facs_length (k : Nat) : ∀ (xs : List BinExt320) (j : Nat), (facs k xs j).length = xs.length
  | [], _ => rfl
  | _ :: xs, j => by simp [facs, facs_length k xs (j + 1)]

theorem prodL_append (xs ys : List BinExt320) : prodL (xs ++ ys) = prodL xs * prodL ys := by
  induction xs with
  | nil => show prodL ys = 1 * prodL ys; grind
  | cons x xs ih => show x * prodL (xs ++ ys) = x * prodL xs * prodL ys; rw [ih]; grind

theorem tabStep_length (T : List BinExt320) (r : BinExt320) : (tabStep T r).length = 2 * T.length := by
  simp [tabStep]; omega

/-- **`eqTable`'s entry `x`** is `Π_i (τ_i if bit i of x, else 1 + τ_i)`. -/
theorem eqTabL_getD : ∀ (τ : List BinExt320), (eqTabL τ).length = 2 ^ τ.length ∧
    ∀ x, x < 2 ^ τ.length → (eqTabL τ).getD x 0 = prodL (facs x τ 0) := by
  intro τ0
  suffices H : ∀ ρ : List BinExt320, (eqTabL ρ.reverse).length = 2 ^ ρ.reverse.length ∧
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

/-! ### The claims' weights -/

/-- Column `base`'s word in the target segment above the entry block: its word in the slot, then
its bits above the entries. -/
def tWord (p : Part) (base : Nat) : Nat :=
  base % 2 ^ p.slotVars / 64 + base / 2 ^ (p.slotVars + p.entryVars) * 2 ^ (p.slotVars - 6)

/-- **The target part's columns** at a free point `x`: per column, `Π_i (1 + τ_b,i + x_i)` over the
low six variables times the factors of the column's word over the rest. -/
theorem columnPoints_spec {s : St bin320} (h : Inv S s) (c : Coins) (p : Part) {τv : List BinExt320}
    (htau : HoldsL S s c.tauB τv) {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv) :
    Spec S s (columnPoints c p x) True (fun out s' => HoldsL S s' out (p.columns.map fun base =>
      prodL (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6) ++ facs (tWord p base) (xv.drop 6) 0)) ∧
      Same s s') := by
  unfold columnPoints
  refine Spec.bindT (eqFactors_spec _ _ _ _ h htau (All₂.takeN 6 hx)) ?_
  rintro low s1 hE1 ⟨hlow, hc1, he1⟩
  unfold columnWeights
  rw [List.mapM_map]
  refine (marked_spec _ _ _ _ (mapM_all _ (fun g (b : Nat) s' => Holds S s' g
      (prodL (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6) ++ facs (tWord p b) (xv.drop 6) 0)))
    (fun s' => HoldsL S s' low (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) ∧ HoldsL S s' x xv)
    (fun _ _ _ _ _ hE hg => Holds.mono hE hg) (fun _ _ _ hE hp => ⟨HoldsL.mono hE hp.1, HoldsL.mono hE hp.2⟩) ?_
    p.columns s1 hE1.inv ⟨hlow, HoldsL.mono hE1 hx⟩) fun _ _ _ h => h).conseq Iff.rfl ?_
  · rintro base s2 h2 ⟨hl2, hx2⟩
    refine Spec.bindT (eqIdx_spec h2 (All₂.dropN 6 hx2) _) ?_
    rintro fs s3 hE3 ⟨hfs, hc3, he3⟩
    refine (prod_spec hE3.inv (All₂.append (HoldsL.mono hE3 hl2) hfs)).conseq Iff.rfl ?_
    rintro v s4 _ ⟨hv, hc4, he4⟩
    exact ⟨hv, hc4.trans hc3, he4.trans he3⟩
  · rintro out s' _ ⟨hout, hc, he⟩
    exact ⟨All₂.map_of hout, hc.trans hc1, he.trans he1⟩

/-- **The target part's weight** at a free point `x`: its columns' weights (`columnPoints_spec`) by the powers of `γ`. -/
theorem columnsWeight_spec {s : St bin320} (h : Inv S s) (c : Coins) (p : Part) {τv : List BinExt320}
    (htau : HoldsL S s c.tauB τv) {γ : BinExt320} (hg : Holds S s c.gamma γ) {x : List V} {xv : List BinExt320}
    (hx : HoldsL S s x xv) :
    Spec S s (columnsWeight c p x) True (Val S s (Dsig.Spine.rlc γ (p.columns.map fun base =>
      prodL (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6) ++ facs (tWord p base) (xv.drop 6) 0)))) := by
  unfold columnsWeight
  refine marked_spec _ _ _ _ ?_ fun _ _ _ h => h
  refine Spec.bindT (columnPoints_spec h c p htau hx) ?_
  rintro ls s1 hE ⟨hls, hc, he⟩
  rw [← hornerV_eq]
  exact (horner_spec hE.inv hls (hg.mono hE)).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans hc, hq.2.2.trans he⟩

/-- **The weight of the target part's one claim.** -/
theorem tWeights_spec {s : St bin320} (h : Inv S s) (c : Coins) (p : Part) {τv : List BinExt320}
    (htau : HoldsL S s c.tauB τv) {γ : BinExt320} (hg : Holds S s c.gamma γ) {x : List V} {xv : List BinExt320}
    (hx : HoldsL S s x xv) :
    Spec S s (tWeights c p x) True (fun out s' => HoldsL S s' out [Dsig.Spine.rlc γ (p.columns.map fun base =>
      prodL (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6) ++ facs (tWord p base) (xv.drop 6) 0))] ∧ Same s s') := by
  refine Spec.bindT (columnsWeight_spec h c p htau hg hx) ?_
  rintro v s1 hE ⟨hv, hc, he⟩
  exact Spec.pure hE.inv _ ⟨.cons hv .nil, hc, he⟩

/-- A lookup in a list of words with registers, each holding the value of its word. -/
theorem lookup_holds {s : St bin320} (F : Nat → BinExt320) : ∀ (we : List (Nat × V)), (∀ q ∈ we, Holds S s q.2 (F q.1)) →
    ∀ w, w ∈ we.map Prod.fst → Holds S s ((we.lookup w).getD 0) (F w)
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
      exact lookup_holds F we (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) w
        (by simp only [List.map_cons, List.mem_cons] at hw; rcases hw with h' | h'
            · exact absurd h' e
            · exact h')

#assert_std_axioms eqTabL_getD columnPoints_spec columnsWeight_spec tWeights_spec lookup_holds

theorem All₂.of_map {α β : Type} {R : α → β → Prop} (f : β → α) : ∀ (l : List β), (∀ b ∈ l, R (f b) b) →
    All₂ R (l.map f) l
  | [], _ => .nil
  | b :: l, h => .cons (h b (List.mem_cons_self ..)) (All₂.of_map f l fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- The value of row column `col`'s `Gather` weight at `x`: the ports' `eq` weights `πv` against the
`eq` factors of each port's word over `x_≥6`, times the low factor (`x_<6` against `0` for `en`,
against `τ_b` for a coordinate). -/
def gatherV (τv πv xv : List BinExt320) (words : List (List Nat)) (col : Nat) : BinExt320 :=
  prodL (wsum πv (words.map fun ws => prodL (facs (ws.getD col 0) (xv.drop 6) 0)) ::
    (if col == 0 then facs 0 (xv.take 6) 0 else List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)))

/-- The ports' sum of column `col`: the ports' weights `πv` against the `eq` factors of each port's word of the column
over `hv`. -/
def colV (πv hv : List BinExt320) (words : List (List Nat)) (col : Nat) : BinExt320 :=
  wsum πv (words.map fun ws => prodL (facs (ws.getD col 0) hv 0))

/-- The ports' sums per column: `eqPi` against the `eq` products of each port's word of the column, read from a list
of the words with their registers. -/
theorem portCols_spec {s : St bin320} (h : Inv S s) (n : Nat) (words : List (List Nat)) {eqPi : List V}
    {πv : List BinExt320} (hpi : HoldsL S s eqPi πv) {hv : List BinExt320} (hlen : ∀ ws ∈ words, n ≤ ws.length)
    (we : List (Nat × V)) (hwe : ∀ q ∈ we, Holds S s q.2 (prodL (facs q.1 hv 0)))
    (hmem : ∀ w ∈ words.flatten, w ∈ we.map Prod.fst) :
    Spec S s ((List.range n).mapM fun col =>
        TransparentLinks.dot eqPi (words.map fun ws => (we.lookup (ws.getD col 0)).getD 0)) True
      (fun out s' => HoldsL S s' out ((List.range n).map (colV πv hv words)) ∧ Same s s') := by
  refine (mapM_mem _ (fun g (col : Nat) s' => Holds S s' g (colV πv hv words col))
    (fun s' => HoldsL S s' eqPi πv ∧ ∀ q ∈ we, Holds S s' q.2 (prodL (facs q.1 hv 0)))
    (fun _ _ _ _ _ hE hg => Holds.mono hE hg)
    (fun _ _ _ hE hp => ⟨HoldsL.mono hE hp.1, fun q hq => (hp.2 q hq).mono hE⟩)
    (List.range n) ?_ s h ⟨hpi, hwe⟩).conseq Iff.rfl ?_
  · rintro col hcolr s3 h3 ⟨hpi3, hwe3⟩
    unfold colV
    refine (ldot_spec h3 hpi3 (All₂.map_of (F := fun ws => prodL (facs (ws.getD col 0) hv 0))
      (All₂.of_map _ words fun ws hws => ?_))).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩
    refine lookup_holds (fun w => prodL (facs w hv 0)) we hwe3 _ (hmem _ ?_)
    have hcol : col < ws.length := by have := hlen ws hws; have := List.mem_range.mp hcolr; omega
    rw [List.mem_flatten]
    exact ⟨ws, hws, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcol]; exact List.getElem_mem hcol⟩
  · rintro out s' _ ⟨hout, hc, he⟩
    exact ⟨All₂.map_of hout, hc, he⟩

theorem All₂.pairs_holds {β : Type} {F : β → BinExt320} {s : St bin320} :
    ∀ {gs : List (β × V)} {l : List β}, All₂ (fun g w => g.1 = w ∧ Holds S s g.2 (F w)) gs l →
      ∀ q ∈ gs, Holds S s q.2 (F q.1)
  | _, _, .nil, _, hq => by simp at hq
  | _, _, .cons h1 ht, q, hq => by
    rcases List.mem_cons.mp hq with e | e
    · subst e; rw [h1.1]; exact h1.2
    · exact All₂.pairs_holds ht q e

theorem All₂.mem_fst {β γ : Type} {P : β × γ → β → Prop} :
    ∀ {gs : List (β × γ)} {l : List β}, All₂ (fun g w => g.1 = w ∧ P g w) gs l → ∀ w ∈ l, w ∈ gs.map Prod.fst
  | _, _, .nil, _, hw => by simp at hw
  | _, _, .cons h1 ht, w, hw => by
    rcases List.mem_cons.mp hw with e | e
    · subst e; exact List.mem_cons.mpr (Or.inl h1.1.symm)
    · exact List.mem_cons_of_mem _ (All₂.mem_fst ht w e)

/-- **`portColumns`**: per column `col < n`, the ports' weights `πv` against the `eq` factors of each port's word of the
column over `high`. Each port names at least `n` words, all below `2 ^ |high|`. -/
theorem portColumns_spec {s : St bin320} (h : Inv S s) (n : Nat) (words : List (List Nat)) {eqPi : List V}
    {πv : List BinExt320} (hpi : HoldsL S s eqPi πv) {high : List V} {hv : List BinExt320} (hhi : HoldsL S s high hv)
    (hlen : ∀ ws ∈ words, n ≤ ws.length) (hw : ∀ ws ∈ words, ∀ w ∈ ws, w < 2 ^ hv.length) :
    Spec S s (portColumns n words eqPi high) True
      (fun out s' => HoldsL S s' out ((List.range n).map (colV πv hv words)) ∧ Same s s') := by
  unfold portColumns
  dsimp only
  split
  · refine Spec.bindT (marked_spec _ _ _ _ (mapM_mem _ (fun (g : Nat × V) (w : Nat) s' => g.1 = w ∧ Holds S s' g.2 (prodL (facs w hv 0)))
      (fun s' => HoldsL S s' high hv) (fun _ _ _ _ _ hE hg => ⟨hg.1, hg.2.mono hE⟩) (fun _ _ _ hE hp => HoldsL.mono hE hp)
      _ ?_ s h hhi) fun _ _ _ h => h) ?_
    · intro w _ s1 h1 hx1
      refine Spec.bindT (eqIdx_spec h1 hx1 w) ?_
      rintro fs s2 hE2 ⟨hfs, hc2, he2⟩
      refine Spec.bindT (prod_spec hE2.inv hfs) ?_
      rintro v s3 hE3 ⟨hv', hc3, he3⟩
      exact Spec.pure hE3.inv _ ⟨⟨rfl, by rw [prodL_facs, ← prodL_facs]; exact hv'⟩, hc3.trans hc2, he3.trans he2⟩
    · rintro we s1 hE1 ⟨hwe, hc1, he1⟩
      have hq : ∀ q ∈ we, Holds S s1 q.2 (prodL (facs q.1 hv 0)) := All₂.pairs_holds hwe
      have hm : ∀ w ∈ words.flatten, w ∈ we.map Prod.fst := fun w hw' =>
        All₂.mem_fst hwe w (List.mem_eraseDups.mpr hw')
      refine (portCols_spec hE1.inv n words (HoldsL.mono hE1 hpi) hlen we hq hm).conseq Iff.rfl ?_
      rintro out s2 _ ⟨hout, hc2, he2⟩
      exact ⟨hout, hc2.trans hc1, he2.trans he1⟩
  · refine Spec.bindT (eqTable_spec h hhi) ?_
    rintro T s1 hE1 ⟨hT, hc1, he1⟩
    obtain ⟨hTl, hTv⟩ := eqTabL_getD hv
    have hq : ∀ q ∈ words.flatten.eraseDups.map (fun w => (w, T.getD w 0)),
        Holds S s1 q.2 (prodL (facs q.1 hv 0)) := by
      intro q hq
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hq
      obtain ⟨ws, hws, hwws⟩ := List.mem_flatten.mp (List.mem_eraseDups.mp hw')
      have hwlt : w < 2 ^ hv.length := hw ws hws w hwws
      have := HoldsL.getD hT w (by rw [All₂.length hT, hTl]; exact hwlt)
      rw [hTv w hwlt] at this
      exact this
    have hm : ∀ w ∈ words.flatten, w ∈ (words.flatten.eraseDups.map (fun w => (w, T.getD w 0))).map Prod.fst := by
      intro w hw'
      rw [List.map_map]
      exact List.mem_map.mpr ⟨w, List.mem_eraseDups.mpr hw', rfl⟩
    refine (portCols_spec hE1.inv n words (HoldsL.mono hE1 hpi) hlen _ hq hm).conseq Iff.rfl ?_
    rintro out s2 _ ⟨hout, hc2, he2⟩
    exact ⟨hout, hc2.trans hc1, he2.trans he1⟩

/-- **`portsWeight`**: the low factors (`x_<6` against `0` for `en`, against `τ_b` otherwise) times the ports' sums
per column (`portColumns_spec`) by the powers of `γ`. -/
theorem portsWeight_spec {s : St bin320} (h : Inv S s) (c : Coins) (en : Bool) (words : List (List Nat)) {eqPi : List V}
    {πv : List BinExt320} (hpi : HoldsL S s eqPi πv) {τv : List BinExt320} (htau : HoldsL S s c.tauB τv)
    {γ : BinExt320} (hg : Holds S s c.gamma γ) {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv)
    (hlen : ∀ ws ∈ words, (words.headD []).length ≤ ws.length) (hw : ∀ ws ∈ words, ∀ w ∈ ws, w < 2 ^ (xv.length - 6)) :
    Spec S s (portsWeight c en words eqPi x) True
      (Val S s (prodL (Dsig.Spine.rlc γ ((List.range (words.headD []).length).map (colV πv (xv.drop 6) words)) ::
        (if en then facs 0 (xv.take 6) 0 else List.zipWith (fun a b => 1 + a + b) τv (xv.take 6))))) := by
  unfold portsWeight
  refine marked_spec _ _ _ _ ?_ fun _ _ _ h => h
  refine Spec.bindT (portColumns_spec h _ words hpi (All₂.dropN 6 hx) hlen (by rw [List.length_drop]; exact hw)) ?_
  rintro cols s1 hE1 ⟨hcols, hc1, he1⟩
  have hlow : Spec S s1 (if en then eqIndexFactors (x.take 6) 0 else eqFactors c.tauB (x.take 6)) True
      (fun low s' => HoldsL S s' low
        (if en then facs 0 (xv.take 6) 0 else List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) ∧ Same s1 s') := by
    cases en
    · exact eqFactors_spec _ _ _ _ hE1.inv (HoldsL.mono hE1 htau) (All₂.takeN 6 (HoldsL.mono hE1 hx))
    · exact eqIdx_spec hE1.inv (All₂.takeN 6 (HoldsL.mono hE1 hx)) 0
  refine Spec.bindT hlow ?_
  rintro low s2 hE2 ⟨hlo, hc2, he2⟩
  refine Spec.bindT (horner_spec hE2.inv (HoldsL.mono hE2 hcols) ((hg.mono hE1).mono hE2)) ?_
  rintro hz s3 hE3 ⟨hhz, hc3, he3⟩
  rw [hornerV_eq] at hhz
  refine (prod_spec hE3.inv (.cons hhz (HoldsL.mono hE3 hlo))).conseq Iff.rfl ?_
  rintro v s4 _ ⟨hv, hc4, he4⟩
  exact ⟨hv, by rw [hc4, hc3, hc2, hc1], by rw [he4, he3, he2, he1]⟩

theorem rlc_scaleR (β k : BinExt320) : ∀ l : List BinExt320,
    Dsig.Spine.rlc β l * k = Dsig.Spine.rlc β (l.map (· * k))
  | [] => by show (0 : BinExt320) * k = 0; grind
  | a :: l => by
    show (a + β * Dsig.Spine.rlc β l) * k = a * k + β * Dsig.Spine.rlc β (l.map (· * k))
    rw [← rlc_scaleR β k l]; grind

/-- The weight of the claim on the ports' `en` words is the `Gather` of column `0` of the ports' words. -/
theorem enWeight_eq (γ : BinExt320) (τv πv xv : List BinExt320) (ports : List Port) (hne : ports ≠ []) :
    prodL (Dsig.Spine.rlc γ ((List.range ((ports.map fun p => [p.enWord]).headD []).length).map
        (colV πv (xv.drop 6) (ports.map fun p => [p.enWord]))) :: facs 0 (xv.take 6) 0) =
      gatherV τv πv xv (ports.map fun p => p.enWord :: p.coordWords) 0 := by
  cases ports with
  | nil => exact absurd rfl hne
  | cons q qs =>
    have e : ((q :: qs).map fun p => [p.enWord]).map (fun ws => prodL (facs (ws.getD 0 0) (xv.drop 6) 0)) =
        ((q :: qs).map fun p => p.enWord :: p.coordWords).map fun ws => prodL (facs (ws.getD 0 0) (xv.drop 6) 0) := by
      rw [List.map_map, List.map_map]; rfl
    show prodL ((wsum πv _ + γ * 0) :: _) = prodL (wsum πv _ :: _)
    rw [e]
    show (_ + γ * 0) * _ = _ * _
    grind

/-- The weight of the claim on the ports' coordinates is the `Gather`s of the columns after the first, by the powers of
`γ`. -/
theorem coWeight_eq (γ : BinExt320) (τv πv xv : List BinExt320) (ports : List Port) (K : Nat)
    (hK : ((ports.map Port.coordWords).headD []).length = K) :
    prodL (Dsig.Spine.rlc γ ((List.range ((ports.map Port.coordWords).headD []).length).map
        (colV πv (xv.drop 6) (ports.map Port.coordWords))) :: List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) =
      Dsig.Spine.rlc γ ((List.range K).map fun k =>
        gatherV τv πv xv (ports.map fun p => p.enWord :: p.coordWords) (1 + k)) := by
  rw [hK]
  show Dsig.Spine.rlc γ _ * prodL _ = _
  rw [rlc_scaleR, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  show colV πv (xv.drop 6) (ports.map Port.coordWords) k * prodL _ = _
  unfold colV
  have e : (ports.map Port.coordWords).map (fun ws => prodL (facs (ws.getD k 0) (xv.drop 6) 0)) =
      (ports.map fun p => p.enWord :: p.coordWords).map fun ws => prodL (facs (ws.getD (1 + k) 0) (xv.drop 6) 0) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show prodL (facs (p.coordWords.getD k 0) _ 0) = prodL (facs ((p.enWord :: p.coordWords).getD (1 + k) 0) _ 0)
    rw [Nat.add_comm 1 k, List.getD_cons_succ]
  unfold gatherV
  rw [show (1 + k == 0) = false by rw [Nat.add_comm]; rfl, ← e]
  rfl

theorem headD_length_le {n : Nat} (words : List (List Nat)) (h : ∀ ws ∈ words, ws.length = n) :
    ∀ ws ∈ words, (words.headD []).length ≤ ws.length := by
  intro ws hws
  cases words with
  | nil => simp at hws
  | cons w rest => rw [List.headD_cons, h w (List.mem_cons_self ..), h ws hws]; exact Nat.le_refl _

/-- **The host segment's weights** at a free point `x`: the `Gather` of the `en` column, and the `Gather`s of the
coordinates' columns by the powers of `γ`. Each port names its `en` word and `K` coordinate words, all below
`2 ^ (|x| - 6)`. -/
theorem hostWeights_spec {s : St bin320} (h0 : Inv S s) (c : Coins) (h : Host) (K : Nat) (hne : h.ports ≠ [])
    (hco : ∀ q ∈ h.ports, q.coordWords.length = K) {eqPi : List V} {πv : List BinExt320} (hpi : HoldsL S s eqPi πv)
    {τv : List BinExt320} (htau : HoldsL S s c.tauB τv) {γ : BinExt320} (hg : Holds S s c.gamma γ)
    {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv)
    (hw : ∀ q ∈ h.ports, ∀ w ∈ q.enWord :: q.coordWords, w < 2 ^ (xv.length - 6)) :
    Spec S s (hWeights c h eqPi x) True (fun out s' => HoldsL S s' out
      [gatherV τv πv xv (h.ports.map fun q => q.enWord :: q.coordWords) 0,
        Dsig.Spine.rlc γ ((List.range K).map fun k =>
          gatherV τv πv xv (h.ports.map fun q => q.enWord :: q.coordWords) (1 + k))] ∧ Same s s') := by
  have hK : ((h.ports.map Port.coordWords).headD []).length = K := by
    cases hp : h.ports with
    | nil => exact absurd hp hne
    | cons q qs => exact hco q (by rw [hp]; exact List.mem_cons_self ..)
  have l1 : ∀ ws ∈ h.ports.map (fun p => [p.enWord]), ((h.ports.map fun p => [p.enWord]).headD []).length ≤ ws.length :=
    headD_length_le (n := 1) _ fun ws hws => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hws; rfl
  have w1 : ∀ ws ∈ h.ports.map (fun p => [p.enWord]), ∀ w ∈ ws, w < 2 ^ (xv.length - 6) := fun ws hws w hw' => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hws
    rw [List.mem_singleton] at hw'
    exact hw q hq w (by rw [hw']; exact List.mem_cons_self ..)
  have l2 : ∀ ws ∈ h.ports.map Port.coordWords, ((h.ports.map Port.coordWords).headD []).length ≤ ws.length :=
    headD_length_le (n := K) _ fun ws hws => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hws; exact hco q hq
  have w2 : ∀ ws ∈ h.ports.map Port.coordWords, ∀ w ∈ ws, w < 2 ^ (xv.length - 6) := fun ws hws w hw' => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hws
    exact hw q hq w (List.mem_cons_of_mem _ hw')
  have hA := portsWeight_spec h0 c true (h.ports.map fun p => [p.enWord]) hpi htau hg hx l1 w1
  unfold hWeights
  refine Spec.bindT hA ?_
  rintro a s1 hE1 ⟨ha, hc1, he1⟩
  have hB := portsWeight_spec hE1.inv c false (h.ports.map Port.coordWords) (HoldsL.mono hE1 hpi)
    (HoldsL.mono hE1 htau) (hg.mono hE1) (HoldsL.mono hE1 hx) l2 w2
  refine Spec.bindT hB ?_
  rintro b s2 hE2 ⟨hb, hc2, he2⟩
  refine Spec.pure hE2.inv _ ⟨.cons ?_ (.cons ?_ .nil), hc2.trans hc1, he2.trans he1⟩
  · rw [← enWeight_eq γ τv πv xv h.ports hne]
    exact ha.mono hE2
  · rw [← coWeight_eq γ τv πv xv h.ports K hK]
    exact hb

#assert_std_axioms portColumns_spec portsWeight_spec enWeight_eq coWeight_eq hostWeights_spec

/-- `(ri.zip xw).mapM add`, the pair's components named by projections. -/
theorem addZipP_spec : ∀ {s : St bin320} (ts hs : List V) (tv hv : List BinExt320), Inv S s → HoldsL S s ts tv →
    HoldsL S s hs hv →
    Spec S s ((ts.zip hs).mapM fun x => TransparentVm.add x.1 x.2) True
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
    refine Spec.bindT (addZipP_spec ts xs _ _ hE.inv (HoldsL.mono hE hts) (HoldsL.mono hE hhs)) ?_
    rintro ms s2 hE2 ⟨hms, hc2, he2⟩
    exact Spec.pure hE2.inv (m :: ms) ⟨.cons (hm.mono hE2) hms, hc2.trans hc, he2.trans he⟩

/-- The tail factor of a chunk's two forms: none when the chunk is six bits wide. -/
def tailV (fs : List BinExt320) : List BinExt320 := if fs.isEmpty then [] else [prodL fs]

/-- Chunk `i`'s two weights at `x`: `eq(r_i ++ tail, x)` and `eq((1 + r_i) ++ tail, x)`, as products
of the factors `1 + r + x` and `r + x` and the tail's factors. -/
def ptrW (L : Link) (rv xv : List BinExt320) (wi i : Nat) : List BinExt320 :=
  [prodL (List.zipWith (fun a b => 1 + a + b) (sliceV L rv wi i) (xv.take wi) ++
      tailV (facs (L.chunkOffset i >>> wi) (xv.drop wi) 0)),
    prodL (List.zipWith (· + ·) (sliceV L rv wi i) (xv.take wi) ++
      tailV (facs (L.chunkOffset i >>> wi) (xv.drop wi) 0))]

theorem ptrStep_spec {s : St bin320} (h : Inv S s) {ri xw tl : List V} {riv xwv tlv : List BinExt320}
    (hri : HoldsL S s ri riv) (hxw : HoldsL S s xw xwv) (htl : HoldsL S s tl tlv) (out : List V) :
    Spec S s (do
      let a ← eqFactors ri xw
      let direct ← prod (a ++ tl)
      let b ← List.mapM (fun x => TransparentVm.add x.fst x.snd) (ri.zip xw)
      let mirrored ← prod (b ++ tl)
      pure (ForInStep.yield (out ++ [direct, mirrored]))) True
      (fun r s' => ∃ d m, r = .yield (out ++ [d, m]) ∧
        Holds S s' d (prodL (List.zipWith (fun a b => 1 + a + b) riv xwv ++ tlv)) ∧
        Holds S s' m (prodL (List.zipWith (· + ·) riv xwv ++ tlv)) ∧ Same s s') := by
  refine Spec.bindT (eqFactors_spec _ _ _ _ h hri hxw) ?_
  rintro a s1 hE1 ⟨ha, hc1, he1⟩
  refine Spec.bindT (prod_spec hE1.inv (All₂.append ha (HoldsL.mono hE1 htl))) ?_
  rintro d s2 hE2 ⟨hd, hc2, he2⟩
  have hE12 := hE1.trans hE2
  refine Spec.bindT (addZipP_spec _ _ _ _ hE2.inv (HoldsL.mono hE12 hri) (HoldsL.mono hE12 hxw)) ?_
  rintro b s3 hE3 ⟨hb, hc3, he3⟩
  refine Spec.bindT (prod_spec hE3.inv (All₂.append hb (HoldsL.mono hE3 (HoldsL.mono hE12 htl)))) ?_
  rintro m s4 hE4 ⟨hm, hc4, he4⟩
  exact Spec.pure hE4.inv _ ⟨d, m, rfl, (hd.mono hE3).mono hE4, hm, by rw [hc4, hc3, hc2, hc1],
    by rw [he4, he3, he2, he1]⟩

/-- **The pointer segment's weights** at a free point `x`: per chunk its two weights. -/
theorem pWeights_spec {s : St bin320} (h : Inv S s) (L : Link) {r : List V} {rv : List BinExt320} (hr : HoldsL S s r rv)
    {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv) :
    Spec S s (pWeights L r x) True (fun out s' =>
      HoldsL S s' out (L.widths.zipIdx.flatMap fun p => ptrW L rv xv p.1 p.2) ∧ Same s s') := by
  unfold pWeights
  refine (Spec.forIn _ L.widths.zipIdx (fun i out s' =>
      HoldsL S s' out ((L.widths.zipIdx.take i).flatMap fun p => ptrW L rv xv p.1 p.2) ∧
      HoldsL S s' r rv ∧ HoldsL S s' x xv ∧ Same s s') (fun _ => True) ?_ [] s h ⟨.nil, hr, hx, rfl, rfl⟩).conseq
    (by simp) ?_
  · rintro i hi out s1 h1 ⟨ho, hr1, hx1, hc1, he1⟩
    rw [List.getElem_zipIdx]
    dsimp only
    rw [List.length_zipIdx] at hi
    refine Spec.bindT (eqIdx_spec h1 (All₂.dropN L.widths[i] hx1) _) ?_
    rintro tl s2 hE2 ⟨htl, hc2, he2⟩
    have hfin : ∀ (tl' : List V) (s3 : St bin320), Inv S s3 → Ext S s1 s3 True → s3.cur = s.cur → s3.epos = s.epos →
        HoldsL S s3 tl' (tailV (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0)) →
        Spec S s3 (do
          let a ← eqFactors (List.take L.widths[i] (List.drop (L.chunkShift (0 + i)) r)) (List.take L.widths[i] x)
          let direct ← prod (a ++ tl')
          let b ← List.mapM (fun x => TransparentVm.add x.fst x.snd)
            ((List.take L.widths[i] (List.drop (L.chunkShift (0 + i)) r)).zip (List.take L.widths[i] x))
          let mirrored ← prod (b ++ tl')
          pure (ForInStep.yield (out ++ [direct, mirrored]))) True
          (fun r' s' => ∃ g', r' = ForInStep.yield g' ∧
            HoldsL S s' g' ((L.widths.zipIdx.take (i + 1)).flatMap fun p => ptrW L rv xv p.1 p.2) ∧
            HoldsL S s' r rv ∧ HoldsL S s' x xv ∧ Same s s') := by
      intro tl' s3 h3 hE13 hc3 he3 htl'
      refine (ptrStep_spec h3 (All₂.takeN _ (All₂.dropN _ (HoldsL.mono hE13 hr1)))
        (All₂.takeN _ (HoldsL.mono hE13 hx1)) htl' out).conseq Iff.rfl ?_
      rintro r' s4 hE4 ⟨d, m, rfl, hd, hm, hc4, he4⟩
      refine ⟨_, rfl, ?_, HoldsL.mono hE4 (HoldsL.mono hE13 hr1), HoldsL.mono hE4 (HoldsL.mono hE13 hx1),
        hc4.trans hc3, he4.trans he3⟩
      rw [List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine All₂.append (HoldsL.mono hE4 (HoldsL.mono hE13 ho)) ?_
      simp only [Nat.zero_add] at hd hm ⊢
      exact .cons hd (.cons hm .nil)
    have hlen := All₂.length htl
    split
    · rename_i hte
      have hfe : (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0).isEmpty = true := by
        rw [List.isEmpty_iff] at hte ⊢; rw [hte] at hlen; exact List.length_eq_zero_iff.mp hlen.symm
      refine Spec.bindT (Spec.pure hE2.inv [] (Q := fun tl' s3 => HoldsL S s3 tl' (tailV
        (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0)) ∧ Same s2 s3) ⟨by
          unfold tailV; rw [hfe]; exact .nil, rfl, rfl⟩) ?_
      rintro tl' s3 hE3 ⟨htl', hc3, he3⟩
      exact hfin tl' s3 hE3.inv (hE2.trans hE3 |>.congr (by simp)) (by rw [hc3, hc2, hc1])
        (by rw [he3, he2, he1]) htl'
    · rename_i hte
      have hfe : (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0).isEmpty = false := by
        cases hfs : (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0).isEmpty
        · rfl
        · rw [List.isEmpty_iff] at hfs; rw [hfs] at hlen
          exact absurd (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp hlen)) hte
      refine Spec.bindT (prod_spec hE2.inv htl) ?_
      rintro p s3 hE3 ⟨hp, hc3, he3⟩
      refine Spec.bindT (Spec.pure hE3.inv [p] (Q := fun tl' s4 => HoldsL S s4 tl' (tailV
        (facs (L.chunkOffset (0 + i) >>> L.widths[i]) (xv.drop L.widths[i]) 0)) ∧ Same s3 s4) ⟨by
          unfold tailV; rw [hfe]; exact .cons hp .nil, rfl, rfl⟩) ?_
      rintro tl' s4 hE4 ⟨htl', hc4, he4⟩
      exact hfin tl' s4 hE4.inv ((hE2.trans hE3).trans hE4 |>.congr (by simp)) (by rw [hc4, hc3, hc2, hc1])
        (by rw [he4, he3, he2, he1]) htl'
  · rintro out s' _ ⟨ho, -, -, hc, he⟩
    rw [List.take_of_length_le (by simp)] at ho
    exact ⟨ho, hc, he⟩

#assert_std_axioms addZipP_spec ptrStep_spec pWeights_spec

/-- `challenges n` from draw `o` of a run: the values at words `17 b + 5 (o + j)`. -/
theorem challenges_at {s : St bin320} (h : Inv S s) {b o : Nat} (hd : DrawAt s.cur b (5 * o)) (n : Nat) :
    Spec S s (challenges n) True (fun gs s' =>
      HoldsL S s' gs ((List.range n).map fun j => extAt (F := bin320) S 1 (17 * b + 5 * (o + j))) ∧
      DrawAt s'.cur b (5 * (o + n)) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  refine (challenges_dr h hd n).conseq Iff.rfl ?_
  rintro gs s' _ ⟨hg, hd', ha, he⟩
  refine ⟨?_, by rw [show 5 * (o + n) = 5 * o + 5 * n by omega]; exact hd', ha, he⟩
  rw [show ((List.range n).map fun j => extAt (F := bin320) S 1 (17 * b + 5 * (o + j))) =
      (List.range n).map fun j => extAt (F := bin320) S 1 (17 * b + (5 * o + 5 * j)) from
    List.map_congr_left fun j _ => by rw [show 5 * (o + j) = 5 * o + 5 * j by omega]]
  exact hg

theorem challenge_at' {s : St bin320} (h : Inv S s) {b o : Nat} (hd : DrawAt s.cur b (5 * o)) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt (F := bin320) S 1 (17 * b + 5 * o)) ∧
      DrawAt s'.cur b (5 * (o + 1)) ∧ s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) :=
  (challenge_dr h hd).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [show 5 * (o + 1) = 5 * o + 5 by omega]; exact hq.2.1,
    hq.2.2⟩

/-- **`bind`** for a bound link of one host without shared batches: `τ_b`, `γ`, the host's `τ`, `μ`
and `α` are consecutive draws, at draw offsets `0`, `6`, `7`, `7 + n`, `7 + n + 1`. -/
theorem bind_spec {s : St bin320} (h0 : Inv S s) (L : Link) (h : Host) (hh : L.hosts = [h]) (hsh : L.shared = false)
    (hq : s.cur.squeezing = false) :
    Spec S s (TransparentLinks.bind L) True (fun c s' =>
      HoldsL S s' c.tauB ((List.range 6).map fun j => extAt (F := bin320) S 1 (17 * s.cur.sblocks + 5 * (0 + j))) ∧
      Holds S s' c.gamma (extAt (F := bin320) S 1 (17 * s.cur.sblocks + 5 * 6)) ∧
      HoldsL S s' (c.tau.getD 0 []) ((List.range h.rowVars).map fun j =>
        extAt (F := bin320) S 1 (17 * s.cur.sblocks + 5 * (7 + j))) ∧
      Holds S s' (c.mu.getD 0 0) (extAt (F := bin320) S 1 (17 * s.cur.sblocks + 5 * (7 + h.rowVars))) ∧
      HoldsL S s' (c.alpha.getD 0 []) ((List.range L.widths.length).map fun j =>
        extAt (F := bin320) S 1 (17 * s.cur.sblocks + 5 * (7 + h.rowVars + 1 + j))) ∧
      DrawAt s'.cur s.cur.sblocks (5 * (7 + h.rowVars + 1 + L.widths.length)) ∧
      s'.cur.apos = s.cur.apos ∧ s'.epos = s.epos) := by
  unfold TransparentLinks.bind
  simp only [hh, hsh, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, Bool.false_eq_true, ite_false,
    List.nil_append]
  have hd0 : DrawAt s.cur s.cur.sblocks (5 * 0) := drawAt_start hq
  refine Spec.bindT (challenges_at h0 hd0 6) ?_
  rintro tauB s1 hE1 ⟨htb, hd1, ha1, he1⟩
  refine Spec.bindT (challenge_at' hE1.inv hd1) ?_
  rintro gamma s2 hE2 ⟨hg, hd2, ha2, he2⟩
  refine Spec.bindT (challenges_at hE2.inv hd2 h.rowVars) ?_
  rintro tau s3 hE3 ⟨ht, hd3, ha3, he3⟩
  refine Spec.bindT (challenge_at' hE3.inv hd3) ?_
  rintro mu s4 hE4 ⟨hm, hd4, ha4, he4⟩
  refine Spec.bindT (challenges_at hE4.inv hd4 L.widths.length) ?_
  rintro alpha s5 hE5 ⟨hal, hd5, ha5, he5⟩
  refine Spec.pure hE5.inv _ ⟨?_, ?_, ?_, ?_, hal, ?_, ?_, ?_⟩
  · exact HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 htb)))
  · exact ((hg.mono hE3).mono hE4).mono hE5
  · exact HoldsL.mono hE5 (HoldsL.mono hE4 ht)
  · exact hm.mono hE5
  · exact hd5
  · rw [ha5, ha4, ha3, ha2, ha1]
  · rw [he5, he4, he3, he2, he1]

#assert_std_axioms challenges_at bind_spec

/-! ## `verify` at one part and one host -/

/-- The duplex positions of one run of `verify` at one part and one host, from `a0` absorbed words
and `b0` drawn-from calls after an absorb: `b1` the calls after `bind`, `b3` after the target
batch; `a1` the part's value, `a2` the target batch's rounds, `a3` the row rounds, `a4` the host
batch's rounds, `a5` the pointer batch's rounds. -/
structure Pos where
  a0 : Nat
  b0 : Nat
  b1 : Nat
  b3 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat

def pos (L : Link) (p : Part) (h : Host) (a0 b0 : Nat) : Pos :=
  let w := L.entryVars
  let ft := p.seg.vars - p.entryVars
  let b1 := b0 + (5 * (7 + h.rowVars + 1 + L.widths.length) + 16) / 17
  let a1 := a0 + 5 + 10 * w
  let a2 := a1 + 10
  let a3 := a2 + 10 * ft + 15
  let a4 := a3 + 5 * L.rowDegree * h.rowVars + 5 * (2 + 2 * L.widths.length)
  { a0, b0, b1, b3 := b1 + w + 1 + ft, a1, a2, a3, a4, a5 := a4 + 10 * h.strideVars + 5 }

/-- The values one run of `verify` reads, by their stream offsets. -/
structure Run where
  tb : List BinExt320
  ga : BinExt320
  tau : List BinExt320
  mu : BinExt320
  al : List BinExt320
  rv : BinExt320
  r : List BinExt320
  tv : BinExt320
  acc : BinExt320
  bt : BinExt320
  xt : List BinExt320
  tbv : BinExt320
  s0 : BinExt320
  s1 : BinExt320
  lam : BinExt320
  lam2 : BinExt320
  pt : List BinExt320
  vals : List BinExt320
  bh : BinExt320
  xh : List BinExt320
  hbv : BinExt320
  bp : BinExt320
  xp : List BinExt320
  pbv : BinExt320

def run (S : Streams) (L : Link) (p : Part) (h : Host) (P : Pos) : Run :=
  let n := h.rowVars
  let d := L.widths.length
  let ft := p.seg.vars - p.entryVars
  let st := h.strideVars
  { tb := (List.range 6).map fun j => extAt (F := bin320) S 1 (17 * P.b0 + 5 * (0 + j))
    ga := extAt (F := bin320) S 1 (17 * P.b0 + 5 * 6)
    tau := (List.range n).map fun j => extAt (F := bin320) S 1 (17 * P.b0 + 5 * (7 + j))
    mu := extAt (F := bin320) S 1 (17 * P.b0 + 5 * (7 + n))
    al := (List.range d).map fun j => extAt (F := bin320) S 1 (17 * P.b0 + 5 * (7 + n + 1 + j))
    rv := extAt (F := bin320) S 0 P.a0
    r := (List.range L.entryVars).map (roundCh S P.b1)
    tv := extAt (F := bin320) S 0 P.a1
    acc := extAt (F := bin320) S 0 (P.a1 + 5)
    bt := extAt (F := bin320) S 1 (17 * (P.b1 + L.entryVars))
    xt := (List.range ft).map (roundCh S (P.b1 + L.entryVars + 1))
    tbv := extAt (F := bin320) S 0 (P.a2 + 10 * ft)
    s0 := extAt (F := bin320) S 0 (P.a2 + 10 * ft + 5)
    s1 := extAt (F := bin320) S 0 (P.a2 + 10 * ft + 10)
    lam := extAt (F := bin320) S 1 (17 * P.b3)
    lam2 := extAt (F := bin320) S 1 (17 * P.b3 + 5)
    pt := (List.range n).map (roundCh S (P.b3 + 1))
    vals := (List.range (2 + 2 * d)).map fun k => extAt (F := bin320) S 0 (P.a3 + 5 * L.rowDegree * n + 5 * k)
    bh := extAt (F := bin320) S 1 (17 * (P.b3 + 1 + n))
    xh := (List.range st).map (roundCh S (P.b3 + 1 + n + 1))
    hbv := extAt (F := bin320) S 0 (P.a4 + 10 * st)
    bp := extAt (F := bin320) S 1 (17 * (P.b3 + 1 + n + 1 + st))
    xp := (List.range 6).map (roundCh S (P.b3 + 1 + n + 1 + st + 1))
    pbv := extAt (F := bin320) S 0 (P.a5 + 10 * 6) }

/-- Each value of the exports stream from `e` on is the list's. -/
def ExportsAt (S : Streams) (e : Nat) (l : List BinExt320) : Prop :=
  ∀ i, i < l.length → extAt (F := bin320) S 2 (e + 6 * i) = l.getD i 0

/-- **What `verify` checks** at one part and one host, on the values `R` it reads at the positions
`P`: the index sum-check's end, the target batch, the two shares, the row sum-check's end, the
host batch, the pointer batch, and the three exported claims. -/
def VChecks (S : Streams) (L : Link) (p : Part) (h : Host) (P : Pos) (R : Run) (e : Nat) : Prop :=
  let K := L.coords
  let n := h.rowVars
  let d := L.widths.length
  let ft := p.seg.vars - p.entryVars
  let st := h.strideVars
  let pv := h.portVars
  let entryV := sumL [prodL (R.tv :: facs 0 (R.r.drop p.entryVars) 0),
    powV R.ga L.ncols * wsum (eqTabL R.tb) R.r]
  let tW := p.columns.map fun base =>
    prodL (List.zipWith (fun a b => 1 + a + b) R.tb (R.xt.take 6) ++ facs (tWord p base) (R.xt.drop 6) 0)
  let pis := L.widths.zipIdx.map fun q => prodL ((sliceV L R.r q.1 q.2).map fun x => x * (1 + x))
  let tgt := R.s0 + R.s1 * R.lam2 + R.lam * sumL ((eqTabL (R.tau.take pv)).take h.ports.length) * wsum R.al pis
  let chunk := (R.vals.drop 2).take d
  let mirror := R.vals.drop (2 + d)
  let summ := R.vals.getD 0 0 * (prodL chunk + R.vals.getD 1 0 * R.lam2) * R.mu +
    wsum (List.zipWith (· * ·) chunk mirror) R.al * R.lam
  let words := h.ports.map fun q => q.enWord :: q.coordWords
  let E1 := pointV p.slotVars (R.r.take p.entryVars) R.xt ++ bitsV p.seg.sel (L.bitVars - p.seg.vars) ++ [R.tbv]
  let E2 := pointV st (R.pt.drop pv) R.xh ++ bitsV h.seg.sel (L.bitVars - h.seg.vars) ++ [R.hbv]
  let E3 := pointV 6 R.pt R.xp ++ bitsV h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars) ++ [R.pbv]
  rndClaim S (P.a0 + 5) P.b1 2 R.rv L.entryVars + R.acc * entryV = 0 ∧
  rndClaim S P.a2 (P.b1 + L.entryVars + 1) 2 (Dsig.Spine.rlc R.bt [R.tv]) ft +
    R.tbv * Dsig.Spine.rlc R.bt [Dsig.Spine.rlc R.ga tW] = 0 ∧
  sumL [R.acc, R.s0] = 0 ∧ sumL [R.rv, R.s1] = 0 ∧
  rndClaim S P.a3 (P.b3 + 1) L.rowDegree tgt n + prodL (summ :: List.zipWith (fun a b => 1 + a + b) R.tau R.pt) = 0 ∧
  rndClaim S P.a4 (P.b3 + 1 + n + 1) 2 (Dsig.Spine.rlc R.bh (R.vals.take 2)) st +
    R.hbv * Dsig.Spine.rlc R.bh [gatherV R.tb (eqTabL (R.pt.take pv)) R.xh words 0,
      Dsig.Spine.rlc R.ga ((List.range K).map fun k => gatherV R.tb (eqTabL (R.pt.take pv)) R.xh words (1 + k))] = 0 ∧
  rndClaim S P.a5 (P.b3 + 1 + n + 1 + st + 1) 2
      (Dsig.Spine.rlc R.bp ((chunk.zip mirror).flatMap fun q => [q.1, q.2])) 6 +
    R.pbv * Dsig.Spine.rlc R.bp (L.widths.zipIdx.flatMap fun q => ptrW L R.r R.xp q.1 q.2) = 0 ∧
  ExportsAt S e E1 ∧ ExportsAt S (e + 6 * E1.length) E2 ∧ ExportsAt S (e + 6 * E1.length + 6 * E2.length) E3

theorem rowClaims_eq (L : Link) (c : Coins) (h : Host) (r point vals : List V) :
    rowClaims L c h r point vals = (do
      let eqPi ← eqTable (point.take h.portVars)
      pure
        ({ seg := h.seg, lo := h.strideVars, shared := point.drop h.portVars, values := vals.take 2,
           weights := hWeights c h eqPi },
         { seg := h.ptrSeg, lo := 6, shared := point,
           values := (((vals.drop 2).take L.widths.length).zip
             (vals.drop (2 + L.widths.length))).flatMap fun (a, b) => [a, b],
           weights := pWeights L r })) := by
  rfl

theorem HoldsL.getElem_holds {s : St bin320} {vs : List V} {xs : List BinExt320} (h : HoldsL S s vs xs) :
    ∀ i (hi : i < vs.length), Holds S s vs[i] (xs.getD i 0) := by
  intro i hi
  have := HoldsL.getD h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

/-- **An exported claim**: the point's registers, then the value's. -/
theorem exportClaim_spec {s : St bin320} (h : Inv S s) {pts : List V} {ptv : List BinExt320} (hp : HoldsL S s pts ptv)
    {v : V} {x : BinExt320} (hv : Holds S s v x) :
    Spec S s («export» (pts ++ [v])) (ExportsAt S s.epos (ptv ++ [x]))
      (fun _ s' => s'.cur = s.cur ∧ s'.epos = s.epos + 6 * (ptv ++ [x]).length) := by
  have hl : HoldsL S s (pts ++ [v]) (ptv ++ [x]) := HoldsL.snoc hp hv
  have hlen : (pts ++ [v]).length = (ptv ++ [x]).length := All₂.length hl
  refine (export_spec h (pts ++ [v]) (fun i => (ptv ++ [x]).getD i 0) (HoldsL.getElem_holds hl)).conseq ?_ ?_
  · unfold ExportsAt; rw [hlen]
  · rintro _ s' _ ⟨hc, he⟩; exact ⟨hc, by rw [he, hlen]⟩

theorem HoldsL.zipFlat {s : St bin320} : ∀ {as bs : List V} {av bv : List BinExt320}, HoldsL S s as av → HoldsL S s bs bv →
    HoldsL S s ((as.zip bs).flatMap fun x => [x.fst, x.snd]) ((av.zip bv).flatMap fun q => [q.1, q.2])
  | _, _, _, _, .nil, _ => by simp; exact .nil
  | _, _, _, _, .cons _ _, .nil => by simp; exact .nil
  | _, _, _, _, .cons ha hat, .cons hb hbt => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    exact .cons ha (.cons hb (HoldsL.zipFlat hat hbt))

/-- **The run of `verify` at one part and one host.** From a position after an absorb, the program
checks exactly `VChecks` on the values at the stream offsets `pos` and `run` name. -/
theorem verify_spec (L : Link) (p : Part) (h : Host) (hp : L.parts = [p]) (hh : L.hosts = [h])
    (hsh : L.shared = false) (hix : L.indexed = true) (hpl : L.placement.2 = [0])
    (hwk : p.entryVars ≤ L.entryVars) (hD : 0 < L.rowDegree)
    (hhs : h.seg.vars = h.laneVars + h.strideVars) (hps : h.ptrSeg.vars = h.laneVars + 6 + h.portVars)
    (hpne : h.ports ≠ []) (hco : ∀ q ∈ h.ports, q.coordWords.length = L.coords)
    (hwd : ∀ q ∈ h.ports, ∀ w ∈ q.enWord :: q.coordWords, w < 2 ^ (h.strideVars - 6))
    (cur : Cursor) (hq : cur.squeezing = false) (epos : Nat) :
    Spec S { cur, epos } (verify (F := bin320) L)
      (VChecks S L p h (pos L p h cur.apos cur.sblocks) (run S L p h (pos L p h cur.apos cur.sblocks)) epos)
      (fun _ _ => True) := by
  have h0 : Inv S ({ cur, epos } : St bin320) := inv_init cur epos
  unfold verify verifySeparate
  simp only [hp, hh, hsh, targetClaims_one L p hp, rowClaims_eq, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, List.zip_cons_cons, List.zip_nil_left, List.zipIdx_cons, List.zipIdx_nil, bind_assoc, pure_bind,
    Bool.false_eq_true, ite_false, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.zero_add]
  refine Spec.bindT (bind_spec h0 L h hh hsh hq) ?_
  rintro c s1 hE1 ⟨htb, hga, htau, hmu, hal, hd1, ha1, he1⟩
  have hb1 := hd1.sblocks
  refine Spec.bindT (recv1_at hE1.inv) ?_
  rintro rv s2 hE2 ⟨hrv, ha2, hb2, hq2, he2⟩
  refine Spec.bindT (verifyRounds_spec hE2.inv hrv L.entryVars 2 (by decide)) ?_
  rintro ⟨r, red⟩ s3 hE3 ⟨hr, hred, ha3, hb3, -, -, he3⟩
  dsimp only at hr hred ⊢
  let P := pos L p h cur.apos cur.sblocks
  let R := run S L p h P
  have eb2 : s2.cur.sblocks = P.b1 := by rw [hb2, hb1]; rfl
  have ea2 : s2.cur.apos = cur.apos + 5 := by rw [ha2, ha1]
  have ea3 : s3.cur.apos = P.a1 := by rw [ha3, ea2]; show _ = cur.apos + 5 + 10 * L.entryVars; omega
  have eb3 : s3.cur.sblocks = P.b1 + L.entryVars := by rw [hb3, eb2]
  have hrR : HoldsL S s3 r R.r := by rw [eb2] at hr; exact hr
  have hredR : Holds S s3 red (rndClaim S (P.a0 + 5) P.b1 2 R.rv L.entryVars) := by
    rw [eb2, ea2, ha1] at hred; exact hred
  refine Spec.bindT (recv_at hE3.inv 1 (by decide)) ?_
  rintro tVals s4 hE4 ⟨htv, htvl, ha4, hb4, -, he4⟩
  have htvR : Holds S s4 (tVals.getD 0 0) R.tv := by
    have := HoldsL.getD htv 0 (by rw [htvl]; decide)
    rw [ea3] at this
    exact this
  refine Spec.bindT (recv1_at hE4.inv) ?_
  rintro access s5 hE5 ⟨hacc, ha5, hb5, hq5, he5⟩
  have haccR : Holds S s5 access R.acc := by rw [ha4, ea3] at hacc; exact hacc
  have hE15 := (((hE2.trans hE3).trans hE4).trans hE5)
  refine Spec.bindT (entryEval_spec hE5.inv L p hp hpl hix c (hga.mono hE15) (HoldsL.mono hE15 htb)
    (htvR.mono hE5) (HoldsL.mono hE5 (HoldsL.mono hE4 hrR))) ?_
  rintro mR s6 hE6 ⟨hmR, hc6, he6⟩
  refine Spec.bindT (mul_spec hE6.inv (haccR.mono hE6) hmR) ?_
  rintro m1 s7 hE7 ⟨hm1, hc7, he7⟩
  refine Spec.bindT (add_spec hE7.inv ((((hredR.mono hE4).mono hE5).mono hE6).mono hE7) hm1) ?_
  rintro z1 s8 hE8 ⟨hz1, hc8, he8⟩
  refine Spec.bind (assertZero_spec hE8.inv hz1) ?_
  rintro _ s9 hE9 ⟨hc9, he9⟩
  have hc95 : s9.cur = s5.cur := by rw [hc9, hc8, hc7, hc6]
  have ea9 : s9.cur.apos = P.a2 := by
    rw [hc95, ha5, ha4, ea3]; show _ = cur.apos + 5 + 10 * L.entryVars + 10; omega
  have eb9 : s9.cur.sblocks = P.b1 + L.entryVars := by rw [hc95, hb5, hb4, eb3]
  have hE19 := ((((hE15.trans hE6).trans hE7).trans hE8).trans hE9)
  have hE59 := (((hE6.trans hE7).trans hE8).trans hE9)
  have hrl : r.length = L.entryVars := by rw [All₂.length hrR]; simp [R, run]
  have hB := verifyBatch_spec hE9.inv L.bitVars
    { seg := p.seg, lo := p.slotVars, shared := List.take p.entryVars r, values := [tVals.getD 0 0],
      weights := tWeights c p }
    (vs := [R.tv]) (sh := R.r.take p.entryVars)
    (.cons ((htvR.mono hE5).mono hE59) .nil)
    (All₂.takeN _ (HoldsL.mono hE59 (HoldsL.mono hE5 (HoldsL.mono hE4 hrR))))
    (by rw [hc95]; exact hq5)
    (fun xv => [Dsig.Spine.rlc R.ga (p.columns.map fun base =>
      prodL (List.zipWith (fun a b => 1 + a + b) R.tb (xv.take 6) ++ facs (tWord p base) (xv.drop 6) 0))])
    (fun x xv s' c' hE hx _ => tWeights_spec hE.inv c p (HoldsL.mono hE (HoldsL.mono hE19 htb))
      ((hga.mono hE19).mono hE) hx)
  have hfv : p.seg.vars - (List.take p.entryVars r).length = p.seg.vars - p.entryVars := by
    rw [List.length_take, hrl, Nat.min_eq_left hwk]
  simp only [SegClaims.freeVars, hfv, ea9, eb9] at hB
  refine Spec.bind hB ?_
  rintro ⟨pt1, v1⟩ s10 hE10 ⟨hpt1, hv1, ha10, hb10, hq10, he10⟩
  dsimp only at hpt1 hv1
  -- the shares
  refine Spec.bindT (recv_at hE10.inv 2 (by decide)) ?_
  rintro x1 s11 hE11 ⟨hx1, hx1l, ha11, hb11, hq11, he11⟩
  have hs0 : Holds S s11 (x1.getD 0 0) R.s0 := by
    have := HoldsL.getD hx1 0 (by rw [hx1l]; decide)
    rw [ha10] at this
    exact this
  have hs1 : Holds S s11 (x1.getD 1 0) R.s1 := by
    have := HoldsL.getD hx1 1 (by rw [hx1l]; decide)
    rw [ha10] at this
    have e : P.a2 + 10 * (p.seg.vars - p.entryVars) + 5 + 5 * 1 = P.a2 + 10 * (p.seg.vars - p.entryVars) + 10 := by
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show 1 < 2 by decide),
      Option.map_some, Option.getD_some, e] at this ⊢
    exact this
  have hE511 := (((hE59.trans hE10).trans hE11))
  refine Spec.bindT (sum_spec hE11.inv (.cons ((haccR.mono hE511)) (.cons hs0 .nil))) ?_
  rintro z3 s12 hE12 ⟨hz3, hc12, he12⟩
  refine Spec.bind (assertZero_spec hE12.inv hz3) ?_
  rintro _ s13 hE13 ⟨hc13, he13⟩
  have hrvR : Holds S s2 rv R.rv := by rw [ha1] at hrv; exact hrv
  have hE213 := (((((hE3.trans hE4).trans hE5).trans hE59).trans hE10).trans hE11 |>.trans hE12).trans hE13
  refine Spec.bindT (sum_spec hE13.inv (.cons (hrvR.mono hE213) (.cons ((hs1.mono hE12).mono hE13) .nil))) ?_
  rintro z4 s14 hE14 ⟨hz4, hc14, he14⟩
  refine Spec.bind (assertZero_spec hE14.inv hz4) ?_
  rintro _ s15 hE15' ⟨hc15, he15⟩
  -- the row coins
  have hc1511 : s15.cur = s11.cur := by rw [hc15, hc14, hc13, hc12]
  have eb15 : s15.cur.sblocks = P.b3 := by
    rw [hc1511, hb11, hb10]; show _ = P.b1 + L.entryVars + 1 + (p.seg.vars - p.entryVars); omega
  have ea15 : s15.cur.apos = P.a3 := by
    rw [hc1511, ha11, ha10]; show _ = P.a2 + 10 * (p.seg.vars - p.entryVars) + 15; omega
  have hd15 : DrawAt s15.cur P.b3 0 := by rw [← eb15]; exact drawAt_start (by rw [hc1511]; exact hq11)
  refine Spec.bindT (challenge_dr hE15'.inv hd15) ?_
  rintro lam s16 hE16 ⟨hlam, hd16, ha16, he16⟩
  refine Spec.bindT (challenge_dr hE16.inv hd16) ?_
  rintro lam2 s17 hE17 ⟨hlam2, hd17, ha17, he17⟩
  have hE117 := ((((hE19.trans hE10).trans hE11).trans hE12 |>.trans hE13 |>.trans hE14).trans hE15' |>.trans hE16)
    |>.trans hE17
  have hE417 := ((((hE4.trans hE5).trans hE59).trans hE10).trans hE11 |>.trans hE12 |>.trans hE13 |>.trans hE14
    |>.trans hE15' |>.trans hE16) |>.trans hE17
  refine Spec.bindT (chunkPis_spec hE17.inv L (HoldsL.mono hE417 hrR)) ?_
  rintro pis s18 hE18 ⟨hpis, hc18, he18⟩
  have hE1118 := (((((hE12.trans hE13).trans hE14).trans hE15').trans hE16).trans hE17).trans hE18
  have hE1618 := (hE17.trans hE18)
  refine Spec.bindT (rowTarget_spec hE18.inv h (HoldsL.mono hE18 (HoldsL.mono hE117 htau))
    (HoldsL.mono hE18 (HoldsL.mono hE117 hal)) hpis ((hlam.mono hE17).mono hE18) (hlam2.mono hE18)
    (hs0.mono hE1118) (hs1.mono hE1118)) ?_
  rintro tgt s19 hE19' ⟨htgt, hc19, he19⟩
  have hrnd := verifyRounds_spec hE19'.inv htgt h.rowVars L.rowDegree hD
  have eb19 : s19.cur.sblocks = P.b3 + 1 := by
    rw [hc19, hc18]; have := hd17.sblocks; rw [this]
  have ea19 : s19.cur.apos = P.a3 := by rw [hc19, hc18, ha17, ha16, ea15]
  rw [eb19, ea19] at hrnd
  refine Spec.bindT hrnd ?_
  rintro ⟨pt, red2⟩ s20 hE20 ⟨hpt, hred2, ha20, hb20, -, -, he20⟩
  dsimp only at hpt hred2
  refine Spec.bindT (recv_at hE20.inv (2 + 2 * L.widths.length) (by omega)) ?_
  rintro vals s21 hE21 ⟨hvals, hvl, ha21, hb21, hq21, he21⟩
  rw [ha20] at hvals
  have hE1921 := hE20.trans hE21
  have hE1121 := ((hE117.trans hE18).trans hE19').trans hE1921
  have hvR : HoldsL S s21 vals R.vals := hvals
  refine Spec.bindT (rowSummand_spec hE21.inv L (hmu.mono hE1121)
    (((hlam.mono hE17).mono hE18 |>.mono hE19').mono hE1921) ((hlam2.mono hE18 |>.mono hE19').mono hE1921)
    (HoldsL.mono hE1121 hal) hvR (by rw [hvl]; omega)) ?_
  rintro summ s22 hE22 ⟨hsumm, hc22, he22⟩
  refine Spec.bindT (eqFactors_spec _ _ _ _ hE22.inv (HoldsL.mono hE22 (HoldsL.mono hE1121 htau))
    (HoldsL.mono hE22 (HoldsL.mono hE21 hpt))) ?_
  rintro fs s23 hE23 ⟨hfs, hc23, he23⟩
  refine Spec.bindT (prod_spec hE23.inv (.cons (hsumm.mono hE23) hfs)) ?_
  rintro pr s24 hE24 ⟨hpr, hc24, he24⟩
  have hE2124 := (hE22.trans hE23).trans hE24
  refine Spec.bindT (add_spec hE24.inv ((hred2.mono hE21).mono hE2124) hpr) ?_
  rintro z5 s25 hE25 ⟨hz5, hc25, he25⟩
  refine Spec.bind (assertZero_spec hE25.inv hz5) ?_
  rintro _ s26 hE26 ⟨hc26, he26⟩
  have hE2126 := (hE2124.trans hE25).trans hE26
  have hpt26 : HoldsL S s26 pt R.pt := HoldsL.mono hE2126 (HoldsL.mono hE21 hpt)
  have hc2621 : s26.cur = s21.cur := by rw [hc26, hc25, hc24, hc23, hc22]
  refine Spec.bindT (eqTable_spec hE26.inv (All₂.takeN h.portVars hpt26)) ?_
  rintro eqPi s27 hE27 ⟨hpi, hc27, he27⟩
  have hE127 := ((hE1121.trans hE2126).trans hE27)
  have hptl : pt.length = h.rowVars := by rw [All₂.length hpt26]; simp [R, run]
  -- the host batch
  have hB2 := verifyBatch_spec hE27.inv L.bitVars
    { seg := h.seg, lo := h.strideVars, shared := List.drop h.portVars pt, values := List.take 2 vals,
      weights := hWeights c h eqPi }
    (vs := R.vals.take 2) (sh := R.pt.drop h.portVars)
    (All₂.takeN _ (HoldsL.mono hE27 (HoldsL.mono hE2126 hvR)))
    (All₂.dropN _ (HoldsL.mono hE27 hpt26))
    (by rw [hc27, hc2621]; exact hq21)
    (fun xv => [gatherV R.tb (eqTabL (R.pt.take h.portVars)) xv (h.ports.map fun (q : Port) => q.enWord :: q.coordWords) 0,
      Dsig.Spine.rlc R.ga ((List.range L.coords).map fun k => gatherV R.tb (eqTabL (R.pt.take h.portVars)) xv
        (h.ports.map fun (q : Port) => q.enWord :: q.coordWords) (1 + k))])
    (fun x xv s' c' hE hx hxl => hostWeights_spec hE.inv c h L.coords hpne hco (HoldsL.mono hE hpi)
      (HoldsL.mono hE (HoldsL.mono hE127 htb)) ((hga.mono hE127).mono hE) hx (fun q hq' w hw => by
        rw [hxl]
        show w < 2 ^ (h.seg.vars - (List.drop h.portVars pt).length - 6)
        rw [List.length_drop, hptl, hhs, Host.rowVars]
        have := hwd q hq' w hw
        rwa [show h.laneVars + h.strideVars - (h.portVars + h.laneVars - h.portVars) = h.strideVars by omega]))
  have hfv2 : h.seg.vars - (List.drop h.portVars pt).length = h.strideVars := by
    rw [List.length_drop, hptl, hhs, Host.rowVars]; omega
  have ea27 : s27.cur.apos = P.a4 := by
    rw [hc27, hc2621, ha21, ha20]
    show _ = P.a3 + 5 * L.rowDegree * h.rowVars + 5 * (2 + 2 * L.widths.length); omega
  have eb27 : s27.cur.sblocks = P.b3 + 1 + h.rowVars := by rw [hc27, hc2621, hb21, hb20]
  simp only [SegClaims.freeVars, hfv2, ea27, eb27] at hB2
  refine Spec.bind hB2 ?_
  rintro ⟨pt2, v2⟩ s28 hE28 ⟨hpt2, hv2, ha28, hb28, hq28, he28⟩
  dsimp only at hpt2 hv2
  -- the pointer batch
  have hE2128 := (hE2126.trans hE27).trans hE28
  have hB3 := verifyBatch_spec hE28.inv L.bitVars
    { seg := h.ptrSeg, lo := 6, shared := pt,
      values := List.flatMap (fun x => [x.fst, x.snd])
        ((List.take L.widths.length (List.drop 2 vals)).zip (List.drop (2 + L.widths.length) vals)),
      weights := pWeights L r }
    (vs := ((R.vals.drop 2).take L.widths.length |>.zip (R.vals.drop (2 + L.widths.length))).flatMap
      fun q => [q.1, q.2]) (sh := R.pt)
    (HoldsL.zipFlat (All₂.takeN _ (All₂.dropN _ (HoldsL.mono hE2128 hvR))) (All₂.dropN _ (HoldsL.mono hE2128 hvR)))
    (HoldsL.mono hE28 (HoldsL.mono hE27 hpt26))
    hq28
    (fun xv => L.widths.zipIdx.flatMap fun q => ptrW L R.r xv q.1 q.2)
    (fun x xv s' c' hE hx _ => pWeights_spec hE.inv L (HoldsL.mono hE
      (HoldsL.mono ((((hE417.trans hE18).trans hE19').trans hE1921).trans hE2128) hrR)) hx)
  have hfv3 : h.ptrSeg.vars - pt.length = 6 := by rw [hptl, hps, Host.rowVars]; omega
  have ea28 : s28.cur.apos = P.a5 := by
    rw [ha28]; rfl
  have eb28 : s28.cur.sblocks = P.b3 + 1 + h.rowVars + 1 + h.strideVars := by rw [hb28]
  simp only [SegClaims.freeVars, hfv3, ea28, eb28] at hB3
  refine Spec.bind hB3 ?_
  rintro ⟨pt3, v3⟩ s29 hE29 ⟨hpt3, hv3, ha29, hb29, hq29, he29⟩
  dsimp only at hpt3 hv3
  -- the exports
  have ep29 : s29.epos = epos := by
    rw [he29, he28, he27, he26, he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13, he12,
      he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1]
  have hE1029 := hE11
  have hE1029 := hE1029.trans hE12
  have hE1029 := hE1029.trans hE13
  have hE1029 := hE1029.trans hE14
  have hE1029 := hE1029.trans hE15'
  have hE1029 := hE1029.trans hE16
  have hE1029 := hE1029.trans hE17
  have hE1029 := hE1029.trans hE18
  have hE1029 := hE1029.trans hE19'
  have hE1029 := hE1029.trans hE20
  have hE1029 := hE1029.trans hE21
  have hE1029 := hE1029.trans hE22
  have hE1029 := hE1029.trans hE23
  have hE1029 := hE1029.trans hE24
  have hE1029 := hE1029.trans hE25
  have hE1029 := hE1029.trans hE26
  have hE1029 := hE1029.trans hE27
  have hE1029 := hE1029.trans hE28
  have hE1029 := hE1029.trans hE29
  have hx := exportClaim_spec hE29.inv (HoldsL.mono hE1029 hpt1) (hv1.mono hE1029)
  rw [ep29] at hx
  refine Spec.bind hx ?_
  rintro _ s30 hE30 ⟨hc30, he30⟩
  have hE2830 := hE29.trans hE30
  have hx2 := exportClaim_spec hE30.inv (HoldsL.mono hE2830 hpt2) (hv2.mono hE2830)
  rw [he30] at hx2
  refine Spec.bind hx2 ?_
  rintro _ s31 hE31 ⟨hc31, he31⟩
  have hx3 := exportClaim_spec hE31.inv (HoldsL.mono hE31 (HoldsL.mono hE30 hpt3)) ((hv3.mono hE30).mono hE31)
  rw [he31] at hx3
  refine Spec.bind_T hx3 ?_
  rintro _ s32 hE32 _
  exact Spec.pure hE32.inv () trivial

/-- **The verdict of `verify`** at one part and one host: the program it builds accepts the streams
exactly when `VChecks` holds of the values at the stream offsets `pos` and `run` name. -/
theorem verify_accepts_iff (L : Link) (p : Part) (h : Host) (hp : L.parts = [p]) (hh : L.hosts = [h])
    (hsh : L.shared = false) (hix : L.indexed = true) (hpl : L.placement.2 = [0])
    (hwk : p.entryVars ≤ L.entryVars) (hD : 0 < L.rowDegree)
    (hhs : h.seg.vars = h.laneVars + h.strideVars) (hps : h.ptrSeg.vars = h.laneVars + 6 + h.portVars)
    (hpne : h.ports ≠ []) (hco : ∀ q ∈ h.ports, q.coordWords.length = L.coords)
    (hwd : ∀ q ∈ h.ports, ∀ w ∈ q.enWord :: q.coordWords, w < 2 ^ (h.strideVars - 6))
    (cur : Cursor) (hq : cur.squeezing = false) (epos : Nat) :
    accepts ((verify (F := bin320) L).run { cur, epos }).2.prog S ↔
      VChecks S L p h (pos L p h cur.apos cur.sblocks) (run S L p h (pos L p h cur.apos cur.sblocks)) epos :=
  accepts_iff _ cur epos (verify_spec L p h hp hh hsh hix hpl hwk hD hhs hps hpne hco hwd cur hq epos).1

#assert_std_axioms verify_spec verify_accepts_iff

end PanZk.Zkvm.TransparentLinksSpec

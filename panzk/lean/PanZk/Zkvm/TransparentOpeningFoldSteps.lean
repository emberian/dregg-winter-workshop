-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPoints

/-!
# The folds, the choices and the routing of a query, as steps

What a query of an opening computes, each part as `TransparentRun.VOp` steps on registers with the values it leaves (`*_spec`):

* `levelSteps`: one fold of a row of a fiber, `lo + f (lo + hi)` a pair, the pairs' factors given: one product a pair. With the factors all one bit
  it is the choice of one of each pair, and `muxSteps` chooses one value of a row by the bits of its place;
* `foldLevelSteps`, `stageSteps`: the folds of a stage. The point `y` after a fold is `g (x^2 + x)` of the point `x` before it, the first pair's
  factor is `x + α + β y`, and pair `u`'s is that plus a value `δ_u` that all queries share: a product and one by a constant for `y`, one for `β y`,
  and no product for the other pairs' factors;
* `pointsSteps`, `finalSteps`: the last polynomial at the point of a place, against a value;
* `routeSteps`, `pathSteps`: a digest is the left or the right of the block it is hashed in, by a bit: `0 = b (L + R) + L + cur` a value.

`TransparentOpeningQueries` puts them together for the queries of an opening and says what the values are in the verifier's terms.
-/

namespace PanZk.Zkvm.TransparentOpeningFoldSteps

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec (All₂.length)
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningPoints
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-! ## Lists of results -/

/-- A list of results made one by one from related inputs. -/
theorem mapM_rel {β γ ρ τ : Type} (R : St F → β → γ → Prop) (hR : ∀ (s s' : St F) (c : Prop) b x, Ext S s s' c → R s b x → R s' b x)
    (Q : St F → ρ → τ → Prop) (hQ : ∀ (s s' : St F) (c : Prop) b x, Ext S s s' c → Q s b x → Q s' b x)
    (f : β → VM F ρ) (val : γ → τ)
    (hf : ∀ b x (s : St F), Inv S s → R s b x → Spec S s (f b) True (fun v s' => Q s' v (val x) ∧ Same s s')) :
    ∀ (l : List β) (xs : List γ) (s : St F), Inv S s → All₂ (R s) l xs →
      Spec S s (l.mapM f) True (fun vs s' => All₂ (Q s') vs (xs.map val) ∧ Same s s')
  | [], _, s, h, hl => by
    cases hl
    rw [List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | b :: l, _, s, h, hl => by
    cases hl with | cons h1 h2 =>
    rw [List.mapM_cons]
    refine Spec.bindT (hf b _ s h h1) ?_
    rintro v s1 hE1 ⟨hv, c1, e1⟩
    refine Spec.bindT (mapM_rel R hR Q hQ f val hf l _ s1 hE1.inv (All₂.imp (fun _ _ hr => hR s s1 _ _ _ hE1 hr) h2)) ?_
    rintro vs s2 hE2 ⟨hvs, c2, e2⟩
    exact Spec.pure hE2.inv _ ⟨.cons (hQ _ _ _ _ _ hE2 hv) hvs, c2.trans c1, e2.trans e1⟩

/-- A list is related to itself where each member is. -/
theorem All₂.refl {α : Type} {R : α → α → Prop} : ∀ (l : List α), (∀ a ∈ l, R a a) → All₂ R l l
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (All₂.refl l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The values at places of streams. -/
def readL (ps : List (Nat × Nat)) : VM F (List V) := ps.mapM fun p => value (.input p.1 p.2)

def valsAt (F : ChallengeField) (S : Streams) (ps : List (Nat × Nat)) : List F.E := ps.map fun p => extAt S p.1 p.2

theorem readL_spec {s : St F} (h : Inv S s) (ps : List (Nat × Nat)) :
    Spec S s (readL ps) True (fun vs s' => HoldsL S s' vs (valsAt F S ps) ∧ Same s s') := by
  refine mapM_rel (fun _ (a b : Nat × Nat) => a = b) (fun _ _ _ _ _ _ hr => hr) (Holds S) (fun _ _ _ _ _ hE hq => hq.mono hE)
    (fun p => value (.input p.1 p.2)) (fun p => extAt S p.1 p.2) ?_ _ _ s h (All₂.refl ps fun _ _ => rfl)
  rintro p _ s1 h1 rfl
  exact (value_spec h1 (op := .input p.1 p.2) rfl).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩

/-! ## A fold of a row -/

/-- One fold of a row of a fiber: of each pair `lo + f (lo + hi)`, the pairs' factors `f` in order. -/
def levelVals : List F.E → List F.E → List F.E
  | [], _ => []
  | _ :: _, [] => []
  | _ :: _, [_] => []
  | f :: fs, lo :: hi :: rest => (lo + f * (lo + hi)) :: levelVals fs rest

def levelSteps : List V → List V → VM F (List V)
  | [], _ => pure []
  | _ :: _, [] => pure []
  | _ :: _, [_] => pure []
  | f :: fs, lo :: hi :: rest => do
    let d ← add lo hi
    let p ← mul f d
    let v ← add lo p
    let vs ← levelSteps fs rest
    pure (v :: vs)

theorem levelSteps_spec : ∀ (fs cur : List V) (fv cv : List F.E) (s : St F), Inv S s → HoldsL S s fs fv → HoldsL S s cur cv →
    Spec S s (levelSteps fs cur) True (fun vs s' => HoldsL S s' vs (levelVals fv cv) ∧ Same s s')
  | [], _, _, _, s, h, hf, _ => by cases hf; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | _ :: _, [], _, _, s, h, hf, hc => by
    cases hf; cases hc; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | _ :: _, [_], _, _, s, h, hf, hc => by
    cases hf; cases hc with | cons _ h2 => cases h2; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | f :: fs, lo :: hi :: rest, _, _, s, h, hf, hc => by
    cases hf with | cons hf1 hf2 =>
    cases hc with | cons hlo h2 => cases h2 with | cons hhi hr =>
    refine Spec.bindT (add_spec h hlo hhi) ?_
    rintro d s1 hE1 ⟨hd, c1, e1⟩
    refine Spec.bindT (mul_spec hE1.inv (hf1.mono hE1) hd) ?_
    rintro p s2 hE2 ⟨hp, c2, e2⟩
    refine Spec.bindT (add_spec hE2.inv ((hlo.mono hE1).mono hE2) hp) ?_
    rintro v s3 hE3 ⟨hv, c3, e3⟩
    refine Spec.bindT (levelSteps_spec fs rest _ _ s3 hE3.inv (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hf2)))
      (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hr)))) ?_
    rintro vs s4 hE4 ⟨hvs, c4, e4⟩
    exact Spec.pure hE4.inv _ ⟨.cons (hv.mono hE4) hvs, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩

/-! ## One of a row, by the bits of its place -/

def muxVals : List F.E → List F.E → List F.E
  | [], cur => cur
  | b :: bs, cur => muxVals bs (levelVals (List.replicate (cur.length / 2) b) cur)

def muxSteps : List V → List V → VM F (List V)
  | [], cur => pure cur
  | b :: bs, cur => do muxSteps bs (← levelSteps (List.replicate (cur.length / 2) b) cur)

theorem muxSteps_spec : ∀ (bs cur : List V) (bv cv : List F.E) (s : St F), Inv S s → HoldsL S s bs bv → HoldsL S s cur cv →
    Spec S s (muxSteps bs cur) True (fun vs s' => HoldsL S s' vs (muxVals bv cv) ∧ Same s s')
  | [], _, _, _, s, h, hb, hc => by cases hb; exact Spec.pure h _ ⟨hc, rfl, rfl⟩
  | b :: bs, cur, _, cv, s, h, hb, hc => by
    cases hb with | cons hb1 hb2 =>
    have hl : cur.length = cv.length := All₂.length hc
    refine Spec.bindT (levelSteps_spec _ cur _ cv s h (All₂.replicate hb1 (cur.length / 2)) hc) ?_
    rintro nx s1 hE1 ⟨hn, c1, e1⟩
    rw [hl] at hn
    exact (muxSteps_spec bs nx _ _ s1 hE1.inv (HoldsL.mono hE1 hb2) hn).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1, hq.2.1.trans c1, hq.2.2.trans e1⟩

/-! ## The folds of a stage -/

/-- The point after a fold: `g (x^2 + x)`. -/
def chainY (g x : F.E) : F.E := 0 + g * (x * x + x)

/-- The first pair's factor: `x + α + β y`. -/
def facOf (x a b y : F.E) : F.E := 0 + 1 * x + 1 * a + 1 * (b * y)

/-- One fold of a stage from the point `x` of its first pair: the point after it and the row after it. -/
def foldLevelVal (p : F.E × F.E × F.E × List F.E) (x : F.E) (cur : List F.E) : F.E × List F.E :=
  (chainY p.1 x, levelVals (facOf x p.2.1 p.2.2.1 (chainY p.1 x) :: p.2.2.2.map (facOf x p.2.1 p.2.2.1 (chainY p.1 x) + ·)) cur)

def foldLevelSteps (p : F.E × V × V × List V) (x : V) (cur : List V) : VM F (V × List V) := do
  let q ← mul x x
  let v ← add q x
  let y ← scale p.1 v
  let t ← mul p.2.2.1 y
  let φ ← lin 0 [(x, 1), (p.2.1, 1), (t, 1)]
  let ds ← p.2.2.2.mapM fun δ => add φ δ
  let cur' ← levelSteps (φ :: ds) cur
  pure (y, cur')

/-- A fold's constant, coins and shared values, in registers. -/
def LevelRel (S : Streams) (s : St F) (p : F.E × V × V × List V) (q : F.E × F.E × F.E × List F.E) : Prop :=
  p.1 = q.1 ∧ Holds S s p.2.1 q.2.1 ∧ Holds S s p.2.2.1 q.2.2.1 ∧ HoldsL S s p.2.2.2 q.2.2.2

theorem LevelRel.mono (s s' : St F) (c : Prop) (p : F.E × V × V × List V) (q : F.E × F.E × F.E × List F.E) (h : Ext S s s' c)
    (hp : LevelRel S s p q) : LevelRel S s' p q :=
  ⟨hp.1, hp.2.1.mono h, hp.2.2.1.mono h, HoldsL.mono h hp.2.2.2⟩

theorem foldLevelSteps_spec {s : St F} (h : Inv S s) {p : F.E × V × V × List V} {q : F.E × F.E × F.E × List F.E} (hp : LevelRel S s p q)
    {x : V} {xv : F.E} (hx : Holds S s x xv) {cur : List V} {cv : List F.E} (hc : HoldsL S s cur cv) :
    Spec S s (foldLevelSteps p x cur) True
      (fun r s' => Holds S s' r.1 (foldLevelVal q xv cv).1 ∧ HoldsL S s' r.2 (foldLevelVal q xv cv).2 ∧ Same s s') := by
  obtain ⟨hg, ha, hb, hδ⟩ := hp
  unfold foldLevelSteps
  refine Spec.bindT (mul_spec h hx hx) ?_
  rintro sq s1 hE1 ⟨hsq, c1, e1⟩
  refine Spec.bindT (add_spec hE1.inv hsq (hx.mono hE1)) ?_
  rintro v s2 hE2 ⟨hv, c2, e2⟩
  refine Spec.bindT (lin_spec' hE2.inv 0 (ts := [(v, p.1)]) (xs := [xv * xv + xv]) (.cons hv .nil)) ?_
  rintro y s3 hE3 ⟨hy, c3, e3⟩
  have hy' : Holds S s3 y (chainY q.1 xv) := by rw [← hg]; exact hy
  have hE13 : Ext S s s3 True := ((hE1.trans hE2).trans hE3).congr (by simp)
  refine Spec.bindT (mul_spec hE3.inv (hb.mono hE13) hy') ?_
  rintro t s4 hE4 ⟨ht, c4, e4⟩
  have hE14 : Ext S s s4 True := (hE13.trans hE4).congr (by simp)
  refine Spec.bindT (lin_spec' hE4.inv 0 (ts := [(x, 1), (p.2.1, 1), (t, 1)]) (xs := [xv, q.2.1, q.2.2.1 * chainY q.1 xv])
    (.cons (hx.mono hE14) (.cons (ha.mono hE14) (.cons ht .nil)))) ?_
  rintro φ s5 hE5 ⟨hφ, c5, e5⟩
  have hφ' : Holds S s5 φ (facOf xv q.2.1 q.2.2.1 (chainY q.1 xv)) := hφ
  have hE15 : Ext S s s5 True := (hE14.trans hE5).congr (by simp)
  refine Spec.bindT (mapM_rel (fun s' (a : V) (b : F.E) => Holds S s' a b ∧ Holds S s' φ (facOf xv q.2.1 q.2.2.1 (chainY q.1 xv)))
    (fun _ _ _ _ _ hE hr => ⟨hr.1.mono hE, hr.2.mono hE⟩) (Holds S) (fun _ _ _ _ _ hE hq => hq.mono hE) (fun δ => add φ δ)
    (fun d => facOf xv q.2.1 q.2.2.1 (chainY q.1 xv) + d) ?_ p.2.2.2 q.2.2.2 s5 hE5.inv
    (All₂.imp (fun _ _ hr => ⟨hr.mono hE15, hφ'⟩) hδ)) ?_
  · rintro δ d s' h' ⟨hd, hf⟩
    exact (add_spec h' hf hd).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  rintro ds s6 hE6 ⟨hds, c6, e6⟩
  have hE16 : Ext S s s6 True := (hE15.trans hE6).congr (by simp)
  refine Spec.bindT (levelSteps_spec (φ :: ds) cur _ cv s6 hE6.inv (.cons (hφ'.mono hE6) hds) (HoldsL.mono hE16 hc)) ?_
  rintro cur' s7 hE7 ⟨hcur, c7, e7⟩
  exact Spec.pure hE7.inv _ ⟨((hy'.mono hE4).mono hE5 |>.mono hE6).mono hE7, hcur, by rw [c7, c6, c5, c4, c3, c2, c1],
    by rw [e7, e6, e5, e4, e3, e2, e1]⟩

/-- The folds of a stage from the point `x` of its first pair: the point of the folded place and the rows' last. -/
def stageVal : List (F.E × F.E × F.E × List F.E) → F.E → List F.E → F.E × List F.E
  | [], x, cur => (x, cur)
  | p :: ps, x, cur => stageVal ps (foldLevelVal p x cur).1 (foldLevelVal p x cur).2

def stageSteps : List (F.E × V × V × List V) → V → List V → VM F (V × List V)
  | [], x, cur => pure (x, cur)
  | p :: ps, x, cur => do
    let r ← foldLevelSteps p x cur
    stageSteps ps r.1 r.2

theorem stageSteps_spec : ∀ (ps : List (F.E × V × V × List V)) (qs : List (F.E × F.E × F.E × List F.E)) (x : V) (xv : F.E) (cur : List V)
    (cv : List F.E) (s : St F), Inv S s → All₂ (LevelRel S s) ps qs → Holds S s x xv → HoldsL S s cur cv →
    Spec S s (stageSteps ps x cur) True
      (fun r s' => Holds S s' r.1 (stageVal qs xv cv).1 ∧ HoldsL S s' r.2 (stageVal qs xv cv).2 ∧ Same s s')
  | [], _, _, _, _, _, s, h, hp, hx, hc => by cases hp; exact Spec.pure h _ ⟨hx, hc, rfl, rfl⟩
  | p :: ps, _, x, xv, cur, cv, s, h, hp, hx, hc => by
    cases hp with | cons hp1 hp2 =>
    refine Spec.bindT (foldLevelSteps_spec h hp1 hx hc) ?_
    rintro r s1 hE1 ⟨hr1, hr2, c1, e1⟩
    exact (stageSteps_spec ps _ r.1 _ r.2 _ s1 hE1.inv (All₂.imp (fun _ _ hq => LevelRel.mono _ _ _ _ _ hE1 hq) hp2) hr1 hr2).conseq Iff.rfl
      fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1.trans c1, hq.2.2.2.trans e1⟩

/-! ## The last polynomial at a place's point -/

/-- The points of a place at the steps from the first on: each `g (x^2 + x)` of the one before. -/
def pointsVal : List F.E → F.E → List F.E
  | [], x => [x]
  | g :: gs, x => x :: pointsVal gs (chainY g x)

def pointsSteps : List F.E → V → VM F (List V)
  | [], x => pure [x]
  | g :: gs, x => do
    let q ← mul x x
    let v ← add q x
    let y ← scale g v
    let rest ← pointsSteps gs y
    pure (x :: rest)

theorem pointsSteps_spec : ∀ (gs : List F.E) (x : V) (xv : F.E) (s : St F), Inv S s → Holds S s x xv →
    Spec S s (pointsSteps gs x) True (fun vs s' => HoldsL S s' vs (pointsVal gs xv) ∧ Same s s')
  | [], _, _, s, h, hx => Spec.pure h _ ⟨.cons hx .nil, rfl, rfl⟩
  | g :: gs, x, xv, s, h, hx => by
    refine Spec.bindT (mul_spec h hx hx) ?_
    rintro sq s1 hE1 ⟨hsq, c1, e1⟩
    refine Spec.bindT (add_spec hE1.inv hsq (hx.mono hE1)) ?_
    rintro v s2 hE2 ⟨hv, c2, e2⟩
    refine Spec.bindT (lin_spec' hE2.inv 0 (ts := [(v, g)]) (xs := [xv * xv + xv]) (.cons hv .nil)) ?_
    rintro y s3 hE3 ⟨hy, c3, e3⟩
    refine Spec.bindT (pointsSteps_spec gs y (chainY g xv) s3 hE3.inv hy) ?_
    rintro rest s4 hE4 ⟨hr, c4, e4⟩
    exact Spec.pure hE4.inv _ ⟨.cons ((((hx.mono hE1).mono hE2).mono hE3).mono hE4) hr, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩

theorem pointsVal_length : ∀ (gs : List F.E) (x : F.E), (pointsVal gs x).length = gs.length + 1
  | [], _ => rfl
  | _ :: gs, x => by rw [pointsVal, List.length_cons, pointsVal_length gs, List.length_cons]

/-- The last polynomial at the points `xs`: its low coefficients as a multilinear's at all but the last point, and the high one times the last. -/
def finalAt (xs cs : List F.E) (high : F.E) : F.E :=
  sumE (monoAt (xs.take (xs.length - 1)) cs) + high * xs.getD (xs.length - 1) 0

/-- The last polynomial, of coefficients `cs` and `high`, at the point `x` of a place and the steps after it, is `v`. -/
def finalSteps (gs : List F.E) (cs : List V) (high x v : V) : VM F Unit := do
  let xs ← pointsSteps gs x
  let e ← monoSteps (xs.take gs.length) cs
  let e0 ← TransparentVm.sum e
  let h ← mul high (xs.getD gs.length 0)
  let t ← add e0 h
  assertEq t v

theorem finalSteps_spec {s : St F} (h : Inv S s) (gs : List F.E) {cs : List V} {cv : List F.E} {high x v : V} {hv xv vv : F.E}
    (hcs : HoldsL S s cs cv) (hh : Holds S s high hv) (hx : Holds S s x xv) (hvv : Holds S s v vv) :
    Spec S s (finalSteps gs cs high x v) (finalAt (pointsVal gs xv) cv hv = vv) (fun _ s' => Same s s') := by
  unfold finalSteps
  refine Spec.bindT (pointsSteps_spec gs x xv s h hx) ?_
  rintro xs s1 hE1 ⟨hxs, c1, e1⟩
  have hxl : (pointsVal gs xv).length = gs.length + 1 := pointsVal_length gs xv
  refine Spec.bindT (monoSteps_spec (xs.take gs.length) _ cs _ s1 hE1.inv (HoldsL.take hxs gs.length) (HoldsL.mono hE1 hcs)) ?_
  rintro e s2 hE2 ⟨he, c2, e2⟩
  refine Spec.bindT (sum_spec hE2.inv he) ?_
  rintro e0 s2' hE2' ⟨he1, c2', e2'⟩
  have hlast : Holds S s2' (xs.getD gs.length 0) ((pointsVal gs xv).getD gs.length 0) :=
    ((All₂.getD hxs 0 0 gs.length (by rw [All₂.length hxs, hxl]; omega)).mono hE2).mono hE2'
  refine Spec.bindT (mul_spec hE2'.inv (((hh.mono hE1).mono hE2).mono hE2') hlast) ?_
  rintro hp s3 hE3 ⟨hhp, c3, e3⟩
  refine Spec.bindT (add_spec hE3.inv (he1.mono hE3) hhp) ?_
  rintro t s4 hE4 ⟨ht, c4, e4⟩
  refine (assertEq_spec hE4.inv ht (((((hvv.mono hE1).mono hE2).mono hE2').mono hE3).mono hE4)).conseq ?_ ?_
  · unfold finalAt
    rw [hxl, Nat.add_sub_cancel]
  · rintro _ s5 - ⟨c5, e5⟩
    exact ⟨by rw [c5, c4, c3, c2', c2, c1], by rw [e5, e4, e3, e2', e2, e1]⟩

/-! ## The routing of a digest -/

/-- `0 = b (L + R) + L + cur` for each value `(cur, L, R)` of a digest. -/
def RouteOk (b : F.E) : List (F.E × F.E × F.E) → Prop
  | [] => True
  | t :: ts => (0 + 1 * (b * (t.2.1 + t.2.2)) + 1 * t.2.1 + 1 * t.1 = 0) ∧ RouteOk b ts

def routeSteps (b : V) : List (V × V × V) → VM F Unit
  | [] => pure ()
  | t :: ts => do
    let d ← add t.2.1 t.2.2
    let p ← mul b d
    let z ← lin 0 [(p, 1), (t.2.1, 1), (t.1, 1)]
    assertZero z
    routeSteps b ts

/-- Three registers and the values they hold. -/
abbrev Holds3 (S : Streams) (s : St F) (p : V × V × V) (q : F.E × F.E × F.E) : Prop :=
  Holds S s p.1 q.1 ∧ Holds S s p.2.1 q.2.1 ∧ Holds S s p.2.2 q.2.2

theorem routeSteps_spec {b : V} {bv : F.E} : ∀ (ts : List (V × V × V)) (tv : List (F.E × F.E × F.E)) (s : St F), Inv S s → Holds S s b bv →
    All₂ (Holds3 S s) ts tv → Spec S s (routeSteps b ts) (RouteOk bv tv) (fun _ s' => Same s s')
  | [], _, s, h, _, ht => by
    cases ht
    exact Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, _, s, h, hb, ht => by
    cases ht with | cons h1 h2 =>
    obtain ⟨hc, hl, hr⟩ := h1
    refine Spec.bindT (add_spec h hl hr) ?_
    rintro d s1 hE1 ⟨hd, c1, e1⟩
    refine Spec.bindT (mul_spec hE1.inv (hb.mono hE1) hd) ?_
    rintro p s2 hE2 ⟨hp, c2, e2⟩
    have hE12 : Ext S s s2 True := (hE1.trans hE2).congr (by simp)
    refine Spec.bindT (lin_spec' hE2.inv 0 (ts := [(p, 1), (t.2.1, 1), (t.1, 1)]) (.cons hp (.cons (hl.mono hE12) (.cons (hc.mono hE12) .nil)))) ?_
    rintro z s3 hE3 ⟨hz, c3, e3⟩
    have hE13 : Ext S s s3 True := (hE12.trans hE3).congr (by simp)
    refine Spec.bind (assertZero_spec hE3.inv hz) ?_
    rintro _ s4 hE4 ⟨c4, e4⟩
    exact (routeSteps_spec ts _ s4 hE4.inv ((hb.mono hE13).mono hE4)
      (All₂.imp (fun _ _ hq => ⟨(hq.1.mono hE13).mono hE4, (hq.2.1.mono hE13).mono hE4, (hq.2.2.mono hE13).mono hE4⟩) h2)).conseq Iff.rfl
      fun _ _ _ hq => ⟨by rw [hq.1, c4, c3, c2, c1], by rw [hq.2, e4, e3, e2, e1]⟩

/-- Two lists are equal value by value. -/
def EqL : List F.E → List F.E → Prop
  | [], _ => True
  | _ :: _, [] => True
  | x :: xs, y :: ys => x = y ∧ EqL xs ys

def eqSteps : List V → List V → VM F Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | x :: xs, y :: ys => do
    assertEq x y
    eqSteps xs ys

theorem eqSteps_spec : ∀ (xs ys : List V) (xv yv : List F.E) (s : St F), Inv S s → HoldsL S s xs xv → HoldsL S s ys yv →
    Spec S s (eqSteps xs ys) (EqL xv yv) (fun _ s' => Same s s')
  | [], _, _, _, s, h, hx, _ => by cases hx; exact Spec.pure h _ ⟨rfl, rfl⟩
  | _ :: _, [], _, _, s, h, hx, hy => by cases hx; cases hy; exact Spec.pure h _ ⟨rfl, rfl⟩
  | x :: xs, y :: ys, _, _, s, h, hx, hy => by
    cases hx with | cons hx1 hx2 =>
    cases hy with | cons hy1 hy2 =>
    refine Spec.bind (assertEq_spec h hx1 hy1) ?_
    rintro _ s1 hE1 ⟨c1, e1⟩
    exact (eqSteps_spec xs ys _ _ s1 hE1.inv (HoldsL.mono hE1 hx2) (HoldsL.mono hE1 hy2)).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1.trans c1, hq.2.trans e1⟩

/-! ## The indices of a place -/

/-- The indices of a place's nodes from its bits, the low one first: `idx_l = b_l + X idx_(l+1)`, `X` the constant `xc`. -/
def chainVals (xc : F.E) : List F.E → List F.E
  | [] => []
  | [b] => [b]
  | b :: b' :: bs => (0 + 1 * b + xc * (chainVals xc (b' :: bs)).getD 0 0) :: chainVals xc (b' :: bs)

def chainSteps (xc : F.E) : List V → VM F (List V)
  | [] => pure []
  | [b] => pure [b]
  | b :: b' :: bs => do
    let rest ← chainSteps xc (b' :: bs)
    let i ← lin 0 [(b, 1), (rest.getD 0 0, xc)]
    pure (i :: rest)

theorem chainVals_length (xc : F.E) : ∀ l : List F.E, (chainVals xc l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b' :: bs => by rw [chainVals, List.length_cons, chainVals_length xc (b' :: bs)]; rfl

theorem chainSteps_spec (xc : F.E) : ∀ (bs : List V) (bv : List F.E) (s : St F), Inv S s → HoldsL S s bs bv →
    Spec S s (chainSteps xc bs) True (fun vs s' => HoldsL S s' vs (chainVals xc bv) ∧ Same s s')
  | [], _, s, h, hb => by cases hb; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | [_], _, s, h, hb => by
    cases hb with | cons h1 h2 => cases h2; exact Spec.pure h _ ⟨.cons h1 .nil, rfl, rfl⟩
  | b :: b' :: bs, _, s, h, hb => by
    cases hb with | cons h1 h2 =>
    cases h2 with | cons h2 h3 =>
    refine Spec.bindT (chainSteps_spec xc (b' :: bs) _ s h (.cons h2 h3)) ?_
    rintro rest s1 hE1 ⟨hr, c1, e1⟩
    have h0 := All₂.getD hr 0 0 0 (by rw [All₂.length hr, chainVals_length]; exact Nat.succ_pos _)
    refine Spec.bindT (lin_spec' hE1.inv 0 (ts := [(b, 1), (rest.getD 0 0, xc)]) (.cons (h1.mono hE1) (.cons h0 .nil))) ?_
    rintro i s2 hE2 ⟨hi, c2, e2⟩
    exact Spec.pure hE2.inv _ ⟨.cons hi (HoldsL.mono hE2 hr), c2.trans c1, e2.trans e1⟩

theorem All₂.append {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β}, All₂ R as bs →
    All₂ R as' bs' → All₂ R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (All₂.append h2 h)

#assert_std_axioms chainSteps_spec

#assert_std_axioms mapM_rel readL_spec levelSteps_spec muxSteps_spec foldLevelSteps_spec stageSteps_spec pointsSteps_spec finalSteps_spec
  routeSteps_spec eqSteps_spec

end PanZk.Zkvm.TransparentOpeningFoldSteps

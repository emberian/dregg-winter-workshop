-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgSlab
import Dsig.Compiler.LoopSupercompile
import Dsig.Compiler.SkewLoopWire

/-!
# Tail-controlled word regions as a skew mosaic

An RVSDG θ body takes the carries and returns a continuation flag followed by
the new carries. Both outgoing edges evaluate the same body. The back edge
asserts that its flag is nonzero, the exit edge that it is zero. Only the
selected edge has a witness. The single application of a subregion below
is independent of the number of visits.
-/

namespace Dsig.Compiler.RvsdgSkewMosaic

open Dsig.Piop Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-- One application of the body, retaining the carries on exactly one edge. -/
def guarded (n : Nat) (again : Bool) (g : WRegion) : WRegion :=
  .mk (sorts n)
    [.theta 1 (inps n) g, .const64 0#64,
     .cmpOp (if again then .ne else .eq) (.out 0 0) (.out 1 0), .assertNz (.out 2 0)]
    ((List.range n).map fun i => .out 0 (i + 1))

def identity (n : Nat) : WRegion := .mk (sorts n) [] (inps n)

variable {n : Nat} {g : WRegion} {xs ys : List Word64} {s t : WExecState}

private theorem args_all (hx : xs.length = n) :
    (inps n).mapM (getWVal (xs.map .w64) []) = some (xs.map .w64) := by
  simpa [hx] using inps_eval xs [] []

private theorem identity_eval (hx : xs.length = n) (s : WExecState) :
    (identity n).eval (xs.map .w64) s true = some (xs.map .w64, s) :=
  eval_mk (vs := []) (by simp [sorts, hx]) rfl (args_all hx)

private theorem guarded_fail (hx : xs.length = n) (b : Bool)
    (he : g.eval (xs.map .w64) s true = none) :
    (guarded n b g).eval (xs.map .w64) s true = none := by
  rw [guarded, Loop.eval_mk, ite_eq_left (by simp [sorts, hx])]
  simp only [evalWNodes, evalWNode, args_all hx, Loop.iterate_one, he, Option.bind_none]

private theorem guarded_eval (hx : xs.length = n) (hy : ys.length = n) (b : Bool) (c : Word64)
    (he : g.eval (xs.map .w64) s true = some ((c :: ys).map .w64, t)) :
    (guarded n b g).eval (xs.map .w64) s true =
      if (c != 0#64) = b then some (ys.map .w64, t) else none := by
  have out : ∀ rest : List (List WVal),
      ((List.range n).map (fun i => WPort.out 0 (i + 1))).mapM
        (getWVal (xs.map .w64) ((.w64 c :: ys.map .w64) :: rest)) = some (ys.map .w64) := by
    intro rest
    rw [Loop.mapM_map']
    exact Loop.range_get _ n (by simp [hy])
  have test : (if b then WCmpOp.ne else .eq).eval c 0#64 = decide ((c != 0#64) = b) := by
    cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [WCmpOp.eval]
  rw [guarded, Loop.eval_mk, ite_eq_left (by simp [sorts, hx])]
  simp only [evalWNodes, evalWNode, args_all hx, Loop.iterate_one, he,
    List.nil_append, List.cons_append, getWVal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.map_cons, Option.bind_eq_bind, Option.bind_some, WVal.asWord64, test]
  by_cases h : (c != 0#64) = b
  · rw [ite_eq_left h]
    simp only [decide_eq_true h, ite_true, show ((1#64 : Word64) == 0#64) = false by decide,
      Bool.and_false, Bool.false_eq_true, ite_false, Option.bind_some, out, Option.map_some]
  · rw [ite_eq_right h]
    simp [h]


variable {T : List (List Word64)} {C : SlabCircuit}

open Slab SlabGadgets in
/-- `compileOpt`'s statement starts in an empty state. The lowering theorem
also yields the same result words in every state with the same tables.
This matters when a loop threads state from one visit to the next. -/
private theorem transfer {pub : List Nat} (hc : compileOpt T pub g = some C)
    (hx : xs.length = g.inputs.length) (hs : s.tables = T) {u : List WVal}
    (he : g.eval (xs.map .w64) s true = some (u, t)) (s' : WExecState) (hs' : s'.tables = T) :
    ∃ t', t'.tables = T ∧ g.eval (xs.map .w64) s' true = some (u, t') := by
  unfold compileOpt compile at hc
  rw [optimize_inputs] at hc
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hc
  obtain ⟨_, o, ho, _⟩ := hc
  generalize hn : g.inputs.length = m at *
  have hinv : (({ next := m } : St)).Inv (decls T) := {
    rows := fun _ h => nomatch h
    muls := fun _ h => nomatch h
    reads := fun _ h => nomatch h
    carries := fun _ _ _ _ h => by simp at h
    ands := fun _ _ _ h => by simp at h
    divs := fun _ _ _ h => by simp at h
    words := fun _ _ h => by simp at h }
  have hb : allBounded (inputs m) m := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact ⟨bounded_word (List.mem_range.mp hi), fun _ h => nomatch h⟩
  have hok : ∀ w, allOk (inputs m) w := fun w v hv => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact fun _ h => nomatch h
  obtain ⟨⟨a⟩, _⟩ := lowerR_lowers (Opt.optimize g) (inputs m) (SlabLin.const ones)
    { next := m } o ho hinv (bounded_const _ _) hb
  let w : Wit := fun i => xs.getD i 0#64
  have hw : (List.range m).map w = xs := by
    apply List.ext_getElem (by simp [hx])
    intro i h1 h2
    simp [w, h2]
  obtain ⟨w', ha, hsat⟩ := a.complete w
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
    ⟨hok w, .inr (.inr ⟨rfl, s, hs, by
      dsimp only
      rw [inputs_sems, hw, Opt.optimize_eval, he]
      rfl⟩)⟩
  have hw' : (List.range m).map w' = xs :=
    (List.map_congr_left fun i hi => ha i (List.mem_range.mp hi)).trans hw
  obtain ⟨_, hr⟩ := a.sound w' hsat (hok w')
  obtain ⟨_, _, h1⟩ := hr rfl s hs
  obtain ⟨v, hv, h2⟩ := hr rfl s' hs'
  rw [inputs_sems, hw', Opt.optimize_eval] at h1 h2
  rw [he] at h1
  exact ⟨v, hv, by rw [show u = _ from congrArg Prod.fst (Option.some.inj h1)]; exact h2⟩


private theorem full_public (hx : xs.length = n) :
    (List.range n).map (fun i => xs.getD i 0#64) = xs := by
  apply List.ext_getElem (by simp [hx])
  intro i h1 h2
  simp [h2]

private theorem eval_iff (hc : Slab.compileOpt T (List.range n) g = some C)
    (hn : g.inputs.length = n) (hx : xs.length = n) (hs : s.tables = T) :
    (∃ w, C.Sat (xs ++ ys) w) ↔
      ∃ t : WExecState, t.tables = T ∧ g.eval (xs.map .w64) s true = some (ys.map .w64, t) := by
  rw [Slab.compileOpt_sat_iff hc]
  constructor
  · rintro ⟨us, hu, vs, v, he, hp⟩
    rw [full_public (hu.trans hn)] at hp
    obtain ⟨rfl, rfl⟩ := List.append_inj hp (hx.trans (hu.trans hn).symm)
    exact transfer hc hu rfl he s hs
  · rintro ⟨v, _, he⟩
    obtain ⟨t, _, h⟩ := transfer hc (hx.trans hn.symm) hs he (WExecState.empty T) rfl
    exact ⟨xs, hx.trans hn.symm, ys, t, h, by rw [full_public hx]⟩

private theorem w64_inj {us vs : List Word64} (h : us.map WVal.w64 = vs.map .w64) : us = vs := by
  simpa [List.map_map, Function.comp_def, WVal.asWord64] using congrArg (List.map WVal.asWord64) h

private theorem identity_iff (hc : Slab.compileOpt T (List.range n) (identity n) = some C)
    (hx : xs.length = n) :
    (∃ w, C.Sat (xs ++ ys) w) ↔ xs = ys := by
  rw [eval_iff hc (by simp [identity, WRegion.inputs, sorts]) hx
    (s := WExecState.empty T) rfl]
  constructor
  · rintro ⟨_, _, h⟩
    rw [identity_eval hx] at h
    exact w64_inj (congrArg Prod.fst (Option.some.inj h))
  · rintro rfl
    exact ⟨_, rfl, identity_eval hx _⟩

private theorem guarded_iff {b : Bool}
    (hc : Slab.compileOpt T (List.range n) (guarded n b g) = some C)
    (ho : g.outputs.length = n + 1) (hx : xs.length = n) (hs : s.tables = T) :
    (∃ w, C.Sat (xs ++ ys) w) ↔
      ∃ (c : Word64) (t : WExecState), (c != 0#64) = b ∧ t.tables = T ∧
        g.eval (xs.map .w64) s true = some ((c :: ys).map .w64, t) := by
  rw [eval_iff hc (by simp [guarded, WRegion.inputs, sorts]) hx hs]
  cases he : g.eval (xs.map .w64) s true with
  | none => simp [guarded_fail hx b he]
  | some q =>
    obtain ⟨us, hu, hul⟩ := Opt.region_words g xs s true q.1 q.2 he
    rw [ho] at hul
    cases us with
    | nil => simp at hul
    | cons c zs =>
      have hz : zs.length = n := by simpa using hul
      have he' : g.eval (xs.map .w64) s true = some ((c :: zs).map .w64, q.2) := by
        rw [he, ← hu]
      rw [guarded_eval hx hz b c he']
      constructor
      · rintro ⟨t, ht, h⟩
        split at h
        · rename_i hb
          obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj h)
          rw [← w64_inj h₁]
          rw [← h₂] at ht
          exact ⟨c, q.2, hb, ht, by rw [← hu]⟩
        · cases h
      · rintro ⟨d, t, hd, ht, h⟩
        have h₁ : c :: zs = d :: ys :=
          w64_inj (hu.symm.trans (congrArg Prod.fst (Option.some.inj h)))
        obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        have h₂ : q.2 = t := congrArg Prod.snd (Option.some.inj h)
        exact ⟨t, ht, by rw [ite_eq_left hd, h₂]⟩


/-- The last invocation returns zero. Every earlier invocation must return
a nonzero flag. Here and below, `k` counts back edges, hence `k + 1` visits. -/
def WTurns (g : WRegion) : Nat → List Word64 → WExecState → List Word64 → Prop
  | 0, xs, s, ys => ∃ t, g.eval (xs.map .w64) s true = some ((0#64 :: ys).map .w64, t)
  | k+1, xs, s, ys => ∃ (c : Word64) (zs : List Word64) (t : WExecState), c ≠ 0#64 ∧
      g.eval (xs.map .w64) s true = some ((c :: zs).map .w64, t) ∧ WTurns g k zs t ys

/-- The RVSDG source relation keeps the store from each body evaluation.
A finite prefix ending with a nonzero flag does not satisfy this relation. -/
def Turns (T : List (List Word64)) (r : RvsdgRegion Word64) :
    Nat → List Word64 → LinStore Word64 → List Word64 → Prop
  | 0, xs, σ, ys => (evalRegion (wordEnv T) r xs σ).1 = 0#64 :: ys
  | k+1, xs, σ, ys => ∃ (c : Word64) (zs : List Word64), c ≠ 0#64 ∧
      (evalRegion (wordEnv T) r xs σ).1 = c :: zs ∧
      Turns T r k zs (evalRegion (wordEnv T) r xs σ).2 ys

variable {r : RvsdgRegion Word64} {σ : LinStore Word64} {k : Nat}

/-- A terminating trace agrees with the original bounded evaluator at every
sufficient budget. No such budget is used in compilation. -/
theorem Turns.evalTheta {m : Nat} (h : Turns T r k xs σ ys) (hm : k < m) :
    (evalThetaSteps (wordEnv T) r m xs σ).1 = ys := by
  induction k generalizing m xs σ with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Turns] at h
      rw [evalThetaSteps]
      simp only [h]
      rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨c, zs, hc, h₁, h₂⟩ := h
      have hn : c.toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq e)
      rw [evalThetaSteps]
      have hf : ((wordEnv T).valToIndex c == 0) = false := beq_eq_false_iff_ne.mpr hn
      simp only [h₁, List.getElem?_cons_zero, Option.getD_some, hf,
        Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
      exact ih h₂ (Nat.lt_of_succ_lt_succ hm)

private theorem arity (ho : g.outputs.length = n + 1) {c : Word64}
    (he : g.eval (xs.map .w64) s true = some ((c :: ys).map .w64, t)) : ys.length = n := by
  obtain ⟨us, hu, hul⟩ := Opt.region_words g xs s true _ t he
  rw [← w64_inj hu, ho] at hul
  simpa using hul

private theorem turns_iff (hg : toWRegion T r = some g) (ho : g.outputs.length = r.numInputs + 1)
    (hx : xs.length = r.numInputs) (hr : Rel T σ s) :
    WTurns g k xs s ys ↔ Turns T r k xs σ ys := by
  induction k generalizing s xs σ with
  | zero =>
    obtain ⟨t, _, ht⟩ := toWRegion_eval hg xs hx σ hr
    rw [WTurns, Turns, ht]
    constructor
    · rintro ⟨_, h⟩
      exact w64_inj (congrArg Prod.fst (Option.some.inj h))
    · intro h
      exact ⟨t, by rw [h]⟩
  | succ k ih =>
    obtain ⟨t, ht, he⟩ := toWRegion_eval hg xs hx σ hr
    rw [WTurns, Turns, he]
    constructor
    · rintro ⟨c, zs, u, hc, hu, h⟩
      obtain ⟨h₁, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      exact ⟨c, zs, hc, w64_inj h₁, (ih (arity ho (he.trans hu)) ht).mp h⟩
    · rintro ⟨c, zs, hc, h₁, h⟩
      rw [h₁] at he
      exact ⟨c, zs, t, hc, by rw [h₁], (ih (arity ho he) ht).mpr h⟩


open SkewMosaic SkewLoop

private theorem tables {b : Bool}
    (hc : Slab.compileOpt T (List.range n) (guarded n b g) = some C)
    (hx : xs.length = n) (hy : ys.length = n) (hs : s.tables = T)
    {c : Word64} (hb : (c != 0#64) = b)
    (he : g.eval (xs.map .w64) s true = some ((c :: ys).map .w64, t)) :
    t.tables = T := by
  have h := (guarded_eval hx hy b c he).trans (ite_eq_left hb)
  obtain ⟨v, hv, h'⟩ := transfer hc (by simp [guarded, WRegion.inputs, sorts, hx]) hs h s hs
  rw [h] at h'
  rwa [(Prod.mk.inj (Option.some.inj h')).2]

private theorem walk_iff {B E : SlabCircuit}
    (hb : Slab.compileOpt T (List.range n) (guarded n true g) = some B)
    (he : Slab.compileOpt T (List.range n) (guarded n false g) = some E)
    (ho : g.outputs.length = n + 1) (hx : xs.length = n) (hs : s.tables = T) :
    Walk n B E k xs ys ↔ WTurns g k xs s ys := by
  induction k generalizing xs s with
  | zero =>
    rw [WTurns]
    constructor
    · intro h
      cases h with
      | stop ha =>
        obtain ⟨c, t, hc, _, ht⟩ := (guarded_iff he ho hx hs).mp ha.2.2
        have h0 : c = 0#64 := by simpa using hc
        exact ⟨t, by rwa [← h0]⟩
    · rintro ⟨t, ht⟩
      have hy := arity ho ht
      exact .stop ⟨hx, hy, (guarded_iff he ho hx hs).mpr
        ⟨0#64, t, rfl, tables he hx hy hs rfl ht, ht⟩⟩
  | succ k ih =>
    rw [WTurns]
    constructor
    · intro h
      cases h with
      | more ha h =>
        obtain ⟨c, t, hc, ht, h₁⟩ := (guarded_iff hb ho hx hs).mp ha.2.2
        exact ⟨c, _, t, bne_iff_ne.mp hc, h₁, (ih ha.2.1 ht).mp h⟩
    · rintro ⟨c, zs, t, hc, ht, h⟩
      have hz := arity ho ht
      have h₁ := bne_iff_ne.mpr hc
      have h₂ := tables hb hx hz hs h₁ ht
      exact .more ⟨hx, hz, (guarded_iff hb ho hx hs).mpr ⟨c, t, h₁, h₂, ht⟩⟩ ((ih hz h₂).mpr h)

mutual
/-- Keep a nested repeated invocation out of the ordinary slab compiler.
A single-call θ node is also used to invoke RVSDG γ arms. -/
def singleVisit : WRegion → Bool
  | .mk _ ns _ => singleNodes ns

def singleNodes : List WNode → Bool
  | [] => true
  | nd :: ns => singleNode nd && singleNodes ns

def singleNode : WNode → Bool
  | .theta n _ g => n ≤ 1 && singleVisit g
  | .gamma _ _ a b => singleVisit a && singleVisit b
  | _ => true
end

/-- Compile a tail-controlled word body with no trip count parameter.
The three slabs each have the whole continuation payload as public I/O
before framing. Each must fit the one-lane descriptor. -/
def ofWTheta (T : List Words) (n : Nat) (g : WRegion) : Option SkewMosaicBook :=
  if g.inputs.length = n ∧ g.outputs.length = n + 1 ∧ singleVisit g then
    (Slab.compileOpt T (List.range n) (identity n)).bind fun i =>
    (Slab.compileOpt T (List.range n) (guarded n true g)).bind fun b =>
    (Slab.compileOpt T (List.range n) (guarded n false g)).bind fun e =>
    if i.numWords + 5 ≤ 2^24 ∧ b.numWords + 5 ≤ 2^24 ∧ e.numWords + 5 ≤ 2^24 then
      some (book n i b e)
    else none
  else none

/-- The source of the loop is its RVSDG body with the usual
`continuation :: carries` result convention. -/
def ofThetaProg (T : List Words) (r : RvsdgRegion Word64) : Option SkewMosaicBook :=
  (toWRegion T r).bind (ofWTheta T r.numInputs)

/-- Encode once for all inputs. The direct wire profile additionally checks
the row kinds, arithmetic width, wire indices and inactive lane. -/
def ofThetaProgKey (T : List Words) (r : RvsdgRegion Word64) : Except String ByteArray := do
  let some B := ofThetaProg T r | throw "unsupported RVSDG loop body"
  Dsig.Compiler.SkewLoop.Wire.key B

variable {M : SkewMosaicBook}

theorem ofWTheta_sat_iff (h : ofWTheta T n g = some M) (hs : s.tables = T)
    (k : Nat) (xs ys : Words) :
    Sat M k xs ys ↔ xs.length = n ∧ WTurns g k xs s ys := by
  simp only [ofWTheta, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨_, ho, _⟩, i, hi, b, hb, e, he, _, rfl⟩ := h
  rw [sat_iff (Slab.compileOpt_wf hi) (Slab.compileOpt_wf hb) (Slab.compileOpt_wf he)]
  constructor
  · rintro ⟨us, ⟨hx, _, hu⟩, hw⟩
    obtain rfl := (identity_iff hi hx).mp hu
    exact ⟨hx, (walk_iff hb he ho hx hs).mp hw⟩
  · rintro ⟨hx, hw⟩
    exact ⟨xs, ⟨hx, hx, (identity_iff hi hx).mpr rfl⟩, (walk_iff hb he ho hx hs).mpr hw⟩

/-- Exactly `k+1` invocations, ending at the first zero flag. The book
is fixed across all counts. Segments link on every carry and on the PC. -/
theorem ofThetaProg_skewMosaic_sat_iff (h : ofThetaProg T r = some M)
    (k : Nat) (xs ys : Words) :
    Sat M k xs ys ↔ xs.length = r.numInputs ∧ Turns T r k xs [] ys := by
  obtain ⟨g, hg, hw⟩ := Option.bind_eq_some_iff.mp h
  rw [ofWTheta_sat_iff hw (s := WExecState.empty T) rfl]
  unfold ofWTheta at hw
  have ho := (Option.ite_none_right_eq_some.mp hw).1.2.1
  exact and_congr_right fun hx => turns_iff hg ho hx ⟨rfl, fun _ => rfl⟩

/-- At the native clock width the witness is one `SkewMosaic.Run`. -/
theorem ofThetaProg_single_iff (h : ofThetaProg T r = some M)
    (k : Nat) (xs ys : Words) (hk : k+2 < 2^64) :
    Single M k xs ys ↔ xs.length = r.numInputs ∧ Turns T r k xs [] ys := by
  rw [← ofThetaProg_skewMosaic_sat_iff h]
  obtain ⟨g, _, hw⟩ := Option.bind_eq_some_iff.mp h
  simp only [ofWTheta, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at hw
  obtain ⟨_, i, hi, b, hb, e, he, _, rfl⟩ := hw
  exact single_iff (Slab.compileOpt_wf hi) (Slab.compileOpt_wf hb) (Slab.compileOpt_wf he) k xs ys hk

/-- Project the selected carries as in an original θ node once the source
budget includes the terminating visit. -/
theorem ofThetaProg_evalNode (h : ofThetaProg T r = some M)
    {args : List (PortRef Word64)} {ins prior : Words} {m : Nat}
    (hw : Sat M k (args.map (evalPortRef ins prior)) ys) (hm : k < m)
    (idxs : List Nat) :
    (evalNode (wordEnv T) ins prior [] (.theta args none m r idxs none)).1 = selectVals idxs ys := by
  have he := ((ofThetaProg_skewMosaic_sat_iff h _ _ _).mp hw).2.evalTheta hm
  rw [evalNode]
  simp only [he]

#assert_std_axioms ofWTheta_sat_iff ofThetaProg_skewMosaic_sat_iff ofThetaProg_single_iff
  Turns.evalTheta ofThetaProg_evalNode


/-! ## Counted WRegion loops

A WRegion θ node executes its body exactly the requested number of times.
Both boundaries are identity slabs, including for a zero-visit loop. -/

def ofCounted (T : List Words) (n : Nat) (g : WRegion) : Option SkewMosaicBook :=
  if g.inputs.length = n ∧ g.outputs.length = n ∧ singleVisit g then
    (Slab.compileOpt T (List.range n) (identity n)).bind fun i =>
    (Slab.compileOpt T (List.range n) g).bind fun b =>
    if i.numWords + 5 ≤ 2^24 ∧ b.numWords + 5 ≤ 2^24 then some (book n i b i) else none
  else none

private theorem counted_iff {I B : SlabCircuit}
    (hi : Slab.compileOpt T (List.range n) (identity n) = some I)
    (hb : Slab.compileOpt T (List.range n) g = some B)
    (hn : g.inputs.length = n) (ho : g.outputs.length = n) (hx : xs.length = n) (hs : s.tables = T) :
    Walk n B I k xs ys ↔
      ∃ t, iterateW (fun us u => g.eval us u true) k (xs.map .w64) s = some (ys.map .w64, t) := by
  induction k generalizing xs s with
  | zero =>
    rw [iterateW]
    constructor
    · intro h
      cases h with
      | stop ha =>
        rw [(identity_iff hi hx).mp ha.2.2]
        exact ⟨s, rfl⟩
    · rintro ⟨t, h⟩
      obtain rfl := w64_inj (Prod.mk.inj (Option.some.inj h)).1
      exact .stop ⟨hx, hx, (identity_iff hi hx).mpr rfl⟩
  | succ k ih =>
    rw [Loop.iterate_succ]
    constructor
    · intro h
      cases h with
      | more ha h =>
        obtain ⟨u, hu, h₁⟩ := (eval_iff hb hn hx hs).mp ha.2.2
        rw [h₁, Option.bind_some]
        exact (ih ha.2.1 hu).mp h
    · rintro ⟨t, h⟩
      obtain ⟨⟨us, u⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨zs, rfl, hz⟩ := Opt.region_words g xs s true us u h₁
      obtain ⟨u', hu', h₃⟩ := transfer hb (hx.trans hn.symm) hs h₁ s hs
      rw [h₁] at h₃
      have hu : u.tables = T := by rwa [(Prod.mk.inj (Option.some.inj h₃)).2]
      exact .more ⟨hx, hz.trans ho, (eval_iff hb hn hx hs).mpr ⟨u, hu, h₁⟩⟩
        ((ih (hz.trans ho) hu).mpr ⟨t, h₂⟩)

/-- The WRegion counted loop agrees with `iterateW`, including traps. -/
theorem ofCounted_sat_iff (h : ofCounted T n g = some M) (hs : s.tables = T)
    (k : Nat) (xs ys : Words) :
    Sat M k xs ys ↔ xs.length = n ∧
      ∃ t, iterateW (fun us u => g.eval us u true) k (xs.map .w64) s = some (ys.map .w64, t) := by
  simp only [ofCounted, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨hn, ho, _⟩, i, hi, b, hb, _, rfl⟩ := h
  rw [sat_iff (Slab.compileOpt_wf hi) (Slab.compileOpt_wf hb) (Slab.compileOpt_wf hi)]
  constructor
  · rintro ⟨us, ⟨hx, _, hu⟩, hw⟩
    obtain rfl := (identity_iff hi hx).mp hu
    exact ⟨hx, (counted_iff hi hb hn ho hx hs).mp hw⟩
  · rintro ⟨hx, hw⟩
    exact ⟨xs, ⟨hx, hx, (identity_iff hi hx).mpr rfl⟩, (counted_iff hi hb hn ho hx hs).mpr hw⟩

/-- The node can take its carries from any list of ports, including earlier nodes. -/
theorem ofCounted_node_sat_iff (h : ofCounted T n g = some M) (hs : s.tables = T)
    {ins : List WVal} {vals : List (List WVal)} {args : List WPort}
    (ha : args.mapM (getWVal ins vals) = some (xs.map .w64)) (hx : xs.length = n)
    (k : Nat) (ys : Words) :
    Sat M k xs ys ↔ ∃ t, evalWNode (.theta k args g) ins vals s true = some (ys.map .w64, t) := by
  rw [ofCounted_sat_iff h hs, and_iff_right hx, evalWNode, ha]

#assert_std_axioms ofCounted_sat_iff ofCounted_node_sat_iff

/-! ## A data-dependent loop

Decrement the carry and use the result as the next flag. In particular,
the second back edge from 3 has flag 1 and the exit has flag 0. -/

def countdown : RvsdgRegion Word64 :=
  .mk 1 none [.simple (.sub (.input 0) (.const 1#64))] [.node 0, .node 0] none

#guard (ofThetaProgKey [] countdown).isOk
#guard (evalThetaSteps (wordEnv []) countdown 3 [3#64] []).1 == [0#64]
#guard (evalThetaSteps (wordEnv []) countdown 250 [250#64] []).1 == [0#64]
#guard (evalThetaSteps (wordEnv []) countdown 3 [250#64] []).1 == [247#64]
#guard (ofCounted [] 1 (identity 1)).isSome

private theorem countdown_eval (x : Word64) :
    evalRegion (wordEnv []) countdown [x] [] = ([x-1#64, x-1#64], []) := by
  simp [countdown, evalRegion, evalNodes, evalNode, evalSimpleOp, evalPortRef]
  rfl

private theorem countdown_turns (k : Nat) (hk : k+1 < 2^64) :
    Turns [] countdown k [BitVec.ofNat 64 (k+1)] [] [0#64] := by
  induction k with
  | zero =>
    rw [Turns, countdown_eval]
    rfl
  | succ k ih =>
    have hk' : k+1 < 2^64 := by omega
    have h₁ : BitVec.ofNat 64 (k+1) ≠ 0#64 := by
      intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', BitVec.toNat_zero] at h'
      omega
    have h₂ : BitVec.ofNat 64 (k+1+1) - 1#64 = BitVec.ofNat 64 (k+1) := by
      rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm 1#64, BitVec.add_left_neg, BitVec.add_zero]
    rw [Turns, countdown_eval, h₂]
    exact ⟨_, _, h₁, rfl, ih hk'⟩

/-- One book for every positive word. Each witness uses exactly one body
invocation per decrement, with the last one executed in the exit region. -/
theorem countdown_sat (h : ofThetaProg [] countdown = some M) (k : Nat) (hk : k+1 < 2^64) :
    Sat M k [BitVec.ofNat 64 (k+1)] [0#64] :=
  (ofThetaProg_skewMosaic_sat_iff h _ _ _).mpr ⟨rfl, countdown_turns k hk⟩

/-- A single run on either input. A 3-visit prefix from 250, even with
the correct intermediate value 247, cannot exit. -/
theorem countdown_examples (h : ofThetaProg [] countdown = some M) :
    Single M 2 [3#64] [0#64] ∧ Single M 249 [250#64] [0#64] ∧
    ¬ Sat M 2 [250#64] [247#64] := by
  refine ⟨(ofThetaProg_single_iff h 2 _ _ (by decide)).mpr
    ⟨rfl, countdown_turns 2 (by decide)⟩,
    (ofThetaProg_single_iff h 249 _ _ (by decide)).mpr
    ⟨rfl, countdown_turns 249 (by decide)⟩, ?_⟩
  intro bad
  have bad' := ((ofThetaProg_skewMosaic_sat_iff h _ _ _).mp bad).2.evalTheta
    (m := 250) (by decide)
  have good := (countdown_turns 249 (by decide)).evalTheta (m := 250) (by decide)
  exact absurd (good.symm.trans bad') (by decide)

#assert_std_axioms countdown_sat countdown_examples

end Dsig.Compiler.RvsdgSkewMosaic

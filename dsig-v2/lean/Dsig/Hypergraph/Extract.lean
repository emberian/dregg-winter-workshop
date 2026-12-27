import Dsig.Hypergraph.TrainingStep
import Dsig.Compiler.SlottedEgraph

/-! # `Dsig.Hypergraph.Extract`: an extracted e-graph term as a hypergraph

`extractNet n ts` lays the slotted templates `ts` (the extracted outputs of a slotted e-graph,
`Dsig.Compiler.SlottedTemplate`) out as a netlist over the `n` inputs, the way Rust
`SlottedEGraph::extract_hypergraph` did: `Sub(a, b)` is `a + (-1) b`, `GammaMux(s, f, t)` is
`s (t + (-1) f) + f`. A `lutQuery` has no circuit here (the template carries a table id, not the
table), so `extractNet` refuses it (`none`); the Rust extraction compiled it to its index wire,
which dropped the lookup.

`extractNet` also refuses a slot that is not one of the `n` inputs (`extractNet_accepts`).

* `extractNet_eval`: the net evaluates on every `x` of length `n` and outputs `arithEval x t` for
  each template (`arithEval` reads `GammaMux` as the polynomial above; it gives a lookup no
  value, and no accepted template has one).
* `arithEval_eq_eval`: on a template without lookups whose every selector evaluates to `0` or `1`
  (`MuxBool`), under an environment that reads `0` as index `0` and `1` as a nonzero index,
  `arithEval` is `evalSlottedTemplate`.
* `extractNet_certified`: if `checkAllOutputChains env srcs dsts chains` accepts (the output
  check of `checkEqSatCert`), the environment reads `0` as index `0` and `1` as a nonzero index,
  and every selector of `dsts` evaluates to `0` or `1` at `x` (`MuxBool`), then the net of the
  extracted `dsts` outputs the source templates' values at `x`. The selector condition is
  needed: the net computes `s (t - f) + f`, which is not a mux at other selector values.
-/
namespace Dsig.Hypergraph

open Dsig.Piop
open Dsig.Compiler

set_option autoImplicit false

abbrev Tm := SlottedTemplate Fp61

/-- The polynomial reading of a template: `GammaMux(s, f, t) = s (t - f) + f`. A lookup has no
polynomial reading (`0` here); `extractNet` refuses templates with one (`extractNet_accepts`). -/
def arithEval (x : List Fp61) : Tm → Fp61
  | .slot i => x[i]?.getD CommRingOps.zero
  | .const c => c
  | .add a b => Fp61.add (arithEval x a) (arithEval x b)
  | .sub a b => Fp61.add (arithEval x a) (Fp61.mul (Fp61.neg Fp61.one) (arithEval x b))
  | .mul a b => Fp61.mul (arithEval x a) (arithEval x b)
  | .scale c a => Fp61.mul c (arithEval x a)
  | .gammaMux s f t =>
    Fp61.add (Fp61.mul (arithEval x s) (Fp61.add (arithEval x t) (Fp61.mul (Fp61.neg Fp61.one) (arithEval x f))))
      (arithEval x f)
  | .lutQuery _ _ | .prim1 _ _ | .prim2 _ _ _ => Fp61.zero

/-- Template `t` on the composite `st`: the new state and the wire carrying `t`. -/
def compileT (n : Nat) (st : CSt) : Tm → Option (CSt × Nat)
  | .slot i => if i < n then some (st, i) else none
  | .const c => some (st.edge1 (.const c) [] [])
  | .add a b =>
    match compileT n st a with
    | none => none
    | some (s1, wa) =>
      match compileT n s1 b with
      | none => none
      | some (s2, wb) => some (s2.edge1 .add [] [wa, wb])
  | .sub a b =>
    match compileT n st a with
    | none => none
    | some (s1, wa) =>
      match compileT n s1 b with
      | none => none
      | some (s2, wb) =>
        let r := s2.edge1 (.scale (Fp61.neg Fp61.one)) [] [wb]
        some (r.1.edge1 .add [] [wa, r.2])
  | .mul a b =>
    match compileT n st a with
    | none => none
    | some (s1, wa) =>
      match compileT n s1 b with
      | none => none
      | some (s2, wb) => some (s2.edge1 .mul [] [wa, wb])
  | .scale c a =>
    match compileT n st a with
    | none => none
    | some (s1, wa) => some (s1.edge1 (.scale c) [] [wa])
  | .gammaMux s f t =>
    match compileT n st s with
    | none => none
    | some (s1, ws) =>
      match compileT n s1 f with
      | none => none
      | some (s2, wf) =>
        match compileT n s2 t with
        | none => none
        | some (s3, wt) =>
          let r1 := s3.edge1 (.scale (Fp61.neg Fp61.one)) [] [wf]
          let r2 := r1.1.edge1 .add [] [wt, r1.2]
          let r3 := r2.1.edge1 .mul [] [ws, r2.2]
          some (r3.1.edge1 .add [] [r3.2, wf])
  | .lutQuery _ _ | .prim1 _ _ | .prim2 _ _ _ => none

def compileAll (n : Nat) (st : CSt) : List Tm → Option (CSt × List Nat)
  | [] => some (st, [])
  | t :: ts =>
    match compileT n st t with
    | none => none
    | some (s1, w) =>
      match compileAll n s1 ts with
      | none => none
      | some (s2, ws) => some (s2, w :: ws)

/-- The extracted outputs `ts` over `n` inputs as a netlist (`none` on a lookup). -/
def extractNet (n : Nat) (ts : List Tm) : Option Net :=
  match compileAll n ⟨n, []⟩ ts with
  | none => none
  | some (st, ws) => some ⟨List.replicate st.nw .field, st.redges.reverse, List.range n, ws⟩

section Ring

theorem negOne_mul (b : Fp61) : Fp61.mul (Fp61.neg Fp61.one) b = Fp61.neg b := by
  have h := LawfulCommRing.neg_mul (R := Fp61) CommRingOps.one b
  rw [LawfulCommRing.one_mul] at h
  exact h

theorem add_negOne_mul (a b : Fp61) : Fp61.add a (Fp61.mul (Fp61.neg Fp61.one) b) = Fp61.sub a b := by
  rw [negOne_mul]; exact (LawfulCommRing.sub_eq_add_neg (R := Fp61) a b).symm

theorem mux_zero (t f : Fp61) :
    Fp61.add (Fp61.mul Fp61.zero (Fp61.add t (Fp61.mul (Fp61.neg Fp61.one) f))) f = f := by
  have h1 := LawfulCommRing.zero_mul (R := Fp61) (Fp61.add t (Fp61.mul (Fp61.neg Fp61.one) f))
  have h2 := LawfulCommRing.zero_add (R := Fp61) f
  exact (congrArg (fun z => Fp61.add z f) h1).trans h2

theorem mux_one (t f : Fp61) :
    Fp61.add (Fp61.mul Fp61.one (Fp61.add t (Fp61.mul (Fp61.neg Fp61.one) f))) f = t := by
  rw [negOne_mul]
  have h1 := LawfulCommRing.one_mul (R := Fp61) (Fp61.add t (Fp61.neg f))
  have h2 := LawfulCommRing.add_assoc (R := Fp61) t (Fp61.neg f) f
  have h3 := LawfulCommRing.add_left_neg (R := Fp61) f
  have h4 := LawfulCommRing.add_zero (R := Fp61) t
  calc Fp61.add (Fp61.mul Fp61.one (Fp61.add t (Fp61.neg f))) f
      = Fp61.add (Fp61.add t (Fp61.neg f)) f := congrArg (fun z => Fp61.add z f) h1
    _ = Fp61.add t (Fp61.add (Fp61.neg f) f) := h2
    _ = Fp61.add t Fp61.zero := congrArg (Fp61.add t) h3
    _ = t := h4

end Ring

section Spec

variable {n0 : Nat} {u0 : Assign}

theorem CStep.refl {st : CSt} {u : Assign} (h : CSim n0 u0 st u) : CStep n0 u0 st st u u :=
  ⟨h, fun _ _ => rfl, Nat.le_refl _⟩

/-- One fresh unary/binary polynomial edge on the composite. -/
private theorem step1 {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (op : Op) (srcs : List Nat)
    (hlk : op.lookupLen? = none) (hs : srcs.length = op.arity.1) (ht : op.arity.2 = 1) :
    ∃ u', CStep n0 u0 st (st.edge1 op [] srcs).1 u u' ∧ (st.edge1 op [] srcs).2 < (st.edge1 op [] srcs).1.nw ∧
      u' (st.edge1 op [] srcs).2 = portVal (op.terms []) (srcs.map u) 0 := by
  obtain ⟨u', hs', he, hlt, hv⟩ := edge1_step h op [] srcs hlk hs ht
  exact ⟨u', hs', by rw [he]; exact hlt, by rw [he]; exact hv⟩

/-- `compileT` is sound: the wire it returns carries `arithEval` of the inputs. -/
theorem compileT_spec (x : List Fp61) (hu0 : ∀ i < n0, u0 i = x[i]?.getD CommRingOps.zero) :
    ∀ (t : Tm) {st st' : CSt} {u : Assign} {w : Nat}, CSim n0 u0 st u → checkSlotsInBounds n0 t = true →
      compileT n0 st t = some (st', w) →
      ∃ u', CStep n0 u0 st st' u u' ∧ w < st'.nw ∧ u' w = arithEval x t
  | .slot i, st, st', u, w, h, hb, hc => by
    simp only [compileT] at hc
    split at hc
    · rename_i hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨u, CStep.refl h, by have := h.base; omega, by rw [h.inputs hi, hu0 _ hi]; rfl⟩
    · cases hc
  | .const c, st, st', u, w, h, _, hc => by
    simp only [compileT, Option.some.injEq, Prod.ext_iff] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u', hs, hlt, hv⟩ := step1 h (.const c) [] rfl rfl rfl
    exact ⟨u', hs, hlt, by rw [hv, portVal_const]; rfl⟩
  | .add a b, st, st', u, w, h, hb, hc => by
    simp only [checkSlotsInBounds, Bool.and_eq_true] at hb
    simp only [compileT] at hc
    split at hc; · cases hc
    rename_i s1 wa ha
    split at hc; · cases hc
    rename_i s2 wb hb'
    simp only [Option.some.injEq, Prod.ext_iff] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 a h hb.1 ha
    obtain ⟨u2, c2, l2, v2⟩ := compileT_spec x hu0 b c1.sim hb.2 hb'
    obtain ⟨u3, c3, l3, v3⟩ := step1 c2.sim .add [wa, wb] rfl rfl rfl
    refine ⟨u3, (c1.trans c2).trans c3, l3, ?_⟩
    rw [v3, portVal_add]; simp [arithEval, c2.agree wa l1, v1, v2]
  | .sub a b, st, st', u, w, h, hb, hc => by
    simp only [checkSlotsInBounds, Bool.and_eq_true] at hb
    simp only [compileT] at hc
    split at hc; · cases hc
    rename_i s1 wa ha
    split at hc; · cases hc
    rename_i s2 wb hb'
    simp only [Option.some.injEq, Prod.ext_iff] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 a h hb.1 ha
    obtain ⟨u2, c2, l2, v2⟩ := compileT_spec x hu0 b c1.sim hb.2 hb'
    obtain ⟨u3, c3, l3, v3⟩ := step1 c2.sim (.scale (Fp61.neg Fp61.one)) [wb] rfl rfl rfl
    obtain ⟨u4, c4, l4, v4⟩ := step1 c3.sim .add [wa, (s2.edge1 (.scale (Fp61.neg Fp61.one)) [] [wb]).2] rfl rfl rfl
    refine ⟨u4, ((c1.trans c2).trans c3).trans c4, l4, ?_⟩
    rw [v4, portVal_add]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [v3, portVal_scale, c3.agree wa (by have := c2.le; omega), c2.agree wa l1, v1]
    simp [arithEval, v2]
  | .mul a b, st, st', u, w, h, hb, hc => by
    simp only [checkSlotsInBounds, Bool.and_eq_true] at hb
    simp only [compileT] at hc
    split at hc; · cases hc
    rename_i s1 wa ha
    split at hc; · cases hc
    rename_i s2 wb hb'
    simp only [Option.some.injEq, Prod.ext_iff] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 a h hb.1 ha
    obtain ⟨u2, c2, l2, v2⟩ := compileT_spec x hu0 b c1.sim hb.2 hb'
    obtain ⟨u3, c3, l3, v3⟩ := step1 c2.sim .mul [wa, wb] rfl rfl rfl
    refine ⟨u3, (c1.trans c2).trans c3, l3, ?_⟩
    rw [v3, portVal_mul]; simp [arithEval, c2.agree wa l1, v1, v2]
  | .scale c a, st, st', u, w, h, hb, hc => by
    simp only [checkSlotsInBounds] at hb
    simp only [compileT] at hc
    split at hc; · cases hc
    rename_i s1 wa ha
    simp only [Option.some.injEq, Prod.ext_iff] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 a h hb ha
    obtain ⟨u2, c2, l2, v2⟩ := step1 c1.sim (.scale c) [wa] rfl rfl rfl
    refine ⟨u2, c1.trans c2, l2, ?_⟩
    rw [v2, portVal_scale]; simp [arithEval, v1]
  | .gammaMux s f t, st, st', u, w, h, hb, hc => by
    simp only [checkSlotsInBounds, Bool.and_eq_true] at hb
    simp only [compileT] at hc
    split at hc; · cases hc
    rename_i s1 ws hs
    split at hc; · cases hc
    rename_i s2 wf hf
    split at hc; · cases hc
    rename_i s3 wt ht
    simp only [Option.some.injEq, Prod.ext_iff] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 s h hb.1.1 hs
    obtain ⟨u2, c2, l2, v2⟩ := compileT_spec x hu0 f c1.sim hb.1.2 hf
    obtain ⟨u3, c3, l3, v3⟩ := compileT_spec x hu0 t c2.sim hb.2 ht
    generalize hr1 : s3.edge1 (.scale (Fp61.neg Fp61.one)) [] [wf] = r1
    obtain ⟨u4, c4, l4, v4⟩ := step1 c3.sim (.scale (Fp61.neg Fp61.one)) [wf] rfl rfl rfl
    rw [hr1] at c4 l4 v4
    generalize hr2 : r1.1.edge1 .add [] [wt, r1.2] = r2
    obtain ⟨u5, c5, l5, v5⟩ := step1 c4.sim .add [wt, r1.2] rfl rfl rfl
    rw [hr2] at c5 l5 v5
    generalize hr3 : r2.1.edge1 .mul [] [ws, r2.2] = r3
    obtain ⟨u6, c6, l6, v6⟩ := step1 c5.sim .mul [ws, r2.2] rfl rfl rfl
    rw [hr3] at c6 l6 v6
    obtain ⟨u7, c7, l7, v7⟩ := step1 c6.sim .add [r3.2, wf] rfl rfl rfl
    refine ⟨u7, (((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7, l7, ?_⟩
    have le2 := c2.le; have le3 := c3.le; have le4 := c4.le; have le5 := c5.le; have le6 := c6.le
    -- every wire keeps its value once written
    have f3 : u3 wf = arithEval x f := by rw [c3.agree wf l2, v2]
    have t4 : u4 wt = arithEval x t := by rw [c4.agree wt l3, v3]
    have s5 : u5 ws = arithEval x s := by
      rw [c5.agree ws (by omega), c4.agree ws (by omega), c3.agree ws (by omega), c2.agree ws l1, v1]
    have f6 : u6 wf = arithEval x f := by
      rw [c6.agree wf (by omega), c5.agree wf (by omega), c4.agree wf (by omega), f3]
    have k1 : u4 r1.2 = Fp61.mul (Fp61.neg Fp61.one) (arithEval x f) := by
      rw [v4, portVal_scale]; simp [f3]
    have k2 : u5 r2.2 = Fp61.add (arithEval x t) (Fp61.mul (Fp61.neg Fp61.one) (arithEval x f)) := by
      rw [v5, portVal_add]; simp [t4, k1]
    have k3 : u6 r3.2 = Fp61.mul (arithEval x s) (Fp61.add (arithEval x t) (Fp61.mul (Fp61.neg Fp61.one) (arithEval x f))) := by
      rw [v6, portVal_mul]; simp [s5, k2]
    rw [v7, portVal_add]; simp [arithEval, k3, f6]
  | .lutQuery _ _, _, _, _, _, _, _, hc | .prim1 _ _, _, _, _, _, _, _, hc | .prim2 _ _ _, _, _, _, _, _, _, hc => by
    simp [compileT] at hc

theorem compileAll_spec (x : List Fp61) (hu0 : ∀ i < n0, u0 i = x[i]?.getD CommRingOps.zero) :
    ∀ (ts : List Tm) {st st' : CSt} {u : Assign} {ws : List Nat}, CSim n0 u0 st u →
      ts.all (checkSlotsInBounds n0) = true → compileAll n0 st ts = some (st', ws) →
      ∃ u', CStep n0 u0 st st' u u' ∧ (∀ w ∈ ws, w < st'.nw) ∧ ws.map u' = ts.map (arithEval x)
  | [], st, st', u, ws, h, _, hc => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨u, CStep.refl h, by simp, rfl⟩
  | t :: ts, st, st', u, ws, h, hb, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    simp only [compileAll] at hc
    split at hc; · cases hc
    rename_i s1 w ht
    split at hc; · cases hc
    rename_i s2 ws' hts
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨u1, c1, l1, v1⟩ := compileT_spec x hu0 t h hb.1 ht
    obtain ⟨u2, c2, l2, v2⟩ := compileAll_spec x hu0 ts c1.sim hb.2 hts
    refine ⟨u2, c1.trans c2, fun w' hw' => ?_, ?_⟩
    · rcases List.mem_cons.mp hw' with rfl | hw'
      · have := c2.le; omega
      · exact l2 w' hw'
    · simp [v2, c2.agree w l1, v1]

end Spec

/-- What `compileT` accepts: every slot is an input, and there is no lookup. -/
theorem compileT_accepts (n : Nat) : ∀ (t : Tm) (st : CSt) {r : CSt × Nat}, compileT n st t = some r →
    checkSlotsInBounds n t = true ∧ isPureNoLut t = true
  | .slot i, st, r, h => by
    simp only [compileT] at h
    split at h
    · rename_i hi; simp [checkSlotsInBounds, isPureNoLut, hi]
    · cases h
  | .const _, _, _, _ => ⟨rfl, rfl⟩
  | .add a b, st, r, h | .sub a b, st, r, h | .mul a b, st, r, h => by
    simp only [compileT] at h
    split at h; · cases h
    rename_i s1 wa ha
    split at h; · cases h
    rename_i s2 wb hb
    have := compileT_accepts n a st ha; have := compileT_accepts n b s1 hb
    simp_all [checkSlotsInBounds, isPureNoLut]
  | .scale c a, st, r, h => by
    simp only [compileT] at h
    split at h; · cases h
    rename_i s1 wa ha
    have := compileT_accepts n a st ha
    simp_all [checkSlotsInBounds, isPureNoLut]
  | .gammaMux s f t, st, r, h => by
    simp only [compileT] at h
    split at h; · cases h
    rename_i s1 ws hs
    split at h; · cases h
    rename_i s2 wf hf
    split at h; · cases h
    rename_i s3 wt ht
    have := compileT_accepts n s st hs; have := compileT_accepts n f s1 hf; have := compileT_accepts n t s2 ht
    simp_all [checkSlotsInBounds, isPureNoLut]
  | .lutQuery _ _, _, _, h | .prim1 _ _, _, _, h | .prim2 _ _ _, _, _, h => by simp [compileT] at h

theorem compileAll_accepts (n : Nat) : ∀ (ts : List Tm) (st : CSt) {r : CSt × List Nat},
    compileAll n st ts = some r → ts.all (checkSlotsInBounds n) = true ∧ ts.all isPureNoLut = true
  | [], _, _, _ => ⟨rfl, rfl⟩
  | t :: ts, st, r, h => by
    simp only [compileAll] at h
    split at h; · cases h
    rename_i s1 w ht
    split at h; · cases h
    rename_i s2 ws hts
    have := compileT_accepts n t st ht; have := compileAll_accepts n ts s1 hts
    simp_all

/-- What `extractNet` accepts: every slot is one of the `n` inputs, and there is no lookup. -/
theorem extractNet_accepts {n : Nat} {ts : List Tm} {net : Net} (h : extractNet n ts = some net) :
    ts.all (checkSlotsInBounds n) = true ∧ ts.all isPureNoLut = true := by
  unfold extractNet at h
  split at h; · cases h
  rename_i st ws hc
  exact compileAll_accepts n ts _ hc

/-- **The extracted net computes the extracted terms.** On every `x` of length `n` the net of
`ts` evaluates and outputs `arithEval x` of each template. -/
theorem extractNet_eval (n : Nat) (ts : List Tm) (net : Net) (h : extractNet n ts = some net)
    (x : List Fp61) (hx : x.length = n) :
    ∃ u, net.evalWires x = some u ∧ net.outputs.map u = ts.map (arithEval x) := by
  have hb := (extractNet_accepts h).1
  unfold extractNet at h
  split at h; · cases h
  rename_i st ws hc
  simp only [Option.some.injEq] at h; subst h
  let u0 := writeAll (fun _ => Fp61.zero) (List.range n) x
  have hu0 : ∀ i < n, u0 i = x[i]?.getD CommRingOps.zero := by
    intro i hi
    have := writeAll_getD (fun _ => Fp61.zero) (List.range n) x List.nodup_range (by simp [hx])
      (k := i) (by simp; omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some] at this
    exact this
  have h0 : CSim n u0 ⟨n, []⟩ u0 := ⟨rfl, fun _ h => by simp at h, Nat.le_refl _⟩
  obtain ⟨u, c, _, v⟩ := compileAll_spec x hu0 ts h0 hb hc
  refine ⟨u, ?_, v⟩
  simp only [Net.evalWires, List.length_range, hx, ite_true]
  exact c.sim.eval

/-- Every selector of the template's live muxes evaluates to `0` or `1`, and it has no operation without a
polynomial reading. -/
def MuxBool (x : List Fp61) : Tm → Prop
  | .slot _ | .const _ => True
  | .add a b | .sub a b | .mul a b => MuxBool x a ∧ MuxBool x b
  | .scale _ a => MuxBool x a
  | .gammaMux s f t =>
    (arithEval x s = Fp61.zero ∨ arithEval x s = Fp61.one) ∧ MuxBool x s ∧ MuxBool x f ∧ MuxBool x t
  | .lutQuery _ i => MuxBool x i
  | .prim1 _ _ | .prim2 _ _ _ => False

/-- **The polynomial reading is the template's semantics** on templates without lookups whose
selectors are boolean, under an environment that reads `0` as index `0` and `1` otherwise. -/
theorem arithEval_eq_eval (env : RvsdgEnv Fp61) (h0 : env.valToIndex Fp61.zero = 0)
    (h1 : env.valToIndex Fp61.one ≠ 0) (x : List Fp61) :
    ∀ t : Tm, isPureNoLut t = true → MuxBool x t → arithEval x t = evalSlottedTemplate env x t
  | .slot _, _, _ => rfl
  | .const _, _, _ => rfl
  | .add a b, hp, hm => by
    simp only [isPureNoLut, Bool.and_eq_true] at hp
    simp only [arithEval, evalSlottedTemplate, arithEval_eq_eval env h0 h1 x a hp.1 hm.1,
      arithEval_eq_eval env h0 h1 x b hp.2 hm.2]; rfl
  | .sub a b, hp, hm => by
    simp only [isPureNoLut, Bool.and_eq_true] at hp
    simp only [arithEval, evalSlottedTemplate, arithEval_eq_eval env h0 h1 x a hp.1 hm.1,
      arithEval_eq_eval env h0 h1 x b hp.2 hm.2]
    exact add_negOne_mul _ _
  | .mul a b, hp, hm => by
    simp only [isPureNoLut, Bool.and_eq_true] at hp
    simp only [arithEval, evalSlottedTemplate, arithEval_eq_eval env h0 h1 x a hp.1 hm.1,
      arithEval_eq_eval env h0 h1 x b hp.2 hm.2]; rfl
  | .scale c a, hp, hm => by
    simp only [isPureNoLut] at hp
    simp only [arithEval, evalSlottedTemplate, arithEval_eq_eval env h0 h1 x a hp hm]; rfl
  | .gammaMux s f t, hp, hm => by
    simp only [isPureNoLut, Bool.and_eq_true] at hp
    obtain ⟨hsel, hms, hmf, hmt⟩ := hm
    have es := arithEval_eq_eval env h0 h1 x s hp.1.1 hms
    have ef := arithEval_eq_eval env h0 h1 x f hp.1.2 hmf
    have et := arithEval_eq_eval env h0 h1 x t hp.2 hmt
    simp only [arithEval, evalSlottedTemplate, ← es, ← ef, ← et]
    rcases hsel with hz | ho
    · rw [hz, mux_zero]; simp [h0]
    · rw [ho, mux_one]; simp [h1]
  | .lutQuery _ _, hp, _ => by simp [isPureNoLut] at hp
  | .prim1 _ _, _, hm | .prim2 _ _ _, _, hm => hm.elim

theorem outputChains_eval (env : RvsdgEnv Fp61) :
    ∀ (ss ds : List Tm) (cs : List (List (SlottedStepRule Fp61 × Tm))),
      checkAllOutputChains env ss ds cs = true →
      ∀ slots : List Fp61, ds.map (evalSlottedTemplate env slots) = ss.map (evalSlottedTemplate env slots)
  | [], [], [], _, _ => rfl
  | s :: ss, d :: ds, c :: cs, h, slots => by
    simp only [checkAllOutputChains, Bool.and_eq_true] at h
    have e := (checkSlottedChain_sound env (fun _ _ => true) c s d h.1 slots).1
    simp [e, outputChains_eval env ss ds cs h.2 slots]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by
    simp [checkAllOutputChains] at h

/-- **The extracted net computes the certified source.** If the output check of
`checkEqSatCert` accepts the extracted templates `dsts` against `srcs`, and the extraction has no
lookups and boolean selectors at `x`, the net of `dsts` evaluates on `x` and outputs the source
templates' values. -/
theorem extractNet_certified (env : RvsdgEnv Fp61) (h0 : env.valToIndex Fp61.zero = 0)
    (h1 : env.valToIndex Fp61.one ≠ 0) (n : Nat) (srcs dsts : List Tm)
    (chains : List (List (SlottedStepRule Fp61 × Tm))) (hc : checkAllOutputChains env srcs dsts chains = true)
    (net : Net) (he : extractNet n dsts = some net) (x : List Fp61) (hx : x.length = n)
    (hm : ∀ t ∈ dsts, MuxBool x t) :
    ∃ u, net.evalWires x = some u ∧ net.outputs.map u = srcs.map (evalSlottedTemplate env x) := by
  have hp := (extractNet_accepts he).2
  obtain ⟨u, hu, ho⟩ := extractNet_eval n dsts net he x hx
  refine ⟨u, hu, ?_⟩
  rw [ho, ← outputChains_eval env srcs dsts chains hc x]
  apply List.map_congr_left
  intro t ht
  simp only [List.all_eq_true] at hp
  exact arithEval_eq_eval env h0 h1 x t (hp t ht) (hm t ht)


/-- Check selectors on the actual assignment, including those in nested muxes.
Extraction already rejects lookups and primitives. -/
def checkMuxes (x : List Fp61) : Tm → Bool
  | .slot _ | .const _ => true
  | .add a b | .sub a b | .mul a b => checkMuxes x a && checkMuxes x b
  | .scale _ a => checkMuxes x a
  | .gammaMux s f t =>
    let b := arithEval x s
    (b == Fp61.zero || b == Fp61.one) && (checkMuxes x s && (checkMuxes x f && checkMuxes x t))
  | .lutQuery _ _ | .prim1 _ _ | .prim2 _ _ _ => false

theorem checkMuxes_sound (x : List Fp61) : ∀ t, checkMuxes x t = true → MuxBool x t
  | .slot _, _ | .const _, _ => trivial
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [checkMuxes, Bool.and_eq_true] at h
    exact ⟨checkMuxes_sound x a h.1, checkMuxes_sound x b h.2⟩
  | .scale _ a, h => checkMuxes_sound x a h
  | .gammaMux s f t, h => by
    simp only [checkMuxes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨h.1, checkMuxes_sound x s h.2.1, checkMuxes_sound x f h.2.2.1, checkMuxes_sound x t h.2.2.2⟩
  | .lutQuery _ _, h | .prim1 _ _, h | .prim2 _ _ _, h => by cases h

/-- Check the input length and the selectors together before executing the extracted net. -/
def checkExtractionInputs (n : Nat) (dsts : List Tm) (x : List Fp61) : Bool :=
  x.length == n && dsts.all (checkMuxes x)

theorem extractNet_checked (env : RvsdgEnv Fp61) (h0 : env.valToIndex Fp61.zero = 0)
    (h1 : env.valToIndex Fp61.one ≠ 0) (n : Nat) (srcs dsts : List Tm)
    (chains : List (List (SlottedStepRule Fp61 × Tm))) (hc : checkAllOutputChains env srcs dsts chains = true)
    (net : Net) (he : extractNet n dsts = some net) (x : List Fp61)
    (hx : checkExtractionInputs n dsts x = true) :
    ∃ u, net.evalWires x = some u ∧ net.outputs.map u = srcs.map (evalSlottedTemplate env x) := by
  simp only [checkExtractionInputs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
  exact extractNet_certified env h0 h1 n srcs dsts chains hc net he x hx.1
    (fun t ht => checkMuxes_sound x t (hx.2 t ht))

/-- A good outer selector cannot mask a bad selector in an inner expression. -/
example :
    let ts : List Tm := [.gammaMux (.slot 0) (.slot 0) (.gammaMux (.slot 1) (.slot 0) (.slot 1))]
    checkExtractionInputs 2 ts [Fp61.zero, Fp61.one] = true ∧
    checkExtractionInputs 2 ts [Fp61.zero, Fp61.ofNat 2] = false := by decide

/-! ## Falsifiers -/

/-- `x - y` is `x + (-1) y`: at `(5, 3)` the net outputs `2`; reading `Sub` as `Add` would give `8`. -/
example : (extractNet 2 [.sub (.slot 0) (.slot 1)]).map (fun net => net.toHg.eval [Fp61.ofNat 5, Fp61.ofNat 3]) =
    some (some [Fp61.ofNat 2]) := by decide

/-- The mux takes `t` at selector `1` and `f` at `0` (`s (t - f) + f`); swapped arms give the
other value. -/
example : (extractNet 3 [.gammaMux (.slot 0) (.slot 1) (.slot 2)]).map
    (fun net => (net.toHg.eval [Fp61.one, Fp61.ofNat 7, Fp61.ofNat 9], net.toHg.eval [Fp61.zero, Fp61.ofNat 7, Fp61.ofNat 9])) =
    some (some [Fp61.ofNat 9], some [Fp61.ofNat 7]) := by decide

/-- A lookup is refused, not compiled to its index wire. -/
example : extractNet 1 [.lutQuery 0 (.slot 0)] = none := rfl

/-- A slot that is not an input is refused (without the check it would name the wire of a later
edge: here the fifth constant). -/
example : extractNet 1 [.slot 5, .const Fp61.one, .const Fp61.one, .const Fp61.one, .const Fp61.one, .const Fp61.one] = none := rfl

end Dsig.Hypergraph

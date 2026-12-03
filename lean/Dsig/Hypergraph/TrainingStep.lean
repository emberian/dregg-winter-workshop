import Dsig.Hypergraph.Splice

/-! # `Dsig.Hypergraph.TrainingStep`: one SGD step as one hypergraph

`trainingStep net nP eta` is Rust `reverse_ad_grad::training_step`: for `f = net` with inputs
`W (nP) ++ x` and outputs `y`, the composite with inputs `W ++ x ++ t` that splices the forward
leg of `toOptic net`, computes `dL/dy = y - t` and `L = 1/2 Σ (y - t)²` (a balanced `Add` tree),
splices the reverse leg on the residuals and `dL/dy`, and updates `W' = W - eta g_W`; outputs
`y ++ [L] ++ g ++ W'` with `g = g_W ++ g_x`.

`trainingStep_eval`: on any inputs where `net` evaluates to `v`, the step evaluates and its
outputs are `y = f(W, x)`, `L`, `g = revEdges net.edges v (scatter net.outputs (y - t))` read on
the inputs, and `W - eta g_W`. `stepGrad_is_transposed_jacobian`: `g = Jᵀ (y - t)` for the
forward tangent map `J = jvpEdges` at `v`.

Against Rust: the part is copied in edge-list order, not by layers, so wire ids differ from the
Rust step while the values agree (`tests/reverse_ad_grad.rs` checks every output, `L` included,
on the `grad_*` circuits). `trainingStep` is total: an `nP` beyond the inputs takes them all, and
a non-`Field` boundary is labelled `Field`, where Rust returns `HgError::Boundary`; the theorem's
hypotheses (all inputs `Field`) and the emitter's checks exclude both.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-! ## Construction -/

/-- `y_k + (-1) t_k` for each `k` (Rust: `nt = scale(-1, t)`, `add(y, nt)`). -/
def diffs (st : CSt) : List Nat → List Nat → CSt × List Nat
  | y :: ys, t :: ts =>
    let r1 := st.edge1 (.scale (Fp61.neg Fp61.one)) [] [t]
    let r2 := r1.1.edge1 .add [] [y, r1.2]
    let r3 := diffs r2.1 ys ts
    (r3.1, r2.2 :: r3.2)
  | _, _ => (st, [])

/-- `1/2 d²` for each `d`. -/
def halfSquares (st : CSt) : List Nat → CSt × List Nat
  | d :: ds =>
    let r1 := st.edge1 .mul [] [d, d]
    let r2 := r1.1.edge1 (.scale (Fp61.inv (Fp61.ofNat 2))) [] [r1.2]
    let r3 := halfSquares r2.1 ds
    (r3.1, r2.2 :: r3.2)
  | [] => (st, [])

/-- One level of a balanced sum: neighbours added in pairs, an odd last one kept. -/
def sumLevel (st : CSt) : List Nat → CSt × List Nat
  | a :: b :: rest =>
    let r1 := st.edge1 .add [] [a, b]
    let r2 := sumLevel r1.1 rest
    (r2.1, r1.2 :: r2.2)
  | l => (st, l)

def sumLevels : Nat → CSt → List Nat → CSt × Nat
  | 0, st, v => (st, v.headD 0)
  | fuel + 1, st, v =>
    if v.length ≤ 1 then (st, v.headD 0) else
      let r := sumLevel st v
      sumLevels fuel r.1 r.2

/-- Rust `sum_tree`: a balanced sum, or a zero constant for no terms. -/
def sumTree (st : CSt) (v : List Nat) : CSt × Nat :=
  if v = [] then st.edge1 (.const Fp61.zero) [] [] else sumLevels v.length st v

/-- `w + (-eta) g` for each parameter. -/
def sgdUpdate (st : CSt) (eta : Fp61) : List Nat → List Nat → CSt × List Nat
  | w :: ws, g :: gs =>
    let r1 := st.edge1 (.scale (Fp61.neg eta)) [] [g]
    let r2 := r1.1.edge1 .add [] [w, r1.2]
    let r3 := sgdUpdate r2.1 eta ws gs
    (r3.1, r2.2 :: r3.2)
  | _, _ => (st, [])

/-- The training step of `net` (Rust `training_step`). -/
def trainingStep (net : Net) (nP : Nat) (eta : Fp61) : Net :=
  let o := toOptic net
  let nIn := net.inputs.length
  let nOut := net.outputs.length
  let s1 := splice ⟨nIn + nOut, []⟩ o.fwd (List.range nIn)
  let y := s1.2.take nOut
  let s2 := diffs s1.1 y (List.range' nIn nOut)
  let s3 := halfSquares s2.1 s2.2
  let s4 := sumTree s3.1 s3.2
  let s5 := splice s4.1 o.rev (s1.2.drop nOut ++ s2.2)
  let s6 := sgdUpdate s5.1 eta ((List.range nIn).take nP) (s5.2.take nP)
  ⟨List.replicate s6.1.nw .field, s6.1.redges.reverse, List.range (nIn + nOut), y ++ [s4.2] ++ s5.2 ++ s6.2⟩

/-! ## What each piece computes -/

section Specs

variable {n0 : Nat} {u0 : Assign}

/-- A builder step: the composite still evaluates, old wires keep their values, wires only get
added. -/
structure CStep (n0 : Nat) (u0 : Assign) (st st' : CSt) (u u' : Assign) : Prop where
  sim : CSim n0 u0 st' u'
  agree : ∀ w < st.nw, u' w = u w
  le : st.nw ≤ st'.nw

theorem CStep.trans {st st1 st2 : CSt} {u u1 u2 : Assign} (h1 : CStep n0 u0 st st1 u u1)
    (h2 : CStep n0 u0 st1 st2 u1 u2) : CStep n0 u0 st st2 u u2 :=
  ⟨h2.sim, fun w hw => by rw [h2.agree w (by have := h1.le; omega), h1.agree w hw], Nat.le_trans h1.le h2.le⟩

theorem edge1_step {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (op : Op) (pl : List Fp61) (srcs : List Nat)
    (hlk : op.lookupLen? = none) (hs : srcs.length = op.arity.1) (ht : op.arity.2 = 1) :
    ∃ u', CStep n0 u0 st (st.edge1 op pl srcs).1 u u' ∧ (st.edge1 op pl srcs).2 = st.nw ∧
      st.nw < (st.edge1 op pl srcs).1.nw ∧ u' st.nw = portVal (op.terms pl) (srcs.map u) 0 := by
  obtain ⟨u', h1, ag, v1, n1⟩ := h.edge1 op pl srcs hlk hs ht
  exact ⟨u', ⟨h1, ag, by omega⟩, rfl, by omega, v1⟩

theorem diffs_spec : ∀ (ys ts : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ ys, w < st.nw) → (∀ w ∈ ts, w < st.nw) →
    ∃ u', CStep n0 u0 st (diffs st ys ts).1 u u' ∧
      (diffs st ys ts).2.map u' = List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg Fp61.one) b))
        (ys.map u) (ts.map u) ∧
      ∀ r ∈ (diffs st ys ts).2, r < (diffs st ys ts).1.nw
  | y :: ys, t :: ts, st, u, h, hy, ht => by
    simp only [diffs]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h (.scale (Fp61.neg Fp61.one)) [] [t] rfl rfl rfl
    generalize st.edge1 (.scale (Fp61.neg Fp61.one)) [] [t] = R1 at *
    obtain ⟨u2, g2, e2, l2, v2⟩ := edge1_step g1.sim .add [] [y, R1.2] rfl rfl rfl
    generalize R1.1.edge1 .add [] [y, R1.2] = R2 at *
    have hy0 := hy y (List.mem_cons_self ..)
    have ht0 := ht t (List.mem_cons_self ..)
    obtain ⟨u3, g3, v3, l3⟩ := diffs_spec ys ts g2.sim
      (fun w hw => by have := hy w (List.mem_cons_of_mem _ hw); have := g1.le; have := g2.le; omega)
      (fun w hw => by have := ht w (List.mem_cons_of_mem _ hw); have := g1.le; have := g2.le; omega)
    refine ⟨u3, g1.trans (g2.trans g3), ?_, fun r hr => ?_⟩
    · simp only [List.map_cons, List.zipWith_cons_cons]
      rw [v3, map_agree ys _ _ st.nw (fun w hw => hy w (List.mem_cons_of_mem _ hw))
          (fun w hw => by rw [g2.agree w (by have := g1.le; omega), g1.agree w hw]),
        map_agree ts _ _ st.nw (fun w hw => ht w (List.mem_cons_of_mem _ hw))
          (fun w hw => by rw [g2.agree w (by have := g1.le; omega), g1.agree w hw]), e2,
        g3.agree _ l2, v2, portVal_add]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [g1.agree y hy0, e1, v1, portVal_scale]
      simp
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [e2]; exact Nat.lt_of_lt_of_le l2 g3.le
      · exact l3 r hr
  | [], _, st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, fun r hr => by simp [diffs] at hr⟩
  | _ :: _, [], st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, fun r hr => by simp [diffs] at hr⟩

theorem halfSquares_spec : ∀ (ds : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u → (∀ w ∈ ds, w < st.nw) →
    ∃ u', CStep n0 u0 st (halfSquares st ds).1 u u' ∧
      (halfSquares st ds).2.map u' = ds.map (fun d => Fp61.mul (Fp61.inv (Fp61.ofNat 2)) (Fp61.mul (u d) (u d))) ∧
      ∀ r ∈ (halfSquares st ds).2, r < (halfSquares st ds).1.nw
  | [], st, u, h, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, fun r hr => by simp [halfSquares] at hr⟩
  | d :: ds, st, u, h, hd => by
    simp only [halfSquares]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h .mul [] [d, d] rfl rfl rfl
    generalize st.edge1 .mul [] [d, d] = R1 at *
    obtain ⟨u2, g2, e2, l2, v2⟩ := edge1_step g1.sim (.scale (Fp61.inv (Fp61.ofNat 2))) [] [R1.2] rfl rfl rfl
    generalize R1.1.edge1 (.scale (Fp61.inv (Fp61.ofNat 2))) [] [R1.2] = R2 at *
    have hd0 := hd d (List.mem_cons_self ..)
    obtain ⟨u3, g3, v3, l3⟩ := halfSquares_spec ds g2.sim
      (fun w hw => by have := hd w (List.mem_cons_of_mem _ hw); have := g1.le; have := g2.le; omega)
    refine ⟨u3, g1.trans (g2.trans g3), ?_, fun r hr => ?_⟩
    · simp only [List.map_cons]
      rw [v3, e2, g3.agree _ l2, v2, portVal_scale]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [e1, v1, portVal_mul]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      congr 1
      apply List.map_congr_left
      intro w hw
      rw [g2.agree w (by have := hd w (List.mem_cons_of_mem _ hw); have := g1.le; omega),
        g1.agree w (hd w (List.mem_cons_of_mem _ hw))]
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [e2]; exact Nat.lt_of_lt_of_le l2 g3.le
      · exact l3 r hr

theorem sumLevel_spec : ∀ (v : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u → (∀ w ∈ v, w < st.nw) →
    ∃ u', CStep n0 u0 st (sumLevel st v).1 u u' ∧
      lsum ((sumLevel st v).2.map u') = lsum (v.map u) ∧
      (∀ r ∈ (sumLevel st v).2, r < (sumLevel st v).1.nw) ∧
      (sumLevel st v).2.length ≤ v.length ∧ (2 ≤ v.length → (sumLevel st v).2.length < v.length) ∧
      (v ≠ [] → (sumLevel st v).2 ≠ [])
  | a :: b :: rest, st, u, h, hv => by
    simp only [sumLevel]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h .add [] [a, b] rfl rfl rfl
    generalize st.edge1 .add [] [a, b] = R1 at *
    obtain ⟨u2, g2, v2, l2, n2, -, -⟩ := sumLevel_spec rest g1.sim
      (fun w hw => by have := hv w (by simp [hw]); have := g1.le; omega)
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    refine ⟨u2, g1.trans g2, ?_, fun r hr => ?_, ?_, fun _ => ?_, fun _ => by simp⟩
    · simp only [List.map_cons]
      rw [lsum_cons, v2, e1, g2.agree _ l1, v1, portVal_add,
        map_agree rest _ _ st.nw (fun w hw => hv w (by simp [hw])) g1.agree]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, lsum_cons, fadd_assoc]
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [e1]; exact Nat.lt_of_lt_of_le l1 g2.le
      · exact l2 r hr
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
  | [], st, u, h, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, fun r hr => by simp [sumLevel] at hr,
      Nat.le_refl _, fun h => by simp at h, fun h => h⟩
  | [a], st, u, h, hv => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl,
      fun r hr => by simp [sumLevel] at hr; rw [hr]; exact hv a (by simp), Nat.le_refl _,
      fun h => by simp at h, fun h => h⟩

theorem sumLevels_spec : ∀ (fuel : Nat) (v : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ v, w < st.nw) → v ≠ [] → v.length ≤ fuel + 1 →
    ∃ u', CStep n0 u0 st (sumLevels fuel st v).1 u u' ∧ u' (sumLevels fuel st v).2 = lsum (v.map u) ∧
      (sumLevels fuel st v).2 < (sumLevels fuel st v).1.nw
  | fuel, v, st, u, h, hv, hne, hl => by
    by_cases h1 : v.length ≤ 1
    · obtain ⟨a, rfl⟩ : ∃ a, v = [a] := by
        cases v with
        | nil => exact absurd rfl hne
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons b t => simp at h1
      have : sumLevels fuel st [a] = (st, a) := by cases fuel <;> simp [sumLevels]
      rw [this]
      exact ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, by simp [lsum], hv a (by simp)⟩
    · cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [sumLevels, h1, ite_false]
        obtain ⟨u1, g1, v1, l1, _, n1, ne1⟩ := sumLevel_spec v h hv
        obtain ⟨u2, g2, v2, l2⟩ := sumLevels_spec fuel (sumLevel st v).2 g1.sim l1 (ne1 hne)
          (by have := n1 (by omega); omega)
        exact ⟨u2, g1.trans g2, by rw [v2, v1], l2⟩

theorem sumTree_spec (v : List Nat) {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (hv : ∀ w ∈ v, w < st.nw) :
    ∃ u', CStep n0 u0 st (sumTree st v).1 u u' ∧ u' (sumTree st v).2 = lsum (v.map u) ∧
      (sumTree st v).2 < (sumTree st v).1.nw := by
  unfold sumTree
  by_cases hn : v = []
  · subst hn
    simp only [ite_true]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h (.const Fp61.zero) [] [] rfl rfl rfl
    exact ⟨u1, g1, by rw [e1, v1, portVal_const]; rfl, by rw [e1]; exact l1⟩
  · simp only [hn, ite_false]
    exact sumLevels_spec v.length v h hv hn (by omega)

theorem sgdUpdate_spec (eta : Fp61) : ∀ (ws gs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ ws, w < st.nw) → (∀ w ∈ gs, w < st.nw) →
    ∃ u', CStep n0 u0 st (sgdUpdate st eta ws gs).1 u u' ∧
      (sgdUpdate st eta ws gs).2.map u' = List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg eta) b))
        (ws.map u) (gs.map u)
  | w :: ws, g :: gs, st, u, h, hw, hg => by
    simp only [sgdUpdate]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h (.scale (Fp61.neg eta)) [] [g] rfl rfl rfl
    generalize st.edge1 (.scale (Fp61.neg eta)) [] [g] = R1 at *
    obtain ⟨u2, g2, e2, l2, v2⟩ := edge1_step g1.sim .add [] [w, R1.2] rfl rfl rfl
    generalize R1.1.edge1 .add [] [w, R1.2] = R2 at *
    have hw0 := hw w (List.mem_cons_self ..)
    have hg0 := hg g (List.mem_cons_self ..)
    obtain ⟨u3, g3, v3⟩ := sgdUpdate_spec eta ws gs g2.sim
      (fun x hx => by have := hw x (List.mem_cons_of_mem _ hx); have := g1.le; have := g2.le; omega)
      (fun x hx => by have := hg x (List.mem_cons_of_mem _ hx); have := g1.le; have := g2.le; omega)
    refine ⟨u3, g1.trans (g2.trans g3), ?_⟩
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [v3, map_agree ws _ _ st.nw (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (fun x hx => by rw [g2.agree x (by have := g1.le; omega), g1.agree x hx]),
      map_agree gs _ _ st.nw (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (fun x hx => by rw [g2.agree x (by have := g1.le; omega), g1.agree x hx]), e2,
      g3.agree _ l2, v2, portVal_add]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [g1.agree w hw0, e1, v1, portVal_scale]
    simp
  | [], _, st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl⟩
  | _ :: _, [], st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl⟩

end Specs

/-! ## The step computes the SGD step -/

/-- `dL/dy = y - t`. -/
def stepDy (net : Net) (v : Assign) (t : List Fp61) : List Fp61 :=
  List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg Fp61.one) b)) (net.outputs.map v) t

/-- The reverse cotangent of every input at `dL/dy`: the gradient `Jᵀ (y - t)` (`toOptic_vjp`). -/
def stepGrad (net : Net) (v : Assign) (t : List Fp61) : List Fp61 :=
  net.inputs.map (revEdges net.edges v (scatter net.outputs (stepDy net v t)))

theorem toOptic_fwd_ordered (net : Net) : (toOptic net).fwd.ordered = net.ordered := rfl

theorem toOptic_fwd_evalWires (net : Net) (x : List Fp61) : (toOptic net).fwd.evalWires x = net.evalWires x := rfl

theorem toOptic_fwd_outputs (net : Net) : (toOptic net).fwd.outputs = net.outputs ++ (toOptic net).residuals := rfl

theorem toOptic_rev_inputs_length (net : Net) :
    (toOptic net).rev.inputs.length = (toOptic net).residuals.length + net.outputs.length := by
  simp [toOptic]

theorem range_map_writeAll (a b : Nat) (x : List Fp61) (hx : x.length = a + b) :
    ((List.range a).map (writeAll (fun _ => Fp61.zero) (List.range (a + b)) x)) = x.take a ∧
    ((List.range' a b).map (writeAll (fun _ => Fp61.zero) (List.range (a + b)) x)) = x.drop a := by
  have hv : ∀ k < a + b, writeAll (fun _ => Fp61.zero) (List.range (a + b)) x k = x.getD k Fp61.zero := by
    intro k hk
    have := writeAll_getD (fun _ => Fp61.zero) (List.range (a + b)) x List.nodup_range (by simp [hx]) (k := k)
      (by simp; omega)
    rw [getD_of_lt _ _ (by simp; omega), List.getElem_range] at this
    exact this
  constructor
  · apply List.ext_getElem (by simp [hx])
    intro i h1 h2
    have hi : i < a := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [hv i (by omega), getD_of_lt _ _ (by omega)]
  · apply List.ext_getElem (by simp [hx])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_drop, Nat.one_mul]
    rw [hv _ (by simp at h1; omega), getD_of_lt _ _ (by simp at h2; omega)]

/-- **The training step.** On inputs `W ++ x` where `net` evaluates to `v`, and any target `t`,
`trainingStep net nP eta` evaluates and outputs `y = f(W, x)`, `L = Σ 1/2 (y - t)²`, the gradient
`g = stepGrad net v t` on every input, and `W' = W - eta g_W`. The hypotheses are decidable;
`opticChecks` checks those on the reverse leg, and an emitter of steps must check `hres` and
`hfield` too. -/
theorem trainingStep_eval (net : Net) (nP : Nat) (eta : Fp61) (wx t : List Fp61) (v : Assign)
    (hhyp : opticHyps net = true) (hord : net.ordered = true)
    (hres : ∀ w ∈ (toOptic net).residuals, w < net.wires.length)
    (hrord : (toOptic net).rev.ordered = true)
    (hrb : ∀ ed ∈ (toOptic net).rev.edges, ∀ x ∈ ed.tgts, x < (toOptic net).rev.wires.length)
    (hri : ∀ w ∈ (toOptic net).rev.inputs, w < (toOptic net).rev.wires.length)
    (hro : ∀ w ∈ (toOptic net).rev.outputs, w < (toOptic net).rev.wires.length)
    (hfield : ∀ w ∈ net.inputs, net.wires.getD w .index = .field)
    (hwx : wx.length = net.inputs.length) (ht : t.length = net.outputs.length)
    (hev : net.evalWires wx = some v) :
    ∃ u, (trainingStep net nP eta).evalWires (wx ++ t) = some u ∧
      (trainingStep net nP eta).outputs.map u =
        net.outputs.map v ++
          [lsum ((stepDy net v t).map fun d => Fp61.mul (Fp61.inv (Fp61.ofNat 2)) (Fp61.mul d d))] ++
          stepGrad net v t ++
          List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg eta) b)) (wx.take nP) ((stepGrad net v t).take nP) := by
  obtain ⟨hnd, hin, hout, hed⟩ := opticHyps_spec net hhyp
  have htg : ∀ ed ∈ net.edges, ∀ x ∈ ed.tgts, x < net.wires.length := fun ed h => (hed ed h).2.2.1
  let nIn := net.inputs.length
  let nOut := net.outputs.length
  let u0 := writeAll (fun _ => Fp61.zero) (List.range (nIn + nOut)) (wx ++ t)
  obtain ⟨hu0in, hu0t⟩ := range_map_writeAll nIn nOut (wx ++ t) (by simp [hwx, ht, nIn, nOut])
  rw [List.take_left' hwx] at hu0in
  rw [List.drop_left' hwx] at hu0t
  have h0 : CSim (nIn + nOut) u0 ⟨nIn + nOut, []⟩ u0 := ⟨rfl, fun _ h => by simp at h, Nat.le_refl _⟩
  -- the forward leg
  have hfo : ∀ w ∈ (toOptic net).fwd.outputs, w < (toOptic net).fwd.wires.length := by
    rw [toOptic_fwd_outputs]; intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hout w hw
    · exact hres w hw
  obtain ⟨u1, h1, ag1, le1, v1, l1⟩ := splice_spec h0 (toOptic net).fwd wx v (List.range nIn) hu0in
    (by rw [toOptic_fwd_ordered]; exact hord) hwx (by rw [toOptic_fwd_evalWires]; exact hev) (by simp; rfl)
    (fun m hm => by simp at hm; simp; omega) hin htg hfo
  simp only [trainingStep]
  generalize splice ⟨nIn + nOut, []⟩ (toOptic net).fwd (List.range nIn) = S1 at *
  rw [toOptic_fwd_outputs, List.map_append] at v1
  have hl1 : S1.2.length = nOut + (toOptic net).residuals.length := by
    have := congrArg List.length v1; simpa using this
  have vy : (S1.2.take nOut).map u1 = net.outputs.map v := by
    rw [List.map_take, v1, List.take_left' (by simp; rfl)]
  have vr : (S1.2.drop nOut).map u1 = (toOptic net).residuals.map v := by
    rw [List.map_drop, v1, List.drop_left' (by simp; rfl)]
  -- `dL/dy`
  have ht1 : (List.range' nIn nOut).map u1 = t := by
    rw [← hu0t]; apply List.map_congr_left; intro w hw
    simp [List.mem_range'] at hw; exact h1.inputs (by omega)
  obtain ⟨u2, g2, v2, l2⟩ := diffs_spec (S1.2.take nOut) (List.range' nIn nOut) h1
    (fun w hw => l1 w (List.mem_of_mem_take hw)) (fun w hw => by simp [List.mem_range'] at hw; have := h1.base; omega)
  generalize diffs S1.1 (S1.2.take nOut) (List.range' nIn nOut) = S2 at *
  rw [vy, ht1] at v2
  have v2' : S2.2.map u2 = stepDy net v t := v2
  have hl2 : S2.2.length = nOut := by
    have := congrArg List.length v2'; simp [stepDy, ht] at this; simpa [nOut] using this
  -- the loss
  obtain ⟨u3, g3, v3, l3⟩ := halfSquares_spec S2.2 g2.sim l2
  generalize halfSquares S2.1 S2.2 = S3 at *
  obtain ⟨u4, g4, v4, l4⟩ := sumTree_spec S3.2 g3.sim l3
  generalize sumTree S3.1 S3.2 = S4 at *
  -- the reverse leg
  have hq : (stepDy net v t).length = net.outputs.length := by simp [stepDy, ht]
  obtain ⟨ur, her, hvr⟩ := toOptic_rev_eval net v (stepDy net v t) hq
    (fun ed h => ⟨(hed ed h).2.1, (hed ed h).2.2.1, (hed ed h).2.2.2⟩) hout hin
  have g24 := g3.trans g4
  have hins5 : (S1.2.drop nOut ++ S2.2).map u4 = (toOptic net).residuals.map v ++ stepDy net v t := by
    rw [List.map_append, ← vr, ← v2']
    congr 1
    · apply List.map_congr_left; intro w hw
      have := l1 w (List.mem_of_mem_drop hw)
      rw [g24.agree w (by have := g2.le; omega), g2.agree w this]
    · apply List.map_congr_left; intro w hw
      exact g24.agree w (l2 w hw)
  obtain ⟨u5, h5, ag5, le5, v5, l5⟩ := splice_spec g4.sim (toOptic net).rev _ ur _ hins5 hrord
    (by rw [toOptic_rev_inputs_length]; simp [hq])
    her (by rw [toOptic_rev_inputs_length]; simp [hl1, hl2, nOut])
    (fun m hm => by
      rcases List.mem_append.mp hm with hm | hm
      · have := l1 m (List.mem_of_mem_drop hm); have := g2.le; have := g24.le; omega
      · have := l2 m hm; have := g24.le; omega)
    hri hrb hro
  generalize splice S4.1 (toOptic net).rev (S1.2.drop nOut ++ S2.2) = S5 at *
  have v5' : S5.2.map u5 = stepGrad net v t := by
    rw [v5, hvr, stepGrad]
    apply List.map_congr_left; intro w hw
    rw [hfield w hw]; rfl
  -- the update
  have hw5 : ((List.range nIn).take nP).map u5 = wx.take nP := by
    rw [List.map_take, ← hu0in]; congr 1
    apply List.map_congr_left; intro w hw
    simp at hw; exact h5.inputs (by omega)
  obtain ⟨u6, g6, v6⟩ := sgdUpdate_spec eta ((List.range nIn).take nP) (S5.2.take nP) h5
    (fun w hw => by have := List.mem_of_mem_take hw; simp at this; have := h1.base; have := g2.le; have := g24.le; omega)
    (fun w hw => l5 w (List.mem_of_mem_take hw))
  generalize sgdUpdate S5.1 eta ((List.range nIn).take nP) (S5.2.take nP) = S6 at *
  rw [hw5, List.map_take, v5'] at v6
  refine ⟨u6, ?_, ?_⟩
  · have hl : (wx ++ t).length = (List.range (nIn + nOut)).length := by simp [hwx, ht, nIn, nOut]
    show (if (wx ++ t).length = (List.range (nIn + nOut)).length then
      evalEdges S6.1.redges.reverse (writeAll (fun _ => Fp61.zero) (List.range (nIn + nOut)) (wx ++ t)) else none) = some u6
    rw [ite_of_pos hl]
    exact g6.sim.eval
  · show (S1.2.take nOut ++ [S4.2] ++ S5.2 ++ S6.2).map u6 = _
    simp only [List.map_append, List.map_cons, List.map_nil]
    have a6 : ∀ w < S5.1.nw, u6 w = u5 w := g6.agree
    have a5 : ∀ w < S4.1.nw, u5 w = u4 w := ag5
    rw [v6]
    congr 1
    congr 1
    · congr 1
      · rw [← vy]; apply List.map_congr_left; intro w hw
        have hw1 := l1 w (List.mem_of_mem_take hw)
        rw [a6 w (by have := g2.le; have := g24.le; omega), a5 w (by have := g2.le; have := g24.le; omega),
          g24.agree w (by have := g2.le; omega), g2.agree w hw1]
      · rw [a6 _ (by omega), a5 _ l4, v4, v3, ← v2', List.map_map]
        rfl
    · rw [← v5']; apply List.map_congr_left; intro w hw; exact a6 w (l5 w hw)

theorem zipWith_mask_all (P : Nat → Prop) [DecidablePred P] : ∀ (ins : List Nat) (dx : List Fp61),
    (∀ w ∈ ins, P w) → List.zipWith (fun w x => if P w then x else Fp61.zero) ins dx = dx.take ins.length
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | w :: ins, x :: dx, h => by
    simp only [List.zipWith_cons_cons, List.length_cons, List.take_succ_cons]
    rw [ite_of_pos (h w (List.mem_cons_self ..)), zipWith_mask_all P ins dx (fun u hu => h u (List.mem_cons_of_mem _ hu))]

/-- **The step's `g` is `Jᵀ (y - t)`.** For every direction `dx` of the inputs,
`⟨y - t, J dx⟩ = ⟨g, dx⟩`, where `J dx` is the forward tangent `jvpEdges` of `net` at `v`. This
is the adjoint identity of `rev_is_transposed_jacobian` at `q = y - t`; it holds at any primal
assignment `v`. That `jvpEdges` at `v = evalWires x` is the derivative of the evaluated function
(so that `g` is the gradient of `L`) is not proved in this development. -/
theorem stepGrad_is_transposed_jacobian (net : Net) (v : Assign) (t dx : List Fp61) (hhyp : opticHyps net = true)
    (hfield : ∀ w ∈ net.inputs, net.wires.getD w .index = .field) (hdx : dx.length = net.inputs.length) :
    lsum ((net.outputs.zip (stepDy net v t)).map fun wq =>
        Fp61.mul wq.2 (jvpEdges net.edges v (writeAll (fun _ => Fp61.zero) net.inputs dx) wq.1)) =
      lsum (List.zipWith Fp61.mul (stepGrad net v t) dx) := by
  obtain ⟨hnd, hin, hout, hed⟩ := opticHyps_spec net hhyp
  have hm : fieldMask net dx = dx := by
    unfold fieldMask
    rw [zipWith_mask_all (fun w => net.wires.getD w .index = .field) _ dx hfield, ← hdx, List.take_length]
  have := rev_is_transposed_jacobian net net.wires.length v (stepDy net v t) dx hdx hnd hin hout hed
  rw [hm] at this
  rw [this, stepGrad, List.zipWith_map_left]

/-! ## Falsifiers -/

/-- `f(w, x) = w x` at `w = 2`, `x = 3`, target `t = 1`, `eta = 1`: `y = 6`, `y - t = 5`, the
gradient `(5 x, 5 w) = (15, 10)` and `w' = 2 - 15`. A loss head that added the target
(`y + t = 7`) would give `(21, 14)`; a reverse leg fed `y` instead of `y - t`, `(18, 12)`. (The
loss output is not read: its `1/2` is `Fp61.inv`, which `decide` does not reduce.) -/
example :
    let net : Net := ⟨[.field, .field, .field], [⟨.mul, [], [0, 1], [2]⟩], [0, 1], [2]⟩
    let step := trainingStep net 1 Fp61.one
    (step.evalWires [Fp61.ofNat 2, Fp61.ofNat 3, Fp61.one]).map
      (fun u => [0, 2, 3, 4].map fun k => u (step.outputs.getD k 0)) =
    some [Fp61.ofNat 6, Fp61.ofNat 15, Fp61.ofNat 10, Fp61.ofNat (p61 - 13)] := by decide

end Dsig.Hypergraph

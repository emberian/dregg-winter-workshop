import Dsig.Hypergraph.OpticSound

/-! # `Dsig.Hypergraph.Splice`: copying a netlist into a composite

`splice st g ins` copies the edges of `g` into the composite `st`, in list order, with the inputs
of `g` identified with the wires `ins` and fresh targets for every edge (Rust
`reverse_ad_grad::splice`, which copies by layers instead: same values, other wire ids). A wire
without an image reads as wire `0` (`mget`); `splice_spec` assumes an ordered part, where every
wire read has one. `splice_spec`: if `g` is ordered and evaluates on `x` to `v`, and the
composite carries `x` on `ins`, then after the copy the image of every wire of `g` carries its
`v` value; in particular the images of the outputs carry `g`'s outputs.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-- A composite netlist under construction: `nw` wires, edges newest first. -/
structure CSt where
  nw : Nat
  redges : List Edge

namespace CSt

def edge (st : CSt) (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) : CSt × List Nat :=
  ({ nw := st.nw + m, redges := ⟨op, pl, srcs, List.range' st.nw m⟩ :: st.redges }, List.range' st.nw m)

def edge1 (st : CSt) (op : Op) (pl : List Fp61) (srcs : List Nat) : CSt × Nat :=
  ((st.edge op pl srcs 1).1, st.nw)

end CSt

/-- The image of a wire (`0` if it has none; `splice_spec` shows every wire it reads has one). -/
def mget (map : Array (Option Nat)) (w : Nat) : Nat := (map.getD w none).getD 0

def setAll (map : Array (Option Nat)) : List Nat → List Nat → Array (Option Nat)
  | w :: ws, m :: ms => setAll (map.setIfInBounds w (some m)) ws ms
  | _, _ => map

def spliceEdges : Array (Option Nat) → CSt → List Edge → CSt × Array (Option Nat)
  | map, st, [] => (st, map)
  | map, st, ed :: es =>
    let r := st.edge ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length
    spliceEdges (setAll map ed.tgts r.2) r.1 es

/-- Copy `g` into `st` with its inputs identified with `ins`; the images of its outputs. -/
def splice (st : CSt) (g : Net) (ins : List Nat) : CSt × List Nat :=
  let r := spliceEdges (setAll (Array.replicate g.wires.length none) g.inputs ins) st g.edges
  (r.1, g.outputs.map (mget r.2))

/-! ## Lemmas -/

theorem size_setAll : ∀ (map : Array (Option Nat)) (ws ms : List Nat), (setAll map ws ms).size = map.size
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | map, w :: ws, m :: ms => by simp only [setAll]; rw [size_setAll]; simp

theorem setAll_not_mem : ∀ (map : Array (Option Nat)) (ws ms : List Nat) (w : Nat), w ∉ ws →
    (setAll map ws ms).getD w none = map.getD w none
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | map, x :: ws, m :: ms, w, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [setAll]
    rw [setAll_not_mem _ ws ms w h.2]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    rw [ite_of_neg (Ne.symm h.1)]

theorem setAll_mem : ∀ (map : Array (Option Nat)) (ws ms : List Nat), ws.Nodup → ms.length = ws.length →
    (∀ w ∈ ws, w < map.size) → ∀ k < ws.length, (setAll map ws ms).getD (ws.getD k 0) none = some (ms.getD k 0)
  | _, [], _, _, _, _, k, hk => absurd hk (by simp)
  | _, _ :: _, [], _, h, _, _, _ => by simp at h
  | map, w :: ws, m :: ms, hnd, hl, hb, k, hk => by
    rw [List.nodup_cons] at hnd
    simp only [setAll]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [setAll_not_mem _ ws ms w hnd.1]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_true,
        hb w (List.mem_cons_self ..)]
      rfl
    | succ k =>
      simp only [List.getD_cons_succ]
      exact setAll_mem _ ws ms hnd.2 (by simpa using hl)
        (fun x hx => by simp only [Array.size_setIfInBounds]; exact hb x (List.mem_cons_of_mem _ hx)) k
        (by simp at hk; omega)

theorem outVals_congr {e₁ e₂ : Edge} (ins : List Fp61) (hop : e₁.op = e₂.op) (hpl : e₁.pl = e₂.pl)
    (hs : e₁.srcs.length = e₂.srcs.length) (ht : e₁.tgts.length = e₂.tgts.length) :
    outVals e₁ ins = outVals e₂ ins := by
  unfold outVals; rw [hop, hpl, hs, ht]

/-! ## The composite invariant -/

/-- The composite's edges evaluate from `u0` to `u`, every target is fresh (`≥ n0`, the inputs of
the composite) and allocated. -/
structure CSim (n0 : Nat) (u0 : Assign) (st : CSt) (u : Assign) : Prop where
  eval : evalEdges st.redges.reverse u0 = some u
  tgt : ∀ ed ∈ st.redges, ∀ t ∈ ed.tgts, n0 ≤ t ∧ t < st.nw
  base : n0 ≤ st.nw

theorem CSim.inputs {n0 : Nat} {u0 : Assign} {st : CSt} {u : Assign} (h : CSim n0 u0 st u) {w : Nat}
    (hw : w < n0) : u w = u0 w :=
  evalEdges_keep _ u0 u w h.eval fun ed hed ht => by
    have := (h.tgt ed (List.mem_reverse.mp hed) w ht).1; omega

theorem CSim.edge {n0 : Nat} {u0 : Assign} {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (op : Op)
    (pl : List Fp61) (srcs : List Nat) (m : Nat) {outs : List Fp61}
    (ho : outVals ⟨op, pl, srcs, List.range' st.nw m⟩ (srcs.map u) = some outs) :
    CSim n0 u0 (st.edge op pl srcs m).1 (writeAll u (List.range' st.nw m) outs) := by
  refine ⟨?_, fun ed hed t ht => ?_, by simp only [CSt.edge]; have := h.base; omega⟩
  · simp only [CSt.edge, List.reverse_cons]
    rw [evalEdges_append, h.eval]
    simp only [Option.bind_some, evalEdges, ho]
  · simp only [CSt.edge, List.mem_cons] at hed
    rcases hed with rfl | hed
    · simp only [List.mem_range'] at ht; obtain ⟨i, hi, rfl⟩ := ht; have := h.base
      simp only [CSt.edge]; omega
    · have := h.tgt ed hed t ht; simp only [CSt.edge]; omega

theorem CSim.edge1 {n0 : Nat} {u0 : Assign} {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (op : Op)
    (pl : List Fp61) (srcs : List Nat) (hlk : op.lookupLen? = none) (hs : srcs.length = op.arity.1)
    (ht : op.arity.2 = 1) :
    ∃ u', CSim n0 u0 (st.edge1 op pl srcs).1 u' ∧ (∀ w < st.nw, u' w = u w) ∧
      u' st.nw = portVal (op.terms pl) (srcs.map u) 0 ∧ (st.edge1 op pl srcs).1.nw = st.nw + 1 := by
  have ho : outVals ⟨op, pl, srcs, List.range' st.nw 1⟩ (srcs.map u) =
      some [portVal (op.terms pl) (srcs.map u) 0] := by
    simp [outVals, hlk, hs, ht]
  refine ⟨_, h.edge op pl srcs 1 ho, fun w hw => writeAll_range'_lt _ _ _ _ hw, ?_, rfl⟩
  have := writeAll_range'_at u st.nw 1 [portVal (op.terms pl) (srcs.map u) 0] rfl (k := 0) (by omega)
  simpa using this

/-! ## Splicing -/

/-- The images of the wires `d` of `g` are allocated and carry `a`. -/
def MapOk (map : Array (Option Nat)) (st : CSt) (u a : Assign) (d : List Nat) : Prop :=
  ∀ w ∈ d, ∃ m, map.getD w none = some m ∧ m < st.nw ∧ u m = a w

theorem spliceEdges_spec {n0 : Nat} {u0 : Assign} : ∀ (es : List Edge) (map : Array (Option Nat)) (st : CSt)
    (u a v : Assign) (d : List Nat), CSim n0 u0 st u → orderedFrom es d = true →
    (∀ ed ∈ es, ∀ t ∈ ed.tgts, t < map.size) → MapOk map st u a d → evalEdges es a = some v →
    ∃ u', CSim n0 u0 (spliceEdges map st es).1 u' ∧ (∀ w < st.nw, u' w = u w) ∧
      st.nw ≤ (spliceEdges map st es).1.nw ∧
      MapOk (spliceEdges map st es).2 (spliceEdges map st es).1 u' v (definedAfter es d)
  | [], map, st, u, a, v, d, h, _, _, hm, he => by
    simp only [evalEdges, Option.some.injEq] at he
    subst he
    exact ⟨u, h, fun _ _ => rfl, Nat.le_refl _, hm⟩
  | ed :: es, map, st, u, a, v, d, h, ho, hb, hm, he => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hs, ht⟩, hnd⟩, hrest⟩ := ho
    simp only [evalEdges] at he
    split at he
    · rename_i outs hout
      have hlen := outVals_length hout
      -- the copied edge reads the images of the sources, which carry the same values
      have hsv : (ed.srcs.map (mget map)).map u = ed.srcs.map a := by
        rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        obtain ⟨m, hmw, _, hum⟩ := hm w (hs w hw)
        simp only [Function.comp, mget, hmw, Option.getD_some]; exact hum
      have ho' : outVals ⟨ed.op, ed.pl, ed.srcs.map (mget map), List.range' st.nw ed.tgts.length⟩
          ((ed.srcs.map (mget map)).map u) = some outs := by
        rw [hsv, ← hout]; exact outVals_congr _ rfl rfl (by simp) (by simp)
      have h1 := h.edge ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length ho'
      have hb0 : ∀ t ∈ ed.tgts, t < map.size := hb ed (List.mem_cons_self ..)
      have hmap : MapOk (setAll map ed.tgts (List.range' st.nw ed.tgts.length))
          (st.edge ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length).1
          (writeAll u (List.range' st.nw ed.tgts.length) outs) (writeAll a ed.tgts outs) (ed.tgts ++ d) := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          refine ⟨st.nw + k, ?_, by simp [CSt.edge]; omega, ?_⟩
          · rw [← getD_of_lt _ 0 hk, setAll_mem _ _ _ hnd (by simp) hb0 k hk, getD_range' _ _ _ hk]
          · rw [writeAll_range'_at _ _ _ _ (by rw [hlen]) hk, ← getD_of_lt _ 0 hk,
              writeAll_getD _ _ _ hnd hlen hk]
        · obtain ⟨m, hmw, hlt, hum⟩ := hm w hw
          have hwt : w ∉ ed.tgts := fun hm => ht w hm hw
          refine ⟨m, by rw [setAll_not_mem _ _ _ _ hwt, hmw], by simp [CSt.edge]; omega, ?_⟩
          rw [writeAll_range'_lt _ _ _ _ hlt, hum, writeAll_not_mem _ _ _ _ hwt]
      obtain ⟨u', h2, ag, hle, hm'⟩ := spliceEdges_spec es (setAll map ed.tgts (List.range' st.nw ed.tgts.length))
        _ _ (writeAll a ed.tgts outs) v (ed.tgts ++ d) h1 hrest
        (fun e he t htt => by rw [size_setAll]; exact hb e (List.mem_cons_of_mem _ he) t htt) hmap he
      refine ⟨u', h2, fun w hw => ?_, Nat.le_trans (Nat.le_add_right st.nw ed.tgts.length) hle, hm'⟩
      rw [ag w (by simp [CSt.edge]; omega)]; exact writeAll_range'_lt _ _ _ _ hw
    · cases he

/-- **Splicing.** If `g` is ordered and evaluates on `x` to `v`, and the composite carries `x` on
the allocated wires `ins`, the copy evaluates and the images of `g`'s outputs carry `g`'s
outputs. -/
theorem splice_spec {n0 : Nat} {u0 : Assign} {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (g : Net)
    (x : List Fp61) (v : Assign) (ins : List Nat) (hx : ins.map u = x) (hord : g.ordered = true)
    (hl : x.length = g.inputs.length) (hev : g.evalWires x = some v) (hil : ins.length = g.inputs.length)
    (hins : ∀ m ∈ ins, m < st.nw) (hin : ∀ w ∈ g.inputs, w < g.wires.length)
    (htg : ∀ ed ∈ g.edges, ∀ t ∈ ed.tgts, t < g.wires.length) (hout : ∀ w ∈ g.outputs, w < g.wires.length) :
    ∃ u', CSim n0 u0 (splice st g ins).1 u' ∧ (∀ w < st.nw, u' w = u w) ∧
      st.nw ≤ (splice st g ins).1.nw ∧ (splice st g ins).2.map u' = g.outputs.map v ∧
      ∀ y ∈ (splice st g ins).2, y < (splice st g ins).1.nw := by
  subst hx
  simp only [Net.ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hord
  obtain ⟨⟨hnd, ho⟩, hall⟩ := hord
  simp only [Net.evalWires, ite_of_pos hl] at hev
  have hm0 : MapOk (setAll (Array.replicate g.wires.length none) g.inputs ins) st u
      (writeAll (fun _ => Fp61.zero) g.inputs (ins.map u)) g.inputs := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    refine ⟨ins.getD k 0, ?_, hins _ (getD_mem _ _ (by omega)), ?_⟩
    · rw [← getD_of_lt _ 0 hk]
      exact setAll_mem _ _ _ hnd hil (fun w hw => by simpa using hin w hw) k hk
    · have := writeAll_getElem (fun _ => Fp61.zero) g.inputs (ins.map u) hnd hl k hk
      rw [this, getD_of_lt _ _ (show k < ins.length by omega)]; simp
  have hsz : (setAll (Array.replicate g.wires.length none) g.inputs ins).size = g.wires.length := by
    simp [size_setAll]
  simp only [splice]
  generalize setAll (Array.replicate g.wires.length none) g.inputs ins = map0 at hm0 hsz ⊢
  obtain ⟨u', h1, ag, hle, hm⟩ := spliceEdges_spec g.edges map0 st u _ v g.inputs h ho
    (fun ed hed t ht => by rw [hsz]; exact htg ed hed t ht) hm0 hev
  generalize spliceEdges map0 st g.edges = R at *
  have himg : ∀ w ∈ g.outputs, ∃ m, R.2.getD w none = some m ∧ m < R.1.nw ∧ u' m = v w :=
    fun w hw => hm w (by simpa using hall w (by simpa using hout w hw))
  refine ⟨u', h1, ag, hle, ?_, fun y hy => ?_⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    obtain ⟨m, hmw, _, hum⟩ := himg w hw
    simp only [Function.comp, mget, hmw, Option.getD_some]; exact hum
  · simp only [List.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨m, hmw, hlt, _⟩ := himg w hw
    simp only [mget, hmw, Option.getD_some]; exact hlt

end Dsig.Hypergraph

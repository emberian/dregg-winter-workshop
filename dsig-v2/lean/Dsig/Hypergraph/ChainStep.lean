import Dsig.Hypergraph.Bonsai

/-! # `Dsig.Hypergraph.ChainStep`: the link of a chain of training steps

`chainLink step p d o` is the link hypergraph of Rust `chained_training::chain_step`: inputs
`W (p) ++ W_next (p) ++ x ++ t (d + o)`; it splices the training step `step` on `W ++ x ++ t` and
outputs `[L] ++ (W' - W_next)`, where `L` and `W'` are the step's loss and update outputs.
`chainLink_eval` proves it; with `trainingStep_eval` (`chainLink_trainingStep`) the link of
`trainingStep net p eta` outputs `L = Σ 1/2 (y - t)²` and `W - eta g_W - W_next`.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-- `chain_step`'s link: the step spliced on `W ++ x ++ t`, then `W' + (-1) W_next`. -/
def chainLink (step : Net) (p d o : Nat) : Net :=
  let s1 := splice ⟨2 * p + d + o, []⟩ step (List.range p ++ List.range' (2 * p) (d + o))
  let s2 := diffs s1.1 (s1.2.drop (o + 1 + p + d)) (List.range' p p)
  finish (2 * p + d + o) s2.1 (s1.2.getD o 0 :: s2.2)

/-- The emitter's check on the spliced step (the hypotheses of `splice_spec`). -/
def linkHyps (step : Net) : Bool :=
  step.ordered && step.inputs.all (· < step.wires.length) &&
    step.edges.all (fun ed => ed.tgts.all (· < step.wires.length)) && step.outputs.all (· < step.wires.length)

/-- `linkHyps` with the wire count computed once: the compiled `linkHyps` (`linkHyps_eq_fast`). -/
def linkHypsFast (step : Net) : Bool :=
  let nw := step.wires.length
  step.ordered && step.inputs.all (· < nw) && step.edges.all (fun ed => ed.tgts.all (· < nw)) &&
    step.outputs.all (· < nw)

@[csimp] theorem linkHyps_eq_fast : @linkHyps = @linkHypsFast := rfl

/-- **The link.** If `step` (with `p + d + o` inputs and `o + 1 + 2p + d` outputs, passing
`linkHyps`) evaluates on `W ++ xt` to `v`, the link evaluates on `W ++ W_next ++ xt` and outputs
the step's output `o` followed by `W' + (-1) W_next`, `W'` the step's outputs from `o + 1 + p + d`
on (`zipWith` stops at the shorter list; for `trainingStep` they are exactly its `p` updates,
`chainLink_trainingStep`). The loss wire is read with a `0` default, which `hout` rules out. -/
theorem chainLink_eval (step : Net) (p d o : Nat) (W Wn xt : List Fp61) (v : Assign)
    (hh : linkHyps step = true) (hW : W.length = p) (hWn : Wn.length = p) (hxt : xt.length = d + o)
    (hin : step.inputs.length = p + (d + o)) (hout : o < step.outputs.length) (hev : step.evalWires (W ++ xt) = some v) :
    ∃ u, (chainLink step p d o).evalWires (W ++ Wn ++ xt) = some u ∧
      (chainLink step p d o).outputs.map u =
        (step.outputs.map v).getD o Fp61.zero ::
          List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg Fp61.one) b))
            ((step.outputs.map v).drop (o + 1 + p + d)) Wn := by
  simp only [linkHyps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hord, hib⟩, htb⟩, hob⟩ := hh
  have hl : (W ++ Wn ++ xt).length = 2 * p + d + o := by simp [hW, hWn, hxt]; omega
  have hu0 : ∀ a b, a + b ≤ 2 * p + d + o →
      (List.range' a b).map (writeAll (fun _ => Fp61.zero) (List.range (2 * p + d + o)) (W ++ Wn ++ xt)) =
        ((W ++ Wn ++ xt).drop a).take b := by
    intro a b hab
    have := range'_map_writeAll (W ++ Wn ++ xt) a b (by omega)
    rw [hl] at this; exact this
  generalize hu0d : writeAll (fun _ => Fp61.zero) (List.range (2 * p + d + o)) (W ++ Wn ++ xt) = u0 at hu0
  have hWin : (List.range p).map u0 = W := by
    rw [List.range_eq_range', hu0 _ _ (by omega), List.drop_zero, List.append_assoc, List.take_left' hW]
  have hWnin : (List.range' p p).map u0 = Wn := by
    rw [hu0 _ _ (by omega), List.append_assoc, List.drop_left' hW, List.take_left' hWn]
  have hxtin : (List.range' (2 * p) (d + o)).map u0 = xt := by
    rw [hu0 _ _ (by omega), List.drop_left' (by simp [hW, hWn]; omega), ← hxt, List.take_length]
  have h0 := init_sim (2 * p + d + o) u0
  simp only [chainLink]
  obtain ⟨u1, s1, a1, le1, v1, l1⟩ := splice_spec h0 step (W ++ xt) v (List.range p ++ List.range' (2 * p) (d + o))
    (by rw [List.map_append, hWin, hxtin]) hord (by simp [hW, hxt, hin]) hev (by simp [hin])
    (fun m hm => by
      simp only [List.mem_append, List.mem_range, List.mem_range'] at hm
      show m < 2 * p + d + o
      rcases hm with hm | ⟨i, hi, rfl⟩ <;> omega)
    hib (fun ed hed t ht => htb ed hed t ht) hob
  generalize splice ⟨2 * p + d + o, []⟩ step (List.range p ++ List.range' (2 * p) (d + o)) = S1 at *
  obtain ⟨u2, g2, v2, l2⟩ := diffs_spec (S1.2.drop (o + 1 + p + d)) (List.range' p p) s1
    (fun w hw => l1 w (List.mem_of_mem_drop hw))
    (fun w hw => by simp [List.mem_range'] at hw; have : (⟨2 * p + d + o, []⟩ : CSt).nw = 2 * p + d + o := rfl; omega)
  have hWn1 : (List.range' p p).map u1 = Wn := by
    rw [← hWnin]; exact List.map_congr_left fun w hw => s1.inputs (by simp [List.mem_range'] at hw; omega)
  rw [hWn1, List.map_drop, v1] at v2
  have g02 : CStep (2 * p + d + o) u0 ⟨2 * p + d + o, []⟩ (diffs S1.1 (S1.2.drop (o + 1 + p + d)) (List.range' p p)).1 u0 u2 :=
    (⟨s1, a1, le1⟩ : CStep _ u0 _ S1.1 u0 u1).trans g2
  refine ⟨u2, finish_eval _ hl _ (hu0d ▸ g02), ?_⟩
  simp only [finish, List.map_cons]
  rw [v2]
  congr 1
  have ho : o < S1.2.length := by have := congrArg List.length v1; simp at this; omega
  rw [getD_of_lt _ _ ho, g2.agree _ (l1 _ (List.getElem_mem ho)), getD_of_lt _ _ (by simpa using hout)]
  have := congrArg (fun l => l[o]?) v1
  simp only [List.getElem?_map, List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hout, Option.map_some,
    Option.some.injEq] at this
  simpa using this

end Dsig.Hypergraph

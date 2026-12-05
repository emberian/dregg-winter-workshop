import Dsig.Hypergraph.Bonsai
import Dsig.Hypergraph.ChainStep
import Dsig.Hypergraph.OpticEmit
import Dsig.Hypergraph.DcborFast
import Dsig.Hypergraph.Extract

/-! # `Dsig.Hypergraph.ModelEmit`: the emitted model circuits, their optics and training steps

* `model_circuits.dsig.cbor`: `modelNets` (`Dsig.Hypergraph.Bonsai`) and `agenticLoraNet`, the
  LoRA forward of `pancake_catena_weld::agentic_pipeline` (Rust `lora_forward` is its pinned
  lookup; it was built here with the `Bld` mirror of the Rust `Builder` the Rust once used).
* `model_optics.dsig.cbor`: `toOptic` of each of them.
* `training_steps.dsig.cbor`: `trainingStep net nP eta` for each `(source, nP, eta)` the Rust
  tests, examples and library use.
* `chain_links.dsig.cbor`: `chainLink` of the steps the chained-training tests use; each passes
  `linkHyps`, so `chainLink_trainingStep` gives its outputs `L` and `W - eta g_W - W_next`. Each source passes `stepHyps`, which implies the hypotheses of
  `trainingStep_eval` (`stepHyps_eval`): every emitted step outputs `y`, `L`, the transposed
  Jacobian applied to `y - t`, and the update.
-/
namespace Dsig.Hypergraph

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

/-- `pancake_catena_weld::lora_forward(w0)`: `(A, B, x) -> W0 x + B (A x)`, `A: 2 x 4`,
`B: 2 x 2`, in the Rust `Builder`'s order. -/
def agenticLoraNet (w0 : List Fp61) : Net :=
  (runBld 0 (do
    let a ← (List.range 8).mapM fun _ => Bld.input .field
    let bm ← (List.range 4).mapM fun _ => Bld.input .field
    let x ← (List.range 4).mapM fun _ => Bld.input .field
    let ax ← Bld.edge (.varMatVec 2 4 false) [] (a ++ x)
    let bax ← Bld.edge (.varMatVec 2 2 false) [] (bm ++ ax)
    let base ← Bld.edge (.matVec 2 4 0) w0 x
    for (u, v) in base.zip bax do
      let y ← Bld.edge .add [] [u, v]
      Bld.output (y.headD 0))).1

/-- The `w0` of the `agentic_pipeline` tests and example. -/
def agenticW0 : List Fp61 := [1, 2, 0, 1, 0, 1, 3, 2].map Fp61.ofNat

/-- The extractions of the `slotted_egraph` tests (`extractNet`): the mux whose selector is the
constant `1` saturates to its live arm, the input `x` (two inputs); `x + 0` before saturation,
and after it, `x`. -/
def egraphNets : List (String × Net) :=
  [("egraph_mux_live_arm", extractNet 2 [.slot 0]),
   ("egraph_add_zero_src", extractNet 1 [.add (.slot 0) (.const Fp61.zero)]),
   ("egraph_add_zero_dst", extractNet 1 [.slot 0])].filterMap fun (n, o) => o.map (n, ·)

def allModelNets (_u : Unit := ()) : List (String × Net) :=
  modelNets ++ [("agentic_lora_w0", agenticLoraNet agenticW0)] ++ egraphNets

def modelBundle (_u : Unit := ()) : List (String × Hg) := allModelNets.map fun (n, net) => (n, net.toHg)

def modelChecks (_u : Unit := ()) : List (String × Bool) :=
  ("egraph extractions", egraphNets.length == 3) ::
  ("even Hadamard blocks", modelNetsK.all fun (_, k, _) => k % 2 == 0) ::
  allModelNets.map fun (n, net) => (n, net.payloadsOk && net.ordered && net.toHg.wf)

def modelOptics (_u : Unit := ()) : List (String × Net × Optic) := allModelNets.map fun (n, net) => (n, net, toOptic net)

def modelOpticChecks (_u : Unit := ()) : List (String × Bool) :=
  modelOptics.map fun (n, net, o) =>
    (n, opticHyps net && o.fwd.payloadsOk && o.fwd.ordered && o.fwd.toHg.wf &&
      o.rev.payloadsOk && o.rev.ordered && o.rev.toHg.wf &&
      o.fwd.outputs == net.outputs ++ o.residuals &&
      o.rev.inputs.length == o.residuals.length + net.outputs.length &&
      o.rev.outputs.length == net.inputs.length)

/-! ## Training steps -/

/-- The emitter's check on the source of a step. -/
def stepHyps (net : Net) : Bool :=
  let o := toOptic net
  opticHyps net && net.ordered && o.residuals.all (· < net.wires.length) && o.rev.ordered &&
    o.rev.edges.all (fun ed => ed.tgts.all (· < o.rev.wires.length)) &&
    o.rev.inputs.all (· < o.rev.wires.length) && o.rev.outputs.all (· < o.rev.wires.length) &&
    net.inputs.all fun w => decide (net.wires.getD w .index = .field)

/-- `stepHyps` with the wire counts computed once and the sorts read from an array: the compiled
`stepHyps` (`stepHyps_eq_fast`). -/
def stepHypsFast (net : Net) : Bool :=
  let o := toOptic net
  let nw := net.wires.length
  let rw := o.rev.wires.length
  let ws := net.wires.toArray
  opticHyps net && net.ordered && o.residuals.all (· < nw) && o.rev.ordered &&
    o.rev.edges.all (fun ed => ed.tgts.all (· < rw)) &&
    o.rev.inputs.all (· < rw) && o.rev.outputs.all (· < rw) &&
    net.inputs.all fun w => decide (ws.getD w .index = .field)

@[csimp] theorem stepHyps_eq_fast : @stepHyps = @stepHypsFast := by
  funext net
  simp only [stepHyps, stepHypsFast, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_toArray]

/-- **Every emitted step is the training step.** For a source passing `stepHyps`, on inputs
`W ++ x` where it evaluates to `v` and any target `t`, `trainingStep net nP eta` evaluates and
outputs `y`, `L = Σ 1/2 (y - t)²`, `g = stepGrad net v t` and `W - eta g_W` (`trainingStep_eval`). -/
theorem stepHyps_eval (net : Net) (nP : Nat) (eta : Fp61) (wx t : List Fp61) (v : Assign)
    (h : stepHyps net = true) (hwx : wx.length = net.inputs.length) (ht : t.length = net.outputs.length)
    (hev : net.evalWires wx = some v) :
    ∃ u, (trainingStep net nP eta).evalWires (wx ++ t) = some u ∧
      (trainingStep net nP eta).outputs.map u =
        net.outputs.map v ++
          [lsum ((stepDy net v t).map fun d => Fp61.mul (Fp61.inv (Fp61.ofNat 2)) (Fp61.mul d d))] ++
          stepGrad net v t ++
          List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg eta) b)) (wx.take nP) ((stepGrad net v t).take nP) := by
  simp only [stepHyps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hhyp, hord⟩, hres⟩, hrord⟩, hrb⟩, hri⟩, hro⟩, hfield⟩ := h
  exact trainingStep_eval net nP eta wx t v hhyp hord (fun w hw => by simpa using hres w hw) hrord
    (fun ed hed x hx => by simpa using hrb ed hed x hx) (fun w hw => by simpa using hri w hw)
    (fun w hw => by simpa using hro w hw) hfield hwx ht hev

/-- `(name, source, nP, eta)`: the `grad_*` steps of `tests/reverse_ad_grad.rs` (`nP = 4`,
`eta = 1/3`), its LoRA steps (`eta = 1/3`, and `1/16` for the tamper test), the chained-training
LoRA (`eta = 1/16`), the bench LoRA and the `agentic_pipeline` LoRA (`eta = 1/1024`). -/
def stepSpecs : List (String × String × Nat × Fp61) :=
  let third := Fp61.inv (Fp61.ofNat 3)
  ((List.range 8).map fun i => (s!"step_grad_{i}", s!"grad_{i}", 4, third)) ++
  [("step_lora_8x128_s77_r2_b64", "lora_8x128_s77_r2_b64", 2 * (128 + 8), third),
   ("step_lora_8x128_s77_r2_b64_sq", "lora_8x128_s77_r2_b64_sq", 2 * (128 + 8), third),
   ("step_lora_8x128_s77_r2_b64_sq_eta16", "lora_8x128_s77_r2_b64_sq", 2 * (128 + 8), Fp61.inv (Fp61.ofNat 16)),
   ("step_lora_8x128_s77_r1_b64_sq", "lora_8x128_s77_r1_b64_sq", 128 + 8, Fp61.inv (Fp61.ofNat 16)),
   ("step_lora_64x256_s3_r4_b256_sq", "lora_64x256_s3_r4_b256_sq", 4 * (256 + 64), Fp61.inv (Fp61.ofNat 1024)),
   ("step_lora_256x1024_s3_r16_b1024_sq", "lora_256x1024_s3_r16_b1024_sq", 16 * (1024 + 256), Fp61.inv (Fp61.ofNat 1024)),
   ("step_agentic_lora_w0", "agentic_lora_w0", 12, Fp61.inv (Fp61.ofNat 1024))]

def sourceNet (n : String) : Option Net :=
  ((testNets ++ allModelNets).find? (·.1 == n)).map (·.2)

/-- `(name, source name, source, nP, eta, step)`. -/
def stepFixtures (_u : Unit := ()) : List (String × String × Net × Nat × Fp61 × Net) :=
  stepSpecs.filterMap fun (n, s, nP, eta) => (sourceNet s).map fun net => (n, s, net, nP, eta, trainingStep net nP eta)

def stepChecks (_u : Unit := ()) : List (String × Bool) :=
  (if stepFixtures.length == stepSpecs.length then [] else [("step sources", false)]) ++
  stepFixtures.map fun (n, _, net, nP, _, st) =>
    (n, stepHyps net && decide (nP ≤ net.inputs.length) && st.payloadsOk && st.ordered && st.toHg.wf)

def encodeStepBundle (fs : List (String × String × Net × Nat × Fp61 × Net)) : Dcbor.Cbor :=
  .array (fs.map fun (n, s, _, nP, eta, st) =>
    .array [.text n.toByteArray.data.toList, .text s.toByteArray.data.toList, .uint nP, .uint eta.val,
      encodeHg st.toHg])

def decodeStepBundle : Dcbor.Cbor → Option (List (List UInt8 × List UInt8 × Nat × Nat × Hg))
  | .array xs => Dsig.Ir.mapListOpt (fun
      | .array [.text n, .text s, .uint nP, .uint eta, g] => (decodeHg g).map fun g => (n, s, nP, eta, g)
      | _ => none) xs
  | _ => none

private def natCsv (xs : List Nat) : String := String.intercalate "," (xs.map toString)

private def draws (seed : UInt64) (n : Nat) (m : Nat) : List Fp61 :=
  ((List.range n).foldl (fun (acc : List Fp61 × UInt64) _ =>
    let (z, s) := splitmix acc.2
    (acc.1 ++ [Fp61.ofNat (z.toNat % m)], s)) ([], seed)).1

/-- `eval <name> <inputs> <outputs>` for the model circuits small enough to evaluate here (the
test LoRA blocks; the Hadamard-1024 and the bench blocks are checked in Rust against the fast
transforms). -/
def modelKatLines (_u : Unit := ()) : List String :=
  ["# Lean-computed evaluations of the model circuits (written by `lake exe dsig-emit`; do not edit)."] ++
  ((allModelNets.filter fun (n, _) => !n.startsWith "hadamard" && !n.startsWith "lora_64" && !n.startsWith "lora_256").zipIdx.map fun ((n, net), k) =>
    let x := draws (UInt64.ofNat (9000 + k)) net.inputs.length 1000
    match net.toHg.eval x with
    | some y => s!"eval {n} {natCsv (x.map (·.val))} {natCsv (y.map (·.val))}"
    | none => s!"eval {n} {natCsv (x.map (·.val))} none")

/-- `step <name> <nP> <eta> <w ++ x ++ t> <outputs>`: Lean evaluations of every emitted step but
the bench ones. -/
def stepKatLines (_u : Unit := ()) : List String :=
  ["# Lean-computed evaluations of the emitted training steps (written by `lake exe dsig-emit`; do not edit)."] ++
  ((stepFixtures.filter fun (n, _) => !n.startsWith "step_lora_64" && !n.startsWith "step_lora_256").zipIdx.map fun ((n, _, net, nP, eta, st), k) =>
    let x := draws (UInt64.ofNat (7000 + k)) (net.inputs.length + net.outputs.length) 1000
    let out : String := match st.toHg.eval x with
      | some (y : List Fp61) => natCsv (y.map Fp61.val)
      | none => "none"
    s!"step {n} {nP} {eta.val} {natCsv (x.map Fp61.val)} {out}")

/-! ## Chain links -/

/-- **The link of a training step.** For a source passing `stepHyps` whose step passes
`linkHyps`, on `W ++ W_next ++ x ++ t` where the source evaluates on `W ++ x` to `v`, the link
outputs `L = Σ 1/2 (y - t)²` and `W - eta g_W - W_next`. -/
theorem chainLink_trainingStep (net : Net) (nP : Nat) (eta : Fp61) (W Wn x t : List Fp61) (v : Assign)
    (h : stepHyps net = true) (hl : linkHyps (trainingStep net nP eta) = true)
    (hW : W.length = nP) (hWn : Wn.length = nP) (hx : W.length + x.length = net.inputs.length)
    (ht : t.length = net.outputs.length) (hev : net.evalWires (W ++ x) = some v) :
    ∃ u, (chainLink (trainingStep net nP eta) nP x.length net.outputs.length).evalWires (W ++ Wn ++ (x ++ t)) = some u ∧
      (chainLink (trainingStep net nP eta) nP x.length net.outputs.length).outputs.map u =
        lsum ((stepDy net v t).map fun d => Fp61.mul (Fp61.inv (Fp61.ofNat 2)) (Fp61.mul d d)) ::
          List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg Fp61.one) b))
            (List.zipWith (fun a b => Fp61.add a (Fp61.mul (Fp61.neg eta) b)) W ((stepGrad net v t).take nP)) Wn := by
  obtain ⟨us, hs, vs⟩ := stepHyps_eval net nP eta (W ++ x) t v h (by simp [hx]) ht hev
  have hin : (trainingStep net nP eta).inputs.length = nP + (x.length + net.outputs.length) := by
    simp [trainingStep]; omega
  have hlen : (trainingStep net nP eta).outputs.length = net.outputs.length + 1 + net.inputs.length + nP := by
    have := congrArg List.length vs
    simp [stepGrad, List.length_zipWith, hW] at this
    omega
  obtain ⟨u, he, vu⟩ := chainLink_eval (trainingStep net nP eta) nP x.length net.outputs.length W Wn (x ++ t) us hl
    hW hWn (by simp [ht]) hin (by omega) (by rw [← List.append_assoc]; exact hs)
  refine ⟨u, he, ?_⟩
  rw [vu, vs]
  have hg : (stepGrad net v t).length = net.inputs.length := by simp [stepGrad]
  congr 1
  · simp [List.getD, List.getElem?_append_right]
  · congr 1
    rw [show net.outputs.length + 1 + nP + x.length = (net.outputs.map v ++ [lsum ((stepDy net v t).map
        fun d => Fp61.mul (Fp61.inv (Fp61.ofNat 2)) (Fp61.mul d d))] ++ stepGrad net v t).length by
        simp [hg]; omega, List.drop_left, List.take_left' hW]

/-- The links the chained-training tests use: `(name, step name, step, link)`. -/
def linkFixtures (_u : Unit := ()) : List (String × String × Nat × Net × Net) :=
  stepFixtures.filterMap fun (n, _, net, nP, _, st) =>
    if n == "step_lora_8x128_s77_r1_b64_sq" then
      some (s!"link_{n.drop 5}", n, nP, st, chainLink st nP (net.inputs.length - nP) net.outputs.length)
    else none

def linkChecks (_u : Unit := ()) : List (String × Bool) :=
  (if linkFixtures.length == 1 then [] else [("link steps", false)]) ++
  linkFixtures.map fun (n, _, _, st, lk) => (n, linkHyps st && lk.payloadsOk && lk.ordered && lk.toHg.wf)

def encodeLinkBundle (fs : List (String × String × Nat × Net × Net)) : Dcbor.Cbor :=
  .array (fs.map fun (n, s, _, _, lk) =>
    .array [.text n.toByteArray.data.toList, .text s.toByteArray.data.toList, encodeHg lk.toHg])

def decodeLinkBundle : Dcbor.Cbor → Option (List (List UInt8 × List UInt8 × Hg))
  | .array xs => Dsig.Ir.mapListOpt (fun
      | .array [.text n, .text s, g] => (decodeHg g).map fun g => (n, s, g)
      | _ => none) xs
  | _ => none

/-! ## Bench circuits -/

/-- `examples/bench.rs`'s layered circuit: each node of a layer is `Add` or `Mul` of two uniformly
drawn nodes of the previous layer (draws `x`, `y`, then the operation bit, as the old Rust bench). -/
def benchLayered (width depth : Nat) : Bld Unit := do
  let mut layer : List Nat ← (List.range width).mapM fun _ => Bld.input .field
  for _ in [0:depth] do
    let pool := layer.toArray
    layer ← (List.range width).mapM fun _ => do
      let x ← Bld.pick pool
      let y ← Bld.pick pool
      let c ← Bld.next
      let o ← Bld.edge (if c &&& 1 == 0 then .add else .mul) [] [x, y]
      pure (o.headD 0)
  for w in layer do
    Bld.output w

/-- The circuits of `examples/bench.rs` (`bench_circuits.dsig.cbor`): the rank-one recurrence
`S_t = 3 S_(t-1) + u_t k_t^T` (`T = 256`, `d = 32`) without and with readouts, and a layered
circuit of width 4096 and depth 16. -/
def benchNets (_u : Unit := ()) : List (String × Net) :=
  [("bench_recurrence_t256_d32", recurrenceNet 256 32 (Fp61.ofNat 3) false),
   ("bench_recurrence_t256_d32_readout", recurrenceNet 256 32 (Fp61.ofNat 3) true),
   ("bench_layered_w4096_d16", (runBld 5 (benchLayered 4096 16)).1)]

def benchBundle (_u : Unit := ()) : List (String × Hg) := benchNets.map fun (n, net) => (n, net.toHg)

def benchChecks (_u : Unit := ()) : List (String × Bool) :=
  benchNets.map fun (n, net) => (n, net.payloadsOk && net.ordered && net.toHg.wf)

/-- The optic the bench reports on: the recurrence without readouts. -/
def benchOptics (_u : Unit := ()) : List (String × Net × Optic) :=
  (benchNets.take 1).map fun (n, net) => (n, net, toOptic net)

def benchOpticChecks (_u : Unit := ()) : List (String × Bool) :=
  benchOptics.map fun (n, net, o) =>
    (n, opticHyps net && o.fwd.payloadsOk && o.fwd.ordered && o.fwd.toHg.wf &&
      o.rev.payloadsOk && o.rev.ordered && o.rev.toHg.wf &&
      o.fwd.outputs == net.outputs ++ o.residuals &&
      o.rev.inputs.length == o.residuals.length + net.outputs.length &&
      o.rev.outputs.length == net.inputs.length)

end Dsig.Hypergraph

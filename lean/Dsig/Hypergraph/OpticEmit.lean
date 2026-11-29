import Dsig.Hypergraph.Fixtures
import Dsig.Hypergraph.OpticSound

/-! # `Dsig.Hypergraph.OpticEmit`: the emitted optics

`opticBundle` is `crates/dsig-hypergraph/descriptors/optics.dsig.cbor`: for every test circuit
the Rust crate differentiates, its name, the forward leg, the reverse leg and the residual wires
of `toOptic`. `opticHyps` is the check the emitter runs on each source netlist; it implies the
hypotheses of `toOptic_vjp` (`opticHyps_spec`), so every emitted reverse leg computes `Jᵀ q`.
`opticKatLines` are Lean evaluations of each reverse leg, for the Rust KAT.
-/
namespace Dsig.Hypergraph

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

/-- The edge and boundary facts `toOptic_vjp` assumes, as a decidable check. -/
def opticHyps (net : Net) : Bool :=
  decide net.inputs.Nodup && net.inputs.all (· < net.wires.length) &&
  net.outputs.all (· < net.wires.length) &&
  net.edges.all fun ed =>
    decide ed.tgts.Nodup && ed.srcs.all (· < net.wires.length) && ed.tgts.all (· < net.wires.length) &&
    (ed.op.lookupLen?.isSome || (ed.srcs.length == ed.op.arity.1 && ed.tgts.length == ed.op.arity.2))

theorem opticHyps_spec (net : Net) (h : opticHyps net = true) :
    net.inputs.Nodup ∧ (∀ w ∈ net.inputs, w < net.wires.length) ∧ (∀ w ∈ net.outputs, w < net.wires.length) ∧
      ∀ ed ∈ net.edges, EdgeShaped net.wires.length ed := by
  simp only [opticHyps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hnd, hin⟩, hout⟩, hed⟩ := h
  refine ⟨hnd, fun w hw => by simpa using hin w hw, fun w hw => by simpa using hout w hw, fun ed hed' => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hed ed hed'
  refine ⟨h1, fun w hw => by simpa using h2 w hw, fun w hw => by simpa using h3 w hw, fun hlk => ?_⟩
  simp only [hlk, Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h4
  exact h4

/-- The test circuits whose optics the Rust tests and library use. -/
def opticWanted (name : String) : Bool :=
  name.startsWith "optic_adjoint" || name.startsWith "optic_deriv" || name.startsWith "recurrence_" ||
  name.startsWith "grad_" || name == "optic_linear" || name == "optic_index"

def opticFixtures : List (String × Net × Optic) :=
  (testNets.filter fun (n, _) => opticWanted n).map fun (n, net) => (n, net, toOptic net)

def encodeOpticBundle (fs : List (String × Net × Optic)) : Dcbor.Cbor :=
  .array (fs.map fun (n, _, o) =>
    .array [.text n.toByteArray.data.toList, encodeHg o.fwd.toHg, encodeHg o.rev.toHg,
      .array (o.residuals.map .uint)])

def decodeOpticBundle : Dcbor.Cbor → Option (List (List UInt8 × Hg × Hg × List Nat))
  | .array xs => Dsig.Ir.mapListOpt (fun
      | .array [.text n, f, r, .array rs] => do
        let f ← decodeHg f
        let r ← decodeHg r
        let rs ← Dsig.Ir.mapListOpt (fun | .uint k => some k | _ => none) rs
        pure (n, f, r, rs)
      | _ => none) xs
  | _ => none

/-- Every emitted optic: its source meets `opticHyps`, both legs are well formed and ordered,
and the forward leg is the source with the residuals appended to its outputs. -/
def opticChecks : List (String × Bool) :=
  opticFixtures.map fun (n, net, o) =>
    (n, opticHyps net && o.fwd.payloadsOk && o.fwd.ordered && o.fwd.toHg.wf &&
      o.rev.payloadsOk && o.rev.ordered && o.rev.toHg.wf &&
      o.fwd.outputs == net.outputs ++ o.residuals &&
      o.rev.inputs.length == o.residuals.length + net.outputs.length &&
      o.rev.outputs.length == net.inputs.length)

private def natCsv (xs : List Nat) : String := String.intercalate "," (xs.map toString)

/-- `pin optics <bytes> <pin>`, then `vjp <name> <x> <q> <grad>` per optic: `grad` is the reverse
leg evaluated (`Hg.eval`) on the forward leg's residual values at `x` and the cotangent `q`. -/
def opticKatLines : List String :=
  let bytes := Dcbor.enc (encodeOpticBundle opticFixtures)
  let pin := byteListToHexLower (turboShake256List bytes pinDomain 32)
  let qOf (seed : UInt64) (n : Nat) : List Fp61 :=
    ((List.range n).foldl (fun (acc : List Fp61 × UInt64) _ =>
      let (z, s) := splitmix acc.2
      (acc.1 ++ [Fp61.ofNat (z.toNat % p61)], s)) ([], seed)).1
  ["# Lean-computed reverse-leg evaluations of the emitted optics (written by `lake exe dsig-emit`; do not edit).",
   s!"pin optics {bytes.length} {pin}"] ++
  (opticFixtures.zipIdx.filterMap fun ((n, net, o), k) =>
    (hgFixtures.find? (·.1 == n)).map fun (_, _, x) =>
      let q := qOf (UInt64.ofNat (5000 + k)) net.outputs.length
      match o.fwd.toHg.eval x with
      | none => s!"vjp {n} {natCsv (x.map (·.val))} {natCsv (q.map (·.val))} none"
      | some y =>
        match o.rev.toHg.eval (y.drop net.outputs.length ++ q) with
        | some g => s!"vjp {n} {natCsv (x.map (·.val))} {natCsv (q.map (·.val))} {natCsv (g.map (·.val))}"
        | none => s!"vjp {n} {natCsv (x.map (·.val))} {natCsv (q.map (·.val))} none")

end Dsig.Hypergraph

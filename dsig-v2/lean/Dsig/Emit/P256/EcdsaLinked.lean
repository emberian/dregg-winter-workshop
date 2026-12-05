import Dsig.Emit.P256.Ecdsa
import Dsig.Emit.P256.Link

/-! # `Dsig.Emit.P256.EcdsaLinked` — P-256 Variant A (shared range pull) composed with the MAC link

Combines `p256EcdsaDescriptorAShared` (with `qx`, `qy`, `e` committed instead of public) and
`Link.linkDescriptor reps` into one two-phase `CanonicalDescriptor` so P-256 verification and
the `GF(2^128)` Frigo–shelat MAC link over the 768 interface bits `(qx, qy, e)` share a single
hiding WHIR commitment and opening.

The interface identity `iface` (`EmitEvalCheck`) asserts:

    Σ_{l < 96} link.limb[l] · Y^l
      - Σ_{i < 32} key.qx_l{i}[0] · Y^i
      - Σ_{i < 32} key.qy_l{i}[0] · Y^{32 + i}
      - Σ_{i < 32} fin.e_l{i}[0]  · Y^{64 + i} = 0

in `Fp61[Y]`, adding zero committed columns and zero LogUp/LinMem bus terms. Together with
`Link.packCheck` (which constrains `link.limb[l]` to the 8-bit integer packed from boolean
`link.x[8 l .. 8 l + 7]`), every interface byte limb `qx_l{i}`, `qy_l{i}`, `e_l{i}` is in
`[0, 256)` and equals the exact shared bits authenticated by the `reps` second-phase MAC checks. -/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir

set_option autoImplicit false

/-- Variant A (shared range pull) with `(qx, qy, e)` committed rather than public. -/
def p256EcdsaCfgASharedCommitted : ECfg :=
  { p256EcdsaCfgAShared with committedInterface := true }

/-- `link`'s 512-row range table renamed to `link_rng` so it coexists with `ec`'s 256-row `rng`. -/
def linkRngTable : EmitTable :=
  { Link.rngTable with name := "link_rng" }

/-- Every `link.q` entry lies in `link_rng` (`[0, 512)`). -/
def linkQRange : EmitLogUpPull :=
  { Link.qRange with target := "link_rng" }

/-- Interface tie: `link.limb[0..96]` equals `key.qx_l0..31 ‖ key.qy_l0..31 ‖ fin.e_l0..31` on row 0. -/
def ifaceCheck : EmitEvalCheck :=
  let negLimb (tbl nm : String) (base i : Nat) : EmitEvalTerm :=
    { coeff := p61 - 1
      shift := base + i
      factor := none
      poly := { table := tbl, weight := "live", exponent := "z0", value := .col s!"{nm}_l{i}" } }
  { name := "iface"
    terms :=
      { coeff := 1
        shift := 0
        factor := none
        poly := Link.lpoly "lw" "e128" (.col "limb") } ::
      ((List.range 32).map (negLimb "key" "qx" 0) ++
       (List.range 32).map (negLimb "key" "qy" 32) ++
       (List.range 32).map (negLimb "fin" "e" 64)) }

/-- Second-phase columns of the composed descriptor (in strictly increasing `(table, col)` order). -/
def ecdsaLinkedSecondPhase (reps : Nat) : SecondPhase :=
  ⟨"mac",
    [("link", "t"), ("link", "q")] ++
    (List.range reps).map (fun r => ("link", Link.aCol r)) ++
    [("link", "m"), ("link_rng", "mult")]⟩

/-- Composed P-256 ECDSA + `reps`-repetition `GF(2^128)` MAC link descriptor (`p256_ecdsa_a_linked`). -/
def p256EcdsaALinkedDescriptor (reps : Nat) : CanonicalDescriptor :=
  let base := ecdsaDescriptor p256EcdsaCfgASharedCommitted
  { tables := base.tables ++ [Link.linkTable reps, linkRngTable]
    polyGates := base.polyGates ++
      [mkBoolGate "x_bool" "link" "x", mkBoolGate "b_bool" "link" "b", mkBoolGate "t_bool" "link" "t"]
    logupPulls := base.logupPulls ++ [linkQRange]
    linmemBuses := base.linmemBuses
    beforeBounds := []
    keccakCalls := []
    evalChecks := Link.packCheck :: ifaceCheck :: (List.range reps).map Link.macCheck
    secondPhase := some (ecdsaLinkedSecondPhase reps) }

/-- The 3-repetition QROM-128 linked P-256 descriptor. -/
def p256EcdsaDescriptorALinked : CanonicalDescriptor := p256EcdsaALinkedDescriptor 3

#guard (validateDescriptor p256EcdsaDescriptorALinked).isOk
#guard (validateEvalChecks p256EcdsaDescriptorALinked).isOk
#guard (validateSecondPhase p256EcdsaDescriptorALinked).isOk

end Dsig.Emit.P256

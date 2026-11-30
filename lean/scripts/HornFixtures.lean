import Dsig.Horn.CfgDescriptor
import Dsig.Horn.CtlDescriptor
import Dsig.Horn.CongruenceDescriptor
import Dsig.Horn.CtlNuFixture
import Dsig.Horn.ParityDescriptor
import Dsig.Emit.DcborEmit

/-! Writes the Horn-layer fixtures the Rust tests prove (`crates/dsig-certs/tests/horn.rs`):

`lake env lean --run scripts/HornFixtures.lean <repo root>`

For each fixture it writes `<name>.dl`, the descriptor `<name>.dsig.cbor` of the circuit the
soundness theorem is about (`cfgCircuit`, `ctlCircuit`, `eqCircuit`, and `gfpDescriptor` of
`nuCircuit` and `parityCircuit`), the manifest
`<name>.dlprog` the Rust builder reads, and `<name>.pins` (descriptor pin, manifest pin). It
refuses unless `parseDatalog` of the `.dl` text gives back the same circuit, so
`dsig-emit datalog <name>.dl` would compile the same descriptor; for `horn_ctl_nu` it compiles
the least-fixpoint one, and no `dsig-emit` kind emits `gfpDescriptor` yet. -/

open Dsig.Ir Dsig.Emit Dsig.Emit.Datalog

def artifact (name : String) (desc : CanonicalDescriptor) : Except String (ByteArray × String) := do
  match validateDescriptor desc with
  | .error err => throw s!"schema error in {name}: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do throw s!"non-canonical CBOR in {name}"
  unless decodeDescriptorBytes (encodeDescriptorBytes desc) == some desc do
    throw s!"wire decode roundtrip failed in {name}"
  let (bytes, pin) := descriptorCborBytesAndPin desc
  if bytes.size > maxCanonBytes then throw s!"descriptor {name} exceeds size limit"
  pure (bytes, pin)

/-- Name, `.dl` text, circuit, relation names, and whether the descriptor is the
greatest-fixpoint one (`Dsig.Horn.gfpDescriptor`, no rank bounds). -/
def fixtures : List (String × String × DatalogCircuit × List (String × Nat) × Bool) :=
  let g := Dsig.Horn.Cfg.bracketGrammar
  let φ := Dsig.Horn.Ctl.ctlFixture
  let ν := Dsig.Horn.CtlNu.nuFixture
  let R := Dsig.Horn.Congruence.ringRules
  [("horn_cfg_brackets", Dsig.Horn.Cfg.cfgDlText g 6 6, Dsig.Horn.Cfg.cfgCircuit g 6 6,
      Dsig.Horn.Cfg.cfgNames g, false),
   ("horn_ctl", Dsig.Horn.Ctl.ctlDlText φ 6 6, Dsig.Horn.Ctl.ctlCircuit φ 6 6,
      Dsig.Horn.Ctl.ctlNames φ, false),
   -- not a certificate: the least-fixpoint CTL program under the rank-free descriptor
   ("horn_ctl_lfp_rules_rank_free", Dsig.Horn.Ctl.ctlDlText φ 6 6, Dsig.Horn.Ctl.ctlCircuit φ 6 6,
      Dsig.Horn.Ctl.ctlNames φ, true),
   ("horn_ctl_nu", Dsig.Horn.CtlNu.nuDlText ν 6 6, Dsig.Horn.CtlNu.nuCircuit ν 6 6,
      Dsig.Horn.CtlNu.nuNames ν, true),
   ("horn_parity_d1", Dsig.Horn.Parity.parityDlText 1 7 6, Dsig.Horn.Parity.parityCircuit 1 7 6,
      Dsig.Horn.Parity.parityNames 1, true),
   ("horn_parity_d2", Dsig.Horn.Parity.parityDlText 2 7 6, Dsig.Horn.Parity.parityCircuit 2 7 6,
      Dsig.Horn.Parity.parityNames 2, true),
   ("horn_egraph_ring", Dsig.Horn.Congruence.eqDlText R 7 6, Dsig.Horn.Congruence.eqCircuit R 7 6,
      Dsig.Horn.Congruence.eqNames, false)]

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD ".."
  let dir := root / "crates" / "dsig-certs" / "tests" / "kat"
  for (name, text, circuit, names, gfp) in fixtures do
    unless circuit.wf do
      IO.eprintln s!"{name}: circuit is not well formed"; return 1
    match parseDatalog text with
    | .error e => IO.eprintln s!"{name}: .dl does not parse: {e}"; return 1
    | .ok spec =>
      unless spec.circuit == circuit do
        IO.eprintln s!"{name}: .dl parses to a different circuit"; return 1
    let spec : DatalogSpec := ⟨circuit, names⟩
    let desc := if gfp then Dsig.Horn.gfpDescriptor circuit else compileDatalogDescriptor circuit
    match artifact name desc with
    | .error e => IO.eprintln e; return 1
    | .ok (bytes, pin) =>
      IO.FS.writeFile (dir / s!"{name}.dl") text
      IO.FS.writeBinFile (dir / s!"{name}.dsig.cbor") bytes
      IO.FS.writeFile (dir / s!"{name}.dlprog") spec.manifest
      IO.FS.writeFile (dir / s!"{name}.pins") s!"{pin} {spec.manifestPin}\n"
      IO.println s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={spec.manifestPin}"
  return 0

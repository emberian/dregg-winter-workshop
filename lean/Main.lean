import Dsig.Emit.Relations
import Dsig.Emit.WotsMerkleWiring
import Dsig.Emit.Kat
import Dsig.DarkCoord.ClearingR1csEmit
import Dsig.DarkCoord.CircuitsEmit
import Dsig.Emit.GuardrailDescriptor
import Dsig.ZkStripe.CallTree
import Dsig.Emit.CertDescriptors
import Dsig.Emit.NfaSpec
import Dsig.Emit.DatalogDescriptor
import Dsig.Horn.Emit
import Dsig.Horn.LinearEmit
import Dsig.Emit.FarkasSpec
import Dsig.Emit.StratDescriptor
import Dsig.Policy.AgentPolicy
import Dsig.Emit.CertLpDescriptors
import Dsig.Emit.RealCryptoDescriptors
import Dsig.Emit.Aes128GcmDescriptor
import Dsig.Emit.Aes128GcmPtDescriptor
import Dsig.Emit.MlDsa.KeccakF
import Dsig.Emit.P256EcdsaDescriptor
import Dsig.Hypergraph.Artifacts
import Dsig.Emit.SharedPullRange
import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase
import Dsig.Emit.MlDsa65ResidueDescriptor
import Dsig.Emit.P256.Link
import Dsig.Emit.IrCache

open Dsig.Ir
open Dsig.Emit
open Dsig.DarkCoord

/-! `dsig-emit [--check] [WORKSPACE_ROOT]`

Writes every Lean-emitted artifact under `WORKSPACE_ROOT/crates` (default: the repository this
`lean/` directory belongs to):
* `dsig-piop/descriptors/<name>.dsig.cbor` for each of `allEmittedDescriptors` and
  `wotsMerkleEmittedDescriptors`, and `eval_product` (`Dsig.Ir.productDescriptor`, the eval-check
  fixture), `shared_pull_range` (`Dsig.Emit.SharedPull`, the shared-multiplicity pull
  fixture), and `phase2_parity` (`Dsig.Ir.phase2ParityDescriptor`, the second-phase fixture);
* `dsig-piop/tests/kat/lean_kat.txt`;
* `dsig-dark-coord/descriptors/clearing_r1cs.dsig.cbor`;
* `dsig-dark-coord/tests/kat/clearing_r1cs.kat.txt`;
* `dsig-dark-coord/descriptors/<name>.dsig.cbor` for each of
  `Dsig.DarkCoord.CircuitsEmit.darkCircuits`, and `dsig-dark-coord/tests/kat/dark_circuits.kat.txt`;
* `dsig-zkstripe/descriptors/<name>.dsig.cbor` for each of `Dsig.ZkStripe.zkstripeDescriptors`;
* `dsig-zkstripe/tests/kat/zkstripe_kat.txt`;
* `dsig-agg/descriptors/<name>.dsig.cbor` for each of
  `Dsig.Emit.Guardrail.guardrailEmittedDescriptors`;
* `dsig-agg/tests/descriptors/<name>.dsig.cbor` for each of `wotsMerkleWiringMutants` (the
  wiring verifier's teeth);
* `dsig-certs/descriptors/<name>.dsig.cbor` for each of `Dsig.Emit.Certs.certEmittedDescriptors`
  and `Dsig.Emit.Certs.lpEmittedDescriptors`;
* for each of `Dsig.Emit.Datalog.datalogFixtures`: `dsig-certs/descriptors/<name>.dsig.cbor` and
  `dsig-certs/tests/kat/<name>.{dl,dlprog,kat.txt}` (the program, its manifest and the canonical
  witness);
* `dsig-certs/tests/kat/farkas_r8_v3.kat.txt` (`Dsig.Emit.Certs.farkasKatLines`);
* `dsig-certs/tests/kat/lp_bound_r16_v3.kat.txt` (`Dsig.Emit.Certs.lpBoundKatLines`);
* for each of `Dsig.Emit.Strat.stratFixtures`: `dsig-certs/descriptors/<name>.dsig.cbor` and
  `dsig-certs/tests/kat/<name>.{dl,slprog,kat.txt}`;
* for each of `Dsig.Policy.Agent.policyFixtures`: `dsig-certs/descriptors/<name>.dsig.cbor` and
  `dsig-certs/tests/kat/<name>.{policy,slprog,kat.txt}`;
* `dsig-realcrypto/descriptors/<name>.dsig.cbor` for each of
  `Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`,
  `Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors`, `Dsig.Emit.P256.p256EmittedDescriptors` and
  `Dsig.Emit.MlDsa.mlDsaEmittedDescriptors`, `mldsa65_residue`
  (`Dsig.Emit.MlDsa.mlDsa65ResidueDescriptor`) and `p256_link_r1`, `p256_link_r3`
  (`Dsig.Emit.P256.Link.linkEmittedDescriptors`);
* `dsig-hypergraph/descriptors/*.dsig.cbor` and `dsig-hypergraph/tests/kat/*.txt`
  (`Dsig.Hypergraph.hgArtifacts`; `lake exe hg-emit` writes these alone).

`dsig-emit nfa SPEC OUT` instead compiles one user NFA spec (see `Dsig.Emit.NfaSpec`).
`dsig-emit datalog SPEC OUT` compiles one `.dl` program (see `Dsig.Emit.DatalogDescriptor`),
writing the descriptor to `OUT` and the program manifest the Rust witness builder reads to
`OUT.dlprog`, and printing both pins. `dsig-emit farkas SPEC OUT` compiles the dimensions of a
Farkas certificate (see `Dsig.Emit.FarkasSpec`). `dsig-emit stratified SPEC OUT` compiles a `.dl`
program with negation over a finite domain (see `Dsig.Emit.StratDescriptor`), writing `OUT` and
`OUT.slprog` and printing both pins. `dsig-emit policy SPEC OUT` compiles an agent policy (see
`Dsig.Policy.AgentPolicy`) the same way.

With `--check` nothing is written: the files on disk must be byte-identical to what would be
emitted, otherwise the exit code is `1`. -/

private def resolveRoot : List String → IO System.FilePath
  | root :: _ => pure ⟨root⟩
  | [] => do
    if ← (System.FilePath.mk "lakefile.toml").pathExists then pure ".." else pure "."

/-- Validated descriptor bytes, or the reason the descriptor must not be emitted. -/
private def descriptorArtifact (name : String) (desc : CanonicalDescriptor) :
    Except String (ByteArray × String) := do
  match validateDescriptor desc with
  | .error err => throw s!"schema error in {name}: {err}"
  | .ok () => pure ()
  match validateEvalChecks desc with
  | .error err => throw s!"eval check error in {name}: {err}"
  | .ok () => pure ()
  match validateSecondPhase desc with
  | .error err => throw s!"second phase error in {name}: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do
    throw s!"non-canonical CBOR in {name}"
  unless decodeDescriptorBytes (encodeDescriptorBytes desc) == some desc do
    throw s!"wire decode roundtrip failed in {name}"
  let (bytes, pin) := descriptorCborBytesAndPin desc
  if bytes.size > maxCanonBytes then
    throw s!"descriptor {name} exceeds size limit"
  pure (bytes, pin)

private def clearingArtifact : Except String (ByteArray × String) := do
  let tape := emittedClearingR1csTape
  unless Dcbor.WF (encodeR1csTape tape) do
    throw "non-canonical CBOR in clearing_r1cs"
  unless decodeR1csTapeBytes (encodeR1csTapeBytes tape) == some tape do
    throw "wire decode roundtrip failed in clearing_r1cs"
  let (bytes, pin) := r1csTapeCborBytesAndPin tape
  if bytes.size > maxCanonBytes then
    throw "clearing_r1cs exceeds size limit"
  pure (bytes, pin)

/-- Every output file with its contents, plus the `name / size / pin` report lines. -/
private def allArtifacts (root : System.FilePath) :
    Except String (List (System.FilePath × ByteArray) × List String) := do
  let piop := root / "crates" / "dsig-piop"
  let dark := root / "crates" / "dsig-dark-coord"
  let mut files : List (System.FilePath × ByteArray) := []
  let mut report : List String := []
  for (name, desc) in allEmittedDescriptors ++ wotsMerkleEmittedDescriptors ++
      [("eval_product", Dsig.Ir.productDescriptor "i"),
       ("shared_pull_range", Dsig.Emit.SharedPull.sharedPullRangeDescriptor),
       ("phase2_parity", Dsig.Ir.phase2ParityDescriptor)] do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(piop / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  files := files ++ [(piop / "tests" / "kat" / "lean_kat.txt", (Kat.renderLines Kat.piopKatLines).toUTF8)]
  let (r1csBytes, r1csPin) ← clearingArtifact
  files := files ++ [(dark / "descriptors" / "clearing_r1cs.dsig.cbor", r1csBytes),
    (dark / "tests" / "kat" / "clearing_r1cs.kat.txt", (Kat.renderLines Kat.clearingKatLines).toUTF8)]
  report := report ++ [s!"clearing_r1cs\tcbor_bytes={r1csBytes.size}\tcbor_pin={r1csPin}"]
  let (darkFiles, darkReport) ← Dsig.DarkCoord.CircuitsEmit.darkCircuitArtifacts
  files := files ++ darkFiles.map fun (p, b) => (dark / p, b)
  report := report ++ darkReport
  let zk := root / "crates" / "dsig-zkstripe"
  for (name, desc) in Dsig.ZkStripe.zkstripeDescriptors do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(zk / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  files := files ++ [(zk / "tests" / "kat" / "zkstripe_kat.txt",
    (Kat.renderLines Dsig.ZkStripe.zkstripeKatLines).toUTF8)]
  let agg := root / "crates" / "dsig-agg"
  for (name, desc) in Dsig.Emit.Guardrail.guardrailEmittedDescriptors do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(agg / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  for (name, desc) in wotsMerkleWiringMutants do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(agg / "tests" / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  let certs := root / "crates" / "dsig-certs"
  for (name, desc) in Dsig.Emit.Certs.certEmittedDescriptors ++ Dsig.Emit.Certs.lpEmittedDescriptors do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(certs / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  for (name, text, edb, goal) in Dsig.Emit.Datalog.datalogFixtures do
    let spec ← Dsig.Emit.Datalog.parseDatalog text
    let (bytes, pin) ← descriptorArtifact name (Dsig.Emit.Datalog.compileDatalogDescriptor spec.circuit)
    let kat ← Dsig.Emit.Datalog.datalogKatLines spec.circuit edb goal
    let kdir := certs / "tests" / "kat"
    files := files ++ [(certs / "descriptors" / s!"{name}.dsig.cbor", bytes),
      (kdir / s!"{name}.dl", text.toUTF8), (kdir / s!"{name}.dlprog", spec.manifest.toUTF8),
      (kdir / s!"{name}.kat.txt", (Kat.renderLines kat).toUTF8)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={spec.manifestPin}"]
  files := files ++ [(certs / "tests" / "kat" / "farkas_r8_v3.kat.txt",
    (Kat.renderLines Dsig.Emit.Certs.farkasKatLines).toUTF8)]
  files := files ++ [(certs / "tests" / "kat" / "lp_bound_r16_v3.kat.txt",
    (Kat.renderLines Dsig.Emit.Certs.lpBoundKatLines).toUTF8)]
  for (name, text, edb, goal) in Dsig.Emit.Strat.stratFixtures do
    let spec ← Dsig.Emit.Strat.parseStratified text
    let (bytes, pin) ← descriptorArtifact name (Dsig.Emit.Strat.compileStratDescriptor spec.circuit)
    let kat ← Dsig.Emit.Strat.stratKatLines spec.circuit edb goal
    let kdir := certs / "tests" / "kat"
    files := files ++ [(certs / "descriptors" / s!"{name}.dsig.cbor", bytes),
      (kdir / s!"{name}.dl", text.toUTF8), (kdir / s!"{name}.slprog", spec.manifest.toUTF8),
      (kdir / s!"{name}.kat.txt", (Kat.renderLines kat).toUTF8)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={spec.manifestPin}"]
  for (name, text, edb, goal) in Dsig.Policy.Agent.policyFixtures do
    let spec ← Dsig.Policy.Agent.parsePolicy text
    let (bytes, pin) ← descriptorArtifact name (Dsig.Emit.Strat.compileStratDescriptor spec.strat.circuit)
    let kat ← Dsig.Emit.Strat.stratKatLines spec.strat.circuit edb goal
    let kdir := certs / "tests" / "kat"
    files := files ++ [(certs / "descriptors" / s!"{name}.dsig.cbor", bytes),
      (kdir / s!"{name}.policy", text.toUTF8), (kdir / s!"{name}.slprog", spec.manifest.toUTF8),
      (kdir / s!"{name}.kat.txt", (Kat.renderLines kat).toUTF8)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={spec.manifestPin}"]
  let realcrypto := root / "crates" / "dsig-realcrypto"
  for (name, desc) in Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors ++
      Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors ++ Dsig.Emit.Aes128Gcm.aes128GcmPtEmittedDescriptors ++
      Dsig.Emit.P256.p256EmittedDescriptors ++ Dsig.Emit.P256.Link.linkEmittedDescriptors ++
      Dsig.Emit.MlDsa.mlDsaEmittedDescriptors ++
      [("mldsa65_residue", Dsig.Emit.MlDsa.mlDsa65ResidueDescriptor)] do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(realcrypto / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    if name == "p256_ecdsa_a_shared" || name == "p256_ecdsa_a_linked" then
      let (irBytes, irPin) ← Dsig.Emit.descriptorIrCacheFromCborBytes desc bytes
      files := files ++ [(realcrypto / "descriptors" / s!"{name}.ir", irBytes)]
      report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tir_bytes={irBytes.size}\tir_pin={irPin}"]
    else
      report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  let (hgFiles, hgReport) ← Dsig.Hypergraph.hgArtifacts (root / "crates" / "dsig-hypergraph")
  files := files ++ hgFiles
  report := report ++ hgReport
  pure (files, report)

/-- `dsig-emit nfa SPEC OUT`: compile a user NFA spec (`Dsig.Emit.Certs.parseNfaSpec`) with
`compileNfaAbsenceDescriptor`, write the descriptor to `OUT`, and print its size and pin. -/
private def emitNfaSpec (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Emit.Certs.parseNfaSpec (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit nfa: {spec}: {err}"
    return 1
  | .ok s =>
    match descriptorArtifact "nfa_spec" s.descriptor with
    | .error err =>
      IO.eprintln s!"dsig-emit nfa: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"
      return 0

/-- `dsig-emit datalog SPEC OUT`: compile a `.dl` program (`Dsig.Emit.Datalog.parseDatalog`) with
`compileDatalogDescriptor`, write the descriptor to `OUT` and its manifest to `OUT.dlprog`, and
print the descriptor's size and pin. -/
private def emitDatalogSpec (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Emit.Datalog.parseDatalog (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit datalog: {spec}: {err}"
    return 1
  | .ok s =>
    match descriptorArtifact "datalog_spec" (Dsig.Emit.Datalog.compileDatalogDescriptor s.circuit) with
    | .error err =>
      IO.eprintln s!"dsig-emit datalog: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.FS.writeFile (out.toString ++ ".dlprog") s.manifest
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={s.manifestPin}"
      return 0

/-- `dsig-emit parity|ctl|ctl-nu|cfg|egraph SPEC OUT`: a Horn-layer spec (`Dsig.Horn.Emit.hornSpec`), compiled
to the descriptor its soundness theorem names. Writes the descriptor to `OUT`, its manifest to
`OUT.dlprog` and the parsed statement (with the subformula relations) to `OUT.horn`, and prints
both pins. -/
private def emitHornSpec (kind : String) (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Horn.Emit.hornSpec kind (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit {kind}: {spec}: {err}"
    return 1
  | .ok a =>
    match descriptorArtifact s!"{kind}_spec" a.descriptor with
    | .error err =>
      IO.eprintln s!"dsig-emit {kind}: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.FS.writeFile (out.toString ++ ".dlprog") a.spec.manifest
      IO.FS.writeFile (out.toString ++ ".horn") (a.report ++ "\n")
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={a.spec.manifestPin}"
      return 0

/-- `dsig-emit linear SPEC OUT`: a linear Horn spec (`Dsig.Horn.Linear.parseLinearSpec`, the
manifest text itself), compiled with `compileLinearDescriptor`, whose satisfying assignments are
runs (`Dsig.Horn.Linear.linearDescriptor_sound`). Writes the descriptor to `OUT` and the manifest
to `OUT.lprog`, and prints both pins. -/
private def emitLinearSpec (spec out : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readFile spec
  match Dsig.Horn.Linear.parseLinearSpec text with
  | .error err =>
    IO.eprintln s!"dsig-emit linear: {spec}: {err}"
    return 1
  | .ok c =>
    match descriptorArtifact "linear_spec" (Dsig.Horn.Linear.compileLinearDescriptor c) with
    | .error err =>
      IO.eprintln s!"dsig-emit linear: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.FS.writeFile (out.toString ++ ".lprog") (Dsig.Horn.Linear.linearManifest c)
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={Dsig.Horn.Linear.linearManifestPin c}"
      return 0

/-- `dsig-emit farkas SPEC OUT`: compile the dimensions in a Farkas spec
(`Dsig.Emit.Certs.parseFarkasSpec`) with `compileFarkasDescriptor`, write the descriptor to `OUT`,
and print its size and pin. -/
private def emitFarkasSpec (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Emit.Certs.parseFarkasSpec (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit farkas: {spec}: {err}"
    return 1
  | .ok s =>
    match descriptorArtifact "farkas_spec" s.descriptor with
    | .error err =>
      IO.eprintln s!"dsig-emit farkas: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"
      return 0

/-- `dsig-emit stratified SPEC OUT`: compile a `.dl` program with negation
(`Dsig.Emit.Strat.parseStratified`) with `compileStratDescriptor`, write the descriptor to `OUT`
and its manifest to `OUT.slprog`, and print both pins. -/
private def emitStratSpec (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Emit.Strat.parseStratified (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit stratified: {spec}: {err}"
    return 1
  | .ok s =>
    match descriptorArtifact "stratified_spec" (Dsig.Emit.Strat.compileStratDescriptor s.circuit) with
    | .error err =>
      IO.eprintln s!"dsig-emit stratified: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.FS.writeFile (out.toString ++ ".slprog") s.manifest
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={s.manifestPin}"
      return 0

/-- `dsig-emit policy SPEC OUT`: compile an agent policy (`Dsig.Policy.Agent.parsePolicy`) to the
stratified descriptor, write it to `OUT` and its manifest (with the named constants) to
`OUT.slprog`, and print both pins. -/
private def emitPolicySpec (spec out : System.FilePath) : IO UInt32 := do
  match Dsig.Policy.Agent.parsePolicy (← IO.FS.readFile spec) with
  | .error err =>
    IO.eprintln s!"dsig-emit policy: {spec}: {err}"
    return 1
  | .ok s =>
    match descriptorArtifact "policy_spec" (Dsig.Emit.Strat.compileStratDescriptor s.strat.circuit) with
    | .error err =>
      IO.eprintln s!"dsig-emit policy: {err}"
      return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile out bytes
      IO.FS.writeFile (out.toString ++ ".slprog") s.manifest
      IO.println s!"{out}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={s.manifestPin}"
      return 0

/-- Emit or byte-check only the compiled `.ir` descriptor caches (`p256_ecdsa_a_shared.ir` and
`p256_ecdsa_a_linked.ir`) with their dedicated `0x25` pins. -/
private def emitIrCaches (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let root ← resolveRoot (args.filter (· != "--check"))
  let realcrypto := root / "crates" / "dsig-realcrypto" / "descriptors"
  let targets := Dsig.Emit.P256.p256EmittedDescriptors.filter fun (name, _) =>
    name == "p256_ecdsa_a_shared" || name == "p256_ecdsa_a_linked"
  let mut stale := false
  for (name, desc) in targets do
    match validateDescriptor desc, validateEvalChecks desc, validateSecondPhase desc with
    | .ok (), .ok (), .ok () => pure ()
    | .error err, _, _ => IO.eprintln s!"dsig-emit ir: schema error in {name}: {err}"; return 1
    | _, .error err, _ => IO.eprintln s!"dsig-emit ir: eval check error in {name}: {err}"; return 1
    | _, _, .error err => IO.eprintln s!"dsig-emit ir: second phase error in {name}: {err}"; return 1
    let cborPath := realcrypto / s!"{name}.dsig.cbor"
    let irPath := realcrypto / s!"{name}.ir"
    let (cborBytes, cborPin) := descriptorCborBytesAndPin desc
    if check then
      let onDiskCbor ← (some <$> IO.FS.readBinFile cborPath) <|> pure none
      unless onDiskCbor == some cborBytes do
        IO.eprintln s!"dsig-emit ir: {cborPath} is not the Lean-emitted artifact"
        stale := true
    match Dsig.Emit.descriptorIrCacheFromCborBytes desc cborBytes with
    | .error err =>
      IO.eprintln s!"dsig-emit ir: {name}: {err}"
      return 1
    | .ok (irBytes, irPin) =>
      if check then
        let onDisk ← (some <$> IO.FS.readBinFile irPath) <|> pure none
        unless onDisk == some irBytes do
          IO.eprintln s!"dsig-emit ir: {irPath} is not the Lean-emitted artifact"
          stale := true
      else
        IO.FS.writeBinFile irPath irBytes
      IO.println s!"{name}\tcbor_bytes={cborBytes.size}\tcbor_pin={cborPin}\tir_bytes={irBytes.size}\tir_pin={irPin}"
  return if stale then 1 else 0

def main (args : List String) : IO UInt32 := do
  if let "ir" :: rest := args then
    return ← emitIrCaches rest
  if let "nfa" :: spec :: out :: _ := args then
    return ← emitNfaSpec spec out
  if let "datalog" :: spec :: out :: _ := args then
    return ← emitDatalogSpec spec out
  if let "farkas" :: spec :: out :: _ := args then
    return ← emitFarkasSpec spec out
  if let "stratified" :: spec :: out :: _ := args then
    return ← emitStratSpec spec out
  if let "policy" :: spec :: out :: _ := args then
    return ← emitPolicySpec spec out
  if let "linear" :: spec :: out :: _ := args then
    return ← emitLinearSpec spec out
  if let kind :: rest := args then
    if ["parity", "ctl", "ctl-nu", "cfg", "egraph"].contains kind then
      match rest with
      | spec :: out :: [] => return ← emitHornSpec kind spec out
      | _ =>
        IO.eprintln s!"usage: dsig-emit {kind} SPEC OUT"
        return 2
  let check := args.contains "--check"
  let root ← resolveRoot (args.filter (· != "--check"))
  match allArtifacts root with
  | .error err =>
    IO.eprintln s!"dsig-emit: {err}"
    return 1
  | .ok (files, report) =>
    if check then
      let mut stale := false
      for (path, bytes) in files do
        let onDisk ← (some <$> IO.FS.readBinFile path) <|> pure none
        unless onDisk == some bytes do
          IO.eprintln s!"dsig-emit: {path} is not the Lean-emitted artifact"
          stale := true
      if stale then return 1
    else
      for (path, bytes) in files do
        if let some dir := path.parent then IO.FS.createDirAll dir
        IO.FS.writeBinFile path bytes
    for line in report do
      IO.println line
    return 0

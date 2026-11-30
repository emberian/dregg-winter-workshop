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
import Dsig.Emit.FarkasSpec
import Dsig.Emit.CertLpDescriptors
import Dsig.Emit.RealCryptoDescriptors
import Dsig.Emit.Aes128GcmDescriptor
import Dsig.Emit.MlDsa65Descriptor
import Dsig.Emit.P256EcdsaDescriptor
import Dsig.Hypergraph.Fixtures
import Dsig.Hypergraph.OpticEmit
import Dsig.Hypergraph.ModelEmit

open Dsig.Ir
open Dsig.Emit
open Dsig.DarkCoord

/-! `dsig-emit [--check] [WORKSPACE_ROOT]`

Writes every Lean-emitted artifact under `WORKSPACE_ROOT/crates` (default: the repository this
`lean/` directory belongs to):
* `dsig-piop/descriptors/<name>.dsig.cbor` for each of `allEmittedDescriptors` and
  `wotsMerkleEmittedDescriptors`;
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
* `dsig-realcrypto/descriptors/<name>.dsig.cbor` for each of
  `Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`,
  `Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors`, `Dsig.Emit.P256.p256EmittedDescriptors` and
  `Dsig.Emit.MlDsa.mlDsaEmittedDescriptors`;
* `dsig-hypergraph/descriptors/test_circuits.dsig.cbor` (`Dsig.Hypergraph.hgBundle`) and
  `dsig-hypergraph/tests/kat/hypergraph_kat.txt`;
* `dsig-hypergraph/descriptors/optics.dsig.cbor` (`Dsig.Hypergraph.opticFixtures`) and
  `dsig-hypergraph/tests/kat/optic_kat.txt`;
* `dsig-hypergraph/descriptors/{model_circuits,model_optics,training_steps,chain_links,bench_circuits,bench_optics}.dsig.cbor`
  (`Dsig.Hypergraph.ModelEmit`), `tests/kat/model_kat.txt` and `tests/kat/step_kat.txt`.

`dsig-emit nfa SPEC OUT` instead compiles one user NFA spec (see `Dsig.Emit.NfaSpec`).
`dsig-emit datalog SPEC OUT` compiles one `.dl` program (see `Dsig.Emit.DatalogDescriptor`),
writing the descriptor to `OUT` and the program manifest the Rust witness builder reads to
`OUT.dlprog`, and printing both pins. `dsig-emit farkas SPEC OUT` compiles the dimensions of a
Farkas certificate (see `Dsig.Emit.FarkasSpec`).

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

private def hypergraphArtifact : Except String (ByteArray × String) := do
  for (name, ok) in Dsig.Hypergraph.fixtureChecks do
    unless ok do throw s!"hypergraph fixture {name} is not well formed and ordered"
  let cb := Dsig.Hypergraph.encodeHgBundle Dsig.Hypergraph.hgBundle
  unless Dcbor.WF cb do throw "non-canonical CBOR in test_circuits"
  let bytes := Dcbor.enc cb
  unless (Dcbor.decode bytes).bind Dsig.Hypergraph.decodeHgBundle ==
      some (Dsig.Hypergraph.hgBundle.map fun (n, g) => (n.toByteArray.data.toList, g)) do
    throw "wire decode roundtrip failed in test_circuits"
  if bytes.length > maxCanonBytes then throw "test_circuits exceeds size limit"
  pure (ByteArray.mk bytes.toArray, byteListToHexLower (turboShake256List bytes pinDomain 32))

private def opticArtifact : Except String (ByteArray × String) := do
  for (name, ok) in Dsig.Hypergraph.opticChecks do
    unless ok do throw s!"optic of {name} fails its emission checks"
  let cb := Dsig.Hypergraph.encodeOpticBundle Dsig.Hypergraph.opticFixtures
  unless Dcbor.WF cb do throw "non-canonical CBOR in optics"
  let bytes := Dcbor.enc cb
  unless (Dcbor.decode bytes).bind Dsig.Hypergraph.decodeOpticBundle ==
      some (Dsig.Hypergraph.opticFixtures.map fun (n, _, o) =>
        (n.toByteArray.data.toList, o.fwd.toHg, o.rev.toHg, o.residuals)) do
    throw "wire decode roundtrip failed in optics"
  if bytes.length > maxCanonBytes then throw "optics exceeds size limit"
  pure (ByteArray.mk bytes.toArray, byteListToHexLower (turboShake256List bytes pinDomain 32))

/-- A checked, canonical, roundtripping bundle and its pin. -/
private def bundleArtifact (what : String) (checks : List (String × Bool)) (cb : Dcbor.Cbor)
    (roundtrips : List UInt8 → Bool) : Except String (ByteArray × String) := do
  for (name, ok) in checks do
    unless ok do throw s!"{what}: {name} fails its emission checks"
  unless Dcbor.WF cb do throw s!"non-canonical CBOR in {what}"
  let bytes := Dcbor.enc cb
  unless roundtrips bytes do throw s!"wire decode roundtrip failed in {what}"
  if bytes.length > maxCanonBytes then throw s!"{what} exceeds size limit"
  pure (ByteArray.mk bytes.toArray, byteListToHexLower (turboShake256List bytes pinDomain 32))

/-- Every output file with its contents, plus the `name / size / pin` report lines. -/
private def allArtifacts (root : System.FilePath) :
    Except String (List (System.FilePath × ByteArray) × List String) := do
  let piop := root / "crates" / "dsig-piop"
  let dark := root / "crates" / "dsig-dark-coord"
  let mut files : List (System.FilePath × ByteArray) := []
  let mut report : List String := []
  for (name, desc) in allEmittedDescriptors ++ wotsMerkleEmittedDescriptors do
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
  let realcrypto := root / "crates" / "dsig-realcrypto"
  for (name, desc) in Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors ++
      Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors ++ Dsig.Emit.P256.p256EmittedDescriptors ++
      Dsig.Emit.MlDsa.mlDsaEmittedDescriptors do
    let (bytes, pin) ← descriptorArtifact name desc
    files := files ++ [(realcrypto / "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  let hg := root / "crates" / "dsig-hypergraph"
  let (hgBytes, hgPin) ← hypergraphArtifact
  files := files ++ [(hg / "descriptors" / "test_circuits.dsig.cbor", hgBytes),
    (hg / "tests" / "kat" / "hypergraph_kat.txt", (Kat.renderLines Dsig.Hypergraph.hgKatLines).toUTF8)]
  report := report ++ [s!"test_circuits\tcbor_bytes={hgBytes.size}\tcbor_pin={hgPin}"]
  let (opBytes, opPin) ← opticArtifact
  files := files ++ [(hg / "descriptors" / "optics.dsig.cbor", opBytes),
    (hg / "tests" / "kat" / "optic_kat.txt", (Kat.renderLines Dsig.Hypergraph.opticKatLines).toUTF8)]
  report := report ++ [s!"optics\tcbor_bytes={opBytes.size}\tcbor_pin={opPin}"]
  let (mBytes, mPin) ← bundleArtifact "model_circuits" Dsig.Hypergraph.modelChecks
    (Dsig.Hypergraph.encodeHgBundle Dsig.Hypergraph.modelBundle) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeHgBundle ==
        some (Dsig.Hypergraph.modelBundle.map fun (n, g) => (n.toByteArray.data.toList, g))
  let (moBytes, moPin) ← bundleArtifact "model_optics" Dsig.Hypergraph.modelOpticChecks
    (Dsig.Hypergraph.encodeOpticBundle Dsig.Hypergraph.modelOptics) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeOpticBundle ==
        some (Dsig.Hypergraph.modelOptics.map fun (n, _, o) =>
          (n.toByteArray.data.toList, o.fwd.toHg, o.rev.toHg, o.residuals))
  let (sBytes, sPin) ← bundleArtifact "training_steps" Dsig.Hypergraph.stepChecks
    (Dsig.Hypergraph.encodeStepBundle Dsig.Hypergraph.stepFixtures) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeStepBundle ==
        some (Dsig.Hypergraph.stepFixtures.map fun (n, s, _, nP, eta, st) =>
          (n.toByteArray.data.toList, s.toByteArray.data.toList, nP, eta.val, st.toHg))
  files := files ++ [(hg / "descriptors" / "model_circuits.dsig.cbor", mBytes),
    (hg / "descriptors" / "model_optics.dsig.cbor", moBytes),
    (hg / "descriptors" / "training_steps.dsig.cbor", sBytes),
    (hg / "tests" / "kat" / "model_kat.txt", (Kat.renderLines Dsig.Hypergraph.modelKatLines).toUTF8),
    (hg / "tests" / "kat" / "step_kat.txt", (Kat.renderLines Dsig.Hypergraph.stepKatLines).toUTF8)]
  let (lBytes, lPin) ← bundleArtifact "chain_links" Dsig.Hypergraph.linkChecks
    (Dsig.Hypergraph.encodeLinkBundle Dsig.Hypergraph.linkFixtures) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeLinkBundle ==
        some (Dsig.Hypergraph.linkFixtures.map fun (n, s, _, _, lk) =>
          (n.toByteArray.data.toList, s.toByteArray.data.toList, lk.toHg))
  let (bBytes, bPin) ← bundleArtifact "bench_circuits" Dsig.Hypergraph.benchChecks
    (Dsig.Hypergraph.encodeHgBundle Dsig.Hypergraph.benchBundle) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeHgBundle ==
        some (Dsig.Hypergraph.benchBundle.map fun (n, g) => (n.toByteArray.data.toList, g))
  let (boBytes, boPin) ← bundleArtifact "bench_optics" Dsig.Hypergraph.benchOpticChecks
    (Dsig.Hypergraph.encodeOpticBundle Dsig.Hypergraph.benchOptics) fun b =>
      (Dcbor.decode b).bind Dsig.Hypergraph.decodeOpticBundle ==
        some (Dsig.Hypergraph.benchOptics.map fun (n, _, o) =>
          (n.toByteArray.data.toList, o.fwd.toHg, o.rev.toHg, o.residuals))
  files := files ++ [(hg / "descriptors" / "chain_links.dsig.cbor", lBytes),
    (hg / "descriptors" / "bench_circuits.dsig.cbor", bBytes),
    (hg / "descriptors" / "bench_optics.dsig.cbor", boBytes)]
  report := report ++ [s!"chain_links\tcbor_bytes={lBytes.size}\tcbor_pin={lPin}",
    s!"bench_circuits\tcbor_bytes={bBytes.size}\tcbor_pin={bPin}",
    s!"bench_optics\tcbor_bytes={boBytes.size}\tcbor_pin={boPin}"]
  report := report ++ [s!"model_circuits\tcbor_bytes={mBytes.size}\tcbor_pin={mPin}",
    s!"model_optics\tcbor_bytes={moBytes.size}\tcbor_pin={moPin}",
    s!"training_steps\tcbor_bytes={sBytes.size}\tcbor_pin={sPin}"]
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

def main (args : List String) : IO UInt32 := do
  if let "nfa" :: spec :: out :: _ := args then
    return ← emitNfaSpec spec out
  if let "datalog" :: spec :: out :: _ := args then
    return ← emitDatalogSpec spec out
  if let "farkas" :: spec :: out :: _ := args then
    return ← emitFarkasSpec spec out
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

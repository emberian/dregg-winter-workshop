import Dsig.Hypergraph.ModelEmit
import Dsig.Hypergraph.WeldEmit

/-! # `Dsig.Hypergraph.Artifacts`: every file the hypergraph emitter writes

`hgArtifacts dir` is the list of `(path under crates/dsig-hypergraph, bytes)` and the
`name / size / pin` report lines, for both emitters: `lake exe dsig-emit` (all crates) and
`lake exe hg-emit` (this crate only). Each bundle is written only after its checks pass, its
CBOR is canonical (`Dcbor.WF`), its bytes decode back to the bundle, and it fits the loader's
size limit.

The checks are linear in the size of the circuits when compiled: `Hg.wf`, `opticHyps`,
`stepHyps`, `linkHyps`, `Net.ordered` and `Dcbor.decode` have `csimp` implementations
(`Hg.wf_eq_arr`, `opticHyps_eq_fast`, `stepHyps_eq_fast`, `linkHyps_eq_fast`,
`Net.ordered_eq_hash`, `Dcbor.decode_eq_fast`).
-/
namespace Dsig.Hypergraph

open Dsig.Emit

set_option autoImplicit false

/-- A checked, canonical, roundtripping bundle and its pin. -/
def bundleArtifact (what : String) (checks : List (String × Bool)) (cb : Dcbor.Cbor)
    (roundtrips : List UInt8 → Bool) : Except String (ByteArray × String) := do
  for (name, ok) in checks do
    unless ok do throw s!"{what}: {name} fails its emission checks"
  unless Dcbor.WF cb do throw s!"non-canonical CBOR in {what}"
  let bytes := Dcbor.enc cb
  unless roundtrips bytes do throw s!"wire decode roundtrip failed in {what}"
  if bytes.length > maxCanonBytes then throw s!"{what} exceeds size limit"
  pure (ByteArray.mk bytes.toArray, byteListToHexLower (turboShake256List bytes pinDomain 32))

private def hgRoundtrip (bundle : List (String × Hg)) (b : List UInt8) : Bool :=
  (Dcbor.decode b).bind decodeHgBundle == some (bundle.map fun (n, g) => (n.toByteArray.data.toList, g))

private def opticRoundtrip (bundle : List (String × Net × Optic)) (b : List UInt8) : Bool :=
  (Dcbor.decode b).bind decodeOpticBundle ==
    some (bundle.map fun (n, _, o) => (n.toByteArray.data.toList, o.fwd.toHg, o.rev.toHg, o.residuals))

/-- One bundle: its file name (under `descriptors/`), its checks, its encoding and its roundtrip. -/
structure HgBundle where
  file : String
  checks : Unit → List (String × Bool)
  cbor : Unit → Dcbor.Cbor
  roundtrips : List UInt8 → Bool

def hgBundles (_u : Unit := ()) : List HgBundle :=
  [⟨"test_circuits", fun _ => fixtureChecks, fun _ => encodeHgBundle hgBundle, hgRoundtrip hgBundle⟩,
   ⟨"optics", fun _ => opticChecks, fun _ => encodeOpticBundle opticFixtures, opticRoundtrip opticFixtures⟩,
   ⟨"model_circuits", fun _ => modelChecks, fun _ => encodeHgBundle modelBundle, hgRoundtrip modelBundle⟩,
   ⟨"model_optics", fun _ => modelOpticChecks, fun _ => encodeOpticBundle modelOptics, opticRoundtrip modelOptics⟩,
   ⟨"training_steps", fun _ => stepChecks, fun _ => encodeStepBundle stepFixtures, fun b =>
      (Dcbor.decode b).bind decodeStepBundle ==
        some (stepFixtures.map fun (n, s, _, nP, eta, st) =>
          (n.toByteArray.data.toList, s.toByteArray.data.toList, nP, eta.val, st.toHg))⟩,
   ⟨"chain_links", fun _ => linkChecks, fun _ => encodeLinkBundle linkFixtures, fun b =>
      (Dcbor.decode b).bind decodeLinkBundle ==
        some (linkFixtures.map fun (n, s, _, _, lk) =>
          (n.toByteArray.data.toList, s.toByteArray.data.toList, lk.toHg))⟩,
   ⟨"bench_circuits", fun _ => benchChecks, fun _ => encodeHgBundle benchBundle, hgRoundtrip benchBundle⟩,
   ⟨"bench_optics", fun _ => benchOpticChecks, fun _ => encodeOpticBundle benchOptics, opticRoundtrip benchOptics⟩,
   ⟨"weld_circuits", fun _ => Weld.weldChecks (), fun _ => Weld.encodeWeldBundle (Weld.weldEntries ()),
      Weld.weldRoundtrips⟩,
   ⟨"weld_index", fun _ => Weld.weldIndexChecks (), fun _ => Weld.encodeWeldIndex (Weld.weldEntries ()),
      Weld.weldIndexRoundtrips⟩]

/-- One line per entry, each ending in a newline (as `Dsig.Emit.Kat.renderLines`). -/
def renderKat (ls : List String) : String := String.join (ls.map fun l => l ++ "\n")

/-- The KAT files under `tests/kat/`. -/
def hgKats (_u : Unit := ()) : List (String × (Unit → List String)) :=
  [("hypergraph_kat.txt", fun _ => hgKatLines), ("optic_kat.txt", fun _ => opticKatLines),
   ("model_kat.txt", fun _ => modelKatLines), ("step_kat.txt", fun _ => stepKatLines),
   ("weld_check_kat.txt", fun _ => Weld.weldCheckKatLines ())]

/-- Every file under `dir` (`crates/dsig-hypergraph`) and the report lines. -/
def hgArtifacts (dir : System.FilePath) :
    Except String (List (System.FilePath × ByteArray) × List String) := do
  let mut files : List (System.FilePath × ByteArray) := []
  let mut report : List String := []
  for b in hgBundles do
    let (bytes, pin) ← bundleArtifact b.file (b.checks ()) (b.cbor ()) b.roundtrips
    files := files ++ [(dir / "descriptors" / s!"{b.file}.dsig.cbor", bytes)]
    report := report ++ [s!"{b.file}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
  for (file, lines) in hgKats do
    files := files ++ [(dir / "tests" / "kat" / file, (renderKat (lines ())).toUTF8)]
  pure (files, report)

end Dsig.Hypergraph

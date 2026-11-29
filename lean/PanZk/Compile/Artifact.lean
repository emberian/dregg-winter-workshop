import PanZk.Compile.Recognize
import PanZk.Compile.PortMap
import PanZk.Compile.PanCorrect
import PanZk.Compile.ProcCheck
import PanZk.Compile.FragCheck
import PanZk.Pancake.Check

/-! # The artifacts `panzk-emit` writes

`buildArtifact` and `buildPanArtifact` compute, for a `crep-eval` or `pan-eval` vector, the
descriptor bytes, pin, witness text and port map text that `panzk-emit` writes. They are pure, so
the theorems below can say what the files hold. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir
open Dsig.Emit
open Dsig.Compiler.RegionDescriptor
open Dsig.Compiler.PanCatenaWeld (Region)

/-- The Rust loader's bound on descriptor bytes. -/
def maxDescriptorBytes : Nat := 1 <<< 20

def renderColumn (name : String) (values : List Nat) : String :=
  values.foldl (fun acc v => acc ++ " " ++ toString v) name

structure Artifact where
  name : String
  cbor : ByteArray
  pin : String
  witness : String
  ports : String
  gates : Nat
  logRows : Nat

/-- Descriptor, pin, witness and port map for a word region run on `ins` to `outs`. `portName`
names port word `i`. -/
def regionArtifact {n : Nat} (name : String) (region : Region n n) (ins outs : Fin n → Nat)
    (portName : Nat → String) : Except String Artifact := do
  let cost := regionCost region
  if cost > 2 ^ 24 then throw s!"the program needs up to {cost} rows, over 2^24"
  let desc := compileRegion region
  match validateDescriptor desc with
  | .error err => throw s!"descriptor schema error: {err}"
  | .ok () => pure ()
  -- `decodeDescriptorBytes_encodeDescriptorBytes` proves the bytes decode to `desc` when the
  -- CBOR is well formed; both are checked here.
  unless Dcbor.WF (encodeDescriptor desc) do throw "descriptor is not canonical CBOR"
  unless decodeDescriptorBytes (encodeDescriptorBytes desc) == some desc do
    throw "descriptor bytes do not decode to the descriptor"
  let (cbor, pin) := descriptorCborBytesAndPin desc
  if cbor.size > maxDescriptorBytes then
    throw s!"descriptor has {cbor.size} bytes, over the loader's {maxDescriptorBytes}"
  let gates := (regionCircuit region).gates.length
  -- The lists below are the ones `regionStatement` and `regionWitness` are defined from.
  let pub := publicColumn region ins outs
  let columns := regionWitnessColumns region ins
  let witness := String.intercalate "\n"
    ([s!"rows {pub.length} gates {gates} inputs {64 * n} outputs {64 * n}",
      renderColumn "pub" pub] ++ columns.map (fun c => renderColumn c.1 c.2)) ++ "\n"
  -- One line per port word: direction, word index, what it is, table, column, and the rows of
  -- its 64 bits from bit 0. `statementOf_input` and `statementOf_output` prove the statement holds
  -- bit `b` of the word at these rows; `outputRowAt gates` is `outputRow region` by definition,
  -- with the gate count computed once.
  let portLine (dir : String) (row : Nat → Nat → Nat) (i : Nat) : String :=
    s!"{dir} {i} {portName i} {portTable} {portColumn} " ++
      String.intercalate " " ((List.range 64).map (fun b => toString (row i b)))
  let ports := String.intercalate "\n"
    ((List.range n).map (portLine "in" inputRow) ++
      (List.range n).map (portLine "out" (outputRowAt gates n))) ++ "\n"
  return { name, cbor, pin, witness, ports, gates, logRows := rowsLog gates }

def buildArtifact (name : String) (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String Artifact := do
  let bound := initial.clock
  let some p := FStmt.ofCrep bound prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  let L := layoutOf base sIn
  unless p.wfB L do throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  let sOut := mexec L p true (accepted sIn)
  unless sOut.ok do throw "internal: the unrolled semantics rejects a normal evaluation"
  unless Sexp.render (encodeCrepState (sOut.toCrep initial base)) == Sexp.render (encodeCrepState final) do
    throw "internal: the unrolled semantics and crepLang disagree on the final state"
  regionArtifact name (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) (portName L)


/-- Port names of an entry region: the state ports, then the returned word and its flags. -/
def portNameP (L : Layout) (i : Nat) : String :=
  if i < nPorts L then portName L i
  else match i - nPorts L with
    | 0 => "ret"
    | 1 => "rv"
    | 2 => "brk"
    | _ => "cnt"

/-- A `pan-eval` vector `Call none f []` on a parameterless `f`: the statement `pan_sound` and
`pan_complete` are about. The input state has every variable slot `0`, the vector's memory and
clock, and `ok` set; the output state is `execEntry` of it, which the emitter compares with the
panLang result and final memory. -/
def buildPanArtifact (name : String) (prog : Pan.Prog) (initial : PanState)
    (expectedResult : Option PanResult) (expectedFinal : PanState) : Except String Artifact := do
  let .Call none start [] := prog | throw "not a call of a parameterless entry function"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  let bound := initial.clock
  if bound ≥ 2 ^ 64 then throw "clock is not a word"
  let some body := Proc.panEntry initial.code start bound
    | throw "entry function is not parameterless or is outside the compiled fragment"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses"
  let L : Layout := ⟨body.slots, m.mem.length, base⟩
  unless body.wfB L [] do throw "body reads an undeclared slot or shifts by 64 or more"
  let sIn : Proc.St := ⟨{ m with vars := List.replicate body.slots 0 }, false, 0, false, false⟩
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let sOut := Proc.execEntry L body sIn
  unless sOut.m.ok do throw s!"the entry call does not return ({renderedPanResult result})"
  match result with
  | some (.Return v) =>
    unless (Pan.flatten v).head? == some (.Word sOut.rv) do
      throw "internal: the unrolled semantics and panLang disagree on the returned word"
  | _ => throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  unless final.memory == memFrom base sOut.m.mem do
    throw "internal: the unrolled semantics and panLang disagree on the final memory"
  regionArtifact name (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut)
    (portNameP L)

end PanZk.Compile

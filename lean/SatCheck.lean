import Dsig.Ir.SatFast
import Dsig.Hypergraph.DcborFast
import Dsig.Emit.DcborEmit

/-! `dsig-satcheck MANIFEST OUT`

Evaluates `checkSatBool` on column files written by the Rust side and writes one `sat` line per
case to `OUT`. Each `MANIFEST` line is `case DESCRIPTOR CASE CBOR_PATH COLS_PATH`. For each case:

* the descriptor is decoded from the bytes at `CBOR_PATH` by `decodeDescriptorBytes` and must pass
  `validateDescriptor`; its pin is `TurboSHAKE256(bytes, 0x21)`, computed here;
* the column file must list, in this order, every public column (`col pub TABLE COLUMN v,...`) and
  then every committed column (`col wit ...`) of every table in descriptor order, each with
  exactly `2^log_rows` canonical values; anything else is an error, not a verdict;
* the verdict is `checkSatBool d pub w` (compiled through `checkSatBool_eq_fast`), and the failing
  constraints are listed by the per-constraint checks it is the conjunction of
  (`polyGateSatFast_eq` and its siblings); the two must agree.

Output line: `sat DESCRIPTOR CASE 0|1 PIN WITNESS_HASH FAILS WEAK_PIN`, where `WITNESS_HASH` is
`TurboSHAKE256(column file bytes, 0x1F)`, `FAILS` is `-` or a comma list of
`gate:NAME`, `logup:NAME`, `linmem:NAME`, `before:NAME`, and `WEAK_PIN` (`-` on accepted cases) is
the pin of `weakened d FAILS`, the descriptor without the failing constraints, on which
`checkSatBool` is checked to accept the same columns. The Rust test loads its own removal of the
same constraints under that pin, so the weakened descriptor it runs is this one. Timings go to
stderr. -/

open Dsig.Ir Dsig.Piop Dsig.Emit

abbrev ColMap := Std.HashMap (String × String) (Array Fp61)

def mkAssign (m : ColMap) : TableAssignment :=
  fun t c r => match m[(t, c)]? with
    | some a => a.getD r (Fp61.ofNat 0)
    | none => Fp61.ofNat 0

/-- The column lines a complete assignment of `d` must have, in order. -/
def expectedCols (d : CanonicalDescriptor) : List (String × String × String × Nat) :=
  (d.tables.flatMap fun t => t.columns.filterMap fun
    | .pubCol n => some ("pub", t.name, n, 1 <<< t.logRows)
    | _ => none) ++
  (d.tables.flatMap fun t => t.columns.filterMap fun
    | .committed n => some ("wit", t.name, n, 1 <<< t.logRows)
    | _ => none)

def parseVals (s : String) (rows : Nat) : Except String (Array Fp61) := do
  let parts := s.splitOn ","
  unless parts.length == rows do throw s!"{parts.length} values, expected {rows}"
  let mut out : Array Fp61 := Array.mkEmpty rows
  for p in parts do
    let some v := p.toNat? | throw s!"bad value {p}"
    unless v < p61 do throw s!"value {v} is not canonical"
    out := out.push (Fp61.ofNat v)
  return out

def parseCols (d : CanonicalDescriptor) (text : String) : Except String (ColMap × ColMap) := do
  let lines := (text.splitOn "\n").filter (· != "")
  let expected := expectedCols d
  unless lines.length == expected.length do
    throw s!"{lines.length} column lines, expected {expected.length}"
  let mut pub : ColMap := {}
  let mut wit : ColMap := {}
  for (line, (kind, t, c, rows)) in lines.zip expected do
    match line.splitOn " " with
    | ["col", k, t', c', vs] =>
      unless k == kind && t' == t && c' == c do
        throw s!"line `col {k} {t'} {c'}`, expected `col {kind} {t} {c}`"
      let vals ← parseVals vs rows
      if kind == "pub" then pub := pub.insert (t, c) vals else wit := wit.insert (t, c) vals
    | _ => throw s!"malformed column line: {line.take 80}"
  return (pub, wit)

def failingConstraints (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : List String :=
  let tm := tableMap d.tables
  (d.polyGates.filter (fun g => !polyGateSatFast (d := d) tm pub w g)).map (s!"gate:{·.name}") ++
  (d.logupPulls.filter (fun p => !logupPullSatFast (d := d) tm pub w p)).map (s!"logup:{·.name}") ++
  (d.linmemBuses.filter (fun b => !linmemBusSatFast (d := d) tm pub w b)).map (s!"linmem:{·.name}") ++
  (d.beforeBounds.filter (fun b => !beforeBoundSatFast (d := d) tm pub w b)).map (s!"before:{·.name}")

/-- `d` without the constraints named in `fails` (`gate:NAME`, ...). -/
def withoutConstraints (d : CanonicalDescriptor) (fails : List String) : CanonicalDescriptor :=
  { d with
    polyGates := d.polyGates.filter (fun g => !fails.contains s!"gate:{g.name}")
    logupPulls := d.logupPulls.filter (fun p => !fails.contains s!"logup:{p.name}")
    linmemBuses := d.linmemBuses.filter (fun b => !fails.contains s!"linmem:{b.name}")
    beforeBounds := d.beforeBounds.filter (fun b => !fails.contains s!"before:{b.name}") }

/-- The weakened descriptor of a rejected case: `d` without its failing constraints, and also
    without its Keccak calls if dropping a booleanity gate leaves a call's bits ungated (which
    `validateDescriptor` refuses; `Sat` does not read Keccak calls). -/
def weakened (d : CanonicalDescriptor) (fails : List String) : Except String CanonicalDescriptor := do
  let d1 := withoutConstraints d fails
  let d2 := if (validateDescriptor d1).isOk then d1 else { d1 with keccakCalls := [] }
  validateDescriptor d2
  return d2

def weakPin (d : CanonicalDescriptor) (fails : List String) : Except String String := do
  let w ← weakened d fails
  return byteListToHexLower (turboShake256List (encodeDescriptorBytes w) pinDomain 32)

/-- Decode, validate and pin a descriptor file. -/
def loadDescriptor (name path : String) : IO (CanonicalDescriptor × String) := do
  let cbor ← IO.FS.readBinFile path
  let pin := bytesToHexLower (turboShake256 cbor pinDomain 32)
  -- `decodeDescriptorBytes` unfolded here, so that `Dcbor.decode` compiles to `decodeFast`
  -- (`Dcbor.decode_eq_fast` only rewrites code compiled where it is imported).
  let some d := (Dcbor.decode cbor.data.toList).bind decodeDescriptor
    | throw (IO.userError s!"{name}: {path} does not decode as a descriptor")
  if let .error e := validateDescriptor d then
    throw (IO.userError s!"{name}: descriptor invalid: {e}")
  return (d, pin)

/-- What `checkCase` evaluates to decode is `decodeDescriptorBytes`. -/
theorem decode_bind_eq (bs : List UInt8) :
    (Dcbor.decode bs).bind decodeDescriptor = decodeDescriptorBytes bs := rfl

def checkCase (descName caseName cborPath colsPath : String) : IO String := do
  let t0 ← IO.monoMsNow
  let (d, pin) ← loadDescriptor descName cborPath
  let t1 ← IO.monoMsNow
  let colBytes ← IO.FS.readBinFile colsPath
  let witHash := bytesToHexLower (turboShake256 colBytes 0x1F 32)
  let some text := String.fromUTF8? colBytes
    | throw (IO.userError s!"{descName}/{caseName}: column file is not UTF-8")
  let (pubM, witM) ← match parseCols d text with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{descName}/{caseName}: {e}")
  let pub := mkAssign pubM
  let wit := mkAssign witM
  let t2 ← IO.monoMsNow
  let ok := checkSatBool d pub wit
  let t3 ← IO.monoMsNow
  let fails := failingConstraints d pub wit
  let t4 ← IO.monoMsNow
  unless ok == fails.isEmpty do
    throw (IO.userError s!"{descName}/{caseName}: checkSatBool = {ok} but failing = {fails}")
  IO.eprintln s!"time {descName} {caseName} load_ms={t1 - t0} parse_ms={t2 - t1} \
    check_ms={t3 - t2} fails_ms={t4 - t3} col_bytes={colBytes.size}"
  let failsTxt := if fails.isEmpty then "-" else ",".intercalate fails
  let weak ← if ok then pure "-" else match weakened d fails with
    | .error e => throw (IO.userError s!"{descName}/{caseName}: weakened descriptor invalid: {e}")
    | .ok w =>
      unless checkSatBool w pub wit do
        throw (IO.userError s!"{descName}/{caseName}: the weakened descriptor still rejects")
      pure (byteListToHexLower (turboShake256List (encodeDescriptorBytes w) pinDomain 32))
  return s!"sat {descName} {caseName} {if ok then 1 else 0} {pin} {witHash} {failsTxt} {weak}"

/-- `weak DESCRIPTORS KAT_IN KAT_OUT`: recompute the `WEAK_PIN` field of every line from the
    descriptor (`desc NAME PATH` lines of `DESCRIPTORS`) and the line's `FAILS`, without the
    witness. -/
def weakMode (descs katIn katOut : String) : IO UInt32 := do
  let mut paths : Std.HashMap String String := {}
  for l in (← IO.FS.lines descs) do
    if let ["desc", n, p] := l.splitOn " " then paths := paths.insert n p
  let mut cache : Std.HashMap String (CanonicalDescriptor × String) := {}
  let mut out : Array String := #[]
  for l in (← IO.FS.lines katIn) do
    match l.splitOn " " with
    | "sat" :: dn :: cn :: v :: pin :: wh :: fails :: _ =>
      let some path := paths[dn]? | IO.eprintln s!"no descriptor path for {dn}"; return 2
      let (d, p) ← match cache[dn]? with
        | some x => pure x
        | none => do let x ← loadDescriptor dn path; cache := cache.insert dn x; pure x
      unless p == pin do IO.eprintln s!"{dn}/{cn}: pin {pin} is not that of {path}"; return 2
      let weak ← if fails == "-" then pure "-" else match weakPin d (fails.splitOn ",") with
        | .ok w => pure w
        | .error e => IO.eprintln s!"{dn}/{cn}: weakened descriptor invalid: {e}"; return 2
      out := out.push s!"sat {dn} {cn} {v} {pin} {wh} {fails} {weak}"
    | _ => out := out.push l
  IO.FS.writeFile katOut (String.join (out.toList.map (· ++ "\n")))
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["weak", descs, katIn, katOut] := args then return ← weakMode descs katIn katOut
  let [manifest, out] := args
    | IO.eprintln "usage: dsig-satcheck MANIFEST OUT | dsig-satcheck weak DESCRIPTORS KAT_IN KAT_OUT"; return 2
  let mut lines : Array String := #[]
  for l in (← IO.FS.lines manifest) do
    match l.splitOn " " with
    | ["case", dn, cn, cbor, cols] => lines := lines.push (← checkCase dn cn cbor cols)
    | [""] => pure ()
    | _ => IO.eprintln s!"dsig-satcheck: bad manifest line: {l}"; return 2
  IO.FS.writeFile out (String.join (lines.toList.map (· ++ "\n")))
  return 0

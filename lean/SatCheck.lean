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

Output line: `sat DESCRIPTOR CASE 0|1 PIN WITNESS_HASH FAILS`, where `WITNESS_HASH` is
`TurboSHAKE256(column file bytes, 0x1F)` and `FAILS` is `-` or a comma list of
`gate:NAME`, `logup:NAME`, `linmem:NAME`, `before:NAME`. Timings go to stderr. -/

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

/-- What `checkCase` evaluates to decode is `decodeDescriptorBytes`. -/
theorem decode_bind_eq (bs : List UInt8) :
    (Dcbor.decode bs).bind decodeDescriptor = decodeDescriptorBytes bs := rfl

def checkCase (descName caseName cborPath colsPath : String) : IO String := do
  let t0 ← IO.monoMsNow
  let cbor ← IO.FS.readBinFile cborPath
  let pin := bytesToHexLower (turboShake256 cbor pinDomain 32)
  -- `decodeDescriptorBytes` unfolded here, so that `Dcbor.decode` compiles to `decodeFast`
  -- (`Dcbor.decode_eq_fast` only rewrites code compiled where it is imported).
  let some d := (Dcbor.decode cbor.data.toList).bind decodeDescriptor
    | throw (IO.userError s!"{descName}: {cborPath} does not decode as a descriptor")
  if let .error e := validateDescriptor d then
    throw (IO.userError s!"{descName}: descriptor invalid: {e}")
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
  return s!"sat {descName} {caseName} {if ok then 1 else 0} {pin} {witHash} {failsTxt}"

def main (args : List String) : IO UInt32 := do
  let [manifest, out] := args
    | IO.eprintln "usage: dsig-satcheck MANIFEST OUT"; return 2
  let mut lines : Array String := #[]
  for l in (← IO.FS.lines manifest) do
    match l.splitOn " " with
    | ["case", dn, cn, cbor, cols] => lines := lines.push (← checkCase dn cn cbor cols)
    | [""] => pure ()
    | _ => IO.eprintln s!"dsig-satcheck: bad manifest line: {l}"; return 2
  IO.FS.writeFile out (String.join (lines.toList.map (· ++ "\n")))
  return 0

import Dsig.Emit.WotsMerkleWiringDerive

/-! `dsig-wiringkat STATEMENTS OUT`

Runs `deriveWiring` (`Dsig/Emit/WotsMerkleWiringDerive.lean`) on wiring statements written by the
Rust side and writes the differential KAT `OUT`: every statement block copied, followed by
`refused` or `ok` and one `p` line per permutation. `STATEMENTS` may itself be a KAT: verdict
lines after a statement's `end` are dropped and derived again.

Statement block: `stmt NAME PERMS`, then `r SIDE P START LEN FLAGS LINK_BYTE LINK BITS` per run
(`SIDE` is `i` or `o`, `BITS` is `-` or the hex of the run's bit-column bytes), then `end`.

Permutation line: `p P CHAIN MASKS CONSTS COPIES EXPECT`: `CHAIN` is `0`/`1`, `MASKS` the hex of
the 25 lane masks, `CONSTS` the hex of the 200 constant bytes with trailing zero bytes dropped
(`-` if none), `COPIES` `dl:q:l` entries joined by `,` (`-` if none), `EXPECT` the hex of the
expected bytes (`8 * expectLanes` of them) or `-`. -/

open Dsig.Emit

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : Except String (Array Nat) := do
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do throw s!"odd hex length: {s}"
  let mut out := #[]
  for i in [0:cs.size / 2] do
    match hexDigit cs[2 * i]!, hexDigit cs[2 * i + 1]! with
    | some a, some b => out := out.push (16 * a + b)
    | _, _ => throw s!"bad hex: {s}"
  return out

def hexByte (n : Nat) : String :=
  let d := fun (k : Nat) => "0123456789abcdef".toList.getD k '0'
  String.ofList [d (n / 16 % 16), d (n % 16)]

def hexBytes (xs : List Nat) : String := String.join (xs.map hexByte)

def natArg (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a number: {s}"

structure StmtBuild where
  name : String
  perms : Nat
  kin : Array (List WiringRun)
  kout : Array (List WiringRun)

def StmtBuild.stmt (b : StmtBuild) : WiringStmt :=
  { perms := b.perms, kin := fun p => b.kin.getD p [], kout := fun p => b.kout.getD p [] }

def addRun (b : StmtBuild) (ws : List String) : Except String StmtBuild := do
  match ws with
  | [side, p, start, len, flags, linkByte, link, bits] =>
    let p ← natArg p
    unless p < b.perms do throw s!"run of permutation {p} past {b.perms}"
    let bytes ← if bits == "-" then pure #[] else parseHex bits
    let start ← natArg start
    let len ← natArg len
    let flags ← natArg flags
    let linkByte ← natArg linkByte
    let link ← natArg link
    unless bits == "-" || bytes.size == len do throw s!"{bytes.size} bit-column bytes on a run of {len}"
    let r : WiringRun := { start, len, flags, linkByte, link, bits := fun i => bytes.getD i 0 }
    match side with
    | "i" => return { b with kin := b.kin.modify p (· ++ [r]) }
    | "o" => return { b with kout := b.kout.modify p (· ++ [r]) }
    | _ => throw s!"bad side {side}"
  | _ => throw s!"bad run line: {ws}"

def permLine (i : WiringPermInfo) : String :=
  let masks := hexBytes ((List.range 25).map i.masks)
  let consts := (List.range 200).map i.consts
  let trimmed := (consts.reverse.dropWhile (· == 0)).reverse
  let cs := if trimmed.isEmpty then "-" else hexBytes trimmed
  let copies := if i.copies.isEmpty then "-"
    else ",".intercalate (i.copies.map fun (dl, q, l) => s!"{dl}:{q}:{l}")
  let ex := match i.expect with
    | some e => hexBytes ((List.range (8 * i.expectLanes)).map e)
    | none => "-"
  s!"p {i.perm} {if i.chain then 1 else 0} {masks} {cs} {copies} {ex}"

def verdict (b : StmtBuild) : List String :=
  let s := b.stmt
  match deriveWiring s with
  | none => ["refused"]
  | some infos => "ok" :: (List.range s.perms).map (fun p => permLine (infos p))

def run (lines : List String) : Except String (Array String) := do
  let mut out : Array String := #[]
  let mut cur : Option StmtBuild := none
  for l in lines do
    let ws := (l.splitOn " ").filter (· != "")
    match ws, cur with
    | [], _ => pure ()
    | ["stmt", name, perms], none =>
      let n ← natArg perms
      cur := some { name, perms := n, kin := Array.replicate n [], kout := Array.replicate n [] }
      out := out.push l
    | "r" :: rest, some b =>
      cur := some (← addRun b rest)
      out := out.push l
    | w :: _, none =>
      unless w == "ok" || w == "refused" || w == "p" do throw s!"unexpected line: {l}"
    | ["end"], some b =>
      out := out.push l
      out := out ++ (verdict b).toArray
      cur := none
    | _, _ => throw s!"unexpected line: {l}"
  if cur.isSome then throw "unterminated statement"
  return out

def main (args : List String) : IO UInt32 := do
  match args with
  | [inp, outp] =>
    let lines := (← IO.FS.lines inp).toList
    match run lines with
    | .ok out =>
      IO.FS.writeFile outp (String.join (out.toList.map (· ++ "\n")))
      return 0
    | .error e =>
      IO.eprintln e
      return 1
  | _ =>
    IO.eprintln "usage: dsig-wiringkat STATEMENTS OUT"
    return 2

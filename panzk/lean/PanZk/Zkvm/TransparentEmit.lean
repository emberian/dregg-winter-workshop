import PanZk.Zkvm.TransparentVm
import PanZk.Zkvm.TransparentReplay
import PanZk.Zkvm.TransparentLinks

/-! # Emitting the transparent child verifier's run regions

`emit dir` (the executable `panzk-transparent-emit`) reads the receiver's description of one child shape from `dir`
(written by `panzk-zkvm`'s example `transparent_child_fixture`):

* `header.txt`: the words the child's transcript absorbs before its first
  coprocessor run (format word, context, opening parameters, layout,
  statement, commitment root);
* `cursors.txt`: the duplex position at the start of every run, in order;
* `calls.txt`: the child's duplex calls in order, `<block length> <0|1>`
  with 1 for a call whose output is drawn from;
* `runs.txt` (optional): for each run a verifier is registered for, a line
  `<run index> <family> <parameter>..`.

and writes `transparent_runs.sembook` and `manifest.txt` there. Region 0
reads the stream pointers from the descriptor cells at `arg0` and calls one
region per registered step on them; `arg1 = k > 0` runs only step `k`
(step 1 is the header, step `i + 2` is run `i`, step `replaySelector` is the
duplex replay of `TransparentReplay` over the receiver's call table).

Every step's program is built from the duplex position the receiver recorded
for it, and the emitter refuses to write a book unless the position the Lean
program ends at is the position the native verifier starts the next run at.
The schedule is thus checked against Rust once, when the book is emitted,
and the regions then read every word at a fixed offset. -/

namespace PanZk.Zkvm.TransparentEmit

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm

set_option autoImplicit false

/-- A decimal or `0x` hexadecimal natural number. -/
def parseNat (s : String) : Option Nat :=
  if s.startsWith "0x" then
    (s.drop 2).toString.foldl (fun acc c =>
      acc.bind fun a =>
        if c.isDigit then some (16 * a + (c.toNat - '0'.toNat))
        else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
        else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
        else none) (some 0)
  else s.toNat?

/-- The non-comment lines of a file as lists of tokens. -/
def rows (s : String) : List (List String) :=
  ((s.splitOn "\n").map fun l => (l.splitOn " ").filter (· ≠ "")).filter fun r =>
    r ≠ [] ∧ !(r.headD "").startsWith "#"

structure RunStart where
  name : String
  cur : Cursor
  deriving Repr

/-- `<name> <absorbed> <squeeze_blocks> <calls> <pending> <squeeze_pos or -1> ..`. -/
def parseCursor (r : List String) : Option RunStart := do
  let name :: a :: b :: _ :: p :: q :: _ := r | none
  let apos ← parseNat a
  let sblocks ← parseNat b
  let pend ← parseNat p
  let (squeezing, spos) ← if q == "-1" then some (false, 0) else (parseNat q).map fun x => (true, x)
  return { name, cur := { apos, pend, squeezing, spos, sblocks } }

/-- A registered family: its verifier for the given parameters. -/
abbrev Family := List Nat → Option (VM Unit)

/-- The families a book can be emitted with. -/
def families : List (String × Family) :=
  [("pointer_link", TransparentLinks.family)]

/-- The header's program: every word is the receiver's. -/
def headerProg (words : List Nat) : VM Unit :=
  words.forM fun w => absorbConst (BitVec.ofNat 64 w)

/-- The selector of the duplex replay step. -/
def replaySelector : Nat := 1000

/-- Region 0: read the stream pointers and call the selected steps. `steps`
pairs each step's selector with its region; the replay chain is region
`replayId` over `ncalls` calls. -/
def driverSrc (steps : List (Nat × Nat)) (replayId ncalls : Nat) : SemSrc := SP.region 0 "transparent_runs" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let desc ← SP.arg0
  let sel ← SP.arg1
  let (absorbed, squeezed) ← SP.consRead one desc
  let (exports, _) ← SP.consRead one (← SP.addK desc 1#64)
  let all ← SP.isZero sel
  for (selector, region) in steps do
    let en ← SP.or all (← SP.eq sel (← SP.const (BitVec.ofNat 64 selector)))
    let _ ← SP.callC en (← SP.const (BitVec.ofNat 64 region)) absorbed squeezed [exports]
  let en ← SP.or all (← SP.eq sel (← SP.const (BitVec.ofNat 64 replaySelector)))
  let _ ← SP.callRow0 en replayId z (← SP.const (BitVec.ofNat 64 ncalls))
    ((List.replicate 27 z) ++ [absorbed, squeezed])
  pure one

structure Step where
  selector : Nat
  name : String
  first : Nat
  last : Nat
  prog : List VOp

def emit (dir : String) : IO Unit := do
  let header ← (rows (← IO.FS.readFile s!"{dir}/header.txt")).mapM fun r =>
    match r with
    | [_, w] => match parseNat w with
      | some x => pure x
      | none => throw (IO.userError s!"header.txt: bad word {w}")
    | _ => throw (IO.userError "header.txt: expected <index> <word>")
  let cursors ← (rows (← IO.FS.readFile s!"{dir}/cursors.txt")).mapM fun r =>
    match parseCursor r with
    | some c => pure c
    | none => throw (IO.userError s!"cursors.txt: bad line {r}")
  let runsPath := s!"{dir}/runs.txt"
  let runRows ← if ← System.FilePath.pathExists runsPath then pure (rows (← IO.FS.readFile runsPath)) else pure []
  let some first := cursors.head? | throw (IO.userError "cursors.txt is empty")
  let (_, st) := build {} (headerProg header)
  unless st.cur == first.cur do
    throw (IO.userError s!"header ends at {repr st.cur}, the first run starts at {repr first.cur}")
  let mut steps : List Step := [⟨1, "header", 0, st.cur.apos, st.prog⟩]
  for r in runRows do
    let idx :: fam :: params := r | throw (IO.userError "runs.txt: expected <run index> <family> <parameter>..")
    let some i := parseNat idx | throw (IO.userError s!"runs.txt: bad run index {idx}")
    let some start := cursors[i]? | throw (IO.userError s!"runs.txt: no run {i}")
    let some next := cursors[i + 1]? | throw (IO.userError s!"runs.txt: run {i} has no successor cursor")
    let some family := families.lookup fam | throw (IO.userError s!"runs.txt: unknown family {fam}")
    let some ps := params.mapM parseNat | throw (IO.userError s!"runs.txt: bad parameters for run {i}")
    let some body := family ps | throw (IO.userError s!"runs.txt: family {fam} rejects {ps}")
    let (_, st) := build start.cur (do absorbConst (BitVec.ofNat 64 i); body)
    unless st.cur == next.cur do
      throw (IO.userError s!"run {i} ({fam}) ends at {repr st.cur}, the next run starts at {repr next.cur}")
    unless wellFormed 1 st.prog do
      throw (IO.userError s!"run {i} ({fam}) names a stream the region does not have")
    steps := steps ++ [⟨i + 2, start.name, start.cur.apos, next.cur.apos, st.prog⟩]
  let calls ← (rows (← IO.FS.readFile s!"{dir}/calls.txt")).mapM fun r =>
    match r.mapM parseNat with
    | some [len, sq] => pure (len, sq == 1)
    | _ => throw (IO.userError s!"calls.txt: bad line {r}")
  let srcs := (steps.zipIdx 1).map fun (s, region) => runSrc region s.name 1 s.prog
  let replayId := 1 + steps.length
  let book : SemBook :=
    { name := "transparent_runs", hashKind := .turboShake12, rootMode := .retWord,
      srcs := driverSrc ((steps.zipIdx 1).map fun (s, region) => (s.selector, region)) replayId calls.length ::
        srcs ++ [TransparentReplay.replaySrc replayId calls] }
  IO.FS.writeBinFile s!"{dir}/transparent_runs.sembook" (encodeSemBook book)
  let total := calls.foldl (fun acc c => acc + c.1) 0
  let lines := (steps.map fun s => s!"{s.selector} {s.name} {s.first} {s.last}") ++
    [s!"{replaySelector} replay 0 {total}"]
  IO.FS.writeFile s!"{dir}/manifest.txt"
    ("# <selector> <step> <first absorbed word> <one past its last absorbed word>\n" ++
      "\n".intercalate lines ++ "\n")
  IO.println s!"Emitted transparent_runs with {book.srcs.length} regions"

end PanZk.Zkvm.TransparentEmit

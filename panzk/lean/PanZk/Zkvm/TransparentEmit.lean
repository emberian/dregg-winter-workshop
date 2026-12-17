import PanZk.Zkvm.TransparentVm
import PanZk.Zkvm.TransparentReplay
import PanZk.Zkvm.TransparentClosing
import PanZk.Zkvm.TransparentLinks
import PanZk.Zkvm.TransparentMults
import PanZk.Zkvm.TransparentFlow
import PanZk.Zkvm.TransparentWords
import PanZk.Zkvm.TransparentHash
import PanZk.Zkvm.TransparentWiring
import PanZk.Zkvm.SemVmLinkChecks

/-! # Emitting the transparent child verifier's run regions

`emit dir` (the executable `panzk-transparent-emit`) reads the receiver's description of one child shape from `dir`
(written by `panzk-zkvm`'s example `transparent_child_fixture`):

* `header.txt`: the words the child's transcript absorbs before its first
  coprocessor run (format word, context, opening parameters, layout,
  statement, commitment root);
* `cursors.txt`: the duplex position at the start of every run, in order,
  and when the transcript is whole a last line named `close`, the position
  after the opening;
* `calls.txt`: the child's duplex calls in order, `<block length> <0|1>`
  with 1 for a call whose output is drawn from;
* `runs.txt` (optional): for each run a verifier is registered for, a line
  `<run index> <family> <parameter>..`.

and writes `transparent_runs.sembook` and `manifest.txt` there. Region 0
reads the stream pointers from the descriptor cells at `arg0`, stops with
status 2 unless each is below the bound (`ptrBound`) that keeps the replay
chain's word addresses from wrapping, and calls one region per registered
step on them; `arg1 = k > 0` runs only step `k`
(step 1 is the header, step `i + 2` is run `i`, step `replaySelector` is the
duplex replay of `TransparentReplay` over the receiver's call table).

Every step's program is built from the duplex position the receiver recorded
for it, and the emitter refuses to write a book unless the position the Lean
program ends at is the position the native verifier starts the next run at, and the duplex calls the
Lean program makes are the calls the native verifier made over that span.
The schedule is thus checked against Rust once, when the book is emitted,
and the regions then read every word at a fixed offset. It writes a book
only when `bookChecked` holds of it, the one hypothesis
`TransparentDuplex.driver_sound_real` takes about the book.

A child's transcript binds an absorbed word only by a later duplex call.
`TransparentDuplex.schedule_sound` gives `absorbed calls + pend` as the
number of absorbed words, `pend` the cursor's pending count (zero while
squeezing), so with a `close` line the emitter requires that count to be zero
(or the cursor squeezing) and the call table to absorb exactly the `close`
line's absorbed words: the replay chain then covers every absorbed word of the
transcript. Without a `close` line the book is a partial one and the emitter
says so. -/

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
  /-- Duplex calls the native verifier had made at this point. -/
  ncalls : Nat
  /-- The run's first word in the exports stream. -/
  epos : Nat
  deriving Repr

/-- `<name> <absorbed> <squeeze_blocks> <calls> <pending> <squeeze_pos or -1> <claims> <export start>`. -/
def parseCursor (r : List String) : Option RunStart := do
  let name :: a :: b :: c :: p :: q :: _ :: e :: _ := r | none
  let apos ← parseNat a
  let sblocks ← parseNat b
  let ncalls ← parseNat c
  let epos ← parseNat e
  let pend ← parseNat p
  let (squeezing, spos) ← if q == "-1" then some (false, 0) else (parseNat q).map fun x => (true, x)
  return { name, cur := { apos, pend, squeezing, spos, sblocks }, ncalls, epos }

/-- A registered family: its verifier for the given parameters. -/
abbrev Family := List Nat → Option (VM Unit)

/-- The families a book can be emitted with. -/
def families : List (String × Family) :=
  [("pointer_link", TransparentLinks.family), ("field", TransparentMults.family),
    ("adjacent_link", TransparentFlow.family), ("word_and", TransparentWords.family),
    ("ragged_word_and", TransparentWords.raggedFamily),
    ("sponge", TransparentHash.spongeFamily), ("perm", TransparentHash.permFamily),
    ("aligned_link", TransparentHash.alignedFamily), ("wiring", TransparentWiring.family)]

/-- The header's program: every word is the receiver's. -/
def headerProg (words : List Nat) : VM Unit :=
  words.forM fun w => absorbConst (BitVec.ofNat 64 w)

/-- The selector of the closing step (the claim batch after the last run). -/
def closingSelector : Nat := 900

/-- The selector of the duplex replay step. -/
def replaySelector : Nat := 1000

/-- Below this bound a cell pointer `p` has `2 p + total < 2 ^ 64`, so the
word addresses `2 p + w` (`w < total`) of a stream from `p` do not wrap. -/
def ptrBound (total : Nat) : Nat := (2 ^ 64 - total) / 2

/-- The words the replay chain absorbs from stream 0. -/
def absorbedWords (calls : List (Nat × Bool)) : Nat := (calls.map (·.1)).sum

/-- The words the replay chain reads from stream 1: 17 per drawn-from call. -/
def drawnWords (calls : List (Nat × Bool)) : Nat := 17 * (calls.filter (·.2)).length

/-- One step at value id `nw`: enabled when the selector is `0` or `sel`, a
call of region `region` on the two stream pointers and the exports pointer. -/
def stepOps (nw sel region : Nat) : List SOp :=
  [.const (BitVec.ofNat 64 sel), .xor 1 nw, .isZero (nw + 1), .or 10 (nw + 2), .const (BitVec.ofNat 64 region),
    .call (nw + 3) (nw + 4) 4 5 [8] false]

def stepsOps : Nat → List (Nat × Nat) → List SOp
  | _, [] => []
  | nw, (sel, region) :: rest => stepOps nw sel region ++ stepsOps (nw + 6) rest

/-- Region 0's operations. Values `0` and `1` are the descriptor's cell
pointer and the selector; `2` is one, `3` zero, `4` and `5` the stream
pointers, `8` the exports pointer, `10` whether every step runs. The two
stream pointers must be below the bounds that keep the replay chain's word
addresses from wrapping. -/
def driverOps (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) : List SOp :=
  [.const 1#64, .const 0#64, .consRead 2 0, .const 1#64, .add 0 6, .consRead 2 7, .isZero 1,
    .const (BitVec.ofNat 64 (ptrBound (absorbedWords calls))), .ltu 4 11, .not 12, .trap 13,
    .const (BitVec.ofNat 64 (ptrBound (drawnWords calls))), .ltu 5 14, .not 15, .trap 16] ++
  stepsOps 17 steps ++
  [.const (BitVec.ofNat 64 replaySelector), .xor 1 (17 + 6 * steps.length), .isZero (18 + 6 * steps.length),
    .or 10 (19 + 6 * steps.length), .const (BitVec.ofNat 64 calls.length),
    .callRow0 (20 + 6 * steps.length) replayId 3 (21 + 6 * steps.length) (List.replicate 27 3 ++ [4, 5])]

/-- Region 0: read the stream pointers, check their bounds and call the
selected steps. `steps` pairs each step's selector with its region; the
replay chain is region `replayId` over the call table `calls`. -/
def driverSrc (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) : SemSrc :=
  SP.region 0 "transparent_runs" 1 do
    modify fun st => { st with
      nvals := st.nvals + 21 + 6 * steps.length
      ops := (driverOps steps replayId calls).reverse ++ st.ops }
    pure 2

structure Step where
  selector : Nat
  name : String
  first : Nat
  last : Nat
  prog : List VOp

/-- Each step's selector with its region: step `i` is region `i + 1`. -/
def stepPairs (steps : List Step) : List (Nat × Nat) := (steps.zipIdx 1).map fun (s, region) => (s.selector, region)

/-- Each step's region. -/
def stepSrcs (steps : List Step) : List SemSrc := (steps.zipIdx 1).map fun (s, region) => runSrc region s.name 1 s.prog

/-- The book: region 0 the driver, region `i + 1` step `i`, region
`1 + steps.length` the replay chain over `calls`. -/
def book (steps : List Step) (calls : List (Nat × Bool)) : SemBook :=
  { name := "transparent_runs", hashKind := .turboShake12, rootMode := .retWord,
    srcs := driverSrc (stepPairs steps) (1 + steps.length) calls :: stepSrcs steps ++
      [TransparentReplay.replaySrc (1 + steps.length) calls] }

/-- **What the emitter checks of a book before writing it**, and what
`TransparentDuplex.driver_sound_real` takes as given: every step's program
names only the lane's streams (`wellFormed 1`) and reads stream 1 only below
the `drawnWords calls` words the call table draws (`readsBelow`); the table
is not empty and every block has at most 16 words; the table and the step
list are shorter than `2 ^ 64`; and the widths of the book's ports agree with
their links' records (`SemVmLinks.LinksWF`, what `sem_vm.rs` checks when it
loads a book), the hypothesis `SemVmLinks.trace_sound_real` takes. -/
def bookChecked (steps : List Step) (calls : List (Nat × Bool)) : Bool :=
  steps.all (fun s => wellFormed 1 s.prog && readsBelow 1 (drawnWords calls) s.prog) &&
    !calls.isEmpty && calls.all (·.1 ≤ 16) && decide (calls.length < 2 ^ 64) &&
    decide (steps.length + 1 < 2 ^ 64) && decide (SemVmLinks.LinksWF (book steps calls))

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
  let calls ← (rows (← IO.FS.readFile s!"{dir}/calls.txt")).mapM fun r =>
    match r.mapM parseNat with
    | some [len, sq] => pure (len, sq == 1)
    | _ => throw (IO.userError s!"calls.txt: bad line {r}")
  let some first := cursors.head? | throw (IO.userError "cursors.txt is empty")
  let (_, st) := build {} (headerProg header)
  unless st.cur == first.cur do
    throw (IO.userError s!"header ends at {repr st.cur}, the first run starts at {repr first.cur}")
  unless st.calls == calls.take first.ncalls do
    throw (IO.userError "the header's duplex calls are not the native verifier's")
  let mut steps : List Step := [⟨1, "header", 0, st.cur.apos, st.prog⟩]
  for r in runRows do
    let idx :: fam :: params := r | throw (IO.userError "runs.txt: expected <run index> <family> <parameter>..")
    let some ps := params.mapM parseNat | throw (IO.userError s!"runs.txt: bad parameters for {idx} {fam}")
    -- A run starts at its cursor and absorbs its index first (`SlabVerifier::run`); the
    -- closing step `end closing ..` runs from the cursor named `end` to `opening_start`.
    let (selector, start, next, body) ←
      if idx == "end" then
        let some start := cursors.find? (·.name == "end") | throw (IO.userError "cursors.txt: no end line")
        let some next := cursors.find? (·.name == "opening_start")
          | throw (IO.userError "cursors.txt: no opening_start line")
        unless fam == "closing" do throw (IO.userError s!"runs.txt: {fam} is not the closing step")
        let some body := TransparentClosing.family ps | throw (IO.userError s!"runs.txt: closing rejects {ps}")
        pure (closingSelector, start, next, body)
      else
        let some i := parseNat idx | throw (IO.userError s!"runs.txt: bad run index {idx}")
        let some start := cursors[i]? | throw (IO.userError s!"runs.txt: no run {i}")
        let some next := cursors[i + 1]? | throw (IO.userError s!"runs.txt: run {i} has no successor cursor")
        let some family := families.lookup fam | throw (IO.userError s!"runs.txt: unknown family {fam}")
        let some body := family ps | throw (IO.userError s!"runs.txt: family {fam} rejects {ps}")
        pure (i + 2, start, next, (do absorbConst (BitVec.ofNat 64 i); body : VM Unit))
    let (_, st) := body.run { cur := start.cur, epos := start.epos }
    unless st.cur == next.cur do
      throw (IO.userError s!"{idx} ({fam}) ends at {repr st.cur}, the next step starts at {repr next.cur}")
    unless st.calls == (calls.drop start.ncalls).take (next.ncalls - start.ncalls) do
      throw (IO.userError s!"{idx} ({fam}): its duplex calls are not the native verifier's calls {start.ncalls}..{next.ncalls}")
    unless st.epos == next.epos do
      throw (IO.userError s!"{idx} ({fam}) leaves the exports stream at word {st.epos}, the next step's part starts at {next.epos}")
    steps := steps ++ [⟨selector, start.name, start.cur.apos, next.cur.apos, st.prog⟩]
  unless bookChecked steps calls do
    let bad := steps.filter fun s => !(wellFormed 1 s.prog && readsBelow 1 (drawnWords calls) s.prog)
    throw (IO.userError (s!"the book fails bookChecked: steps {bad.map (·.name)} name a stream the region " ++
      s!"does not have or read stream 1 at or past word {drawnWords calls}; {calls.length} calls, " ++
      s!"every block at most 16 words: {calls.all (·.1 ≤ 16)}, " ++
      s!"port widths agree: {decide (SemVmLinks.LinksWF (book steps calls))}"))
  match cursors.find? (·.name == "close") with
  | some close =>
    unless close.cur.squeezing || close.cur.pend == 0 do
      throw (IO.userError s!"the transcript ends with {close.cur.pend} absorbed words that no duplex call binds")
    unless absorbedWords calls == close.cur.apos do
      throw (IO.userError
        s!"the call table absorbs {absorbedWords calls} words, the transcript {close.cur.apos}")
  | none =>
    IO.println "cursors.txt has no close line: a partial book, its call table not checked to cover a whole transcript"
  let book := book steps calls
  IO.FS.writeBinFile s!"{dir}/transparent_runs.sembook" (encodeSemBook book)
  let total := calls.foldl (fun acc c => acc + c.1) 0
  let lines := (steps.map fun s => s!"{s.selector} {s.name} {s.first} {s.last}") ++
    [s!"{replaySelector} replay 0 {total}"]
  IO.FS.writeFile s!"{dir}/manifest.txt"
    ("# <selector> <step> <first absorbed word> <one past its last absorbed word>\n" ++
      "\n".intercalate lines ++ "\n")
  IO.println s!"Emitted transparent_runs with {book.srcs.length} regions"

end PanZk.Zkvm.TransparentEmit

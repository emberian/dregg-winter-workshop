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
import PanZk.Zkvm.TransparentOpening

/-! # Emitting the transparent child verifier's book

`emit dir` (the executable `panzk-transparent-emit`) reads the receiver's description of one child shape from `dir`
(written by `panzk-zkvm`'s example `transparent_child_fixture`). A child's coprocessor runs and its claim batch are
written for any challenge field (`buildSteps F`); the book, whose regions compute in SemVM's `GF(2^320)`, and the
opening are of a child over `bin320` (`build_`):

* `header.txt`: the words the child's transcript absorbs before its first
  coprocessor run (format word, context, opening parameters, layout,
  statement, commitment root);
* `cursors.txt`: the duplex position at the start of every run, in order, then
  `end` (after the last run), `opening_start` (where the opening resumes the
  duplex) and `close` (after the opening);
* `calls.txt`: the child's duplex calls in order, `<block length> <0|1>`
  with 1 for a call whose output is drawn from;
* `shape.txt`: the child's shape, of which the emitter reads the position of
  the commitment root among the header words (`header root <first> <count>`)
  and the opening's descriptor words (`opening_descriptor ..`);
* `runs.txt`: for each run a verifier is registered for, a line
  `<run index> <family> <parameter>..`, and the closing step `end closing ..`.

and writes `transparent_runs.sembook`, `manifest.txt` and the opening's plans
`opening.txplan` and `opening.qpplan` (what `panzk-zkvm` lays the opening's
arena out from) there.

**The book.** Region 0 (the driver) reads the stream pointers from the
descriptor cells at `arg0`, stops with status 2 unless each is below the
bound (`ptrBound`) that keeps the replay chain's word addresses from wrapping,
and calls one region per registered step; `arg1 = k > 0` runs only step `k`
(step 1 is the header, step `i + 2` is run `i`, `closingSelector` the claim
batch, `pinsSelector` the pinned words). A step's region holds its program
less its origin (`TransparentRun.relProg`), and the driver calls it on the
three pointers advanced by the origin (`TransparentRun.accepts_shift`), so
steps whose relative programs are equal, such as the companion sponges of one
shape, call one region (`regionProgs`). The words in which such runs differ
(the run's index, a segment's index) are absorbed unchecked by their programs
(`TransparentVm.absorbPinned`) and checked by the step of pinned words; a step
that shares its region with no other checks its own. A selector coordinate a
run exports is left unread (`TransparentVm.skipExport`) only where the closing
step checks it against the same constant, which the emitter confirms. Then:

* `replaySelector`: the duplex replay of `TransparentReplay` over the call
  table up to the opening (`calls.take opening_start.calls`), which hands the
  duplex state there to `TransparentReplay.finishSrc`: the 25 words of the
  drawn stream after the drawn words must be that state;
* `openingSelector`: the binding step (`TransparentOpening.bindProg`) on the
  absorbed, drawn and exports streams and the opening's arena, which starts at
  heap cell `0`, then the child's opening, `TransparentOpening.openingBook`
  built with its region ids from `4 + nRegions steps`, entered at its first
  region. The opening's regions are the standalone program's with their region
  ids advanced; they read their arena at the cells the standalone program
  reads, so no address of theirs is rewritten. A book thus holds one child's
  opening.

Every step's program is built from the duplex position the receiver recorded
for it, and the emitter refuses to write a book unless the position the Lean
program ends at is the position the native verifier starts the next run at, and the duplex calls the
Lean program makes are the calls the native verifier made over that span.
The opening's plan is checked the same way: its duplex calls are the native
verifier's calls from `opening_start` to `close`, and it absorbs and draws
exactly the words between them. The schedule is thus checked against Rust
once, when the book is emitted, and the regions then read every word at a
fixed offset. It writes a book only when `bookChecked` holds of it, the one
hypothesis `TransparentDuplex.driver_sound_real` takes about the book.

A child's transcript binds an absorbed word only by a later duplex call.
`TransparentDuplex.schedule_sound` gives `absorbed calls + pend` as the number
of absorbed words, `pend` the cursor's pending count, so the emitter requires
the `opening_start` cursor to be aligned (absorbing, nothing pending) and the
call table to absorb exactly its absorbed words: the replay chain then covers
every absorbed word before the opening, and the opening's own transcript chain
every word after it. The header step checks every header word against the
receiver's except the commitment root's, a value of the proof: the replay
binds those words, and the binding step makes them the opening's root. -/

namespace PanZk.Zkvm.TransparentEmit

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField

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

/-- A registered family: its verifier for the given parameters, of proofs over `F`. -/
abbrev Family (F : ChallengeField) := List Nat → Option (VM F Unit)

/-- The families a book can be emitted with. The `field` run is of rows over `GF(2^320)`, and a proof over another
field has none. -/
def families (F : ChallengeField) : List (String × Family F) :=
  [("pointer_link", TransparentLinks.family), ("adjacent_link", TransparentFlow.family),
    ("ragged_word_and", TransparentWords.raggedFamily),
    ("sponge", TransparentHash.spongeFamily), ("perm", TransparentHash.permFamily),
    ("aligned_link", TransparentHash.alignedFamily), ("wiring", TransparentWiring.family)] ++
  match sameField F bin320 with
  | isTrue h => [("field", h ▸ TransparentMults.family)]
  | isFalse _ => []

variable {F : ChallengeField}

/-- The header's program: every word is the receiver's, except the words at
the positions `free` names (the commitment root), which it absorbs unchecked. -/
def headerProg (words : List Nat) (free : Nat → Bool) : VM F Unit :=
  words.zipIdx.forM fun (w, i) => do
    if free i then
      let _ ← absorbFree 1
    else
      absorbConst (BitVec.ofNat 64 w)

/-- The selector of the step of pinned words: the words runs that share a
region absorb but do not check (`TransparentVm.absorbPinned`). -/
def pinsSelector : Nat := 800

/-- The selector of the closing step (the claim batch after the last run). -/
def closingSelector : Nat := 900

/-- The selector of the duplex replay step. -/
def replaySelector : Nat := 1000

/-- The selector of the binding step and the opening. -/
def openingSelector : Nat := 1100

/-- Below this bound a cell pointer `p` has `2 p + total < 2 ^ 64`, so the
word addresses `2 p + w` (`w < total`) of a stream from `p` do not wrap. -/
def ptrBound (total : Nat) : Nat := (2 ^ 64 - total) / 2

/-- The words the replay chain absorbs from stream 0. -/
def absorbedWords (calls : List (Nat × Bool)) : Nat := (calls.map (·.1)).sum

/-- The words the replay chain reads from stream 1: 17 per drawn-from call. -/
def drawnWords (calls : List (Nat × Bool)) : Nat := 17 * (calls.filter (·.2)).length

/-- One step at value id `nw`: enabled when the selector is `0` or `sel`, a
call of region `region` on the absorbed, drawn and exports pointers, each
advanced by the step's origin `o` (cells). -/
def stepOps (nw sel region : Nat) (o : Origin) : List SOp :=
  [.const (BitVec.ofNat 64 sel), .xor 1 nw, .isZero (nw + 1), .or 10 (nw + 2), .const (BitVec.ofNat 64 region),
    .const (BitVec.ofNat 64 o.1), .add 4 (nw + 5), .const (BitVec.ofNat 64 o.2.1), .add 5 (nw + 7),
    .const (BitVec.ofNat 64 o.2.2), .add 8 (nw + 9), .call (nw + 3) (nw + 4) (nw + 6) (nw + 8) [nw + 10] false]

def stepsOps : Nat → List (Nat × Nat × Origin) → List SOp
  | _, [] => []
  | nw, (sel, region, o) :: rest => stepOps nw sel region o ++ stepsOps (nw + 12) rest

/-- Region 0's operations. Values `0` and `1` are the descriptor's cell
pointer and the selector; `2` is one, `3` zero, `4` and `5` the stream
pointers, `8` the exports pointer (`9`, the descriptor's last word, is not
used), `10` whether every step runs. The two stream pointers must be below the
bounds that keep the replay chain's word addresses from wrapping. After the
steps: the replay chain (region `replayId`, its hand-off region
`replayId + 1`), then the binding step (region `replayId + 2`) on the three
stream pointers and the opening's arena at cell `0`, and the opening's entry
(region `replayId + 3`) on zero arguments. -/
def driverOps (steps : List (Nat × Nat × Origin)) (replayId : Nat) (calls : List (Nat × Bool)) : List SOp :=
  let n := steps.length
  [.const 1#64, .const 0#64, .consRead 2 0, .const 1#64, .add 0 6, .consRead 2 7, .isZero 1,
    .const (BitVec.ofNat 64 (ptrBound (absorbedWords calls))), .ltu 4 11, .not 12, .trap 13,
    .const (BitVec.ofNat 64 (ptrBound (drawnWords calls))), .ltu 5 14, .not 15, .trap 16] ++
  stepsOps 17 steps ++
  [.const (BitVec.ofNat 64 replaySelector), .xor 1 (17 + 12 * n), .isZero (18 + 12 * n),
    .or 10 (19 + 12 * n), .const (BitVec.ofNat 64 calls.length),
    .callRow0 (20 + 12 * n) replayId 3 (21 + 12 * n) (List.replicate 27 3 ++ [4, 5])] ++
  [.const (BitVec.ofNat 64 openingSelector), .xor 1 (23 + 12 * n), .isZero (24 + 12 * n), .or 10 (25 + 12 * n),
    .const (BitVec.ofNat 64 (replayId + 2)), .call (26 + 12 * n) (27 + 12 * n) 4 5 [8, 3] false,
    .const (BitVec.ofNat 64 (replayId + 3)), .call (26 + 12 * n) (29 + 12 * n) 3 3 [] false]

/-- Region 0: read the stream pointers, check their bounds and call the
selected steps. `steps` gives each step's selector, region and origin; the
replay chain is region `replayId` over the call table `calls`. -/
def driverSrc (steps : List (Nat × Nat × Origin)) (replayId : Nat) (calls : List (Nat × Bool)) : SemSrc :=
  SP.region 0 "transparent_runs" 1 do
    modify fun st => { st with
      nvals := st.nvals + 29 + 12 * steps.length
      ops := (driverOps steps replayId calls).reverse ++ st.ops }
    pure 2

structure Step (F : ChallengeField) where
  selector : Nat
  name : String
  first : Nat
  last : Nat
  prog : List (VOp F)
  /-- The structured operations of `prog`, in the order they end. -/
  marks : List Mark := []

/-- `acc` with the step's program less its origin (`relProg`) added, named
after the step, unless `acc` holds that program already. -/
def addRegion (acc : List (String × List (VOp F))) (s : Step F) : List (String × List (VOp F)) :=
  let p := relProg s.prog
  if acc.any (·.2 == p) then acc else acc ++ [(s.name, p)]

/-- The programs of the step regions: every step's program less its origin,
each distinct program once, in the order of the first step that has it. Runs
of one coprocessor with one shape differ only in their origins (and in words
pinned out of their programs), so they share one region. -/
def regionProgs (steps : List (Step F)) : List (String × List (VOp F)) := steps.foldl addRegion []

/-- The number of step regions. -/
def nRegions (steps : List (Step F)) : Nat := (regionProgs steps).length

/-- Each step's call: its selector, its region (`1 +` the index of its
relative program in `regionProgs`) and its origin. -/
def stepCalls (steps : List (Step F)) : List (Nat × Nat × Origin) :=
  let regs := regionProgs steps
  steps.map fun s => (s.selector, regs.findIdx (·.2 == relProg s.prog) + 1, origin s.prog)

/-- The step regions: region `j + 1` runs program `j` of `regionProgs`. -/
def stepSrcs (steps : List (Step bin320)) : List SemSrc :=
  ((regionProgs steps).zipIdx 1).map fun ((name, p), region) => runSrc region name 1 p

/-- What the book runs after the replay: the binding step's program and the
opening's verifier book, its regions numbered from `4 + nRegions steps`
(`TransparentOpening.openingBook`), and the transcript plan the book's
transcript chain was built from (`TransparentOpening.openingPlan`). -/
structure Opening where
  bind : List (VOp bin320)
  book : SemBook
  plan : SemVmTranscript.TxPlan
  /-- The plan-table row of the child's opening. -/
  row : Dsig.ConcreteSecurity.BinPcsPlan.Row

/-- The book: region 0 the driver, regions `1 ..= nRegions steps` the step
regions (`stepSrcs`), region `1 + nRegions steps` the replay chain over
`calls`, `2 + nRegions steps` its hand-off, `3 + nRegions steps` the binding
step, and the opening's regions (`op.book.srcs`, numbered from
`4 + nRegions steps` on) after them. -/
def book (steps : List (Step bin320)) (calls : List (Nat × Bool)) (op : Opening) : SemBook :=
  { name := "transparent_runs", hashKind := .turboShake12, rootMode := .retWord,
    srcs := driverSrc (stepCalls steps) (1 + nRegions steps) calls :: stepSrcs steps ++
      [TransparentReplay.replaySrc (1 + nRegions steps) calls,
        TransparentReplay.finishSrc (2 + nRegions steps) (drawnWords calls),
        runSrc (3 + nRegions steps) "transparent_bind" 2 op.bind] ++ op.book.srcs }

/-- **What the emitter checks of a book before writing it**, and what
`TransparentDuplex.driver_sound_real` takes as given: every step's program
names only the lane's streams (`wellFormed 1`) and reads stream 1 only below
the `drawnWords calls` words the call table draws (`readsBelow`); the binding
step names only its four streams; the table is not empty and every block has
at most 16 words; the table is shorter than `2 ^ 64`; the
opening's regions are numbered from `4 + nRegions steps` below that plus their
count, each costs at least one step and less than `2 ^ 64`; the opening meets
`TransparentOpening.openingChecked` on its row and plan (its plan, its coins and
proof shape, its regions numbered in order); and the book's region count
(`nRegions steps + 4` and the opening's) is below `2 ^ 64`; and the widths of the book's ports agree with their
links' records (`SemVmLinks.LinksWF`, what `sem_vm.rs` checks when it loads a
book), the hypothesis `SemVmLinks.trace_sound_real` takes. -/
def bookChecked (steps : List (Step bin320)) (calls : List (Nat × Bool)) (op : Opening) : Bool :=
  steps.all (fun s => wellFormed 1 s.prog && readsBelow 1 (drawnWords calls) s.prog) &&
    wellFormed 2 op.bind &&
    !calls.isEmpty && calls.all (·.1 ≤ 16) && decide (calls.length < 2 ^ 64) &&
    op.book.srcs.all (fun s => decide (4 + nRegions steps ≤ s.regionId) &&
      decide (s.regionId < 4 + nRegions steps + op.book.srcs.length) && decide (1 ≤ s.cost) &&
      decide (s.cost < 2 ^ 64)) &&
    TransparentOpening.openingChecked op.row op.plan op.book.srcs (4 + nRegions steps) &&
    decide (nRegions steps + 4 + op.book.srcs.length < 2 ^ 64) && decide (SemVmLinks.LinksWF (book steps calls op))

/-- `bookChecked` on the book `b` and its compiled regions `regs`, as `emit` decides it: the book
is built once and each region compiled once, for this check and for the file
(`bookCheckedWith_eq`). -/
def bookCheckedWith (b : SemBook) (regs : List CompiledSemRegion) (steps : List (Step bin320)) (calls : List (Nat × Bool))
    (op : Opening) : Bool :=
  steps.all (fun s => wellFormed 1 s.prog && readsBelow 1 (drawnWords calls) s.prog) &&
    wellFormed 2 op.bind &&
    !calls.isEmpty && calls.all (·.1 ≤ 16) && decide (calls.length < 2 ^ 64) &&
    op.book.srcs.all (fun s => decide (4 + nRegions steps ≤ s.regionId) &&
      decide (s.regionId < 4 + nRegions steps + op.book.srcs.length) && decide (1 ≤ s.cost) &&
      decide (s.cost < 2 ^ 64)) &&
    TransparentOpening.openingChecked op.row op.plan op.book.srcs (4 + nRegions steps) &&
    decide (nRegions steps + 4 + op.book.srcs.length < 2 ^ 64) && regs.all (fun r => decide (SemVmLinks.RegionWF b r))

theorem bookCheckedWith_eq (steps : List (Step bin320)) (calls : List (Nat × Bool)) (op : Opening) :
    bookCheckedWith (book steps calls op) (book steps calls op).regions steps calls op = bookChecked steps calls op := by
  have h : ((book steps calls op).regions.all fun r => decide (SemVmLinks.RegionWF (book steps calls op) r)) =
      decide (SemVmLinks.LinksWF (book steps calls op)) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, SemVmLinks.LinksWF, SemBook.regions]
    simp only [List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp]
    exact ⟨fun h s hs => h _ s hs rfl, fun h r s hs hr => hr ▸ h s hs⟩
  rw [bookCheckedWith, bookChecked, h]

/-- The words after `key` on the line of `shape.txt` that starts with `key`. -/
def shapeLine (shape : List (List String)) (key : List String) : Option (List Nat) :=
  (shape.find? fun r => r.take key.length == key).bind fun r => (r.drop key.length).mapM parseNat

/-- The steps of a child's verifier over `F`, built from a child-shape directory: the header, every registered run, the
claim batch and the pinned words, with what the opening is built from. -/
structure Steps (F : ChallengeField) where
  steps : List (Step F)
  /-- The child's duplex calls, the opening's included. -/
  allCalls : List (Nat × Bool)
  openStart : RunStart
  close : RunStart
  /-- The opening's descriptor words. -/
  desc : List Nat
  /-- The absorbed words whose checks are in the step of pinned words. -/
  shared : List (Nat × BitVec 64)
  rootPos : Nat
  rootLen : Nat
  claimOff : Nat
  /-- The variables of the claim batch's point. -/
  claimVars : Nat

/-- The duplex calls up to the opening: what the replay chain covers. -/
def Steps.calls (P : Steps F) : List (Nat × Bool) := P.allCalls.take P.openStart.ncalls

/-- A book built from a child-shape directory, of a child over `bin320`. -/
structure Built where
  steps : List (Step bin320)
  calls : List (Nat × Bool)
  op : Opening
  /-- The absorbed words whose checks are in the step of pinned words. -/
  shared : List (Nat × BitVec 64)
  rootPos : Nat
  claimOff : Nat

/-- Build the steps of a child over `F` from the files of `dir`. `free` names header words besides the commitment root
that are absorbed unchecked, and `extra` gives a run's family more parameters than `runs.txt` does. -/
def buildSteps (F : ChallengeField) (dir : String) (free : Nat → Bool := fun _ => false)
    (extra : String → List Nat → List Nat := fun _ ps => ps) : IO (Steps F) := do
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
  let shape := rows (← IO.FS.readFile s!"{dir}/shape.txt")
  let runRows := rows (← IO.FS.readFile s!"{dir}/runs.txt")
  let allCalls ← (rows (← IO.FS.readFile s!"{dir}/calls.txt")).mapM fun r =>
    match r.mapM parseNat with
    | some [len, sq] => pure (len, sq == 1)
    | _ => throw (IO.userError s!"calls.txt: bad line {r}")
  let some [rootPos, rootLen] := shapeLine shape ["header", "root"]
    | throw (IO.userError "shape.txt: expected header root <first word> <count>")
  let some desc := shapeLine shape ["opening_descriptor"]
    | throw (IO.userError "shape.txt: no opening_descriptor line")
  let some first := cursors.head? | throw (IO.userError "cursors.txt is empty")
  let some openStart := cursors.find? (·.name == "opening_start")
    | throw (IO.userError "cursors.txt: no opening_start line")
  let some close := cursors.find? (·.name == "close") | throw (IO.userError "cursors.txt: no close line")
  let (_, st) := build (F := F) {} (headerProg header fun i => (rootPos ≤ i && i < rootPos + rootLen) || free i)
  unless st.cur == first.cur do
    throw (IO.userError s!"header ends at {repr st.cur}, the first run starts at {repr first.cur}")
  unless st.calls == allCalls.take first.ncalls do
    throw (IO.userError "the header's duplex calls are not the native verifier's")
  let mut steps : List (Step F) := [⟨1, "header", 0, st.cur.apos, st.prog, []⟩]
  -- Each step's pinned words, in the order of `steps`, and the constant export coordinates the
  -- runs pass unread.
  let mut pins : List (List (Nat × BitVec 64)) := [st.pins.reverse]
  let mut consts : List (Nat × Bool) := []
  let mut closing : Option (Nat × Nat × TransparentClosing.Closing) := none
  for r in runRows do
    let idx :: fam :: params := r | throw (IO.userError "runs.txt: expected <run index> <family> <parameter>..")
    let some ps := params.mapM parseNat | throw (IO.userError s!"runs.txt: bad parameters for {idx} {fam}")
    let ps := extra fam ps
    -- A run starts at its cursor and absorbs its index first (`SlabVerifier::run`), pinned so that
    -- equal runs share a region; the closing step `end closing ..` runs from the cursor named
    -- `end` to `opening_start`.
    let (selector, start, next, body) ←
      if idx == "end" then
        let some start := cursors.find? (·.name == "end") | throw (IO.userError "cursors.txt: no end line")
        unless fam == "closing" do throw (IO.userError s!"runs.txt: {fam} is not the closing step")
        let some body := TransparentClosing.family (F := F) ps | throw (IO.userError s!"runs.txt: closing rejects {ps}")
        pure (closingSelector, start, openStart, body)
      else
        let some i := parseNat idx | throw (IO.userError s!"runs.txt: bad run index {idx}")
        let some start := cursors[i]? | throw (IO.userError s!"runs.txt: no run {i}")
        let some next := cursors[i + 1]? | throw (IO.userError s!"runs.txt: run {i} has no successor cursor")
        let some family := (families F).lookup fam | throw (IO.userError s!"runs.txt: unknown family {fam}")
        let some body := family ps | throw (IO.userError s!"runs.txt: family {fam} rejects {ps}")
        pure (i + 2, start, next, (do absorbPinned (BitVec.ofNat 64 i); body : VM F Unit))
    let (_, st) := body.run { cur := start.cur, epos := start.epos }
    unless st.cur == next.cur do
      throw (IO.userError s!"{idx} ({fam}) ends at {repr st.cur}, the next step starts at {repr next.cur}")
    unless st.calls == (allCalls.drop start.ncalls).take (next.ncalls - start.ncalls) do
      throw (IO.userError s!"{idx} ({fam}): its duplex calls are not the native verifier's calls {start.ncalls}..{next.ncalls}")
    unless st.epos == next.epos do
      throw (IO.userError s!"{idx} ({fam}) leaves the exports stream at word {st.epos}, the next step's part starts at {next.epos}")
    if idx == "end" then
      -- `closing` exports its claim last: `committedVars` coordinates, then the value.
      let some C := TransparentClosing.parse ps | throw (IO.userError s!"runs.txt: closing rejects {ps}")
      closing := some (st.epos - exportWords F * (C.committedVars + 1), C.committedVars, C)
    steps := steps ++ [⟨selector, start.name, start.cur.apos, next.cur.apos, st.prog, st.marks.reverse⟩]
    pins := pins ++ [st.pins.reverse]
    consts := consts ++ st.consts.reverse
  let some (claimOff, cv, C) := closing | throw (IO.userError "runs.txt: no closing step; the opening needs its claim")
  -- Every constant a run leaves unread in the exports stream is a coordinate of a claim whose
  -- value the closing step checks against that constant (`TransparentClosing.claimPoint`).
  for (off, b) in consts do
    let f := off / exportWords F
    let (k, i) := (f / (C.claimVars + 1), f % (C.claimVars + 1))
    let checked := off % exportWords F == 0 && i < C.claimVars && match C.claims[k]? with
      | some (mask, bits) => mask.testBit i && bits.testBit i == b
      | none => false
    unless checked do
      throw (IO.userError s!"exports word {off}: a run leaves the constant {b} there to the closing step, which does not check it")
  -- A step whose relative program no other step has checks its own pinned words; the pinned
  -- words of steps that share a region are checked by one step of their own.
  let rels := steps.map fun s => relProg s.prog
  let mut shared : List (Nat × BitVec 64) := []
  let mut withPins : List (Step F) := []
  for (s, ps) in steps.zip pins do
    let p := relProg s.prog
    if (rels.filter (· == p)).length == 1 then
      withPins := withPins ++ [{ s with prog := s.prog ++ ps.map fun (o, w) => .word 0 o w }]
    else
      shared := shared ++ ps
      withPins := withPins ++ [s]
  steps := withPins
  if let some lo := (shared.map (·.1)).min? then
    let hi := (shared.map (·.1)).foldl max lo
    steps := steps ++ [⟨pinsSelector, "pins", lo, hi + 1, shared.map fun (o, w) => .word 0 o w, []⟩]
  -- A selector names one step: `arg1 = k` runs exactly the steps with selector `k`, the replay
  -- chain or the opening.
  let sels := steps.map (·.selector) ++ [replaySelector, openingSelector]
  unless sels.eraseDups.length == sels.length do
    throw (IO.userError s!"two steps have one selector among {sels}")
  -- The replay chain covers the transcript up to the opening, which resumes an aligned duplex.
  unless !openStart.cur.squeezing && openStart.cur.pend == 0 do
    throw (IO.userError s!"the opening resumes at {repr openStart.cur}, not an aligned duplex")
  let calls := allCalls.take openStart.ncalls
  unless absorbedWords calls == openStart.cur.apos do
    throw (IO.userError s!"the call table up to the opening absorbs {absorbedWords calls} words, the transcript {openStart.cur.apos}")
  return { steps, allCalls, openStart, close, desc, shared, rootPos, rootLen, claimOff, claimVars := cv }

/-- The steps of a child over `bin320` with the child's opening: its parameters are the descriptor's, and its plan is
the rest of the transcript. -/
def Steps.withOpening (P : Steps bin320) : IO Built := do
  let { steps, allCalls, openStart, close, desc, shared, rootPos, rootLen, claimOff, claimVars := cv } := P
  let calls := P.calls
  let some r := TransparentOpening.openingRow desc
    | throw (IO.userError s!"no plan-table row has the opening descriptor {desc}")
  unless r.bitVars == cv do
    throw (IO.userError s!"the opening is over {r.bitVars} variables, the claim batch's point has {cv}")
  unless rootLen == SemVmTranscript.digestWords r do
    throw (IO.userError s!"shape.txt: a root of {rootLen} words, the opening's digests take {SemVmTranscript.digestWords r}")
  let p := TransparentOpening.openingPlan r
  let laneCalls := p.lanes.map fun l => (l.inLen, l.squeezeIdx.isSome)
  unless laneCalls == allCalls.drop openStart.ncalls do
    throw (IO.userError s!"the opening's {laneCalls.length} duplex calls are not the native verifier's calls {openStart.ncalls}..{allCalls.length}")
  unless p.stream.size == close.cur.apos - openStart.cur.apos && p.nSqueeze == close.cur.sblocks - openStart.cur.sblocks do
    throw (IO.userError s!"the opening absorbs {p.stream.size} words and draws {p.nSqueeze} blocks, the transcript after opening_start {close.cur.apos - openStart.cur.apos} and {close.cur.sblocks - openStart.cur.sblocks}")
  let op : Opening := ⟨TransparentOpening.bindProg (TransparentOpening.bindPairs (drawnWords calls) rootPos claimOff cv
      (TransparentOpening.stateWord r) (TransparentOpening.rootWord r) (TransparentOpening.claimWord r)
      (SemVmTranscript.digestWords r)),
    TransparentOpening.openingBook r desc (4 + nRegions steps), p, r⟩
  return { steps, calls, op, shared, rootPos, claimOff }

/-- Build the child's book from the files of `dir`: the steps over `bin320` and the opening. -/
def build_ (dir : String) (free : Nat → Bool := fun _ => false) (extra : String → List Nat → List Nat := fun _ ps => ps) :
    IO Built := do
  (← buildSteps bin320 dir free extra).withOpening

/-- The checks of `bookChecked` on `B`'s book, and the book with its regions compiled. -/
def Built.checked (B : Built) : IO (SemBook × List CompiledSemRegion) := do
  let { steps, calls, op, .. } := B
  let (r, p) := (op.row, op.plan)
  -- `bookChecked steps calls op`, by `bookCheckedWith_eq`, on the book built once.
  let book := book steps calls op
  let regs := book.regions
  unless bookCheckedWith book regs steps calls op do
    let bad := steps.filter fun s => !(wellFormed 1 s.prog && readsBelow 1 (drawnWords calls) s.prog)
    throw (IO.userError (s!"the book fails bookChecked: steps {bad.map (·.name)} name a stream the region " ++
      s!"does not have or read stream 1 at or past word {drawnWords calls}; {calls.length} calls, " ++
      s!"every block at most 16 words: {calls.all (·.1 ≤ 16)}, binding step well formed: {wellFormed 2 op.bind}, " ++
      s!"port widths agree: {regs.all fun r => decide (SemVmLinks.RegionWF book r)}, " ++
      s!"opening plan in order with the grinding word first: {TransparentOpening.planChecked p}, " ++
      s!"opening coins at the field half's positions: {TransparentOpening.coinsChecked r p}, " ++
      s!"opening proof shape: {TransparentOpening.shapeChecked r p}"))
  return (book, regs)

/-- The plans `panzk-zkvm` lays a child's opening out from. -/
def Built.writePlans (B : Built) (dir : String) : IO Unit := do
  let (r, p) := (B.op.row, B.op.plan)
  IO.FS.writeBinFile s!"{dir}/opening.txplan" (SemVmTranscript.encodeTxPlan p)
  IO.FS.writeBinFile s!"{dir}/opening.qpplan"
    (SemVmQueryPhase.encodeQpPlan p.arena r.powBits .merged true (SemVmQueryPhase.qpStages r p))

def emit (dir : String) : IO Unit := do
  let B ← build_ dir
  let (book, regs) ← B.checked
  IO.FS.writeBinFile s!"{dir}/transparent_runs.sembook" (encodeSemBookWith book regs)
  B.writePlans dir
  let { steps, calls, op, shared, rootPos, claimOff } := B
  let p := op.plan
  let lines := (steps.map fun s =>
      if s.selector == pinsSelector then s!"{s.selector} pins {" ".intercalate (shared.map (toString ·.1))}"
      else s!"{s.selector} {s.name} {s.first} {s.last}") ++
    [s!"{replaySelector} replay 0 {absorbedWords calls}"]
  IO.FS.writeFile s!"{dir}/manifest.txt"
    ("# <selector> <step> <first absorbed word> <one past its last absorbed word>; the step of pinned words: " ++
      s!"{pinsSelector} pins <absorbed word>..\n" ++
      "\n".intercalate lines ++ "\n" ++
      s!"# opening {openingSelector}: the binding step and the opening, {p.lanes.length} duplex calls; " ++
      s!"root at absorbed word {rootPos}, claim at export word {claimOff}\n")
  IO.println (s!"Emitted transparent_runs with {book.srcs.length} regions ({op.book.srcs.length} the opening's); " ++
    s!"its {steps.length} steps share {nRegions steps} regions, {shared.length} words pinned")

end PanZk.Zkvm.TransparentEmit

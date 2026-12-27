-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.AdversarialVault

/-! `closed-world-adversary TOKEN.so MODE ...`: a vault among people who send anything (`ClosedWorld.AdversarialVault`), on the program that Lean writes. `TOKEN.so` is the token program that stakes are held with.

* `answers`: what the program says to each thing that mallory could send in five states, as it is; `answers:N`, what it says without its check `N`.
* `sweep`: each of those with each change to its accounts and its words; `far` puts every account that there is in the place of each, and not mallory's alone. `sweep:N` is on the program without its check `N`.
* `faults`: the sweep on each program of `planted`, in all of which something has to be found; and on a vault that was opened without an end.
* `census:N,N,...`: one row per check. A build failure prints the error and the census continues.
* `PROGRAM.so LIVES TRIES SEED`, where the program may be `lean` or `without:N`: so many lives at random. The same arguments give the same lives.

A build failure in `sweep:N` or `census` exits with 2. It ends with 1 where something is wrong; `faults` where nothing is. -/

open ClosedWorld ClosedWorld.Ends ClosedWorld.Ends.Hostile SolanaLift.Vault

/-- The first life in which something goes wrong, of so many, or what all of them came to. -/
def run (elf token : ByteArray) (t : Vault.Terms) (lives tries seed : Nat) : IO (Option (Nat × String × List String) × Lived) := do
  let w ← match begin_ elf token t with | .ok w => pure w | .error e => return (some (0, e, []), {})
  let mut all : Lived := {}
  for k in List.range ((lives + 7) / 8) do
    let ts := (List.range (min 8 (lives - 8 * k))).map fun i => (8 * k + i, Task.spawn fun _ => lifeOf t w tries (seed + 8 * k + i))
    for (i, x) in ts do
      let r := x.get
      all := { all with steps := all.steps + r.steps, sent := all.sent + r.sent, took := all.took + r.took, names := r.names ++ all.names }
      if let some (e, path) := r.broken then return (some (i, e, path), all)
  return (none, all)

def told (r : Option (Nat × String × List String) × Lived) : IO Unit := do
  match r.1 with
  | some (i, e, path) =>
    IO.println s!"life {i}, after {path.length} moves: {e.take 700}"
    path.forM fun p => IO.println s!"  {p}"
  | none =>
    IO.println s!"{r.2.steps} moves; mallory sent {r.2.sent}, of which {r.2.took} were taken; nobody else has less, the vault has what it owes, and everybody has what is due"
    -- What went through, by its first words.
    let kinds := r.2.names.map fun x => (((x.splitOn ",").headD "").splitOn " ").headD ""
    IO.println s!"taken: {", ".intercalate (kinds.eraseDups.map fun k => s!"{k} {kinds.count k}")}"

/-- What the program says to each thing that mallory could send in some states, sent as it is. An attack that is refused elsewhere than it is meant to be tells nothing. -/
def answers (elf token : ByteArray) : IO Unit := do
  let w ← IO.ofExcept ((begin_ elf token terms).mapError IO.userError)
  for (says, kinds, w) in ← IO.ofExcept ((states terms w).mapError IO.userError) do
    IO.println s!"{says}:"
    for (_, f) in plans terms w 1000 do
      for p in (f ()).filter fun p => kinds.any (p.what.startsWith ·) do
        let said := match p.txs.foldlM Vault.Sent_.go p.c with
          | .error e => e
          | .ok c => match taken terms ⟨w, false⟩ p c with | .ok _ => "taken" | .error e => s!"TAKEN, {e}"
        IO.println s!"  {p.what}: {said}"

/-- Each of those as it is and once more, and then with each of its changes: how many were sent, and what was wrong, at most one of each kind of thing sent. In place of an account comes each of mallory's, or if
`far` each that there is. It ends soon after the first that is wrong. -/
def sweep (elf token : ByteArray) (t : Vault.Terms) (far : Bool) : Except String (Nat × List String) := do
  -- A failure to reach the fixture must never count as finding a planted fault.
  let w ← begin_ elf token t
  let l ← states t w
  let had := hadBy w
  let all := l.flatMap fun (says, kinds, w) => (plans t w 1000).flatMap fun (_, f) => ((f ()).filter fun p => kinds.any (p.what.startsWith ·)).map fun p => (says, w, p)
  let one (says : String) (w : World) (p : Plan) : Option String := (wrongs t had w p).map fun e => s!"{says}; {p.what}: {(e.take 300).toString}"
  let whose (w : World) := if far then strangers w else hers
  -- What is sent of each: as it is, in the first round, and changed in the second.
  let rounds : List (World → Plan → List Plan) := [fun _ p => [p], fun w p => (allOf w (whose w) p).drop 1]
  let mut n := 0
  for some_ in rounds do
    let mut left := all
    while !left.isEmpty do
      let rs := ((left.take 16).map fun (says, w, p) => Task.spawn fun _ =>
        let l := some_ w p
        (l.length, l.findSome? (one says w))).map Task.get
      n := n + (rs.map (·.1)).foldl (· + ·) 0
      let bad := rs.filterMap (·.2)
      if !bad.isEmpty then return (n, bad)
      left := left.drop 16
  -- The sweep above treats all refusals alike. Also check the ordinary call and its repeat.
  let some (_, _, frozen) := l.find? (fun (_, _, v) => isFrozen_ v) | throw "no frozen vault"
  return (n + 2, (← paidOnce frozen).toList)

/-- Checks exercised by the sweep. For 352 we also check which refusal stopped the repeat. -/
def planted : List (Nat × String) := [
  (131, "a quorum signed"), (121, "the roster is the committee's"), (122, "the signatures were the runtime's to check"), (270, "the batch is this vault's"), (275, "an exit is claimed once"),
  (341, "the account is in the settled state"), (352, "a place is paid once"), (553, "the entry is this vault's"), (592, "what a batch took does not go back"), (14, "a vault that lives gives nothing back"), (276, "who paid for a record has it back"), (476, "the proof is of the state after"), (478, "the proof is of the total"), (479, "the proof is of the exits"), (728, "a stake is its owner's to change"), (743, "a stake is its owner's to take out"), (754, "a stake goes where its owner said"), (758, "a stake waits"), (583, "the lease is over")]

/-- The program with one check less, and what is found in it. -/
def swept (n : Nat) (token : ByteArray) : Except String (Nat × List String) :=
  (buildWithout n).bind fun elf => sweep elf token terms false

def main (args : List String) : IO UInt32 := do
  let token :: what :: more := args | IO.eprintln "TOKEN.so answers[:N]|sweep[:N]|far|faults|census:N,N,..., or TOKEN.so PROGRAM.so|lean|without:N LIVES TRIES SEED"; return 2
  let token ← IO.FS.readBinFile token
  let real := IO.ofExcept ((build.map (·.elf)).mapError IO.userError)
  let say (r : Nat × List String) : IO UInt32 := do
    r.2.forM fun b => IO.println b
    IO.println s!"{r.1} transactions, {r.2.length} kinds with something wrong"
    return if r.2.isEmpty then 0 else 1
  if what.startsWith "answers" then
    answers (← match (what.drop 8).toString.toNat? with | some n => IO.ofExcept ((buildWithout n).mapError IO.userError) | none => real) token
    return 0
  if what == "sweep" || what == "far" then
    return ← say (← IO.ofExcept ((sweep (← real) token terms (what == "far")).mapError IO.userError))
  if what.startsWith "sweep:" then
    let n := (what.drop 6).toString.toNat!
    match swept n token with
    | .ok r => return ← say r
    | .error e => IO.eprintln s!"without {n}: {e}"; return 2
  if what == "faults" then
    let mut bad := 0
    -- The last is a vault that was opened with no end, by a program that lets it.
    let endless : Except String (Nat × List String) := do
      let elf ← buildWithout 508
      let w ← begin_ elf token { terms with wind := 0 }
      return (1, (endsWell ⟨w, false⟩ (hadBy w)).toList)
    let all := planted.map (fun (n, says) => (s!"without {n} ({says})", Task.spawn (prio := .dedicated) fun _ => swept n token)) ++ [("a vault without an end", Task.spawn (prio := .dedicated) fun _ => endless)]
    for (says, x) in all do
      match x.get with
      | .error e => bad := bad + 1; IO.eprintln s!"{says}: {e}"
      | .ok (_, e :: _) => IO.println s!"{says}: {(e.take 260).toString}"
      | .ok (_, []) => bad := bad + 1; IO.println s!"{says}: NOTHING FOUND"
    return if bad = 0 then 0 else 1
  if what.startsWith "census:" then
    let mut failed := false
    for n in ((what.drop 7).toString.splitOn ",").filterMap (·.toNat?) do
      let from_ ← IO.monoMsNow
      let r := swept n token
      let ms := (← IO.monoMsNow) - from_
      match r with
      | .error e =>
        failed := true
        let detail := ((e.replace "\t" " ").replace "\n" " ").replace "\r" " "
        IO.println s!"{n}\terror\t{ms}\t{detail}"
      | .ok (_, found) =>
        IO.println s!"{n}\t{if found.isEmpty then "-" else "found"}\t{ms}\t{((found.headD "").take 260).toString}"
      (← IO.getStdout).flush
    return if failed then 2 else 0
  let [lives, tries, seed] := more | return 2
  let (lives, tries, seed) := (lives.toNat!, tries.toNat!, seed.toNat!)
  let elf ← if what == "lean" then real else if what.startsWith "without:" then IO.ofExcept ((buildWithout ((what.drop "without:".length).toString.toNat!)).mapError IO.userError) else IO.FS.readBinFile what
  let r ← run elf token terms lives tries seed
  told r
  return if r.1.isSome then 1 else 0

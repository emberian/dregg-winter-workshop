-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys
import Dreggference.Evm.TxSegs

/-!
# `emit-evm-tx`: one recorded transaction whole, every frame a path template's circuit

`emit-evm-tx <recording dir> <tx index> [<outDir>]` replays the recorded block with Jaune and, for
every frame of the transaction that runs code, computes its shape from its own run, its key
`pathKey` (`PathKey`), the public words and the witness, and checks that the witness satisfies
every row and that the frame's words meet `KeyHyp` (`TxKeys.keyFrame`). For every call a frame's
path makes it compares the call record words the parent computes with the child's
(`TxKeys.recordChecks`). It then computes the transaction's root frame as `CallTree.res` does
(`TxKeys.linkedRes`: each frame's path tree with its children's linked results in place of their
runs) and compares it with Jaune's run of the frame. With `<outDir>`, each frame's circuit, public
words and witness are written as `tx<N>_f<frame>.slbc`, `.pub`, `.wit`.
With `--segs`, every frame is checked instead as a chain of template instances, one per region of the code
the run goes along (`TxSegs`, `Seg.region`), or per basic block with `--basic`.
-/

namespace Dreggference.Evm.TxEmit
open Jaune Recording Sym Census TxKeys
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl

def bytesOf (ws : List (BitVec 64)) : ByteArray := ws.foldl (fun b (x : BitVec 64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

def run (dir : System.FilePath) (tx : Nat) (out : Option String) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let found ← IO.mkRef (none : Option (Array FrameRec))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if t.index == tx then found.set (some acc.frames)
  let some frames ← found.get | do IO.eprintln s!"no transaction {tx}"; return 1
  let mut keys : Std.HashMap Nat KeyRes := {}
  let mut templates : Std.HashSet (Nat × UInt64) := {}
  let mut tot : Sums := {}
  let mut nCode := 0
  let mut nPre := 0
  let mut allOk := true
  IO.println s!"block {r.number} tx {tx}: {frames.size} frames"
  IO.println "frame | depth | code | instructions | gas | shape words | guarded | rds | words | AND | MUL | public | Keccak-f | ordered | KeyHyp | witness"
  for fr in frames do
    if !fr.ranCode then
      let name := (precompileName fr.codeAddress).getD "no code"
      IO.println s!"{fr.frame}\t{fr.depth}\t{addrHex fr.codeAddress} ({name}): settles at entry"
      if (precompileName fr.codeAddress).isSome then nPre := nPre + 1
      continue
    nCode := nCode + 1
    let t0 ← IO.monoMsNow
    let k ← keyFrame feats fr true
    keys := keys.insert fr.frame k
    templates := templates.insert (k.codeHash, hash k.shape)
    let guarded := match k.plan with
      | some p => guardsOf p.tree 0
      | none => 0
    let ok := k.plan.isSome && k.ordered && k.hyp && k.sat == some true
    allOk := allOk && ok
    IO.println s!"{fr.frame}\t{fr.depth}\t{addrHex fr.codeAddress}\t{k.instrs}\t{k.gas}\t\
      {k.shape.words.length}\t{guarded}\t{k.shape.rds.length}\t{k.numWords}\t{k.andRows}\t{k.mulRows}\t\
      {k.pubWords}\t{k.perms}\t{k.ordered}\t{k.hyp}\t\
      {match k.sat with | some true => "satisfies every row" | some false => "FAILS" | none => "-"}\t\
      ({(← IO.monoMsNow) - t0} ms){if k.plan.isNone then " NO PLAN" else ""}{if k.missing.isEmpty then "" else s!" not lowered: {k.missing}"}{if k.failure.isEmpty then "" else " (first failing row: " ++ (k.failure.take 60).replace "\n" " " ++ ")"}"
    tot := tot.add k
    if let some o := out then
      if let some p := k.plan then
        let cc := SlabM.build (lowerPath p.spec)
        let r := (lowerPathH p.spec).run SlabSt.empty
        if let .ok wit := SlabSolve.solve cc r.1.2 (cc.pubIoWords.zip k.pubV) then
          IO.FS.createDirAll o
          let name := s!"{o}/tx{tx}_f{fr.frame}"
          IO.FS.writeBinFile s!"{name}.slbc" (encodeSlabCircuitSlbc cc)
          IO.FS.writeBinFile s!"{name}.pub" (bytesOf k.pubV)
          IO.FS.writeBinFile s!"{name}.wit" (bytesOf wit.toList)
  -- call records, parent to child
  let mut nRec := 0
  for fr in frames do
    let some k := keys[fr.frame]? | continue
    let (n, bad) := recordChecks frames fr k
    nRec := nRec + n
    for b in bad do
      IO.println s!"record mismatch, frame {fr.frame}: {b}"
      allOk := false
  -- every frame linked through its children's records, at its own recorded entry, against Jaune's
  let mut frameBad := 0
  for fr in frames.reverse do
    let some _ := keys[fr.frame]? | continue
    let some c0 := fr.runs[0]? | continue
    let lk := ((linkedRes frames keys fr c0).map resKey).getD "none"
    let rk := resKey (realFrom fr c0)
    if lk != rk then
      frameBad := frameBad + 1
      if frameBad ≤ 8 then
        let alone := (keys[fr.frame]?.bind (·.plan)).map fun p =>
          resKey (p.path.run (frameEnv p.spec c0 (keys[fr.frame]?.map (·.env.obs) |>.getD fun _ => 0)
            (keys[fr.frame]?.map (·.env.rd) |>.getD fun _ => [])) (strip c0.state))
        IO.println s!"frame {fr.frame} (depth {fr.depth}, {(kidsOf frames fr).size} children): linked {lk}; \
          its path with Jaune's children {alone.getD "none"}; Jaune {rk}"
  IO.println s!"frames whose linked result differs from Jaune's run: {frameBad}"
  -- every code frame's meter, from its entry gauge with the gas words of its run, against Jaune's
  let mut gasBad := 0
  let mut gasN := 0
  for fr in frames do
    let some k := keys[fr.frame]? | continue
    gasN := gasN + 1
    if let some why := gasCheck fr k then
      gasBad := gasBad + 1
      allOk := false
      IO.println s!"frame {fr.frame} gas: {why}"
  IO.println s!"frames whose meter differs from Jaune's gas: {gasBad} of {gasN}"
  -- every code frame's accesses (`KeyTree.acc`), replayed on the view of its own entry world
  let mut accBad := 0
  for fr in frames do
    let some _ := keys[fr.frame]? | continue
    let some c0 := fr.runs[0]? | continue
    let (n, why) := accCheck c0 (linkedAcc frames keys fr c0)
    if let some w := why then
      accBad := accBad + 1
      allOk := false
      if accBad ≤ 8 then IO.println s!"frame {fr.frame} accesses ({n}): {w}"
    else if fr.frame == 0 then IO.println s!"root accesses: {n}, replay on the entry view and are consistent"
  IO.println s!"frames whose accesses do not replay: {accBad}"
  -- the root frame linked through every call record, against Jaune's run
  let some top := frames[0]? | return 1
  let some r0 := top.runs[0]? | return 1
  let linked := linkedRes frames keys top r0
  let real := realFrom top r0
  let linkedKey := (linked.map resKey).getD "none"
  let eq := linkedKey == resKey real && linkedKey != "off"
  allOk := allOk && eq
  IO.println s!"linked root: {linkedKey}; Jaune's run: {resKey real}; {if eq then "equal" else "DIFFERENT"}"
  IO.println s!"total: {nCode} code frames, {templates.size} templates, {nPre} precompile calls, \
    {nRec} call records equal parent to child; instructions {tot.instrs}, gas {tot.gas}; \
    words {tot.numWords}, AND rows {tot.andRows}, multiplication rows {tot.mulRows}, \
    public words {tot.pubWords}, Keccak-f {tot.perms}"
  IO.println (if allOk then "every frame's witness satisfies its key, every record matches, the linked root equals Jaune's run"
    else "NOT ALL CHECKS HOLD")
  return if allOk then 0 else 1


/-- Add one to a tally. -/
def bump (m : Std.HashMap String Nat) (s : String) : Std.HashMap String Nat := m.insert s (m.getD s 0 + 1)

/-- `emit-evm-tx --checks <dir>`: for every transaction of the recorded block, every frame that runs
code: its meter from its entry gauge with its run's gas words against Jaune's gas (`gasCheck`), its
accesses replayed on the view of its entry world (`accCheck`), the nodes of its path at which
`Tree.Linked` is `False` by definition (`falseKinds`), the other clauses of `Tree.Linked` that do not
hold along its linked run (`linkedWhy`), the view its accesses replay to against the world Jaune's
run leaves where it finishes (`viewCheck`), and the root's linked result against Jaune's run. A frame
is covered when none of these fails. No witness is solved. One line per transaction that runs code,
then the totals and the tallies by kind and by clause (each frame counted once per kind or clause). -/
def checkBlock (dir : System.FilePath) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let tot ← IO.mkRef ((0, 0, 0, 0, 0, 0) : Nat × Nat × Nat × Nat × Nat × Nat)
  let kinds ← IO.mkRef ({} : Std.HashMap String Nat)
  let clauses ← IO.mkRef ({} : Std.HashMap String Nat)
  let cover ← IO.mkRef ((0, 0, 0, 0, 0) : Nat × Nat × Nat × Nat × Nat)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      let frames := acc.frames
      if !frames.any (·.ranCode) then return
      let t0 ← IO.monoMsNow
      let mut keys : Std.HashMap Nat KeyRes := {}
      for fr in frames do
        if fr.ranCode then
          let s0 ← IO.monoMsNow
          keys := keys.insert fr.frame (← keyFrame feats fr false)
          let s1 ← IO.monoMsNow
          if s1 - s0 > 2000 then IO.eprintln s!"tx {t.index} frame {fr.frame}: key {s1 - s0} ms"
      let mut gasBad := 0
      let mut accBad := 0
      let mut falseN := 0
      let mut clauseN := 0
      let mut viewN := 0
      let mut covered := 0
      let mut why : List String := []
      for fr in frames do
        let some k := keys[fr.frame]? | continue
        let some c0 := fr.runs[0]? | continue
        let s0 ← IO.monoMsNow
        let gw := gasCheck fr k
        if let some w := gw then
          gasBad := gasBad + 1
          why := s!"frame {fr.frame} gas: {w}" :: why
        let s1 ← IO.monoMsNow
        let ev := evalFrame frames keys fr c0
        let aw := (accCheck c0 (ev.map (·.acc))).2
        if let some w := aw then
          accBad := accBad + 1
          why := s!"frame {fr.frame} accesses: {w}" :: why
        let fk := (k.plan.map fun p => falseKinds p.path).getD []
        if !fk.isEmpty then
          falseN := falseN + 1
          kinds.modify fun m => fk.eraseDups.foldl bump m
        let own := ((ev.map (·.why)).getD ["no statement"]).filter fun s => !(fk.contains s)
        if !own.isEmpty then
          clauseN := clauseN + 1
          clauses.modify fun m => own.eraseDups.foldl bump m
          why := s!"frame {fr.frame} links: {own.eraseDups}" :: why
        let vw := ev.bind fun l => viewCheck c0.state l.acc (realFrom fr c0)
        if let some w := vw then
          viewN := viewN + 1
          why := s!"frame {fr.frame} view: {w}" :: why
        if gw.isNone && aw.isNone && fk.isEmpty && own.isEmpty && vw.isNone then covered := covered + 1
        let s2 ← IO.monoMsNow
        if s2 - s0 > 2000 then IO.eprintln s!"tx {t.index} frame {fr.frame}: meter {s1 - s0} ms, accesses {s2 - s1} ms"
      let rootEq := match frames[0]?, (frames[0]?.bind (·.runs[0]?)) with
        | some top, some r0 =>
          let lk := ((linkedRes frames keys top r0).map resKey).getD "none"
          lk == resKey (realFrom top r0) && lk != "off"
        | _, _ => false
      IO.println s!"tx {t.index}: {keys.size} code frames, meter differs {gasBad}, accesses fail {accBad}, \
        Linked False by definition {falseN}, other link clauses fail {clauseN}, view differs {viewN}, \
        covered {covered}, linked root {if rootEq then "equal" else "DIFFERENT"} ({(← IO.monoMsNow) - t0} ms)"
      for w in why.reverse.take 4 do IO.println s!"  {w}"
      (← IO.getStdout).flush
      tot.modify fun (a, b, c, d, e, f) =>
        (a + 1, b + keys.size, c + gasBad, d + accBad, e + (if rootEq then 1 else 0), f)
      cover.modify fun (a, b, c, d, e) =>
        (a + falseN, b + clauseN, c + viewN, d + covered, e + (if covered == keys.size && rootEq then 1 else 0))
  let (ntx, nfr, gb, ab, eq, _) ← tot.get
  let (fN, cN, vN, cov, txCov) ← cover.get
  IO.println s!"block {r.number}: {ntx} transactions that run code, {nfr} code frames; meter differs on {gb}, \
    accesses fail on {ab}; linked root equals Jaune's run on {eq} of {ntx}"
  IO.println s!"block {r.number} links: Linked False by definition on {fN} frames, other link clauses fail on {cN}, \
    replayed view differs from Jaune's on {vN}; frames covered {cov} of {nfr}; transactions whose every frame is \
    covered and whose root equals Jaune's {txCov} of {ntx}"
  for (s, n) in (← kinds.get).toList do IO.println s!"  frames with a {s} node: {n}"
  for (s, n) in (← clauses.get).toList do IO.println s!"  frames failing clause {s}: {n}"
  return if gb == 0 && ab == 0 && eq == ntx then 0 else 1

end Dreggference.Evm.TxEmit

/-- A transaction index, or `all`. -/
def txArg (s : String) : Option Nat := if s == "all" then none else some s.toNat!

/-- The regions' limits from the options `--basic` (basic blocks), `--len <n>`, `--arm <n>`, `--nest <n>`,
`--revert <n>` and `--sides none|entry|all` (`Seg.Limits`), and the other arguments. -/
def limits : List String → Option Dreggference.Evm.Seg.Limits → Option Dreggference.Evm.Seg.Limits × List String
  | "--basic" :: l, _ => (none, (limits l none).2)
  | "--len" :: n :: l, L => limits l (L.map ({ · with len := n.toNat! }))
  | "--arm" :: n :: l, L => limits l (L.map ({ · with arm := n.toNat! }))
  | "--nest" :: n :: l, L => limits l (L.map ({ · with nest := n.toNat! }))
  | "--revert" :: n :: l, L => limits l (L.map ({ · with revert := n.toNat! }))
  | "--sides" :: v :: l, L => limits l (L.map ({ · with sides := if v == "all" then .all else if v == "none" then .none else .entry }))
  | x :: l, L => let (L, l) := limits l L; (L, x :: l)
  | [], L => (L, [])

def main (args : List String) : IO UInt32 := do
  let (L, args) := limits args (some {})
  let segs := fun dir tx solve only out => Dreggference.Evm.TxSegs.run dir (txArg tx) solve only out L
  match args with
  | ["--checks", dir] => Dreggference.Evm.TxEmit.checkBlock dir
  | ["--segs", dir, tx, "--out", o] => segs dir tx true none (some o)
  | ["--segs", dir, tx] => segs dir tx true none none
  | ["--segs-nowit", dir, tx] => segs dir tx false none none
  | ["--segs", dir, tx, fr] => segs dir tx true (some fr.toNat!) none
  | ["--segs-nowit", dir, tx, fr] => segs dir tx false (some fr.toNat!) none
  | [dir, tx] => Dreggference.Evm.TxEmit.run dir tx.toNat! none
  | [dir, tx, out] => Dreggference.Evm.TxEmit.run dir tx.toNat! (some out)
  | _ => IO.eprintln "usage: emit-evm-tx <recording dir> <tx index> [<outDir>] | emit-evm-tx --checks <recording dir> | emit-evm-tx --segs[-nowit] <recording dir> <tx index>|all [<frame> | --out <dir>] [--basic | --len <n> --arm <n> --nest <n> --revert <n> --sides none|entry|all]"; return 2

/-
  ExportLean4.lean — Authentic Lean 4 `lean4export` (0.1.4) exporter over `Lean.Environment`.
  Elaborates a Lean 4 source file via the real Lean 4 frontend + kernel (`Lean.Elab.runFrontend`)
  and exports the exact topological transitive declaration cone of the requested target theorems
  in `lean4export` 0.1.4 text format (`#NS`, `#NI`, `#U0`..`#UP`, `#EV`..`#EM`, `#RR`,
  `#AX`, `#DEF`, `#THM`, `#OPAQUE`, `#QUOT`, `#IND`, `#CTOR`, `#REC`).

  Usage, from panzk/lean (the `zklean-bench-export` executable):
    lake exe zklean-bench-export ../benchmarks/zklean_reproducible/BenchTheorems.lean \
      ../benchmarks/zklean_reproducible/bench_theorems.export \
      ZkLeanBench.one_add_one ZkLeanBench.u64_roundtrip

  A census of library declarations (`censusMain`): the names of a list and an evenly spaced sample of a module tree's theorems,
  with the report of which of them the toolchain has:
    lake exe zklean-bench-export --census ../benchmarks/zklean_reproducible/CensusImports.lean OUT.export REPORT.tsv \
      --names NAMES.txt --sample Init 1000
-/
import Lean

open Lean

namespace Lean4Exporter

structure State where
  env       : Environment
  names     : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert .anonymous 0
  nextName  : Nat := 1
  levels    : Std.HashMap Level Nat := ({} : Std.HashMap Level Nat).insert .zero 0
  nextLevel : Nat := 1
  exprs     : Std.HashMap Expr Nat := {}
  nextExpr  : Nat := 0
  nextRR    : Nat := 0
  visited   : Std.HashSet Name := {}
  inStack   : Std.HashSet Name := {}
  lines     : Array String := #["0.1.4"]
  -- Telemetry
  nInd      : Nat := 0
  nCtor     : Nat := 0
  nRec      : Nat := 0
  nDef      : Nat := 0
  nThm      : Nat := 0
  nAx       : Nat := 0
  nQuot     : Nat := 0
  nOpaque   : Nat := 0
  nLitStr   : Nat := 0
  nBigNat   : Nat := 0
  axioms    : Array Name := #[]

abbrev M := StateT State IO

def emit (s : String) : M Unit :=
  modify fun st => { st with lines := st.lines.push s }

partial def dumpName (n : Name) : M Nat := do
  if let some id := (← get).names[n]? then
    return id
  match n with
  | .anonymous => return 0
  | .str p s =>
    let pid ← dumpName p
    let st ← get
    let id := st.nextName
    set { st with names := st.names.insert n id, nextName := id + 1 }
    emit s!"{id} #NS {pid} {s}"
    return id
  | .num p k =>
    let pid ← dumpName p
    let st ← get
    let id := st.nextName
    set { st with names := st.names.insert n id, nextName := id + 1 }
    emit s!"{id} #NI {pid} {k}"
    return id

partial def dumpLevel (l : Level) : M Nat := do
  if let some id := (← get).levels[l]? then
    return id
  match l with
  | .zero => return 0
  | .succ u =>
    let uid ← dumpLevel u
    let st ← get
    let id := st.nextLevel
    set { st with levels := st.levels.insert l id, nextLevel := id + 1 }
    emit s!"{id} #US {uid}"
    return id
  | .max a b =>
    let aid ← dumpLevel a
    let bid ← dumpLevel b
    let st ← get
    let id := st.nextLevel
    set { st with levels := st.levels.insert l id, nextLevel := id + 1 }
    emit s!"{id} #UM {aid} {bid}"
    return id
  | .imax a b =>
    let aid ← dumpLevel a
    let bid ← dumpLevel b
    let st ← get
    let id := st.nextLevel
    set { st with levels := st.levels.insert l id, nextLevel := id + 1 }
    emit s!"{id} #UIM {aid} {bid}"
    return id
  | .param n =>
    let nid ← dumpName n
    let st ← get
    let id := st.nextLevel
    set { st with levels := st.levels.insert l id, nextLevel := id + 1 }
    emit s!"{id} #UP {nid}"
    return id
  | .mvar _ => throw <| IO.userError s!"unexpected level mvar: {l}"

def biTag : BinderInfo → String
  | .default => "#BD"
  | .implicit => "#BI"
  | .strictImplicit => "#BS"
  | .instImplicit => "#BC"

def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b.toNat / 16) % 16]!
  let lo := digits[b.toNat % 16]!
  String.ofList [hi, lo]

partial def dumpExpr (e : Expr) : M Nat := do
  let e := e.consumeMData
  if let some id := (← get).exprs[e]? then
    return id
  let id ← match e with
    | .bvar i =>
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EV {i}"
      pure id
    | .sort u =>
      let uid ← dumpLevel u
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #ES {uid}"
      pure id
    | .const n us =>
      let nid ← dumpName n
      let uids ← us.mapM dumpLevel
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      let usStr := String.intercalate " " (uids.map toString)
      if usStr.isEmpty then emit s!"{id} #EC {nid}"
      else emit s!"{id} #EC {nid} {usStr}"
      pure id
    | .app f a =>
      let fid ← dumpExpr f
      let aid ← dumpExpr a
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EA {fid} {aid}"
      pure id
    | .lam n ty body bi =>
      let nid ← dumpName n
      let tid ← dumpExpr ty
      let bid ← dumpExpr body
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EL {biTag bi} {nid} {tid} {bid}"
      pure id
    | .forallE n ty body bi =>
      let nid ← dumpName n
      let tid ← dumpExpr ty
      let bid ← dumpExpr body
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EP {biTag bi} {nid} {tid} {bid}"
      pure id
    | .letE n ty val body _ =>
      let nid ← dumpName n
      let tid ← dumpExpr ty
      let vid ← dumpExpr val
      let bid ← dumpExpr body
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EZ {nid} {tid} {vid} {bid}"
      pure id
    | .proj s idx structExpr =>
      let sid ← dumpName s
      let eid ← dumpExpr structExpr
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #EJ {sid} {idx} {eid}"
      pure id
    | .lit (.natVal n) =>
      if n > UInt64.size - 1 then
        modify fun st => { st with nBigNat := st.nBigNat + 1 }
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      emit s!"{id} #ELN {n}"
      pure id
    | .lit (.strVal s) =>
      modify fun st => { st with nLitStr := st.nLitStr + 1 }
      let bs := s.toUTF8.toList.map hexByte
      let st ← get
      let id := st.nextExpr
      set { st with exprs := st.exprs.insert e id, nextExpr := id + 1 }
      if bs.isEmpty then emit s!"{id} #ELS"
      else emit s!"{id} #ELS {String.intercalate " " bs}"
      pure id
    | .mdata _ inner => dumpExpr inner
    | .fvar _ => throw <| IO.userError s!"unexpected fvar in kernel expr"
    | .mvar _ => throw <| IO.userError s!"unexpected mvar in kernel expr"
  return id

def collectConsts (e : Expr) : Array Name :=
  e.getUsedConstants

def joinIds (xs : List Nat) : String :=
  if xs.isEmpty then "" else " " ++ String.intercalate " " (xs.map toString)

def hintStr : ReducibilityHints → String
  | .opaque => "O"
  | .abbrev => "A"
  | .regular h => s!"R {h}"

partial def visitConst (n : Name) : M Unit := do
  let st ← get
  if st.visited.contains n || st.inStack.contains n then return
  let some ci := st.env.find? n | return
  match ci with
  | .ctorInfo cv =>
    visitConst cv.induct
    return
  | .recInfo rv =>
    if let some ind0 := rv.all.head? then
      visitConst ind0
      if (← get).visited.contains n then return
    -- Auxiliary nested-inductive recursors (e.g. `Lean.Syntax.rec_1`) are not `mkRecName ind0`
    -- and must be emitted after their parent inductive block!
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts rv.type do visitConst dep
    for rule in rv.rules do
      for dep in collectConsts rule.rhs do visitConst dep
    let nid ← dumpName rv.name
    let tid ← dumpExpr rv.type
    let allIds ← rv.all.mapM dumpName
    let mut rrIds : List Nat := []
    for rule in rv.rules do
      let cid ← dumpName rule.ctor
      let rhsId ← dumpExpr rule.rhs
      let st' ← get
      let rrid := st'.nextRR
      set { st' with nextRR := rrid + 1 }
      emit s!"{rrid} #RR {cid} {rule.nfields} {rhsId}"
      rrIds := rrIds ++ [rrid]
    let lpIds ← rv.levelParams.mapM dumpName
    let kbit : Nat := if rv.k then 1 else 0
    emit s!"#REC {nid} {tid} {allIds.length}{joinIds allIds} {rv.numParams} {rv.numIndices} {rv.numMotives} {rv.numMinors} {rrIds.length}{joinIds rrIds} {kbit}{joinIds lpIds}"
    modify fun s =>
      { s with
        nRec := s.nRec + 1
        visited := s.visited.insert n
        inStack := s.inStack.erase n }
    return
  | _ => pure ()
  let st ← get
  if st.visited.contains n || st.inStack.contains n then return

  match ci with
  | .inductInfo iv =>
    -- Group entire mutual inductive block (all inductives, constructors, recursors)
    let mut blockNames : Array Name := #[]
    for indName in iv.all do
      blockNames := blockNames.push indName
      if let some (.inductInfo iv') := st.env.find? indName then
        for c in iv'.ctors do blockNames := blockNames.push c
      let rName := mkRecName indName
      if st.env.contains rName then blockNames := blockNames.push rName
    modify fun s =>
      { s with inStack := blockNames.foldl (fun acc x => acc.insert x) s.inStack }

    -- Visit all external dependencies of the block first
    for indName in iv.all do
      if let some (.inductInfo iv') := (← get).env.find? indName then
        for dep in collectConsts iv'.type do
          if !blockNames.contains dep then visitConst dep
        for c in iv'.ctors do
          if let some (.ctorInfo cv) := (← get).env.find? c then
            for dep in collectConsts cv.type do
              if !blockNames.contains dep then visitConst dep
      let rName := mkRecName indName
      if let some (.recInfo rv) := (← get).env.find? rName then
        for dep in collectConsts rv.type do
          if !blockNames.contains dep then visitConst dep
        for rule in rv.rules do
          for dep in collectConsts rule.rhs do
            if !blockNames.contains dep then visitConst dep

    -- Emit all `#IND`
    for indName in iv.all do
      let some (.inductInfo iv') := (← get).env.find? indName | continue
      let nid ← dumpName iv'.name
      let tid ← dumpExpr iv'.type
      let allIds ← iv'.all.mapM dumpName
      let ctorIds ← iv'.ctors.mapM dumpName
      let lpIds ← iv'.levelParams.mapM dumpName
      let b (x : Bool) : Nat := if x then 1 else 0
      emit s!"#IND {nid} {tid} {iv'.numParams} {iv'.numIndices} {allIds.length}{joinIds allIds} {ctorIds.length}{joinIds ctorIds} {b iv'.isRec} {b iv'.isUnsafe} {b iv'.isReflexive} {iv'.numNested}{joinIds lpIds}"
      modify fun s => { s with nInd := s.nInd + 1 }

    -- Emit all `#CTOR`
    for indName in iv.all do
      let some (.inductInfo iv') := (← get).env.find? indName | continue
      for c in iv'.ctors do
        let some (.ctorInfo cv) := (← get).env.find? c | continue
        let nid ← dumpName cv.name
        let tid ← dumpExpr cv.type
        let iid ← dumpName cv.induct
        let lpIds ← cv.levelParams.mapM dumpName
        emit s!"#CTOR {nid} {tid} {iid} {cv.cidx} {cv.numParams} {cv.numFields}{joinIds lpIds}"
        modify fun s => { s with nCtor := s.nCtor + 1 }

    -- Emit all `#REC`
    for indName in iv.all do
      let rName := mkRecName indName
      let some (.recInfo rv) := (← get).env.find? rName | continue
      let nid ← dumpName rv.name
      let tid ← dumpExpr rv.type
      let allIds ← rv.all.mapM dumpName
      let mut rrIds : List Nat := []
      for rule in rv.rules do
        let cid ← dumpName rule.ctor
        let rhsId ← dumpExpr rule.rhs
        let st' ← get
        let rrid := st'.nextRR
        set { st' with nextRR := rrid + 1 }
        emit s!"{rrid} #RR {cid} {rule.nfields} {rhsId}"
        rrIds := rrIds ++ [rrid]
      let lpIds ← rv.levelParams.mapM dumpName
      let kbit : Nat := if rv.k then 1 else 0
      emit s!"#REC {nid} {tid} {allIds.length}{joinIds allIds} {rv.numParams} {rv.numIndices} {rv.numMotives} {rv.numMinors} {rrIds.length}{joinIds rrIds} {kbit}{joinIds lpIds}"
      modify fun s => { s with nRec := s.nRec + 1 }

    modify fun s =>
      { s with
        visited := blockNames.foldl (fun acc x => acc.insert x) s.visited
        inStack := blockNames.foldl (fun acc x => acc.erase x) s.inStack }

  | .axiomInfo av =>
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts av.type do visitConst dep
    let nid ← dumpName av.name
    let tid ← dumpExpr av.type
    let lpIds ← av.levelParams.mapM dumpName
    emit s!"#AX {nid} {tid}{joinIds lpIds}"
    modify fun s =>
      { s with
        nAx := s.nAx + 1
        axioms := s.axioms.push av.name
        visited := s.visited.insert n
        inStack := s.inStack.erase n }

  | .defnInfo dv =>
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts dv.type do visitConst dep
    for dep in collectConsts dv.value do visitConst dep
    let nid ← dumpName dv.name
    let tid ← dumpExpr dv.type
    let vid ← dumpExpr dv.value
    let lpIds ← dv.levelParams.mapM dumpName
    emit s!"#DEF {nid} {tid} {vid} {hintStr dv.hints}{joinIds lpIds}"
    modify fun s =>
      { s with
        nDef := s.nDef + 1
        visited := s.visited.insert n
        inStack := s.inStack.erase n }

  | .thmInfo tv =>
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts tv.type do visitConst dep
    for dep in collectConsts tv.value do visitConst dep
    let nid ← dumpName tv.name
    let tid ← dumpExpr tv.type
    let vid ← dumpExpr tv.value
    let lpIds ← tv.levelParams.mapM dumpName
    emit s!"#THM {nid} {tid} {vid}{joinIds lpIds}"
    modify fun s =>
      { s with
        nThm := s.nThm + 1
        visited := s.visited.insert n
        inStack := s.inStack.erase n }

  | .opaqueInfo ov =>
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts ov.type do visitConst dep
    for dep in collectConsts ov.value do visitConst dep
    let nid ← dumpName ov.name
    let tid ← dumpExpr ov.type
    let vid ← dumpExpr ov.value
    let lpIds ← ov.levelParams.mapM dumpName
    emit s!"#OPAQUE {nid} {tid} {vid}{joinIds lpIds}"
    modify fun s =>
      { s with
        nOpaque := s.nOpaque + 1
        visited := s.visited.insert n
        inStack := s.inStack.erase n }

  | .quotInfo qv =>
    modify fun s => { s with inStack := s.inStack.insert n }
    for dep in collectConsts qv.type do visitConst dep
    let nid ← dumpName qv.name
    let tid ← dumpExpr qv.type
    let lpIds ← qv.levelParams.mapM dumpName
    emit s!"#QUOT {nid} {tid}{joinIds lpIds}"
    modify fun s =>
      { s with
        nQuot := s.nQuot + 1
        visited := s.visited.insert n
        inStack := s.inStack.erase n }

  | .ctorInfo _ | .recInfo _ => pure ()

end Lean4Exporter

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => Name.mkStr acc seg) Name.anonymous

/-- A name as a census list writes it: a component of digits is a numeral, as in `_private.Init.Data.Nat.Basic.0.Nat.foo`. -/
def parseCensusName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg =>
    if !seg.isEmpty && seg.all Char.isDigit then Name.mkNum acc seg.toNat! else Name.mkStr acc seg) Name.anonymous

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

/-- The module that declares `n`, or `""` for a declaration of the elaborated file itself. -/
def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString (env.header.moduleNames[i.toNat]!)
  | none => ""

/-- Every theorem declared in a module `pre` or `pre.*`, in the order of `Name.lt` on the printed names. -/
def theoremsOf (env : Environment) (pre : String) : Array Name :=
  let all := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      let m := moduleOf env n
      if m == pre || m.startsWith (pre ++ ".") then acc.push n else acc
    | _ => acc
  all.qsort fun a b => toString a < toString b

/-- `k` of `xs`, evenly spaced: the element in the middle of each of `k` equal stretches. -/
def evenly (xs : Array Name) (k : Nat) : Array Name :=
  if k == 0 || xs.size ≤ k then xs else
    (Array.range k).map fun i => xs[((2 * i + 1) * xs.size) / (2 * k)]!

partial def collectAmbient (env : Environment) (isLocal : Name → Bool)
    (seen : Std.HashSet Name) (work : List Name) (acc : Array Name) : Array Name :=
  match work with
  | [] => acc
  | n :: rest =>
    if seen.contains n then collectAmbient env isLocal seen rest acc
    else
      let seen := seen.insert n
      match env.find? n with
      | none => collectAmbient env isLocal seen rest acc
      | some ci =>
        if !isLocal n then
          collectAmbient env isLocal seen rest (acc.push n)
        else
          let deps : List Name := match ci with
            | .thmInfo tv => (tv.type.getUsedConstants ++ tv.value.getUsedConstants).toList
            | .defnInfo dv => (dv.type.getUsedConstants ++ dv.value.getUsedConstants).toList
            | .axiomInfo av => av.type.getUsedConstants.toList
            | .opaqueInfo ov => (ov.type.getUsedConstants ++ ov.value.getUsedConstants).toList
            | _ => []
          collectAmbient env isLocal seen (deps ++ rest) acc

/-- `--census SRC OUT.export REPORT.tsv [--names FILE] [--sample PREFIX N]`: the declarations named in `FILE` (one a line) and `N`
theorems spaced evenly over those of the modules `PREFIX`, `PREFIX.*`, with everything they use, as one export. The report has one
line for each requested name: where it came from, whether the environment has it, its kind, how many universe parameters it has
and its module. A name the environment lacks is reported and left out; nothing else is. -/
unsafe def censusMain (srcPath outPath reportPath : String) (opts : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile srcPath
  let some env ← Elab.runFrontend input {} srcPath `CensusImports
    | do
      IO.eprintln s!"error: Lean frontend failed on {srcPath}"
      return 1
  let rec requested (opts : List String) (acc : Array (String × Name)) : IO (Array (String × Name)) := do
    match opts with
    | "--names" :: file :: rest =>
      let ls := (← IO.FS.lines file).filter (!·.trimAscii.isEmpty)
      requested rest (acc ++ ls.map fun l => ("names", parseCensusName l.trimAscii.toString))
    | "--sample" :: pre :: n :: rest =>
      let all := theoremsOf env pre
      let pick := evenly all n.toNat!
      IO.println s!"sample: {pick.size} of the {all.size} theorems of {pre}"
      requested rest (acc ++ pick.map fun x => (s!"sample:{pre}", x))
    | [] => pure acc
    | o :: _ => throw <| IO.userError s!"unknown census option {o}"
  let reqs ← requested opts #[]
  let mut report : Array String := #["name\tsource\tstatus\tkind\tlparams\tmodule"]
  let mut targets : Array Name := #[]
  for (src, n) in reqs do
    match env.find? n with
    | some ci =>
      report := report.push s!"{n}\t{src}\tpresent\t{kindOf ci}\t{ci.levelParams.length}\t{moduleOf env n}"
      targets := targets.push n
    | none => report := report.push s!"{n}\t{src}\tabsent\t\t\t"
  IO.FS.writeFile reportPath (String.intercalate "\n" report.toList ++ "\n")
  let initSt : Lean4Exporter.State := { env }
  let (_, finalSt) ← (do for tn in targets do Lean4Exporter.visitConst tn).run initSt
  let content := String.intercalate "\n" finalSt.lines.toList ++ "\n"
  IO.FS.writeFile outPath content
  let total := finalSt.nInd + finalSt.nCtor + finalSt.nRec + finalSt.nDef +
               finalSt.nThm + finalSt.nAx + finalSt.nQuot + finalSt.nOpaque
  IO.println s!"Requested {reqs.size} names, {targets.size} present. Exported {total} declarations to {outPath} ({content.utf8ByteSize} bytes):"
  IO.println s!"  #IND={finalSt.nInd} #CTOR={finalSt.nCtor} #REC={finalSt.nRec} #DEF={finalSt.nDef} #THM={finalSt.nThm} #AX={finalSt.nAx} #QUOT={finalSt.nQuot} #OPAQUE={finalSt.nOpaque}"
  IO.println s!"  axioms={finalSt.axioms.toList} | str_lits={finalSt.nLitStr} big_nats(>u64::MAX)={finalSt.nBigNat}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "--census" :: srcPath :: outPath :: reportPath :: opts => censusMain srcPath outPath reportPath opts
  | srcPath :: outPath :: targets =>
    if targets.isEmpty then
      IO.eprintln "usage: zklean-bench-export <Bench.lean> <out.export> <Target1> [Target2 ...]"
      return 2
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let input ← IO.FS.readFile srcPath
    let some env ← Elab.runFrontend input {} srcPath `BenchTheorems
      | do
        IO.eprintln s!"error: Lean frontend failed on {srcPath}"
        return 1
    let targetNames := targets.map parseName
    for tn in targetNames do
      if !env.contains tn then
        IO.eprintln s!"error: target constant '{tn}' not found in elaborated environment"
        return 1
    -- Pass 1: emit the entire ambient `Init`/stdlib transitive cone before any local benchmark
    -- declaration, so `stop_before` cleanly separates ambient `Init` (`EnvRoot`) from benchmark targets.
    let targetRoots : List Name :=
      targetNames.filterMap fun n => match n.getRoot with | .anonymous => none | r => some r
    let isLocal (n : Name) : Bool :=
      targetNames.contains n || targetRoots.contains n.getRoot
    let ambientRoots := collectAmbient env isLocal {} targetNames #[]
    let initSt : Lean4Exporter.State := { env }
    let (_, finalSt) ← (do
      for an in ambientRoots do
        Lean4Exporter.visitConst an
      for tn in targetNames do
        Lean4Exporter.visitConst tn
    ).run initSt
    let content := String.intercalate "\n" finalSt.lines.toList ++ "\n"
    IO.FS.writeFile outPath content
    let total := finalSt.nInd + finalSt.nCtor + finalSt.nRec + finalSt.nDef +
                 finalSt.nThm + finalSt.nAx + finalSt.nQuot + finalSt.nOpaque
    IO.println s!"Exported {total} declarations to {outPath} ({content.utf8ByteSize} bytes):"
    IO.println s!"  #IND={finalSt.nInd} #CTOR={finalSt.nCtor} #REC={finalSt.nRec} #DEF={finalSt.nDef} #THM={finalSt.nThm} #AX={finalSt.nAx} #QUOT={finalSt.nQuot} #OPAQUE={finalSt.nOpaque}"
    IO.println s!"  names={finalSt.nextName} levels={finalSt.nextLevel} exprs={finalSt.nextExpr} rec_rules={finalSt.nextRR}"
    IO.println s!"  axioms={finalSt.axioms.toList} | str_lits={finalSt.nLitStr} big_nats(>u64::MAX)={finalSt.nBigNat}"
    return 0
  | _ =>
    IO.eprintln "usage: zklean-bench-export <Bench.lean> <out.export> <Target1> [Target2 ...]"
    return 2

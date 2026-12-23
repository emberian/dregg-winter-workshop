import PanZk.OpenTheory.Check
import PanZk.OpenTheory.Link
import PanZk.HolMeta.LinkCheck
import PanZk.HolMeta.BoolDefsTrue
import PanZk.HolMeta.LinkFastBase
import PanZk.HolMeta.LinkFastSem
import PanZk.HolMeta.PanSemPort
import PanZk.HolMeta.PanSemArticleBridge
import PanZk.OpenTheory.Stream

open PanZk.OpenTheory

/-- A type, with each operator marked undefined (`?`) or defined (`!`). -/
partial def ppTyP : HolType → String
  | .mk _ (.var v) => v
  | .mk _ (.op n p args) =>
    let mark := match p with | .undef => "?" | .def _ _ => "!"
    if args.isEmpty then n.pp ++ mark
    else "(" ++ n.pp ++ mark ++ " " ++ " ".intercalate (args.map ppTyP) ++ ")"

/-- For a refused link, the first few leaf constants of an export that are
not at an instance of the definition list's type for their name, with the
article. Untrusted diagnostics. -/
def instOffenders (paths : List String) (rs : List Report)
    (order : List (List PanZk.HolMeta.XThm) → List OTName) : List String := Id.run do
  match PanZk.HolMeta.xReports rs PanZk.HolMeta.initXS with
  | .error _ _ => return []
  | .ok ls _ =>
    let lm := PanZk.HolMeta.lmapOf (PanZk.HolMeta.defListX ls (order ls))
    let mut out : Array String := #[]
    let mut seen : Std.HashSet String := {}
    for (path, l) in paths.zip ls do
      for y in l do
        for t in y.c.e :: y.hs.map (·.e) do
          let mut stack := [t]
          let mut vis : Std.HashSet Nat := {}
          while !stack.isEmpty && out.size < 8 do
            match stack with
            | [] => pure ()
            | u :: rest =>
              stack := rest
              if !vis.contains u.id then
                vis := vis.insert u.id
                match u.kind with
                | .const n _ ty =>
                  match lm.get? n with
                  | some T =>
                    if (PanZk.HolMeta.tyMatchG T.typeOf ty []).isNone && !seen.contains n.pp then
                      seen := seen.insert n.pp
                      out := out.push s!"{path}: {n.pp} at {ppTyP ty}, defined at {ppTyP T.typeOf}"
                  | none => pure ()
                | .app f a _ => stack := f :: a :: stack
                | .abs _ x _ => stack := x :: stack
                | _ => pure ()
    return out.toList

/-- The defined names among a term's leaf constants, each node visited once. -/
partial def leafNamesInto (dm : Std.HashMap OTName Term) (t : Term)
    (st : Std.HashSet Nat × Std.HashSet OTName) : Std.HashSet Nat × Std.HashSet OTName :=
  if st.1.contains t.id then st else
  let st := (st.1.insert t.id, st.2)
  match t.kind with
  | .const n _ _ => if dm.contains n then (st.1, st.2.insert n) else st
  | .app f a _ => leafNamesInto dm a (leafNamesInto dm f st)
  | .abs _ x _ => leafNamesInto dm x st
  | _ => st

/-- An order of the defined names, latest definition first, so that each
right-hand side mentions only names further down: names in dependency
order, reversed. Untrusted: `linkFast` checks it. Names on a cycle are
put first, where the check refuses them. -/
def orderOf (ls : List (List PanZk.HolMeta.XThm)) : List OTName := Id.run do
  let dm := PanZk.HolMeta.defMapOf ls
  let mut deps : Std.HashMap OTName (List OTName) := {}
  let mut users : Std.HashMap OTName (List OTName) := {}
  let mut indeg : Std.HashMap OTName Nat := {}
  for (n, T) in dm.toList do
    let ds := ((leafNamesInto dm T ({}, {})).2.erase n).toList
    deps := deps.insert n ds
    indeg := indeg.insert n ds.length
    for m in ds do
      users := users.insert m (n :: users.getD m [])
  let mut queue := (dm.toList.map Prod.fst).filter fun n => indeg.getD n 0 == 0
  let mut emitted : Array OTName := #[]
  let mut done : Std.HashSet OTName := {}
  while !queue.isEmpty do
    match queue with
    | [] => pure ()
    | n :: rest =>
      queue := rest
      emitted := emitted.push n
      done := done.insert n
      for u in users.getD n [] do
        let d := indeg.getD u 0 - 1
        indeg := indeg.insert u d
        if d == 0 then queue := u :: queue
  let cyclic := (dm.toList.map Prod.fst).filter fun n => !done.contains n
  return cyclic ++ emitted.toList.reverse

/-- Collect all dependency `DefKey`s referenced by a type (each type id visited once). -/
partial def tyDepsInto (typeOwner : Std.HashMap OTName PanZk.HolMeta.DefKey) (ty : HolType)
    (st : Std.HashSet Nat × Std.HashSet PanZk.HolMeta.DefKey) :
    Std.HashSet Nat × Std.HashSet PanZk.HolMeta.DefKey :=
  if st.1.contains ty.id then st else
  let st := (st.1.insert ty.id, st.2)
  match ty.kind with
  | .var _ => st
  | .op n _ args =>
    let st := match typeOwner.get? n with
      | some k => (st.1, st.2.insert k)
      | none => st
    args.foldl (fun acc a => tyDepsInto typeOwner a acc) st

/-- Collect all dependency `DefKey`s (constants, abs/rep constants, and type operators) referenced by
a term, visiting each term id and type id at most once. -/
partial def tmDepsInto
    (constOwner typeOwner : Std.HashMap OTName PanZk.HolMeta.DefKey) (t : Term)
    (st : Std.HashSet Nat × Std.HashSet Nat × Std.HashSet PanZk.HolMeta.DefKey) :
    Std.HashSet Nat × Std.HashSet Nat × Std.HashSet PanZk.HolMeta.DefKey :=
  if st.1.contains t.id then st else
  let st := (st.1.insert t.id, st.2.1, st.2.2)
  match t.kind with
  | .const n _ ty =>
    let (vT, deps) := tyDepsInto typeOwner ty (st.2.1, st.2.2)
    let deps := match constOwner.get? n with
      | some k => deps.insert k
      | none => deps
    (st.1, vT, deps)
  | .fvar _ ty | .bvar _ ty =>
    let (vT, deps) := tyDepsInto typeOwner ty (st.2.1, st.2.2)
    (st.1, vT, deps)
  | .app f a ty =>
    let st := tmDepsInto constOwner typeOwner f st
    let st := tmDepsInto constOwner typeOwner a st
    let (vT, deps) := tyDepsInto typeOwner ty (st.2.1, st.2.2)
    (st.1, vT, deps)
  | .abs b x ty =>
    let (vT, deps) := tyDepsInto typeOwner b (st.2.1, st.2.2)
    let (vT, deps) := tyDepsInto typeOwner ty (vT, deps)
    tmDepsInto constOwner typeOwner x (st.1, vT, deps)

/-- Unified topological order (latest definition first) over all `cdef` and `tdef` definitions
recorded in the transferred exports. Untrusted: `linkFastSem` verifies the resulting DAG. -/
def orderOfSem (ls : List (List PanZk.HolMeta.XFThm)) : List PanZk.HolMeta.DefKey := Id.run do
  let dm := PanZk.HolMeta.defXMapOf ls
  let mut constOwner : Std.HashMap OTName PanZk.HolMeta.DefKey := {}
  let mut typeOwner : Std.HashMap OTName PanZk.HolMeta.DefKey := {}
  for (k, entry) in dm.toList do
    match entry with
    | .cdef c _ => constOwner := constOwner.insert c k
    | .tdef tn a r _ _ =>
      typeOwner := typeOwner.insert tn k
      constOwner := (constOwner.insert a k).insert r k
  let mut users : Std.HashMap PanZk.HolMeta.DefKey (List PanZk.HolMeta.DefKey) := {}
  let mut indeg : Std.HashMap PanZk.HolMeta.DefKey Nat := {}
  for (k, entry) in dm.toList do
    let root := match entry with | .cdef _ rhs => rhs | .tdef _ _ _ _ pred => pred
    let (_, _, depSet) := tmDepsInto constOwner typeOwner root ({}, {}, {})
    let ds := (depSet.erase k).toList
    indeg := indeg.insert k ds.length
    for m in ds do
      users := users.insert m (k :: users.getD m [])
  let mut queue := (dm.toList.map Prod.fst).filter fun k => indeg.getD k 0 == 0
  let mut emitted : Array PanZk.HolMeta.DefKey := #[]
  let mut done : Std.HashSet PanZk.HolMeta.DefKey := {}
  while !queue.isEmpty do
    match queue with
    | [] => pure ()
    | k :: rest =>
      queue := rest
      emitted := emitted.push k
      done := done.insert k
      for u in users.getD k [] do
        let d := indeg.getD u 0 - 1
        indeg := indeg.insert u d
        if d == 0 then queue := u :: queue
  let cyclic := (dm.toList.map Prod.fst).filter fun k => !done.contains k
  return cyclic ++ emitted.toList.reverse

def nameLean (n : OTName) : String :=
  "⟨[" ++ ", ".intercalate (n.comps.map fun c =>
    "\"" ++ (c.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\"") ++ "]⟩"

mutual
/-- A type as Lean source over the abbreviations of `PanZk.HolMeta.BaseTerms`;
`none` for a defined type operator, which the base does not cover. -/
partial def tyLean : HolType → Option String
  | .mk _ (.var v) => some s!"(tv \"{v}\")"
  | .mk _ (.op n .undef args) => do
    if n.comps = ["bool"] && args.isEmpty then return "bo"
    if n.comps = ["->"] then
      match args with
      | [a, b] => return s!"(ar {← tyLean a} {← tyLean b})"
      | _ => none
    none
  | .mk _ (.op _ (.def _ _) _) => none
partial def tmLean : Term → Option String
  | .mk _ (.const n .undef ty) => do return s!"(cn {nameLean n} {← tyLean ty})"
  | .mk _ (.const _ _ _) => none
  | .mk _ (.fvar n ty) => do return s!"(fv {nameLean n} {← tyLean ty})"
  | .mk _ (.bvar i ty) => do return s!"(bv {i} {← tyLean ty})"
  | .mk _ (.app f a ty) => do return s!"(ap {← tmLean f} {← tmLean a} {← tyLean ty})"
  | .mk _ (.abs b x ty) => do return s!"(lm {← tyLean b} {← tmLean x} {← tyLean ty})"
end

/-- An exported theorem printed without depth cut-off. -/
def ppThmDeep (th : Thm) : String :=
  let hs := th.hyps.map (ppTerm 100000 [])
  let c := ppTerm 100000 [] th.concl
  if hs.isEmpty then "|- " ++ c else ", ".intercalate hs ++ " |- " ++ c

/-- Replay OpenTheory articles and print the theorems they export (the
first eight, or all of them in full with `--exports`). With
`--link`, also link them in the order given (see `PanZk.OpenTheory.Link`)
and list every axiom no earlier article exports. The verified check `PanZk.HolMeta.linkFastSem` also runs and
prints its own count of open axioms (`VLINK`); `linkFastSem_residual_sound` is
about the axioms left after the standard base's are discharged (`RESIDUAL`), and
`BASE` says whether `linkFastSem_bool` applies.
Exit status: 0 when everything checks (and, with `--link`, the verified
check succeeds and every open axiom is one of `bool_defs`' axioms, so
`linkFastSem_bool` applies), 1 on a checker failure, a name-linker failure or
a refusal by the verified check, 2 on bad usage, 3 when the verified check
succeeds but some open axiom is not the base's. -/
def main (args : List String) : IO UInt32 := do
  let link := args.contains "--link"
  let checkPort := args.contains "--check-port"
  let showResidual := args.contains "--residual"
  let files := args.filter (fun a => a != "--link" && a != "--open" && a != "--lean-axioms" &&
    a != "--exports" && a != "--check-port" && a != "--residual")
  let whole := args.contains "--whole"
  let files := files.filter (· != "--whole")
  if files.isEmpty then
    IO.eprintln "usage: panzk-art [--link] [--whole] [--check-port] [--open] [--residual] FILE..."
    return 2
  let mut failed := false
  let mut portMatched := false
  let mut reports : Array (String × Report) := #[]
  for path in files do
    -- by default one line at a time (checkFile, equal to checkText by
    -- checkLines_ok); --whole reads the text first, for comparison
    let res ← if whole then do
        let text ← IO.FS.readFile path
        pure (checkText text)
      else checkFile {} path
    match res with
    | .error e =>
      failed := true
      IO.eprintln s!"FAIL {path}: {e}"
    | .ok r =>
      IO.println s!"OK {path} version={r.version} cmds={r.commands} exports={r.exports.length} stack={r.stackSize} terms={r.termCount} types={r.typeCount} cdefsOnly={PanZk.HolMeta.cdefsOnlyB r}"
      if checkPort then
        let matching := (r.exports.zipIdx).filter fun (th, _) =>
          PanZk.HolMeta.PanSemArticleBridge.checkPanSemEvaluateExact th
        if !matching.isEmpty then
          portMatched := true
          let idxs := ", ".intercalate (matching.map fun (_, i) => toString i)
          IO.println s!"PORT_CHECK OK {path}: export [{idxs}] matches 18 exact noShMem clauses + 2 head-checked ShMem clauses of HOL4.panSem.evaluate (PanSemArticleBridge.checkPanSemEvaluateExact)"
        else if !link then
          let headMatch := (r.exports.zipIdx).filter fun (th, _) =>
            PanZk.HolMeta.checkPanSemEvaluateExport th
          for (th, i) in headMatch do
            let bad := PanZk.HolMeta.PanSemArticleBridge.diagnosePanSemEvaluateExact th
            IO.eprintln s!"PORT_CHECK DIAG {path} export [{i}]: failed clauses = {bad}"
          IO.eprintln s!"PORT_CHECK FAIL {path}: no export matched exact AST+types of HOL4.panSem.evaluate"
          failed := true
      if link then
        reports := reports.push (path, r)
      else
        let n := if args.contains "--exports" then r.exports.length else min 8 r.exports.length
        for i in List.range n do
          match r.exports[i]? with
          | some th =>
            if args.contains "--exports" then
              IO.println s!"  [{i}] {ppThmDeep th}"
            else IO.println s!"  [{i}] {ppThm th}"
          | none => pure ()
        if r.exports.length > 8 then
          IO.println s!"  … {r.exports.length - 8} more"
  if checkPort && link && !portMatched then
    IO.eprintln "PORT_CHECK FAIL: no linked article matched all 20 HOL4.panSem.evaluate clauses"
    failed := true
  if link then
    if failed then
      IO.eprintln "LINK not attempted: an article or port check failed"
      return 1
    let mut nameFail := false
    match Link.linkReports reports.toList with
    | .error e =>
      IO.eprintln s!"LINK FAIL {e}"
      nameFail := true
    | .ok ls =>
      let mut total := 0
      for a in ls do
        IO.println s!"LINK {a.name} exports={a.exports} axioms={a.axioms} resolved={a.resolved} open={a.open_.length}"
        total := total + a.open_.length
        for ax in a.open_ do
          let th : Thm := { hyps := ax.hyps, concl := ax.concl, axioms := [], defs := [] }
          IO.println s!"  open: {if args.contains "--exports" then ppThmDeep th else ppThm th}"
      IO.println s!"LINK total open axioms: {total}"
    do
      let rs := reports.toList.map Prod.snd
      match PanZk.HolMeta.linkFastSem rs orderOfSem with
      | .ok (Dx, _, u) =>
        -- distinct open axioms, compared by the ids of their forgotten sequents
        let mut seenK : Std.HashSet (List Nat × Nat) := {}
        let mut distinct : Array PanZk.HolMeta.XFAx := #[]
        for a in u do
          let k := (a.hs.map (·.id), a.c.id)
          if !seenK.contains k then
            seenK := seenK.insert k
            distinct := distinct.push a
        let resU := PanZk.HolMeta.residualOpenF Dx u
        let mut seenR : Std.HashSet (List Nat × Nat) := {}
        let mut distinctRes : Array PanZk.HolMeta.XFAx := #[]
        for a in resU do
          let k := (a.hs.map (·.id), a.c.id)
          if !seenR.contains k then
            seenR := seenR.insert k
            distinctRes := distinctRes.push a
        let nCdefs := (Dx.filter fun d => match d with | .cdef .. => true | _ => false).length
        let nTdefs := Dx.length - nCdefs
        IO.println s!"VLINK verified: definitions={Dx.length} (cdefs={nCdefs} tdefs={nTdefs}) open={u.length} distinct={distinct.size}"
        IO.println s!"RESIDUAL stdBaseDischarged={u.length - resU.length} residual={resU.length} distinctResidual={distinctRes.size} (linkFastSem_residual_sound)"
        let base := PanZk.HolMeta.baseOpenSemF Dx u
        if base then
          IO.println "BASE every open axiom is one of bool_defs' axioms: linkFastSem_bool applies, so every export's sequent holds in linkModel D V for every StdBase valuation V, assuming only these checks and that each file's lines were read as String.splitOn cuts its text (checkFile's reading is not verified; --whole reads the text whole for checkText)"
        else
          let off := u.filter fun a => !(a.hs.isEmpty &&
            PanZk.HolMeta.BoolDefs.axioms.any fun b => PanZk.HolMeta.tmEqE a.c b)
          IO.println s!"BASE does not apply: {off.length} open axioms are not among bool_defs' axioms"
        if args.contains "--lean-axioms" then
          let mut out : Array String := #[]
          for a in distinct do
            if !a.hs.isEmpty then
              IO.eprintln "an open axiom has hypotheses; the base covers only theorems"
              return 1
            match tmLean a.c with
            | some src => out := out.push src
            | none =>
              IO.eprintln s!"an open axiom is outside the base fragment: {ppThm { hyps := [], concl := a.ax.concl, axioms := [], defs := [] }}"
              return 1
          for (src, i) in out.toList.zipIdx do
            IO.println s!"def ax{i} : Term :=\n  {src}\n"
          IO.println ("def axioms : List Term :=\n  [" ++
            ", ".intercalate ((List.range out.size).map fun i => s!"ax{i}") ++ "]")
        if args.contains "--open" then
          let deep := args.contains "--exports"
          for a in distinct do
            let th : Thm := { hyps := a.ax.hyps, concl := a.ax.concl, axioms := [], defs := [] }
            IO.println s!"  vopen: {if deep then ppThmDeep th else ppThm th}"
        if showResidual then
          let deep := args.contains "--exports"
          for a in distinctRes do
            let th : Thm := { hyps := a.ax.hyps, concl := a.ax.concl, axioms := [], defs := [] }
            IO.println s!"  vresidual: {if deep then ppThmDeep th else ppThm th}"
        if nameFail then return 1
        -- 0: linkFastSem_bool applies; 3: verified, but some open axioms are not the base's
        return if base then 0 else 3
      | .error e =>
        IO.println s!"VLINK rejected: {e}"
        return 1
  return if failed then 1 else 0

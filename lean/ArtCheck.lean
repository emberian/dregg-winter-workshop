import PanZk.OpenTheory.Check
import PanZk.OpenTheory.Link
import PanZk.HolMeta.LinkCheck
import PanZk.HolMeta.BoolDefsTrue
import PanZk.HolMeta.LinkFastBase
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
and list every axiom no earlier article exports. The verified check `PanZk.HolMeta.linkFast` also runs and
prints its own count of open axioms (`VLINK`); `linkFast_sound` makes that
count the one `linked_validated` is about, and `BASE` says whether
`linkFast_bool` (so `linked_bool`) applies.
Exit status: 0 when everything checks (and, with `--link`, the verified
check succeeds and every open axiom is one of `bool_defs`' axioms, so
`linked_bool` applies), 1 on a checker failure, a name-linker failure or
a refusal by the verified check, 2 on bad usage, 3 when the verified check
succeeds but some open axiom is not the base's. -/
def main (args : List String) : IO UInt32 := do
  let link := args.contains "--link"
  let files := args.filter (fun a => a != "--link" && a != "--open" && a != "--lean-axioms" &&
    a != "--exports")
  let whole := args.contains "--whole"
  let files := files.filter (· != "--whole")
  if files.isEmpty then
    IO.eprintln "usage: panzk-art [--link] [--whole] FILE..."
    return 2
  let mut failed := false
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
  if link then
    if failed then
      IO.eprintln "LINK not attempted: an article failed to check"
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
      match PanZk.HolMeta.linkFast rs orderOf with
      | .ok (Lx, _, u) =>
        -- distinct open axioms, compared by the ids of their forgotten sequents
        let mut seenK : Std.HashSet (List Nat × Nat) := {}
        let mut distinct : Array PanZk.HolMeta.XAx := #[]
        for a in u do
          let k := (a.hs.map (·.f.id), a.c.f.id)
          if !seenK.contains k then
            seenK := seenK.insert k
            distinct := distinct.push a
        IO.println s!"VLINK verified: definitions={Lx.length} open={u.length} distinct={distinct.size}"
        let base := PanZk.HolMeta.baseOpenF Lx u
        let lm := PanZk.HolMeta.lmapOf Lx
        if base then
          IO.println "BASE every open axiom is one of bool_defs' axioms: linkFast_bool (so linked_bool) applies, so every export's sequent holds in the base, assuming only these checks and that each file's lines were read as String.splitOn cuts its text (checkFile's reading is not verified; --whole reads the text whole for checkText)"
        else
          let off := u.filter fun a => !(a.hs.isEmpty &&
            PanZk.HolMeta.BoolDefs.axioms.any fun b => PanZk.HolMeta.tmEqE a.c.f b)
          let undefTop := u.filter fun a => !PanZk.HolMeta.topF lm a.c.e
          let clash := PanZk.HolMeta.BoolDefs.axioms.filter fun b =>
            !(PanZk.HolMeta.leafAllB (fun n p _ => PanZk.HolMeta.isUndefB p && !(lm.contains n))
              (fun _ _ => true) (fun _ => true) b)
          IO.println s!"BASE does not apply: {off.length} open axioms are not among bool_defs' axioms, {undefTop.length} mention a defined constant the list lacks, and {clash.length} of bool_defs' axioms mention a constant the list defines"
        if args.contains "--lean-axioms" then
          let mut out : Array String := #[]
          for a in distinct do
            if !a.hs.isEmpty then
              IO.eprintln "an open axiom has hypotheses; the base covers only theorems"
              return 1
            match tmLean a.c.f with
            | some src => out := out.push src
            | none =>
              IO.eprintln s!"an open axiom is outside the base fragment: {ppThm { hyps := [], concl := a.ax.concl, axioms := [], defs := [] }}"
              return 1
          for (src, i) in out.toList.zipIdx do
            IO.println s!"def ax{i} : Term :=\n  {src}\n"
          IO.println ("def axioms : List Term :=\n  [" ++
            ", ".intercalate ((List.range out.size).map fun i => s!"ax{i}") ++ "]")
        if args.contains "--open" then
          for a in distinct do
            IO.println s!"  vopen: {ppThm { hyps := a.ax.hyps, concl := a.ax.concl, axioms := [], defs := [] }}"
        if nameFail then return 1
        -- 0: linked_bool applies; 3: verified, but some open axioms are not the base's
        return if base then 0 else 3
      | .error e =>
        IO.println s!"VLINK rejected: {e}"
        for o in instOffenders (reports.toList.map Prod.fst) rs orderOf do
          IO.println s!"  not at an instance: {o}"
        return 1
  return if failed then 1 else 0

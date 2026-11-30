import PanZk.OpenTheory.Check
import PanZk.OpenTheory.Link
import PanZk.HolMeta.LinkCheck
import PanZk.HolMeta.BoolDefsTrue

open PanZk.OpenTheory

/-- The names of the constants at a term's leaves. -/
def leafConsts : Term → List OTName
  | .mk _ (.const n _ _) => [n]
  | .mk _ (.fvar _ _) => []
  | .mk _ (.bvar _ _) => []
  | .mk _ (.app f a _) => leafConsts f ++ leafConsts a
  | .mk _ (.abs _ x _) => leafConsts x

/-- The constant definitions the exports record, first definition of each
name only, with ids erased and provenance forgotten, ordered latest first
so that each right-hand side mentions only names further down. The order
is found here and checked by `linkValidate`. -/
def defList (rs : List Report) : List (OTName × Term) := Id.run do
  let mut seen : Std.HashSet OTName := {}
  let mut found : Array (OTName × Term) := #[]
  for r in rs do
    for th in r.exports do
      for d in th.defs do
        match d with
        | .cdef n rhs =>
          if !seen.contains n then
            seen := seen.insert n
            found := found.push (n, PanZk.HolMeta.forgetC (PanZk.HolMeta.eraseTm rhs))
        | .tdef .. => pure ()
  -- emit an entry once every defined name it mentions is emitted
  let mut done : Std.HashSet OTName := {}
  let mut acc : List (OTName × Term) := []
  let mut pending := found.toList
  let mut progress := true
  while progress && !pending.isEmpty do
    progress := false
    let mut rest := []
    for (n, F) in pending do
      if (leafConsts F).all (fun m => !seen.contains m || done.contains m) then
        done := done.insert n
        acc := (n, F) :: acc
        progress := true
      else
        rest := rest ++ [(n, F)]
    pending := rest
  -- anything left is cyclic; append it so that the check reports it
  return pending.reverse ++ acc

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

/-- Why the verified link check refused, for the message. -/
def vlinkReason (L : List (OTName × Term)) (rs : List (String × Report)) : String := Id.run do
  if !PanZk.HolMeta.envOkB L then
    return "the definition list is not well formed (a right-hand side mentions a later or equal name, a name repeats, or = is defined)"
  for (path, r) in rs do
    for th in r.exports do
      for d in th.defs do
        if !PanZk.HolMeta.defOkB L d then
          let what := match d with
            | .cdef n _ => s!"constant {n.comps}"
            | .tdef n .. => s!"type {n.comps} (type definitions are not covered)"
          return s!"{path}: an export records {what}, which disagrees with the definition list"
  if !PanZk.HolMeta.exportsInstB L (rs.map Prod.snd) then
    return "a defined constant occurs in an export at a type that is not an instance of its definition's type"
  if !PanZk.HolMeta.recordedB L (rs.map Prod.snd) then
    return "an entry of the definition list is not a constant definition any export records"
  return "unknown"

/-- Replay OpenTheory articles and print the theorems they export. With
`--link`, also link them in the order given (see `PanZk.OpenTheory.Link`)
and list every axiom no earlier article exports. The verified check `PanZk.HolMeta.linkValidate` also runs and
prints its own count of open axioms (`VLINK`); that count is the one
`linked_validated` is about, and `BASE` says whether `linked_bool` applies.
Exit status: 0 when everything checks (and, with `--link`, the verified
check succeeds and every open axiom is one of `bool_defs`' axioms, so
`linked_bool` applies), 1 on a checker failure, a name-linker failure or
a refusal by the verified check, 2 on bad usage, 3 when the verified check
succeeds but some open axiom is not the base's. -/
def main (args : List String) : IO UInt32 := do
  let link := args.contains "--link"
  let files := args.filter (fun a => a != "--link" && a != "--open" && a != "--lean-axioms")
  if files.isEmpty then
    IO.eprintln "usage: panzk-art [--link] FILE..."
    return 2
  let mut failed := false
  let mut reports : Array (String × Report) := #[]
  for path in files do
    let text ← IO.FS.readFile path
    match checkText text with
    | .error e =>
      failed := true
      IO.eprintln s!"FAIL {path}: {e}"
    | .ok r =>
      IO.println s!"OK {path} version={r.version} cmds={r.commands} exports={r.exports.length} stack={r.stackSize} terms={r.termCount} types={r.typeCount} cdefsOnly={PanZk.HolMeta.cdefsOnlyB r}"
      if link then
        reports := reports.push (path, r)
      else
        let n := min 8 r.exports.length
        for i in List.range n do
          match r.exports[i]? with
          | some th => IO.println s!"  [{i}] {ppThm th}"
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
          IO.println s!"  open: {ppThm { hyps := ax.hyps, concl := ax.concl, axioms := [], defs := [] }}"
      IO.println s!"LINK total open axioms: {total}"
    do
      let rs := reports.toList.map Prod.snd
      let L := defList rs
      match PanZk.HolMeta.linkValidate L rs with
      | some U =>
        let key (a : Ax) : List Term × Term :=
          (a.hyps.map (PanZk.HolMeta.forgetC ∘ PanZk.HolMeta.eraseTm),
            PanZk.HolMeta.forgetC (PanZk.HolMeta.eraseTm a.concl))
        let same (p q : List Term × Term) : Bool :=
          PanZk.HolMeta.tmBeq p.2 q.2 && p.1.length == q.1.length &&
            (p.1.zip q.1).all fun (x, y) => PanZk.HolMeta.tmBeq x y
        let distinct := U.foldl (fun acc a =>
          let k := key a
          if acc.any (same k) then acc else k :: acc) ([] : List (List Term × Term))
        IO.println s!"VLINK verified: definitions={L.length} open={U.length} distinct={distinct.length}"
        let base := PanZk.HolMeta.baseOpenB L U
        if base then
          IO.println "BASE every open axiom is one of bool_defs' axioms: linked_bool applies, so every export's sequent holds in the base, with no assumption beyond these checks"
        else
          let off := U.filter fun a => !(a.hyps.isEmpty &&
            PanZk.HolMeta.BoolDefs.axioms.any fun b =>
              PanZk.HolMeta.tmBeq (PanZk.HolMeta.forgetC (PanZk.HolMeta.eraseTm a.concl)) b)
          let undefTop := U.filter fun a => !PanZk.HolMeta.topDefB L (PanZk.HolMeta.eraseTm a.concl)
          let clash := PanZk.HolMeta.BoolDefs.axioms.filter fun b =>
            !(PanZk.HolMeta.leafAllB (fun n p _ => (match p with | .undef => true | _ => false) &&
              !(L.any (·.1 == n))) (fun _ _ => true) (fun _ => true) b)
          IO.println s!"BASE does not apply: {off.length} open axioms are not among bool_defs' axioms, {undefTop.length} mention a defined constant the list lacks, and {clash.length} of bool_defs' axioms mention a constant the list defines"
        if args.contains "--lean-axioms" then
          let mut out : Array String := #[]
          for (hs, c) in distinct.reverse do
            if !hs.isEmpty then
              IO.eprintln "an open axiom has hypotheses; the base covers only theorems"
              return 1
            match tmLean c with
            | some src => out := out.push src
            | none =>
              IO.eprintln s!"an open axiom is outside the base fragment: {ppThm { hyps := [], concl := c, axioms := [], defs := [] }}"
              return 1
          for (src, i) in out.toList.zipIdx do
            IO.println s!"def ax{i} : Term :=\n  {src}\n"
          IO.println ("def axioms : List Term :=\n  [" ++
            ", ".intercalate ((List.range out.size).map fun i => s!"ax{i}") ++ "]")
        if args.contains "--open" then
          for (hs, c) in distinct.reverse do
            IO.println s!"  vopen: {ppThm { hyps := hs, concl := c, axioms := [], defs := [] }}"
        if nameFail then return 1
        -- 0: linked_bool applies; 3: verified, but some open axioms are not the base's
        return if base then 0 else 3
      | none =>
        IO.println s!"VLINK rejected: {vlinkReason L reports.toList}"
        return 1
  return if failed then 1 else 0

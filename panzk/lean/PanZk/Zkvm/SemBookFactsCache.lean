import PanZk.Zkvm.SemBookFacts

/-!
# `PanZk.Zkvm.SemBookFactsCache`: a book's region facts, evaluated once per region

`checkBookAnchors_eq_facts` turns a book's anchor gate into `checkFacts` of its regions' facts.
Deciding that in one `decide +kernel` evaluates `factsOf` of every region in one kernel check, which
for the 42-region witnessed-call book takes 1.5 GB above the imports; a book that contains another
book's regions evaluates them all again.

`book_facts fs := b` adds `fs : List RegionFacts`, the facts of `b`'s regions as a literal (computed
by the interpreter; the kernel checks every one), one theorem `fs_get<i>` a region
(`(b.srcs[i]?).map factsOf = fs[i]?`, each its own kernel check over one region), and
`fs_eq : b.srcs.map factsOf = fs`. A gate decision over `fs` then reads literals and evaluates no
region, and a book built from `b`'s regions reuses `fs_eq` through `facts_append`.
-/

namespace PanZk.Zkvm.SemBookFacts

open Lean Elab Command Term Meta
open Lean.Parser.Term (matchAltExpr)
open PanZk.Zkvm.SemVmRegionsEmit

deriving instance Lean.ToExpr for RegionFacts

/-- A list mapped through `f` is `m` when they have one length and agree at every index. -/
theorem map_eq_of_getElem? {α β : Type} (f : α → β) (l : List α) (m : List β) (hlen : l.length = m.length)
    (h : ∀ i, i < m.length → (l[i]?).map f = m[i]?) : l.map f = m := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases hi : i < m.length
  · exact h i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

/-- Add `base : List RegionFacts := fs` (a literal), one theorem `base_get<i>` a region of the book
`book` stating its facts, each decided by the kernel over that region alone, and
`base_eq : book.srcs.map factsOf = base`. `fs` is the value the interpreter computed; the kernel
checks it region by region. -/
def addBookFacts (base book : Name) (fs : List RegionFacts) : CommandElabM Unit := do
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``RegionFacts)
  let declName := (← getCurrNamespace) ++ base
  let d : DefinitionVal :=
    { name := declName, levelParams := [], type := ty, value := toExpr fs, hints := .regular 0, safety := .safe }
  liftTermElabM (addDecl (.defnDecl d))
  let nameId := mkIdent base
  let bookId := mkIdent book
  let n := fs.length
  let getName (i : Nat) : Ident := mkIdent (base.appendAfter s!"_get{i}")
  for i in List.range n do
    elabCommand (← `(theorem $(getName i) :
        Option.map PanZk.Zkvm.SemBookFacts.factsOf ((SemBook.srcs $bookId)[$(quote i)]?) = ($nameId)[$(quote i)]? := by
      decide +kernel))
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for i in List.range n do
    alts := alts.push (← `(matchAltExpr| | $(quote i), _ => $(getName i)))
  alts := alts.push (← `(matchAltExpr| | k + $(quote n), hk => absurd hk (by
      have : List.length $nameId = $(quote n) := rfl
      omega)))
  elabCommand (← `(theorem $(mkIdent (base.appendAfter "_eq")) :
      List.map PanZk.Zkvm.SemBookFacts.factsOf (SemBook.srcs $bookId) = $nameId :=
    PanZk.Zkvm.SemBookFacts.map_eq_of_getElem? _ _ _ (by decide +kernel) (fun i hi => match i, hi with $alts:matchAlt*)))

/-- `book_facts fs := b`: the facts of the book `b`'s regions as the literal `fs`, a kernel-checked
theorem a region, and `fs_eq : b.srcs.map factsOf = fs` (`addBookFacts`). -/
macro "book_facts " fs:ident " := " b:ident : command =>
  `(run_cmd PanZk.Zkvm.SemBookFacts.addBookFacts $(quote fs.getId) $(quote b.getId)
                (List.map PanZk.Zkvm.SemBookFacts.factsOf (PanZk.Zkvm.SemVmRegionsEmit.SemBook.srcs $b)))

end PanZk.Zkvm.SemBookFacts

#assert_std_axioms PanZk.Zkvm.SemBookFacts.map_eq_of_getElem?

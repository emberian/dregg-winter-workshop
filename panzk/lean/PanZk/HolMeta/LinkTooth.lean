import PanZk.HolMeta.BoolDefsTrue
import PanZk.HolMeta.LinkFastSem

/-!
Teeth for the verified link checks: `linkFastSem`, which `panzk-art --link` runs over whole
articles, and `linkValidate`, the definition-list check for constants alone.

`defC` records the definition `c := \x. x : bool -> bool`; `useC` uses `c`,
undefined there, at `bool`. Relabeling would give that `c` the definition,
at a type that is not an instance of the definition's, where the model of
definitions reads it as an arbitrary element. `linkValidate` refuses the
pair; the same check without the instance condition accepts it. The two
pair `defC` with itself as a control.

`linkFastSem` refuses the same pair for the same reason, and accepts `defC` with `useEq`, which
assumes the equation `defC` proves: linked, no axiom is left open. It refuses a cycle of
definitions in either order, a definition listed before one that uses it, two articles that
define one constant differently, a recorded definition the order leaves out, a definition of
`=`, and a type definition whose two maps share a name. Each refusal is checked by its reason.
-/

namespace PanZk.HolMeta.LinkTooth

open PanZk.OpenTheory PanZk.HolMeta BaseTerms

def cName : OTName := ⟨["c"]⟩

/-- `\x. x : bool -> bool`. -/
def idB : Term := lm bo (bv 0 bo) (ar bo bo)

def cDef : Term := .mk 0 (.const cName (.def idB) (ar bo bo))

def mkReport (ths : List Thm) : Report :=
  { version := 6, commands := 0, stackSize := 0, termCount := 0, typeCount := 0, exports := ths }

/-- `|- c = \x. x`, recording the definition. -/
def defC : Report := mkReport
  [{ hyps := [], concl := semEqTerm cDef idB (ar bo bo), axioms := [], defs := [.cdef cName idB] }]

/-- `|- c = c` with `c : bool`, undefined. -/
def useC : Report := mkReport
  [{ hyps := [], concl := semEqTerm (cn cName bo) (cn cName bo) bo, axioms := [], defs := [] }]

def L : List (OTName × Term) := [(cName, forgetC (eraseTm idB))]

/-- `linkValidate` without the instance condition. -/
def linkValidateWeak (L : List (OTName × Term)) (rs : List Report) : Option (List Ax) :=
  if envOkB L && recordedB L rs then valArts L [] rs else none

#guard (linkValidate L [defC, useC]).isNone
#guard (linkValidateWeak L [defC, useC]).isSome
#guard (linkValidate L [defC]).isSome

/-! ## `linkFastSem`

The checker compares an article's types and terms by the ids its store gave them, so each fixture
is interned in a store of its own first. -/

mutual
def internTyF : HolType → M HolType
  | .mk _ (.var v) => internTy (.var v)
  | .mk _ (.op n p args) => do
    let args ← internTysF args
    internTy (.op n p args)

def internTysF : List HolType → M (List HolType)
  | [] => return []
  | t :: ts => return (← internTyF t) :: (← internTysF ts)
end

def internTmF : Term → M Term
  | .mk _ (.const n p ty) => do
    let ty ← internTyF ty
    internTm (.const n p ty)
  | .mk _ (.fvar n ty) => do
    let ty ← internTyF ty
    internTm (.fvar n ty)
  | .mk _ (.bvar j ty) => do
    let ty ← internTyF ty
    internTm (.bvar j ty)
  | .mk _ (.app f a ty) => do
    let f ← internTmF f
    let a ← internTmF a
    let ty ← internTyF ty
    internTm (.app f a ty)
  | .mk _ (.abs b x ty) => do
    let b ← internTyF b
    let x ← internTmF x
    let ty ← internTyF ty
    internTm (.abs b x ty)

def internDefF : DefTag → M DefTag
  | .cdef n rhs => return .cdef n (← internTmF rhs)
  | .tdef tn a r vs pred wit waxs wdefs =>
    return .tdef tn a r vs (← internTmF pred) (← internTmF wit) waxs wdefs

def internThmF (th : Thm) : M Thm := do
  let hyps ← th.hyps.mapM internTmF
  let concl ← internTmF th.concl
  let axioms ← th.axioms.mapM fun a => return { hyps := ← a.hyps.mapM internTmF, concl := ← internTmF a.concl }
  let defs ← th.defs.mapM internDefF
  return { hyps, concl, axioms, defs }

def internReportF (r : Report) : Except String Report :=
  match r.exports.mapM internThmF (Store.empty {}) with
  | .ok ths _ => .ok { r with exports := ths }
  | .error e _ => .error e

/-- `linkFastSem` on the articles `rs`, with the definitions `keys`, latest first. -/
def link (rs : List Report) (keys : List DefKey) :
    Except String (List LinkDefX × List (List XFThm) × List XFAx) :=
  match rs.mapM internReportF with
  | .ok rs => linkFastSem rs fun _ => keys
  | .error e => .error e

/-- The articles link and leave `k` axioms open. -/
def linksWith (k : Nat) : Except String (List LinkDefX × List (List XFThm) × List XFAx) → Bool
  | .ok (_, _, u) => u.length == k
  | .error _ => false

/-- The link is refused with a reason that starts with `why`. -/
def refusedAs (why : String) :
    Except String (List LinkDefX × List (List XFThm) × List XFAx) → Bool
  | .ok _ => false
  | .error e => e.startsWith why

def badDag : String := "the unified definition DAG is not well formed"
def badInst : String := "a defined constant occurs in an export at a type"
def badRecord : String := "an export records a constant or type definition that disagrees"

def bb : HolType := ar bo bo
def dName : OTName := ⟨["d"]⟩

/-- `\x. f x` for a constant `f : bool -> bool`, undefined where it is used. -/
def callOf (f : OTName) : Term := lm bo (ap (cn f bb) (bv 0 bo) bo) bb

/-- `\x. x = x`. -/
def reflB : Term := lm bo (semEqTerm (bv 0 bo) (bv 0 bo) bo) bb

/-- An article that proves `(\x. x) = (\x. x)` and records the definitions `ds`. -/
def recording (ds : List DefTag) : Report := mkReport
  [{ hyps := [], concl := semEqTerm idB idB bb, axioms := [], defs := ds }]

/-- `|- c = \x. x` from the axiom `c = \x. x`, with `c` undefined. -/
def useEq : Report :=
  let eq := semEqTerm (cn cName bb) idB bb
  mkReport [{ hyps := [], concl := eq, axioms := [⟨[], eq⟩], defs := [] }]

def defD : Report := recording [.cdef dName (callOf cName)]

#guard linksWith 0 (link [defC] [.c cName])
#guard linksWith 0 (link [useC] [])
#guard refusedAs badInst (link [defC, useC] [.c cName])

#guard linksWith 1 (link [useEq] [])
#guard linksWith 0 (link [defC, useEq] [.c cName])

#guard linksWith 0 (link [defC, defD] [.c dName, .c cName])
#guard refusedAs badDag (link [defC, defD] [.c cName, .c dName])

def cycC : Report := recording [.cdef cName (callOf dName)]

#guard linksWith 0 (link [cycC] [.c cName])
#guard linksWith 0 (link [defD] [.c dName])
#guard refusedAs badDag (link [cycC, defD] [.c cName, .c dName])
#guard refusedAs badDag (link [cycC, defD] [.c dName, .c cName])
#guard refusedAs badDag (link [recording [.cdef cName (callOf cName)]] [.c cName])

#guard refusedAs badRecord (link [defC, recording [.cdef cName reflB]] [.c cName])
#guard refusedAs badRecord (link [defC] [])
#guard refusedAs badDag (link [defC] [.c cName, .c cName])
#guard refusedAs badDag (link [recording [.cdef eqName idB]] [.c eqName])

/-- The type `tn` carved out of `bool` by `\x. x = x`, with the maps `abs` and `rep`. -/
def typeT (tn abs rep : OTName) (pred : Term := reflB) : Report :=
  recording [.tdef tn abs rep [] pred (cn cName bo) [] []]

def tName : OTName := ⟨["t"]⟩
def absN : OTName := ⟨["abs"]⟩
def repN : OTName := ⟨["rep"]⟩

#guard linksWith 0 (link [typeT tName absN repN] [.t tName])
#guard refusedAs badDag (link [typeT tName absN absN] [.t tName])
#guard refusedAs badDag (link [typeT boolName absN repN] [.t boolName])
#guard refusedAs badDag (link [typeT tName absN repN (callOf absN)] [.t tName])
#guard refusedAs badRecord (link [typeT tName absN repN, typeT tName repN absN] [.t tName])

end PanZk.HolMeta.LinkTooth

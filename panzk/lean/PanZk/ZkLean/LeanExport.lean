/-
# PanZk.ZkLean.LeanExport — untrusted: lower Lean 4 kernel declarations into the ZkLean kernel

`exportStatement` reads a theorem from a Lean `Environment` (as the Lean kernel accepted it) and
produces a ZkLean environment, the theorem's statement and its proof term, ready for the
certificate prover (`PanZk.ZkLean.Prover`) and `flatten`.

* **Public constants** are declared in the ZkLean environment through `checkDecl`, each with a
  certificate from the prover, so every one is re-checked by the certified ZkLean kernel:
  inductive blocks (whose recursors ZkLean synthesizes; each synthesized recursor type is
  compared with the recursor Lean generated, so Lean's `casesOn` and recursor applications mean
  the same thing in both kernels), definitions (`casesOn` included) and theorems. Axioms, opaque
  constants, quotients, nested inductives and string literals are refused. A `Nat` literal is
  lowered to its numeral `Nat.succ (… Nat.zero)`, which the Lean kernel identifies with it.
* **The interface.** The constants a floor declares public (`iface`) and everything they use are
  declared first; then the environment is sealed. A proof that needs any other public constant
  is refused, so the public statement depends on the floor alone.
* **Private constants** (`priv`: the new code and its lemmas) are never declared. Each one the
  proof uses, directly or through another, is bound once around the proof term, so their bodies
  exist only in the proof term, which the circuit keeps private. A definition is bound by a `let`,
  and its variable unfolds by ζ where δ would unfold a declaration. A theorem is bound by a `λ`
  applied to its proof: nothing unfolds it. Theorems are bound in groups (`bindingGroups`): a
  theorem joins the first group whose predecessors hold everything it uses, so the proofs of one
  group are typed in one context and share its rows.
* **Canonical public facts** (`ifacePubSpecs`): the type of every declared constant, the unfolding
  of every definition and every recursor rule, each at every assignment of `0` / `1` to its
  universe parameters. `flatten` places exactly these in the public prefix, in this order,
  whatever subset a proof uses.

Universe parameters of a declaration are numbered by position; a synthesized recursor's motive
universe is `PanZk.ZkLean.emitBlock`'s fresh parameter.

Nothing here is trusted: a wrong lowering is refused by `checkDecl`, by the certificate checker
or by the circuit.
-/
import Lean
import PanZk.ZkLean.SlabWitness

namespace PanZk.ZkLean.LeanExport

open PanZk.ZkLean (Env IndBlock IndTypeDecl Decl DeclCert checkDecl ConstKind)
open PanZk.ZkLean.SlabEmit.Prover (PubSpec)

abbrev ZExpr := PanZk.ZkLean.Expr
abbrev ZLevel := PanZk.ZkLean.Level

structure Config where
  /-- Constants replaced by their values wherever they occur. -/
  priv : List Lean.Name
  /-- Fuel of the certificate prover. -/
  fuel : Nat := 300

structure St where
  ids : Std.HashMap Lean.Name Nat := {}
  next : Nat := 1
  env : Env := Env.empty
  /-- Declared constants with their ZkLean ids, in admission order. -/
  order : Array (Lean.Name × Nat) := #[]
  busy : List Lean.Name := []
  /-- Once set, declaring another public constant is an error. -/
  sealed : Bool := false

abbrev M := ReaderT (Lean.Environment × Config) (StateT St (Except String))

def fail {α : Type} (msg : String) : M α := throw msg

/-- The universe parameters of a declaration with their ZkLean numbers. -/
structure LParams where
  names : List Lean.Name
  ids : List Nat

def LParams.ofNames (ns : List Lean.Name) : LParams := ⟨ns, List.range ns.length⟩

def trLevel (ps : LParams) : Lean.Level → M ZLevel
  | .zero => pure .zero
  | .succ l => return .succ (← trLevel ps l)
  | .max a b => return .max (← trLevel ps a) (← trLevel ps b)
  | .imax a b => return .imax (← trLevel ps a) (← trLevel ps b)
  | .param n =>
    match ps.names.idxOf? n with
    | some i => pure (.param (ps.ids.getD i 0))
    | none => fail s!"unbound universe parameter {n}"
  | .mvar _ => fail "universe metavariable"

def isPriv (n : Lean.Name) : M Bool := return (← read).2.priv.contains n

def constInfo (n : Lean.Name) : M Lean.ConstantInfo := do
  match (← read).1.find? n with
  | some ci => pure ci
  | none => fail s!"unknown constant {n}"

def assignId (n : Lean.Name) : M Nat := do
  let s ← get
  if let some i := s.ids[n]? then return i
  set { s with ids := s.ids.insert n s.next, next := s.next + 1 }
  return s.next

mutual

/-- Lower a Lean kernel expression under `depth` binders, declaring the public constants it uses.
A private constant must be one of the `let`-bound `slots` around the term (innermost last) and
becomes the bound variable of its `let`. -/
partial def trExpr (ps : LParams) (slots : List Lean.Name) (depth : Nat) : Lean.Expr → M ZExpr
  | .bvar i => pure (.bvar i)
  | .sort l => return .sort (← trLevel ps l)
  | .const n us => do
    if ← isPriv n then
      let some j := slots.idxOf? n | fail s!"private {n} used outside its scope"
      unless us.isEmpty do fail s!"private {n} is universe polymorphic"
      return .bvar (depth + (slots.length - 1 - j))
    else
      let i ← declare n
      return .const i (← us.mapM (trLevel ps))
  | .app f a => return .app (← trExpr ps slots depth f) (← trExpr ps slots depth a)
  | .lam _ t b _ => return .lam (← trExpr ps slots depth t) (← trExpr ps slots (depth + 1) b)
  | .forallE _ t b _ => return .forallE (← trExpr ps slots depth t) (← trExpr ps slots (depth + 1) b)
  | .letE _ t v b _ =>
    return .letE (← trExpr ps slots depth t) (← trExpr ps slots depth v) (← trExpr ps slots (depth + 1) b)
  | .lit (.natVal n) => do
    -- the flat tables hold no literal kind: a literal is the numeral `Nat.succ (… Nat.zero)`
    let z ← declare ``Nat.zero
    let s ← declare ``Nat.succ
    return n.fold (fun _ _ e => .app (.const s []) e) (.const z [])
  | .lit (.strVal _) => fail "string literal"
  | .mdata _ e => trExpr ps slots depth e
  | .proj s i e => do
    let si ← declare s
    return .proj si i (← trExpr ps slots depth e)
  | .fvar _ => fail "free variable in a closed declaration"
  | .mvar _ => fail "metavariable in a kernel term"

/-- Declare a public constant (and everything it uses) in the ZkLean environment. -/
partial def declare (n : Lean.Name) : M Nat := do
  if let some i := (← get).ids[n]? then
    if (← get).order.any (·.1 == n) || (← get).busy.contains n then return i
  if (← get).sealed then fail s!"the proof uses {n}, which is not in the floor interface"
  if ← isPriv n then fail s!"private {n} used by a public declaration"
  match ← constInfo n with
  | .inductInfo iv => declareBlock iv.all; return (← get).ids[n]?.getD 0
  | .ctorInfo cv => declare cv.induct
  | .recInfo rv => do
    let some ind := rv.all.head? | fail s!"recursor {n} without a type"
    let _ ← declare ind
    return (← get).ids[n]?.getD 0
  | .defnInfo dv => declareVal n dv.levelParams dv.type dv.value false
  | .thmInfo tv => declareVal n tv.levelParams tv.type tv.value true
  | .axiomInfo _ => fail s!"axiom {n}"
  | .opaqueInfo _ => fail s!"opaque {n}"
  | .quotInfo _ => fail s!"quotient {n}"

partial def declareVal (n : Lean.Name) (lps : List Lean.Name) (ty v : Lean.Expr) (isThm : Bool) :
    M Nat := do
  if (← get).busy.contains n then fail s!"cyclic declaration {n}"
  modify fun s => { s with busy := n :: s.busy }
  let ps := LParams.ofNames lps
  let zty ← trExpr ps [] 0 ty
  let zv ← trExpr ps [] 0 v
  let i ← assignId n
  let s ← get
  let fuel := (← read).2.fuel
  let some c := Prover.valueC s.env ps.ids fuel zty zv | fail s!"no certificate for {n}"
  let d := if isThm then Decl.thm i ps.ids zty zv else Decl.defn i ps.ids zty zv
  let some env' := checkDecl s.env d (.val c) | fail s!"ZkLean refuses {n}"
  set { s with env := env', order := s.order.push (n, i), busy := s.busy.erase n }
  return i

partial def declareBlock (all : List Lean.Name) : M Unit := do
  let ivs ← all.mapM fun t => do
    match ← constInfo t with
    | .inductInfo iv => pure iv
    | _ => fail s!"{t} is not an inductive type"
  let some iv0 := ivs.head? | fail "empty inductive block"
  if ivs.any (·.numNested != 0) then fail s!"nested inductive {iv0.name}"
  let names := ivs.flatMap (fun iv => iv.name :: iv.ctors ++ [iv.name ++ `rec])
  modify fun s => { s with busy := names ++ s.busy }
  -- the block's names first, so its types and constructors can refer to them
  for iv in ivs do
    let _ ← assignId iv.name
    for k in iv.ctors do let _ ← assignId k
    let _ ← assignId (iv.name ++ `rec)
  let ps := LParams.ofNames iv0.levelParams
  let types ← ivs.mapM fun iv => do
    let ty ← trExpr ps [] 0 iv.type
    let ctors ← iv.ctors.mapM fun k => do
      let kty ← match ← constInfo k with
        | .ctorInfo cv => trExpr ps [] 0 cv.type
        | _ => fail s!"{k} is not a constructor"
      return ((← get).ids[k]?.getD 0, kty)
    return ({ name := (← get).ids[iv.name]?.getD 0, type := ty, ctors,
              recName := (← get).ids[iv.name ++ `rec]?.getD 0 } : IndTypeDecl)
  let blk : IndBlock := ⟨ps.ids, iv0.numParams, types⟩
  let s ← get
  let fuel := (← read).2.fuel
  let some c := Prover.indC s.env fuel blk (Prover.noSteps blk) | fail s!"no admission certificate for {iv0.name}"
  let some env' := checkDecl s.env (.induct blk) (.ind c) | fail s!"ZkLean refuses {iv0.name}"
  set { s with env := env' }
  -- Lean's recursors and ZkLean's synthesized ones must be the same constants
  for iv in ivs do
    let rn := iv.name ++ `rec
    let ri ← match ← constInfo rn with
      | .recInfo ri => pure ri
      | _ => fail s!"no recursor {rn}"
    let some zci := env'.find? ((← get).ids[rn]?.getD 0) | fail s!"ZkLean did not synthesize {rn}"
    let rps : LParams := ⟨ri.levelParams, zci.lparams⟩
    unless ri.levelParams.length = zci.lparams.length do
      fail s!"{rn}: universe parameters differ between Lean and ZkLean"
    let lty ← trExpr rps [] 0 ri.type
    unless lty == zci.type do fail s!"{rn}: Lean's recursor type is not ZkLean's"
  modify fun s => { s with
    order := s.order ++ names.toArray.map (fun t => (t, s.ids[t]?.getD 0)),
    busy := s.busy.filter (!names.contains ·) }

end

/-- Every assignment of `0` / `1` to `k` universe parameters. -/
def levelChoices : Nat → List (List ZLevel)
  | 0 => [[]]
  | k + 1 => (levelChoices k).flatMap (fun us => [.zero :: us, .succ .zero :: us])

/-- The canonical public facts of an environment. -/
def ifacePubSpecs (env : Env) (order : Array (Lean.Name × Nat)) : Array PubSpec := Id.run do
  let mut out : Array PubSpec := #[]
  for (_, c) in order do
    let some ci := env.find? c | continue
    for us in levelChoices ci.lparams.length do
      out := out.push (.axTy c us)
      match ci.kind with
      | .defn _ => out := out.push (.axConv c us)
      | .recursor ri =>
        let cus := if ri.largeElim then us.drop 1 else us
        for rule in ri.rules do out := out.push (.schema c us rule.ctor cus)
      | _ => pure ()
  return out

/-- An exported statement: the ZkLean environment, the goal, the proof term, the canonical
public facts, the declared constants, and the private constants bound in the proof, outermost
first. -/
structure Exported where
  env : Env
  goal : ZExpr
  proof : ZExpr
  pubSpecs : Array PubSpec
  order : Array (Lean.Name × Nat)
  slots : List Lean.Name

/-- The private constants `e` uses, directly or through other private constants, each after the
ones its type and value use. -/
partial def privClosure (lenv : Lean.Environment) (priv : List Lean.Name) (e : Lean.Expr) :
    Except String (List Lean.Name) := do
  let rec visit (seen : List Lean.Name) (e : Lean.Expr) : Except String (List Lean.Name) :=
    e.getUsedConstants.foldlM (init := seen) fun seen n => do
      if !priv.contains n || seen.contains n then return seen
      let (ty, v) ← match lenv.find? n with
        | some (.defnInfo dv) => pure (dv.type, dv.value)
        | some (.thmInfo tv) => pure (tv.type, tv.value)
        | _ => throw s!"private {n} is not a definition or theorem"
      let seen ← visit seen ty
      let seen ← visit seen v
      if seen.contains n then throw s!"private {n} is recursive"
      return seen ++ [n]
  visit [] e

/-- One binding of private constants around the proof. -/
inductive Binding where
  | defn (n : Lean.Name)
  | thms (ns : List Lean.Name)

def Binding.names : Binding → List Lean.Name
  | .defn n => [n]
  | .thms ns => ns

/-- The order in which the private constants `ns` (each after the ones it uses) are bound: every
definition as soon as what it uses is bound, and otherwise all theorems whose dependencies are
bound, as one group. -/
partial def bindingGroups (lenv : Lean.Environment) (ns : List Lean.Name) :
    Except String (List Binding) := do
  let uses ← ns.mapM fun n => do
    match lenv.find? n with
    | some (.defnInfo dv) =>
      return (n, true, (dv.type.getUsedConstants ++ dv.value.getUsedConstants).toList.filter ns.contains)
    | some (.thmInfo tv) =>
      return (n, false, (tv.type.getUsedConstants ++ tv.value.getUsedConstants).toList.filter ns.contains)
    | _ => throw s!"private {n} is not a definition or theorem"
  let rec go (done : List Lean.Name) (todo : List (Lean.Name × Bool × List Lean.Name)) :
      Except String (List Binding) := do
    if todo.isEmpty then return []
    let ready := todo.filter fun (_, _, us) => us.all done.contains
    let next ← match ready.find? (·.2.1), ready with
      | some (n, _), _ => pure (Binding.defn n)
      | none, [] => throw "cyclic private constants"
      | none, ts => pure (.thms (ts.map (·.1)))
    return next :: (← go (done ++ next.names) (todo.filter fun (n, _) => !next.names.contains n))
  go [] uses

/-- Export the closed term `proof` of the closed type `goal` against the floor interface `iface`.
The private constants it uses are bound around the proof, so their bodies and proofs are part of
the private term and appear nowhere in the statement. -/
def exportTerm (lenv : Lean.Environment) (iface priv : List Lean.Name) (goal proof : Lean.Expr)
    (fuel : Nat := 300) : Except String Exported := do
  let groups ← bindingGroups lenv (← privClosure lenv priv proof)
  let cfg : Config := { priv, fuel }
  let none' := LParams.ofNames []
  let tyVal := fun (n : Lean.Name) => do
    match ← constInfo n with
    | .defnInfo dv => pure (dv.type, dv.value)
    | .thmInfo tv => pure (tv.type, tv.value)
    | _ => fail s!"private {n} is not a definition or theorem"
  let rec bind (slots : List Lean.Name) : List Binding → M ZExpr
    | [] => trExpr none' slots 0 proof
    | .defn n :: gs => do
      let (ty, v) ← tyVal n
      return .letE (← trExpr none' slots 0 ty) (← trExpr none' slots 0 v) (← bind (slots ++ [n]) gs)
    | .thms ns :: gs => do
      let vals ← ns.mapM fun n => do trExpr none' slots 0 (← tyVal n).2
      let tys ← (List.range ns.length).mapM fun i => do
        trExpr none' (slots ++ ns.take i) 0 (← tyVal (ns.getD i .anonymous)).1
      let body ← bind (slots ++ ns) gs
      return PanZk.ZkLean.Expr.mkApps (tys.foldr PanZk.ZkLean.Expr.lam body) vals
  let run : M Exported := do
    for n in iface do let _ ← declare n
    modify fun s => { s with sealed := true }
    let zgoal ← trExpr none' [] 0 goal
    let zproof ← bind [] groups
    let s ← get
    return ⟨s.env, zgoal, zproof, ifacePubSpecs s.env s.order, s.order, groups.flatMap (·.names)⟩
  (run.run (lenv, cfg)).run' {}

/-- Export theorem `thm` against the floor interface `iface`: its statement is public, its proof
term and the private constants `priv` it uses are not. -/
def exportStatement (lenv : Lean.Environment) (iface priv : List Lean.Name) (thm : Lean.Name)
    (fuel : Nat := 300) : Except String Exported := do
  let some (.thmInfo tv) := lenv.find? thm | throw s!"unknown theorem {thm}"
  unless tv.levelParams.isEmpty do throw s!"{thm} is universe polymorphic"
  exportTerm lenv iface (thm :: priv) tv.type tv.value fuel

end PanZk.ZkLean.LeanExport

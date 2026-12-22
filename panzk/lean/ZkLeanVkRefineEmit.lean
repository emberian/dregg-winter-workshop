import PanZk.ZkLean.LeanExport
import PanZk.ZkLean.VkRefinement

/-! `ZkLeanVkRefineEmit [--check] OUTDIR`: export the verifier-key refinement statements of
`PanZk.ZkLean.VkRefinement` through ZkLean and write, for each statement, its witness tables
(`ZLWIT` v1) and public words (`ZLPUB` v1), and for each interface its public prefix (`ZLFACE`
v1) and the ZkLean ids of its constants (`ZLNAMES` v1):

* `zklean_vkrefine_isqrt.*`: `VkAdmits (Claim.mk isqrtProg isqrtVk)`, proved by `isqrt_admitted`;
* `zklean_vkrefine_debit<k>.*`, `zklean_vkrefine_debitnaive<k>.*` for `k` in `debitCounts`:
  `VkAdmits` of the debit loop of `k` steps with its one-row circuit and with its unrolled
  circuit, each the instance at `k` and `debitAmount` of one private theorem about every `k`;
* `zklean_vkrefine_under_weak.*`: `WeakVkAdmits (Claim.mk isqrtProg underVk)`, the statement
  without soundness about the square-root circuit without its upper bound;
* `zklean_vkrefine.zlface`, `zklean_vkrefine.zlnames`, `zklean_vkrefine_weak.zlface`,
  `zklean_vkrefine_weak.zlnames`.

The declarations are read from the environment the Lean kernel checked (`importModules`). Every
constant of the namespace `PanZk.ZkLean.VkRefinement.Proofs` is private: bound inside the proof
term when the proof uses it, never declared. Before anything is written each statement is checked with
`statementOk` and `flatten` evaluates every row program on the tables, and all statements over one interface must share its prefix and its ids. Forged proofs
must be refused by ZkLean or the run fails: the square-root proof offered for the circuit without
its upper bound and for the dead circuit, the weak proof offered for the full statement, and the
debit proof offered for the square-root program.

With `--check` nothing is written: every file must already exist in OUTDIR with exactly the bytes
that would be written. `--only STEM` emits one statement, `--refusals` runs the forged proofs alone,
and `--diagnose` writes nothing and names the private lemma ZkLean cannot certify. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport

def ns : Name := `PanZk.ZkLean.VkRefinement
def pfx (s : String) : Name := ns ++ s.toName
def prf (s : String) : Name := ns ++ `Proofs ++ s.toName

/-- The loop counts of the emitted debit statements, and their amount. -/
def debitCounts : List Nat := [64, 256, 1024]
def debitAmount : Nat := 3

/-- The public interface: the kernel vocabulary a proof may use and the statement former, which
brings the canonical semantics and the constraint semantics with it. -/
def kernelIface : List Name :=
  [``Eq, ``rfl, ``congrArg, ``And, ``Or, ``Exists, ``True, ``Nat, ``Option]

def strongIface : List Name := kernelIface ++ [pfx "VkAdmits"]
def weakIface : List Name := kernelIface ++ [pfx "WeakVkAdmits"]

/-- Every definition and theorem of the namespace `Proofs`. -/
def privNames (lenv : Environment) : List Name :=
  let all := lenv.constants.fold (init := #[]) fun acc n ci =>
    if (ns ++ `Proofs).isPrefixOf n && (ci matches .defnInfo _ | .thmInfo _) then acc.push n else acc
  (all.qsort (fun a b => a.toString < b.toString)).toList

def natE : Nat → Lean.Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (natE n)

def fuelFor (k : Nat) : Nat := 400 + 4 * k

/-- A certificate of the exported statement. -/
def certify (fuel : Nat) (x : Exported) : Except String PanZk.ZkLean.Prover.CertGraph := do
  let some c := PanZk.ZkLean.Prover.proveM x.env [] fuel [] x.proof x.goal
    | throw "no certificate that the proof has the goal's type"
  return c

def ok {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def idOf (x : Exported) (n : Name) : IO Nat :=
  match x.order.find? (·.1 == n) with
  | some (_, i) => pure i
  | none => throw (IO.userError s!"{n} is not declared")

def put (check : Bool) (path : String) (bytes : ByteArray) : IO Unit := do
  if check then
    unless (← System.FilePath.pathExists path) do throw (IO.userError s!"{path} is missing")
    unless (← IO.FS.readBinFile path).data == bytes.data do
      throw (IO.userError s!"{path} differs from the Lean export")
  else
    IO.FS.writeBinFile path bytes

/-- `ZLNAMES` v1: the ZkLean id of every declared constant of an interface. -/
def zlnames (x : Exported) : String :=
  s!"ZLNAMES 1\n{x.order.size}\n" ++ String.join (x.order.toList.map (fun (n, i) => s!"{n} {i}\n"))

def emit (check : Bool) (out stem : String) (fuel : Nat) (x : Exported) :
    IO PanZk.ZkLean.SlabEmit.Prover.Flat := do
  let f ← ok stem (proveFlat x.env fuel x.goal x.proof x.pubSpecs)
  let sh := f.shape
  unless statementOk sh x.env f.pubWords do throw (IO.userError s!"{stem}: statementOk refuses")
  IO.println s!"{stem}: {x.order.size} declared constants, {x.slots.length} private, {x.pubSpecs.size} public facts; rows L {f.L.size} E {f.E.size} F {f.F.size} (live facts {f.liveFacts}, public {sh.pubF}); public expressions {sh.pubE}; pubIo {f.pubIo.size} words"
  put check s!"{out}/{stem}.zlwit" (zlwit f).toUTF8
  put check s!"{out}/{stem}.zlpub"
    (s!"ZLPUB 1\npubio {f.pubIo.size}" ++ String.join (f.pubIo.toList.map (fun v => s!" {v}")) ++ "\n").toUTF8
  return f

/-! ## Diagnosis: where the certificate search stops -/

/-- A ZkLean expression with the Lean names of its constants. -/
partial def showE (names : Std.HashMap Nat Name) : PanZk.ZkLean.Expr → String
  | .bvar i => s!"#{i}"
  | .fvar x => s!"x{x}"
  | .sort _ => "Sort"
  | .const c _ => match names[c]? with
    | some n => toString (n.replacePrefix ns .anonymous)
    | none => s!"c{c}"
  | .app f a => s!"({showE names f} {showE names a})"
  | .lam A b => s!"(fun {showE names A} => {showE names b})"
  | .forallE A b => s!"(Π {showE names A}, {showE names b})"
  | .letE _ v b => s!"(let {showE names v}; {showE names b})"
  | .lit (.natVal n) => toString n
  | .proj _ i e => s!"{showE names e}.{i}"

/-- The smallest subterm of `e` without a typing certificate, with the reason. -/
partial def blame (env : Env) (names : Std.HashMap Nat Name) (fuel : Nat) (Γ : LCtx)
    (e : PanZk.ZkLean.Expr) : String :=
  let ty? := fun (Γ : LCtx) (t : PanZk.ZkLean.Expr) => PanZk.ZkLean.Prover.typeM env [] fuel Γ t
  let sub := fun (Γ : LCtx) (t : PanZk.ZkLean.Expr) =>
    if (ty? Γ t).isNone then some (blame env names fuel Γ t) else none
  let x := PanZk.ZkLean.Prover.freshId Γ
  match e with
  | .app f a =>
    match sub Γ f, sub Γ a with
    | some r, _ => r
    | _, some r => r
    | none, none =>
      match ty? Γ f, ty? Γ a with
      | some F, some A' =>
        match (PanZk.ZkLean.Prover.whnfM env Γ fuel F).2 with
        | .forallE A _ => s!"argument type\n  {showE names A'}\ndoes not convert to\n  {showE names A}\nin\n  {showE names e}"
        | F' => s!"not a function type: {showE names F'}"
      | _, _ => "?"
  | .lam A b => (sub Γ A).getD (blame env names fuel (.cdecl x A :: Γ) (PanZk.ZkLean.Expr.inst1 b (.fvar x)))
  | .forallE A b => (sub Γ A).getD (blame env names fuel (.cdecl x A :: Γ) (PanZk.ZkLean.Expr.inst1 b (.fvar x)))
  | .letE A v b =>
    match sub Γ A, sub Γ v with
    | some r, _ => r
    | _, some r => r
    | none, none =>
      match ty? Γ v with
      | some V =>
        if (PanZk.ZkLean.Prover.convM env fuel Γ V A).isNone then
          s!"let value of type\n  {showE names V}\ndoes not convert to\n  {showE names A}"
        else blame env names fuel (.ldecl x A v :: Γ) (PanZk.ZkLean.Expr.inst1 b (.fvar x))
      | none => "?"
  | e => s!"no certificate for {showE names e}"

/-- Walk the bindings of the private constants around an exported proof and report the first whose
value ZkLean cannot certify. -/
partial def diagnose (x : Exported) (fuel : Nat) : IO Unit := do
  let names : Std.HashMap Nat Name := x.order.foldl (fun m (n, i) => m.insert i n) {}
  -- `v : A` in `Γ`
  let certified (Γ : LCtx) (n : Name) (A v : PanZk.ZkLean.Expr) : IO Bool := do
    match PanZk.ZkLean.Prover.typeM x.env [] fuel Γ v with
    | none => IO.println s!"{n}: {blame x.env names fuel Γ v}"; return false
    | some V =>
      if (PanZk.ZkLean.Prover.convM x.env fuel Γ V A).isSome then return true
      IO.println s!"{n}: its value has type\n  {showE names V}\nwhich does not convert to its statement\n  {showE names A}"
      return false
  let rec go (Γ : LCtx) (e : PanZk.ZkLean.Expr) (args : List PanZk.ZkLean.Expr) (slots : List Name) :
      IO Unit := do
    let y := PanZk.ZkLean.Prover.freshId Γ
    match e, args, slots with
    | .letE A v b, [], n :: rest =>
      if ← certified Γ n A v then go (.ldecl y A v :: Γ) (PanZk.ZkLean.Expr.inst1 b (.fvar y)) [] rest
    | .lam A b, v :: vs, n :: rest =>
      if ← certified Γ n A v then go (.cdecl y A :: Γ) (PanZk.ZkLean.Expr.inst1 b (.fvar y)) vs rest
    | .app _ _, [], _ :: _ =>
      let (f, vs) := PanZk.ZkLean.Expr.getAppFnArgs e
      go Γ f vs slots
    | body, _, _ =>
      let body := PanZk.ZkLean.Expr.mkApps body args
      match PanZk.ZkLean.Prover.typeM x.env [] fuel Γ body with
      | none => IO.println s!"the final term: {blame x.env names fuel Γ body}"
      | some V =>
        IO.println s!"every private constant is certified; the final term has type\n  {showE names V}"
  go [] x.proof [] x.slots

def thmInfo (lenv : Environment) (n : Name) : IO TheoremVal := do
  let some (.thmInfo t) := lenv.find? n | throw (IO.userError s!"no theorem {n}")
  return t

/-- The statement and proof of the private theorem `thm : ∀ k amt, VkAdmits …` at `k`, `amt`. -/
def instance2 (lenv : Environment) (thm : Name) (k amt : Nat) : IO (Lean.Expr × Lean.Expr) := do
  let t ← thmInfo lenv thm
  let .forallE _ _ (.forallE _ _ body _) _ := t.type
    | throw (IO.userError s!"{thm} is not a statement about two numbers")
  return (body.instantiateRev #[natE k, natE amt], Lean.mkAppN (.const thm []) #[natE k, natE amt])

/-- The `Claim.mk prog vk` a statement is about. -/
def claimOf (e : Lean.Expr) : IO Lean.Expr :=
  match e.find? (·.isAppOfArity (pfx "Claim.mk") 2) with
  | some c => pure c
  | none => throw (IO.userError "no claim in the statement")

/-- A forged proof of `goal` must be refused. -/
def refuse (lenv : Environment) (iface priv : List Name) (what : String) (goal pf : Lean.Expr) :
    IO Unit := do
  let forged ← ok s!"export forged ({what})" (exportTerm lenv iface priv goal pf 400)
  match certify 400 forged with
  | .ok _ => throw (IO.userError s!"ZkLean accepted {what}")
  | .error e => IO.println s!"{what}: refused ({e})"

/-- Forged proofs: each must be refused by ZkLean. -/
def refusals (lenv : Environment) (priv : List Name) : IO Unit := do
  let admits := fun (c : Lean.Expr) => Lean.Expr.app (.const (pfx "VkAdmits") []) c
  let isqrtClaim ← claimOf (← thmInfo lenv (prf "isqrt_admitted")).type
  let underClaim ← claimOf (← thmInfo lenv (prf "under_weak_admitted")).type
  let deadClaim ← claimOf (← thmInfo lenv (pfx "dead_not_admitted")).type
  let (debitGoal, debitPf) ← instance2 lenv (prf "debit_admitted") 4 debitAmount
  let debitClaim ← claimOf debitGoal
  let isqrtPf : Lean.Expr := .const (prf "isqrt_admitted") []
  refuse lenv strongIface priv "the square-root proof offered for the circuit without its upper bound"
    (admits underClaim) isqrtPf
  refuse lenv strongIface priv "the square-root proof offered for the dead circuit"
    (admits deadClaim) isqrtPf
  refuse lenv strongIface (pfx "WeakVkAdmits" :: priv)
    "the weak proof offered for the statement about the circuit without its upper bound"
    (admits underClaim) (.const (prf "under_weak_admitted") [])
  refuse lenv strongIface priv "the debit proof offered for the square-root program"
    (admits (Lean.mkAppN (.const (pfx "Claim.mk") []) #[isqrtClaim.getAppArgs[0]!, debitClaim.getAppArgs[1]!]))
    debitPf
  refuse lenv strongIface priv "the square-root proof offered for the debit program"
    (admits (Lean.mkAppN (.const (pfx "Claim.mk") []) #[debitClaim.getAppArgs[0]!, isqrtClaim.getAppArgs[1]!]))
    isqrtPf

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let diag := args.contains "--diagnose"
  let only := (args.dropWhile (· != "--only")).drop 1 |>.head?
  let out := (args.filter (fun a => !a.startsWith "--" && some a != only)).headD "."
  let want := fun (stem : String) => only.all (· == stem)
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := `PanZk.ZkLean.VkRefinement }] {} (trustLevel := 1024)
  let priv := privNames lenv
  IO.println s!"{priv.length} private constants"
  if args.contains "--refusals" then
    refusals lenv priv
    return 0
  if only.isNone && !diag then refusals lenv priv
  let mut face : Option (String × String) := none
  let mut pubs : Array (Array Nat) := #[]
  let mut strong : Array (String × Nat × Exported) := #[]
  if want "zklean_vkrefine_isqrt" then
    if (lenv.find? (prf "isqrt_admitted")).isSome then
      let x ← ok "export isqrt" (exportStatement lenv strongIface priv (prf "isqrt_admitted") 400)
      strong := strong.push ("zklean_vkrefine_isqrt", 400, x)
  for k in debitCounts do
    for (stem, thm) in [(s!"zklean_vkrefine_debit{k}", "debit_admitted"),
        (s!"zklean_vkrefine_debitnaive{k}", "debit_naive_admitted")] do
      if want stem then
        let (goal, pf) ← instance2 lenv (prf thm) k debitAmount
        let x ← ok s!"export {stem}" (exportTerm lenv strongIface priv goal pf (fuelFor k))
        strong := strong.push (stem, fuelFor k, x)
  for (stem, fuel, x) in strong do
    if diag then
      IO.println s!"-- {stem}"
      diagnose x fuel
      continue
    let f ← emit check out stem fuel x
    let fc := (zlface f (← idOf x (pfx "VkAdmits")), zlnames x)
    match face with
    | none => face := some fc
    | some fc0 =>
      unless fc0 == fc do throw (IO.userError s!"{stem} does not share the interface prefix")
    if pubs.contains f.pubIo then throw (IO.userError s!"{stem}: two claims, one statement")
    pubs := pubs.push f.pubIo
  -- the weakened interface and its one statement
  if want "zklean_vkrefine_under_weak" then
    let weakThm := prf "under_weak_admitted"
    let xw ← ok "export weak" (exportStatement lenv weakIface priv weakThm 400)
    if diag then
      IO.println "-- zklean_vkrefine_under_weak"
      diagnose xw 400
    else
      let fw ← emit check out "zklean_vkrefine_under_weak" 400 xw
      put check s!"{out}/zklean_vkrefine_weak.zlface" (zlface fw (← idOf xw (pfx "WeakVkAdmits"))).toUTF8
      put check s!"{out}/zklean_vkrefine_weak.zlnames" (zlnames xw).toUTF8
  if let some (fc, names) := face then
    put check s!"{out}/zklean_vkrefine.zlface" fc.toUTF8
    put check s!"{out}/zklean_vkrefine.zlnames" names.toUTF8
  if only.isNone && !diag then
    if face.isNone then throw (IO.userError "no statement over the interface")
  return 0

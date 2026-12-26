-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ExportFiles
import PanZk.ZkLean.AgileVerifierEnv
import PanZk.ZkLean.EnvExport
import PanZk.ZkLean.EnvGrounded

/-! `zklean-agile-emit [--check] [--only NAME] OUTDIR`, `zklean-agile-emit [--check] --env FILE`: export the statements about a cell's verifier (`PanZk.ZkLean.AgileVerifier`) through
ZkLean. `statements` lists them. For each `NAME`:

* `zklean_agile_NAME.zlpub`: its public words (`ZLPUB` v1).

Alongside those, `zklean_agile_proofs.export` (`lean4export` 0.1.4) holds `AgileVerifierEnv.env`
together with the private `Proofs.*` definitions, lemmas, and the eleven instantiated statements
`PanZk.ZkLean.AgileVerifier.Export.<NAME>` for sharded `DRGLINK/BUS/v1` proving (`ZoleanCertDag`)
under the pinned `AgileVerifierEnv.env` root.

The five statement formers are over one environment, `AgileVerifierEnv.env`, about which `PanZk.ZkLean.AgileVerifierConsistency` proves that a
derivation of a statement makes it true. An interface file names the constant at the head of its goals, so there is one for each former:
`zklean_agile.zlface` for `AdmitsVerifier`, `zklean_agile_{caged,refines,migrates,pareto}.zlface` for the others. They differ in the line `head` and in
nothing else. `zklean_agile.zlnames` has the ids of the constants.

Every constant of the namespaces `Proofs` is private. Before anything is written, the exported environment is compared with
`AgileVerifierEnv.env` and each goal with `goalE`, `goalCagedE`, `goalRefinesE`, `goalMigratesE` or `goalParetoE` of its arguments; each statement is
checked with `statementOk`; and ZkLean must refuse the proof of one implementation offered for another's statement, a proof of `CagedVerifier` offered
for `AdmitsVerifier`, a proof about one pair of verifiers offered for the pair the other way round, and a proof with the programs of a pair offered for
the same pair with those programs exchanged. With `--check` nothing is written: every file must exist with exactly these bytes.

With `--env FILE` it exports the statement formers alone and writes the names, the values and `entries` of `AgileVerifierEnv` into `FILE`, which is that
module's source. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport
open PanZk.ZkLean.ExportFiles

namespace AgileVerifierEmit

def ns : Name := `PanZk.ZkLean.AgileVerifier

/-- The statement formers, with the interface file of each. -/
def formers : List (Name × String) :=
  [(ns ++ `AdmitsVerifier, "zklean_agile"), (ns ++ `CagedVerifier, "zklean_agile_caged"), (ns ++ `Refines, "zklean_agile_refines"),
   (ns ++ `Migrates, "zklean_agile_migrates"), (ns ++ `ParetoEquiv, "zklean_agile_pareto")]

def iface : List Name :=
  [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, ``PanZk.ZkLean.VaultFloor.num] ++ formers.map (·.1)

/-- No external verifier is permitted. -/
def noneE : Lean.Expr := .const ``AgileVerifier.Lbls.nil []

/-- What is exported: the name of the files, the theorem and its arguments. `tree` is the layout of `tree_admitted`: its commitment, view and
invariant. -/
def statements (tree : List Lean.Expr) : List (String × String × List Lean.Expr) :=
  [("direct", "direct_admitted", [noneE]),
   ("tree", "tree_admitted", [noneE]),
   ("fold_refines", "fold_refines", []),
   ("fold", "fold_admitted", [noneE]),
   ("migrate_a_b", "migrate_a_b", []),
   ("migrate_b_a", "migrate_b_a", []),
   ("migrate_same", "migrate_same", tree),
   ("pareto_a_b", "pareto_a_b", []),
   ("pareto_b_a", "pareto_b_a", []),
   ("dead_caged", "dead_caged", [noneE]),
   ("attested", "attested_admitted", [])]

def fuel : Nat := 6000
/-- For the proofs that must be refused: enough to find the certificates of the statements' own. -/
def fuelOfRefusals : Nat := 200

/-! ## Reading a goal's arguments -/

open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Ports Lbls)

/-- The constructor or former at the head of a term, and its arguments. -/
def headOf (e : Lean.Expr) : Name × List Lean.Expr := (e.getAppFn.constName, e.getAppArgs.toList)

partial def natOf (e : Lean.Expr) : Option Nat := match headOf e with
  | (``Nat.zero, []) => some 0
  | (``Nat.succ, [n]) => return (← natOf n) + 1
  | _ => none

partial def bitsOf (e : Lean.Expr) : Option Bits := match headOf e with
  | (``Bits.nil, []) => some .nil
  | (``Bits.b0, [b]) => return .b0 (← bitsOf b)
  | (``Bits.b1, [b]) => return .b1 (← bitsOf b)
  | _ => none

partial def tmOf (e : Lean.Expr) : Option Tm := match headOf e with
  | (``Tm.lit, [b]) => return .lit (← bitsOf b)
  | (``Tm.reg, [r]) => return .reg (← natOf r)
  | (``Tm.rd, [t, i]) => return .rd (← tmOf t) (← tmOf i)
  | (``Tm.hash, [a, b]) => return .hash (← tmOf a) (← tmOf b)
  | (``Tm.add, [a, b]) => return .add (← tmOf a) (← tmOf b)
  | (``Tm.mul, [a, b]) => return .mul (← tmOf a) (← tmOf b)
  | (``Tm.op, [o, a, b]) => return .op (← bitsOf o) (← tmOf a) (← tmOf b)
  | (``Tm.sig, [k, m, r, s]) => return .sig (← tmOf k) (← tmOf m) (← tmOf r) (← tmOf s)
  | (``Tm.ext, [k]) => return .ext (← natOf k)
  | _ => none

partial def fmOf (e : Lean.Expr) : Option Fm := match headOf e with
  | (``Fm.tt, []) => some .tt
  | (``Fm.eq, [a, b]) => return .eq (← tmOf a) (← tmOf b)
  | (``Fm.and, [f, g]) => return .and (← fmOf f) (← fmOf g)
  | (``Fm.or, [f, g]) => return .or (← fmOf f) (← fmOf g)
  | _ => none

partial def codeOf (e : Lean.Expr) : Option Code := match headOf e with
  | (``Code.set, [t]) => return .set (← tmOf t)
  | (``Code.assert, [f]) => return .assert (← fmOf f)
  | (``Code.seq, [c, d]) => return .seq (← codeOf c) (← codeOf d)
  | (``Code.loop, [n, c]) => return .loop (← bitsOf n) (← codeOf c)
  | _ => none

partial def tmsOf (e : Lean.Expr) : Option Tms := match headOf e with
  | (``Tms.nil, []) => some .nil
  | (``Tms.cons, [t, r]) => return .cons (← tmOf t) (← tmsOf r)
  | _ => none

partial def portsOf (e : Lean.Expr) : Option Ports := match headOf e with
  | (``Ports.nil, []) => some .nil
  | (``Ports.cons, [k, c, r]) => return .cons (← natOf k) (← bitsOf c) (← portsOf r)
  | _ => none

partial def lblsOf (e : Lean.Expr) : Option Lbls := match headOf e with
  | (``Lbls.nil, []) => some .nil
  | (``Lbls.cons, [k, c, r]) => return .cons (← natOf k) (← codeOf c) (← lblsOf r)
  | _ => none

open PanZk.ZkLean.AgileVerifierEnv in
/-- The goal as the environment's file writes it, from the statement's arguments. -/
def goalOf (e : Lean.Expr) : Option PanZk.ZkLean.Expr := match headOf e with
  | (``AgileVerifier.AdmitsVerifier, [p, x, per, c, vk, n, b, com, view, inv, l]) =>
    return goalE (← portsOf p) (← natOf x) (← lblsOf per) (← codeOf c) (← tmsOf vk) (← natOf n) (← bitsOf b) (← tmOf com) (← tmsOf view) (← fmOf inv)
      (← lblsOf l)
  | (``AgileVerifier.CagedVerifier, [p, per, c, vk, n, b, com, view, inv, l]) =>
    return goalCagedE (← portsOf p) (← lblsOf per) (← codeOf c) (← tmsOf vk) (← natOf n) (← bitsOf b) (← tmOf com) (← tmsOf view) (← fmOf inv)
      (← lblsOf l)
  | (``AgileVerifier.Refines, [c, vk, n, b, spec]) =>
    return goalRefinesE (← codeOf c) (← tmsOf vk) (← natOf n) (← bitsOf b) (← codeOf spec)
  | (``AgileVerifier.Migrates, [c, vk, n, b, com, view, inv, com', view', inv']) =>
    return goalMigratesE (← codeOf c) (← tmsOf vk) (← natOf n) (← bitsOf b) (← tmOf com) (← tmsOf view) (← fmOf inv) (← tmOf com') (← tmsOf view')
      (← fmOf inv')
  | (``AgileVerifier.ParetoEquiv, [p, c, vk, com, view, inv, c', vk', com', view', inv', to, nxt, wit, back, nxt', wit']) =>
    return goalParetoE (← portsOf p) (← codeOf c) (← tmsOf vk) (← tmOf com) (← tmsOf view) (← fmOf inv) (← codeOf c') (← tmsOf vk') (← tmOf com')
      (← tmsOf view') (← fmOf inv') (← tmsOf to) (← tmsOf nxt) (← tmsOf wit) (← tmsOf back) (← tmsOf nxt') (← tmsOf wit')
  | _ => none

/-- An interface file without the line that names the head. -/
def headless (face : String) : List String := (face.splitOn "\n").filter (!·.startsWith "head ")

/-- Reuse the kernel exporter with the declarations already written. A private name becomes
a reference to an earlier declaration in the prover's file. The sealed interface prevents
the exporter from silently adding any other constant. -/
def lowerClosed (lenv : Lean.Environment) (st : LeanExport.St)
    (lps : List Lean.Name) (e : Lean.Expr) : Except String ZExpr :=
  ((trExpr (LParams.ofNames lps) [] 0 e).run (lenv, { priv := [] })).run' st

/-- Build only the public prefix tables (`L`, `E`, `F`, `pubIo`) matching `flattenRows` byte-for-byte,
without running `proveFlat`. -/
def emitPubPrefix (env : PanZk.ZkLean.Env) (goal : ZExpr) (pubSpecs : Array PubSpec) :
    Except String Flat := do
  let pre : PanZk.ZkLean.SlabEmit.Prover.M (Nat × Nat × Nat) := do
    let _ ← lvlRow .zero
    for spec in pubSpecs do let _ ← pubRow spec env
    let s ← get
    let g ← exprRow goal
    modify fun s => { s with sealed := true }
    return (s.L.size, s.E.size, g)
  let ((ifaceL, ifaceE, goalH), st) ← pre.run {}
  let pubL := st.L.size
  let pubE := st.E.size
  let pubF := st.pubRows.size
  let bitsL := max 1 (ceilLog2 pubL)
  let bitsE := max 1 (ceilLog2 (pubE + 1))
  let bitsF := max 1 (ceilLog2 (pubF + 1))
  let sh : PanZk.ZkLean.SlabEmit.ZkLeanShape := ⟨bitsL, bitsE, bitsF, pubL, pubE, pubF⟩
  let pubRows := st.pubRows.map (·.map (resolve pubF))
  let pubIo := (st.L.extract 0 pubL).flatten ++ (st.E.extract 0 pubE).flatten ++
    (pubRows.extract 0 pubF).flatten ++ #[goalH]
  return ⟨sh, st.L, st.E, pubRows, #[], #[], #[], pubIo, ifaceL, ifaceE, pubF⟩

def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let only := (args.dropWhile (· != "--only")).drop 1 |>.head?
  let envFile := (args.dropWhile (· != "--env")).drop 1 |>.head?
  let out := (args.filter (fun a => !a.startsWith "--" && some a != only)).headD "."
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let priv := privNames lenv [ns, `PanZk.ZkLean.VaultFloor, `PanZk.ZkLean.VkRefinement]
  if let some file := envFile then
    let x ← ok "export the statement formers" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) fuel)
    putEnvSource check file (← ok file (envSource x KernelPrelude.prelude "prelude" [(ns ++ `holds, "InvHolds")]))
    IO.println s!"{file}: {x.order.size} declared constants"
    return 0
  let refusals : IO Unit := do
    unless only.isNone || only == some "refusals" do return
    let (direct, own) ← instanceOf lenv ns "direct_admitted" #[noneE]
    let (_, tree) ← instanceOf lenv ns "tree_admitted" #[noneE]
    refuse lenv iface priv "the proof about the tree offered for the chain" direct tree fuelOfRefusals
    let (caged, dead) ← instanceOf lenv ns "dead_caged" #[noneE]
    let (pair, there) ← instanceOf lenv ns "pareto_a_b" #[]
    let (rev, back) ← instanceOf lenv ns "pareto_b_a" #[]
    -- At that depth the search finds what there is to find.
    for (what, goal, pf) in [("the chain", direct, own), ("the verifier that accepts nothing", caged, dead), ("the pair", pair, there),
        ("the pair the other way round", rev, back)] do
      let x ← ok what (exportTerm lenv iface priv goal pf fuelOfRefusals)
      if (PanZk.ZkLean.Prover.proveM x.env [] fuelOfRefusals [] x.proof x.goal).isNone then throw (IO.userError s!"no certificate of the own proof about {what}")
    let (``AgileVerifier.CagedVerifier, ports :: rest) := headOf caged | throw (IO.userError "dead_caged is not about CagedVerifier")
    refuse lenv iface priv "the proof without a way out offered for the verifier that accepts nothing"
      (Lean.mkAppN (.const ``AgileVerifier.AdmitsVerifier []) (ports :: .const ``Nat.zero [] :: rest).toArray) dead fuelOfRefusals
    refuse lenv iface priv "the proof about the tree and the chain offered for the chain and the tree" pair back fuelOfRefusals
    refuse lenv iface priv "the proof about the chain and the tree offered for the tree and the chain" rev there fuelOfRefusals
    let args := pair.getAppArgs
    unless pair.getAppFn.constName == ``AgileVerifier.ParetoEquiv && args.size == 17 do throw (IO.userError "pareto_a_b is not about ParetoEquiv")
    refuse lenv iface priv "the proof about a pair offered for the pair with its programs exchanged"
      (Lean.mkAppN pair.getAppFn (args.extract 0 11 ++ args.extract 14 17 ++ args.extract 11 14)) there fuelOfRefusals
  let refused ← IO.asTask refusals .dedicated
  let base ← ok "export agile interface" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) fuel)
  unless base.env == AgileVerifierEnv.env do throw (IO.userError "agile interface is not AgileVerifierEnv.env")
  unless EnvGrounded.ordered base.env.consts do throw (IO.userError "a constant of the interface comes before one it is defined by")
  let mut ids : Std.HashMap Lean.Name Nat := {}
  for (n, i) in base.order do ids := ids.insert n i
  let closed : LeanExport.St := { ids, order := base.order, sealed := true }
  let (tree, _) ← instanceOf lenv ns "tree_admitted" #[noneE]
  let allStmts := statements (tree.getAppArgs.extract 7 10).toList
  let todo := allStmts.filter fun (name, _) => only.all (· == name)
  let mut faces : List (Name × String) := []
  let mut stmtGoals : Array (String × Lean.Expr × Lean.Expr) := #[]
  for (name, thm, args) in todo do
    let t₀ ← IO.monoMsNow
    let (goal, pf) ← instanceOf lenv ns thm args.toArray
    let zgoal ← ok s!"lower goal {name}" (lowerClosed lenv closed [] goal)
    unless goalOf goal == some zgoal do throw (IO.userError s!"{name}: the goal is not the one AgileVerifierEnv writes of its arguments")
    let f ← ok name (emitPubPrefix base.env zgoal base.pubSpecs)
    unless statementOk f.shape base.env f.pubWords do throw (IO.userError s!"{name}: statementOk refuses")
    put check s!"{out}/zklean_agile_{name}.zlpub" (zlpub f).toUTF8
    let former := goal.getAppFn.constName
    let face := zlface f (← idOf base former)
    match faces.find? (·.1 == former) with
    | some (_, seen) => unless seen == face do throw (IO.userError s!"{name} does not share the interface prefix")
    | none =>
      if let some (_, seen) := faces.head? then
        unless headless seen == headless face do throw (IO.userError s!"{name}: the interfaces differ in more than the head")
      let some (_, file) := formers.find? (·.1 == former) | throw (IO.userError s!"{name}: {former} is no statement former")
      if faces.isEmpty then put check s!"{out}/zklean_agile.zlnames" (zlnames base).toUTF8
      faces := (former, face) :: faces
      put check s!"{out}/{file}.zlface" face.toUTF8
    stmtGoals := stmtGoals.push (name, goal, pf)
    IO.println s!"{name}: pubIo {f.pubIo.size} words; {(← IO.monoMsNow) - t₀} ms"
  IO.ofExcept refused.get
  -- Emit `zklean_agile_proofs.export` (`lean4export` 0.1.4) holding `AgileVerifierEnv.env` plus the
  -- topological closure of private `Proofs.*` declarations and all instantiated agile statements.
  if only.isNone then
    let mut privOrdered : Array Lean.Name := #[]
    let mut privSeen : Std.HashSet Lean.Name := {}
    for (_, _, pf) in stmtGoals do
      let cl ← ok "privClosure" (privClosure lenv priv pf)
      for n in cl do
        unless privSeen.contains n do
          privSeen := privSeen.insert n
          privOrdered := privOrdered.push n
    let mut nextId : Nat := base.order.foldl (fun m (_, i) => max m i) 0 + 1
    let mut fullConsts := base.env.consts
    let mut extended := closed
    for n in privOrdered do
      let (lps, ty, val, isThm) ← match lenv.find? n with
        | some (.defnInfo dv) => pure (dv.levelParams, dv.type, dv.value, false)
        | some (.thmInfo tv) => pure (tv.levelParams, tv.type, tv.value, true)
        | _ => throw (IO.userError s!"private {n} is not a def or thm")
      let zty ← ok s!"lower ty {n}" (lowerClosed lenv extended lps ty)
      let zv ← ok s!"lower val {n}" (lowerClosed lenv extended lps val)
      let cid := nextId
      nextId := nextId + 1
      extended := { extended with ids := extended.ids.insert n cid, order := extended.order.push (n, cid) }
      let lpIds := List.range lps.length
      let kind := if isThm then PanZk.ZkLean.ConstKind.thm zv else PanZk.ZkLean.ConstKind.defn zv
      fullConsts := ⟨cid, lpIds, zty, kind⟩ :: fullConsts
    for (name, goal, pf) in stmtGoals do
      let expName := ns ++ `Export ++ name.toName
      let zgoal ← ok s!"lower stmt goal {name}" (lowerClosed lenv closed [] goal)
      let zpf ← ok s!"lower stmt proof {name}" (lowerClosed lenv extended [] pf)
      let cid := nextId
      nextId := nextId + 1
      extended := { extended with ids := extended.ids.insert expName cid, order := extended.order.push (expName, cid) }
      fullConsts := ⟨cid, [], zgoal, PanZk.ZkLean.ConstKind.thm zpf⟩ :: fullConsts
    let fullEnv : PanZk.ZkLean.Env := { base.env with consts := fullConsts }
    let (expText, _) ← ok "export agile proofs" (PanZk.ZkLean.EnvExport.exportEnv fullEnv extended.order.toList)
    put check s!"{out}/zklean_agile_proofs.export" expText.toUTF8
    IO.println s!"zklean_agile_proofs.export: {base.order.size} public + {privOrdered.size} private + {stmtGoals.size} statements ({expText.utf8ByteSize} bytes)"
  return 0

end AgileVerifierEmit

def main (args : List String) : IO UInt32 := AgileVerifierEmit.run args

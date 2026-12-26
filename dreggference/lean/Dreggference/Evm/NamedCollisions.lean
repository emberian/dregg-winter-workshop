-- SPDX-License-Identifier: AGPL-3.0-or-later
import OleanAudit.Checks
import Dreggference.Evm.BlockFlat
import Dreggference.Evm.BlockAccess
import Dreggference.Evm.Weth9BlockCircuit
import Dreggference.Evm.Weth9TxCall
import Dreggference.Evm.Weth9Block
import Dreggference.Evm.TxSigCircuit
import Dreggference.Evm.TxPlainCycle
import Dreggference.Evm.TrieCall
import Dreggference.Evm.FinalizedRun

/-!
# The Ethereum statements name the inputs whose collision they allow

Two different inputs with one Keccak-256 or SHA-256 digest exist by counting, so a theorem that
ends in "or some collision exists" (`StateTrie.Collision`, `Ssz.Collision`) says nothing, and one
that assumes no collision exists assumes something false. The theorems of the EVM's trie, block
and transaction proofs and of the light client end instead in a clash among a list of inputs that
their objects hashed (`StateTrie.Clash`, `Ssz.Clash`, `Dsig.CollisionIn`), which is false for any
list anyone can compute.

`#no_unlocated_collision` reads every declaration of the modules under `Dreggference` that this
file imports, and refuses to elaborate when one states or assumes a collision nobody located: the
statement of a theorem or of one of its premises (a premise such as `∀ st, ¬ Collision → P st` is
satisfied for the wrong reason), the body of a definition of a proposition, a field of a structure
or a constructor of an inductive predicate. The pattern is `olean-audit`'s
`shape[unlocated-collision]` (`OleanAudit.Shape.claimsCollision`: `P ∨ C` or `¬ C → P` where `C` is only
`∃ x y, x ≠ y ∧ H x = H y`, also inside the project's own definitions). Building the project runs
it.
-/

namespace Dreggference.Evm.NamedCollisions
open Lean Elab Command Meta

/-- Non-internal declarations of imported modules under `Dreggference`. -/
private def dreggferenceDecls (env : Environment) : Array (Name × ConstantInfo) := Id.run do
  let mut decls := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Dreggference).isPrefixOf m do continue
    for n in d.constNames do
      if n.isInternal then continue
      let some ci := env.find? n | continue
      decls := decls.push (n, ci)
  return decls

/-- Where a declaration's statement, one of its premises, a defined proposition's body or a
structure's field states or assumes a collision nobody located. -/
def unlocatedIn (env : Environment) (isOurs : Name → Bool) (hidden : NameSet) (ci : ConstantInfo) : MetaM (Option String) := do
  let check (e : Expr) : MetaM (Option String) := OleanAudit.Shape.claimsCollision env isOurs hidden 6 [] e
  let premises (t : Expr) : MetaM (Option String) := forallTelescope t fun xs _ => do
    for x in xs do
      if let some w ← check (← inferType x) then return some s!"takes a premise that {w}"
    return none
  match ci with
  | .thmInfo d =>
    if let some w ← check d.type then return some w
    premises d.type
  | .defnInfo d =>
    if d.type.getForallBody.isProp then
      lambdaTelescope d.value fun _ body => check body
    else return none
  | .ctorInfo c => premises c.type
  | _ => return none

/-- Every declaration of a module under `Dreggference` in the environment that states or assumes a
collision nobody located, with what it does. -/
def unlocated (env : Environment) : MetaM (Array (Name × String) × NameSet) := do
  let isOurs := OleanAudit.inScope env #[`Dreggference]
  let decls := dreggferenceDecls env
  let hidden ← OleanAudit.Shape.hiddenCollisions env decls
  let mut out := #[]
  let mut seen : NameSet := {}
  for (n, ci) in decls do
    seen := seen.insert n
    if let some w ← unlocatedIn env isOurs hidden ci then out := out.push (n, w)
  return (out.qsort (fun a b => a.1.toString < b.1.toString), seen)

/-- Refuse to elaborate while a declaration under `Dreggference` that this file imports states or
assumes a collision nobody located. -/
elab "#no_unlocated_collision" : command => do
  let env ← getEnv
  let (found, seen) ← liftTermElabM (unlocated env)
  for n in [``BlockTrie.block_root, ``BlockFlat.block_flat, ``TxTreeStmt.rootCore,
      ``Dreggference.Finality.EthereumChain.receipt_final, ``Weth9BlockCircuit.batch_state] do
    unless seen.contains n do throwError m!"the check did not read {n}"
  logInfo m!"read {seen.size} declarations"
  unless found.isEmpty do
    throwError m!"{found.size} declaration(s) state or assume a collision nobody located:\n" ++
      MessageData.joinSep (found.toList.map fun (n, w) => m!"{n} {w}") "\n"

#no_unlocated_collision

/-! The check refuses the two shapes: a conclusion with an unnamed collision among its
alternatives, and a premise that is satisfied by assuming none exists. -/

theorem probeConcludes : True ∨ StateTrie.Collision := .inl trivial

theorem probeAssumes (_h : ∀ n : Nat, ¬ StateTrie.Collision → n = n) : True := trivial

/-- Fail unless `unlocatedIn` reports each named declaration of this file. -/
elab "#refuses " ns:ident* : command => do
  let env ← getEnv
  let isOurs := OleanAudit.inScope env #[`Dreggference]
  let hidden ← liftTermElabM (OleanAudit.Shape.hiddenCollisions env (dreggferenceDecls env))
  for n in ns do
    let name ← liftCoreM (realizeGlobalConstNoOverload n)
    let some ci := env.find? name | throwError m!"{name} is not declared"
    let r ← liftTermElabM (unlocatedIn env isOurs hidden ci)
    if r.isNone then throwError m!"{name} states or assumes an unnamed collision and was not refused"

#refuses probeConcludes probeAssumes

end Dreggference.Evm.NamedCollisions

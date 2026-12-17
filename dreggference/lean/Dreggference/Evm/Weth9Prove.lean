-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Relation
import Dreggference.Evm.LowerPath

/-!
# The circuit of WETH9's successful `transfer`

`transferSpec` is the path of `transferRel` that passes both checks (no value sent; balance at
least the amount): its conditions, its atoms, its two entry reads, its two writes and its
return word, planned by `Expr.plan`. `transferCircuit` is that path built by `lowerPath`.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
set_option autoImplicit false

/-- The outputs of a branch-free path: each write's key and value, then the returned words. -/
def outsOf (t : Tree) : List Expr :=
  (t.writes.flatMap fun (k, v) => [k, v]) ++ ((t.retData.map Data.toList).getD [])

def specOf (cs : List (Expr × Bool)) (t : Tree) : PathSpec :=
  let outs := outsOf t
  { plan := (cs.map Prod.fst ++ outs).foldl (fun p e => e.plan p) {}, conds := cs, outs := outs }

/-- The branch directions of the successful transfer. -/
def transferDirs : List Bool := [true, true]

def transferPath : List (Expr × Bool) × Tree := (transferRel.walk transferDirs).getD ([], .invalid)

def transferSpec : PathSpec := specOf transferPath.1 transferPath.2

set_option maxRecDepth 100000 in
theorem transferPath_some : (transferRel.walk transferDirs).isSome = true := by decide +kernel

theorem transfer_walk : transferRel.walk transferDirs = some transferPath := by
  unfold transferPath
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp transferPath_some
  rw [hp]; rfl

set_option maxRecDepth 100000 in
theorem transferSpec_ok : transferSpec.Ok = true := by decide +kernel

def transferCircuit : SlabCircuit := SlabM.build (lowerPath transferSpec)

end Dreggference.Evm.Weth9

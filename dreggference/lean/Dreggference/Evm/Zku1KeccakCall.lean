-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Zku1SemVmVerifier
import Dreggference.Evm.EvmStraight
import Dreggference.Evm.Keccak256Jaune

namespace Dreggference.Evm.Zku1KeccakCall
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.ViewCall
open Dreggference.Evm.Zku1 (kCUR kL kR kTREE kLVL kPIDX kIDX kI kN kPTR kA kLP kLL kBUF kMaxLeaf
  kMaxPath fKNode fKClimb hKNode hKLeaf hKPathRoot hKVerifyPath zku1Prog)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-- Straight-line code with the call's value and call-data size. -/
def kcore (cv cds : Nat) (cd : Bytes) (n : Nat) (F : Nat → UInt8) (st : List Nat) : Option PS :=
  if n = 0x34 then some (F, cv :: st) else if n = 0x36 then some (F, cds :: st) else pcore cd n F st

def kstep (cv cds : Nat) (cd : Bytes) : PrimOp → PS → Option PS
  | .pushBytes bs, σ => pstep cd (.pushBytes bs) σ
  | .coreOp b, (F, st) => kcore cv cds cd b.toNat F st

def krun (cv cds : Nat) (cd : Bytes) : EvmStmt → PS → Option PS
  | .skip, σ => some σ
  | .prim p, σ => kstep cv cds cd p σ
  | .seq a b, σ => (krun cv cds cd a σ).bind (krun cv cds cd b)
  | _, _ => none

set_option maxRecDepth 100000 in
example (cd : Bytes) (F : Nat → UInt8) : ∃ G, krun 0 200 cd fKNode.body (F, []) = some (G, []) := by
  exact ⟨_, rfl⟩

end Dreggference.Evm.Zku1KeccakCall

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAst
import PanZk.Zkvm.SolanaSquaredAgileSteps
import PanZk.Zkvm.SolanaSquaredAgileDagReceipts
import PanZk.Zkvm.SolanaSquaredAgileDefer
import PanZk.Zkvm.BoundSetSound

/-! Executable account and price comparisons shared by the trace receiver
and the Rust interoperability gate. Keep this layer independent of the
proofs for the other settlement programs. -/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp B nm)
open PanZk.Zkvm.SolanaSquared.AgileWrap (hashBlock)
open PanZk.ZkLean.SemVmBook (Sponge64)
open PanZk.ZkLean.KernelPrelude (bitsE)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierEnv (portsE lblsE codeE tmsE tmE fmE)

set_option autoImplicit false

/-- Materialize the permutation once per block when evaluating the
receiver. The proof and the public statement use Agile's original hash. -/
def block : Sponge64 := fun x =>
  words (BoundSet.compress ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
    ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩)

theorem block_eq : block = hashBlock := by
  unfold block
  rw [BoundSet.compress_eq]
  rfl

abbrev AccountId := PanZk.ZkLean.AgileVerifier.Identity

/-- The book stores the exit and round count as words in commitments.
Only the corresponding goal expressions use an index constructor. -/
def identityName (H : Sponge64) (id : AccountId) : Dg :=
  chain (comp H) [nm H (portsE id.ports), ⟨w64 id.exit, 0#64, 0#64, 0#64⟩, nm H (lblsE id.permitted)]

def verifierFields (H : Sponge64) (v : Impl) : List Dg :=
  [nm H (codeE v.code), nm H (tmsE v.vk), ⟨w64 v.rounds, 0#64, 0#64, 0#64⟩,
    nm H (bitsE v.bound), nm H (tmE v.com), nm H (tmsE v.view), nm H (fmE v.inv), nm H (lblsE v.labels)]

def verifierName (H : Sponge64) (v : Impl) : Dg :=
  chain (comp H) (verifierFields H v)

def heldWith (H : Sponge64) (m : Heap) (force : Dg) (w : Impl) (amount : Word) : Dg :=
  chain (comp H) (heldBlocks (comp H force (verifierName H w))
    (B m 0) (B m 2) amount (B m 1).b (B m 1).c)

def heldName (H : Sponge64) (m : Heap) (v w : Impl) (amount : Word) : Dg :=
  heldWith H m (verifierName H v) w amount

/-- Check register indices structurally, before hashing any unary index.
Use the predicate consumed by the AST reader itself. -/
private def regTm : (t : Tm) → Decidable (Ast.RegTm t)
  | .lit _ | .ext _ => isTrue trivial
  | .reg i => Nat.decLt i _
  | .rd a b | .hash a b | .add a b | .mul a b | .op _ a b =>
    @instDecidableAnd _ _ (regTm a) (regTm b)
  | .sig a b c d => @instDecidableAnd _ _ (regTm a)
    (@instDecidableAnd _ _ (regTm b) (@instDecidableAnd _ _ (regTm c) (regTm d)))

private def regFm : (f : Fm) → Decidable (Ast.RegFm f)
  | .tt => isTrue trivial
  | .eq a b => @instDecidableAnd _ _ (regTm a) (regTm b)
  | .and a b | .or a b => @instDecidableAnd _ _ (regFm a) (regFm b)

def regCode : (c : Code) → Decidable (Ast.RegCode c)
  | .set t => regTm t
  | .assert f => regFm f
  | .seq c d => @instDecidableAnd _ _ (regCode c) (regCode d)
  | .loop _ c => regCode c

def registersFit (v : Impl) : Bool := @decide _ (regCode v.code)

theorem checked_registers {v : Impl} (ok : registersFit v = true) : Ast.RegCode v.code :=
  @of_decide_eq_true _ (regCode v.code) ok

#assert_std_axioms checked_registers

/-- The same private fields must explain the two public commitments.
The closing leg's signed lamport gain fixes the post-state bounty. -/
def checkAccount (m : Heap) (id : AccountId) (im w new : Impl) (post : Dg) (d0 left : Word) : Bool :=
  registersFit im && registersFit new && registersFit w &&
  decide (id.exit < 2^64) && decide (im.rounds < 2^64) && (w.rounds == 0) && (new.rounds == 0) &&
  (B m 22 == verifierName block im) && (B m 23 == verifierName block w) &&
  ((left.toNat : Int) == (B m 1).a.toNat + d0.toInt) && (post == heldName block m new w left)

def prizeFor (m : Heap) (im new : Impl) : Nat :=
  min ((B m 4).c.toNat * (codeSteps im.code - codeSteps new.code)) (B m 1).a.toNat

end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

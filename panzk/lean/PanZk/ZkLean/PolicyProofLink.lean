/-
# PanZk.ZkLean.PolicyProofLink — a policy circuit and a kernel proof joined by a bus commitment

One party shows `P x` with a compiled region. Another shows, by kernel proofs, `Imp → Goal` and `Hyp`.
The two kernel statements are joined by equal 48-byte commitments to the hashes of `Imp` and `Hyp`.
The conclusion names the finite list of blocks hashed: either two of them collide, or the goal has a
proof.
-/
import PanZk.ZkLean.UpgradePolicyProgram
import PanZk.ZkLean.SemVmBookSoundBase

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- Every block hashed to commit to `P₁` and `P₂` on the bus: the nodes of both terms and the two
commitments. -/
def busLinkBlocks (H : Sponge64) (env : Env) (schema : BitVec 64) (P₁ P₂ : Expr)
    (salt₁ salt₂ : Hash256) : List Block64 :=
  exprHashBlocks H env P₁ ++ exprHashBlocks H env P₂ ++
    drglinkBusCommit48Blocks H schema (exprHash H env P₁) salt₁ ++
    drglinkBusCommit48Blocks H schema (exprHash H env P₂) salt₂

/-- The policy holds, and unless two of the listed blocks collide under `H`, the linked statements
are one and the goal has a closed kernel proof. -/
theorem futamura_modusPonens_zolean_bridge_sound {Pub : Type}
    {P : Pub → Prop} {encodePub : Pub → BitVec 64}
    (cp : CompiledSemPred P encodePub)
    (x : Pub) (w : Nat → BitVec 64)
    (hsat : (SemReg.compile cp.src).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile cp.src).statusWord = 0#64)
    (hret : w (SemReg.compile cp.src).ret0Word = 1#64)
    (harg0 : w wArg0 = encodePub x)
    (H : Sponge64) (env : Env) (schema : BitVec 64)
    (Imp Hyp Goal pfMeta pfFast : Expr) (salt₁ salt₂ : Hash256)
    (hb1 : exprBounded64 Imp) (hb2 : exprBounded64 Hyp)
    (hClosedGoal : Goal.bvarRange = 0)
    (hMetaCert : HasType ⟨env, []⟩ [] pfMeta (.forallE Imp Goal))
    (hFastCert : HasType ⟨env, []⟩ [] pfFast Hyp)
    (hBusLink : drglinkBusCommit48 H schema (exprHash H env Imp) salt₁ =
                drglinkBusCommit48 H schema (exprHash H env Hyp) salt₂) :
    P x ∧ (CollisionAmong H (· ∈ busLinkBlocks H env schema Imp Hyp salt₁ salt₂) ∨
      (Imp = Hyp ∧ ∃ pfGoal, HasType ⟨env, []⟩ [] pfGoal Goal)) := by
  refine ⟨cp.circuit_sound x w hsat hen hok hret harg0, ?_⟩
  refine (modusPonens_busLink48_sound_on (Q := (· ∈ busLinkBlocks H env schema Imp Hyp salt₁ salt₂))
    env schema Imp Hyp Goal pfMeta pfFast salt₁ salt₂
    (fun b h => by simp [busLinkBlocks, h]) (fun b h => by simp [busLinkBlocks, h])
    (fun hInj => exprHash_inj_on hInj env (fun b h => by simp [busLinkBlocks, h])
      (fun b h => by simp [busLinkBlocks, h]) hb1 hb2)
    hClosedGoal hMetaCert hFastCert hBusLink).imp_right ?_
  rintro ⟨hEq, hGoal⟩
  exact ⟨hEq, _, hGoal⟩

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms PanZk.ZkLean.ProofCompiler.futamura_modusPonens_zolean_bridge_sound

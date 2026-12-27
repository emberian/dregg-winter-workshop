import Dsig.Spine.UniformZkByteCount
import Dsig.Piop.PiopZkSoundMain
import Dsig.Infer.Dispute
import Dsig.Infer.Statement

/-!
# Inference step claims and the two verifier experiments

A bad step with matching reported outputs gives an instruction at which
the reported register trace fails. Keep that failure separate from a
violation of the proof system's count. No refinement from a deployed
inference circuit to the integer program is assumed here.

The descriptor verifier and the binary verifier need different counts.
The former extends Fp61. The latter cannot be its challenge field.
-/

namespace Dsig.Spine.UniformZkStep

open Dsig.BinField Dsig.Ir Dsig.Infer Dsig.Piop Dsig.Piop.ZkSound CommRingOps
open Dsig.Piop.Verifier Dsig.Piop.ZkVerifier
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabPiopSound (SlabPlan)
open Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir
open Dsig.Spine.UniformZkByteVerify Dsig.Spine.UniformZkByteCount
open Dsig.Spine.UniformZkVerifySound (UniformPlanSpec zku1CoinSpace zku1SoundnessBound)
open Dsig.Spine.UniformZkCoins (grindCount)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Destination)

set_option autoImplicit false
set_option maxHeartbeats 500000

/-- The embedding premise of piop_zk_extract is impossible at ZKU1's E. -/
theorem no_binary_embedding (ι : Fp61 → E) : ¬ FpHom ι := by
  intro h
  have bad : add (one : Fp61) one = zero := by
    apply h.inj
    rw [h.map_add, h.map_one', h.map_zero', BinPcsVerify.add_self]
  exact (by decide : add (one : Fp61) one ≠ zero) bad

def input (s : Step) (a : StepClaim) :=
  stepInputs s a.tok a.pos a.draw a.invT a.stateIn

/-- Read the state and sampled token directly from an alleged register file. -/
def output (s : Step) (t : Array Int) : List (String × List Int) × Nat :=
  let outs := splitOuts s (s.prog.outs.toList.map fun r => t.getD r 0)
  (outs.filter (fun o => o.1.startsWith "state:"),
    match outs.find? (fun o => o.1 == "tok") with
    | some o => (o.2.headD 0).toNat
    | none => 0)

def traceFault (s : Step) (a : StepClaim) (t : Array Int) : Prop :=
  t.size ≠ s.prog.base s.prog.code.size ∨ output s t ≠ (a.stateOut, a.token) ∨
    ∃ k < s.prog.code.size, ¬ s.prog.HoldsAt (input s a) t k

theorem locate (s : Step) (a : StepClaim) (bad : ¬ a.holds s) (t : Array Int) :
    traceFault s a t := by
  by_cases len : t.size = s.prog.base s.prog.code.size
  · by_cases out : output s t = (a.stateOut, a.token)
    · refine .inr (.inr (fails_somewhere s.prog (input s a) t len ?_))
      intro eq
      rw [eq] at out
      exact bad out
    · exact .inr (.inl out)
  · exact .inl len

/-- Count raw descriptor acceptance, charging separately each accepting
tuple whose emitted claims do not hold, and locate a trace fault if the
descriptor itself admits the false step. -/
theorem descriptor_step_count {F : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
    (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
    (P : List F → Nat → List F) (K : Nat) (hι : FpHom ι)
    (valid : validateDescriptor d = .ok ()) (checks : validateEvalChecks d = .ok ())
    (phase : d.secondPhase = none) (size : dzkOf (3 + max K 1) + 1 ≤ p61)
    (S : List F) (nd : S.Nodup) (s : Step) (a : StepClaim)
    (decode : TableAssignment → Array Int) (bad : ¬ a.holds s) :
    let space := Twist.tuples S (numChallengesZk d)
    let raw := fun u => (verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], u, 0⟩).isOk
    let miss := fun u => raw u && !RunGoodZk ι limb d pub Chat Gc Psi P K u
    (space.filter raw).length * S.length ≤
      zkErr d K * S.length ^ numChallengesZk d + (space.filter miss).length * S.length ∨
      (SatEval d pub Chat ∧ traceFault s a (decode Chat)) := by
  intro space raw miss
  let good := RunGoodZk ι limb d pub Chat Gc Psi P K
  by_cases h : zkErr d K * S.length ^ numChallengesZk d < (space.filter good).length * S.length
  · exact .inr ⟨piop_zk_extract ι limb d pub Chat Gc Psi P K hι valid checks phase size S nd h,
      locate s a bad _⟩
  left
  have sub := Twist.length_filter_mono space raw (fun x => good x || miss x) (by
    intro x _ hx
    change (good x || (raw x && !good x)) = true
    rw [hx]; cases good x <;> rfl)
  have count := Nat.le_trans sub (Dsig.Spine.length_filter_or_le space good miss)
  refine Nat.le_trans (Nat.mul_le_mul_right _ count) ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_of_not_gt h) (Nat.le_refl _)

/-- The same separation for the executable binary verifier. The second
case exhibits a satisfying slab witness with an incorrect decoding.
Eliminating it is the compiler's task for a concrete inference plan. -/
theorem byte_step_count (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (u : UniformPlanSpec) (valid : u.Valid)
    (P : SlabPlan) (F : StatementFamily) (bank : Nat → E)
    (shape : u.row.shapeOk = true) (hp : u.row.shape.proximity.isSome = true)
    (x : Nat → GF2_64)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (hCapacity : ∀ cs, (F.claims cs).length + wordCount (bankClaim (F.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + u.row.shape.wordVars)
    (bind : F.Binds bank u P c (pubIoToBitVecs pubIo) (decoded u.row shape hp x))
    (wordOk : ∀ cs, wcBad u.row (F.claims cs).length (F.wc cs) = false)
    (bf : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (reads (orderings allStates) c pubIo dest A cs η α) ((decoded u.row shape hp x).map BinPcsMember.trueFinal) False)
    (align : ∀ σ ∈ orderings allStates, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = u ∧ BankHolds bank v.replay.queries ∧ F.Follows v bank)
    (s : Step) (a : StepClaim) (decode : (Nat → BitVec 64) → Array Int) (bad : ¬ a.holds s) :
    let coins := zku1CoinSpace u.row (grindCount u.row) (circuitRowVars c) 0 0
    let samples := coinPairs (orderings allStates) (pads u.row)
    let K := concentration samples coins (fiber c pubIo dest A)
    permFrac (fun p inv => (runBytes c pubIo dest A p inv).isOk = true) ≤
      (K : Frac) * zku1SoundnessBound u.row u.row.shape.listBound
        (pubIoToBitVecs pubIo).length (circuitRowVars c) 0 0 ∨
      ∃ w, c.Sat (pubIoToBitVecs pubIo) w ∧ traceFault s a (decode w) := by
  intro coins samples K
  by_cases h : ∃ w, c.Sat (pubIoToBitVecs pubIo) w
  · obtain ⟨w, hw⟩ := h
    exact .inr ⟨w, hw, locate s a bad _⟩
  · exact .inl (perm_unsat_le c pubIo dest A u valid P F bank shape hp x hRows
      hCapacity lens bind wordOk bf align h)

#assert_std_axioms no_binary_embedding locate descriptor_step_count byte_step_count
end Dsig.Spine.UniformZkStep

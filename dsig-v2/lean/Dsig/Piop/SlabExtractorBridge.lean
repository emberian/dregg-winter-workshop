import Dsig.Piop.PiopZkSoundMain
import Dsig.Compiler.SlabPiopSound

/-!
# `Dsig.Piop.SlabExtractorBridge` — composed PIOP → `SlabCircuit.Sat` extraction

`piop_zk_extract` proves that an accepting challenge set larger than `zkErr / |S|` makes the
committed assignment satisfy `SatEval`. `slabClaimsHold_implies_slabCircuitSat` proves that the
four lowered coprocessor relations on a packed bit table give `SlabCircuit.Sat` for `slabTrace`.
This file composes those two theorems without inserting a new soundness error: the acceptance
threshold is exactly the one from `PiopZkSoundMain`.

The interface between the two semantics is `SlabPiopCompilation`. It is the compiler refinement
statement for one circuit/descriptor/public-statement/tuple of committed tables: a satisfying
compiled PIOP assignment yields the four coprocessor relations on the decoded packed bit table.
This is deliberately a relation between the two *existing* semantics, not a premise of the form
`∃ w, SlabCircuit.Sat pubIo w`. The conclusion supplies the actual decoded word trace and checks
all public pins, AND rows, multiplications and lookups.

The falsifier uses a one-word circuit with no private rows. Every private coprocessor obligation
holds on the all-zero table, but extraction for `pubIo = [1]` is impossible when the `pubIoWords`
wiring prefix is omitted. Thus the public-prefix part of `SlabPiopCompilation` is load-bearing.
-/

namespace Dsig.Piop.SlabExtractorBridge

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.BinField Dsig.Ir Dsig.Piop Dsig.Piop.ZkSound CommRingOps
open Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.Twist

set_option autoImplicit false

/-- Refinement of one compiled Slab instance. `Chat` is the PIOP's committed table assignment and
`wTable` is the packed bit table decoded from it. The field says that the *whole* `SatEval`
relation, including its public statement and eval checks, refines to all four lowered relations. -/
structure SlabPiopCompilation (c : SlabCircuit) (plan : SlabPlan) (d : CanonicalDescriptor)
    (pub Chat : TableAssignment) (pubIo : List (BitVec 64)) (wTable : Nat → GF2_64) : Prop where
  decode_sound : SatEval d pub Chat → SlabClaimsHold c plan pubIo wTable

/-- The concrete private witness read off the extracted packed table. -/
def extractedSlabWitness (plan : SlabPlan) (wTable : Nat → GF2_64) : Nat → BitVec 64 :=
  slabTrace plan wTable

section Bridge

variable {F : Type} [LawfulField F] [DecidableEq F]
  (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
  (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (prover : List F → Nat → List F) (K : Nat)

/-- **Composed SlabCircuit knowledge-soundness bridge.** If the modelled `ZkSlab` PIOP prover makes
`verifyZk` accept with all claims holding on strictly more than the explicit `zkErr d K / |S|`
challenge floor, then the extracted committed assignment refines to a packed table whose decoded
word trace satisfies the original `SlabCircuit`. No additional Merkle/transcript-collision branch
is needed at this layer: `RunGoodZk` already assumes the committed assignment and every output claim;
commitment-opening collisions belong to the protocol that constructs that assignment. -/
theorem slab_circuit_knowledge_soundness_bridge
    (c : SlabCircuit) (hwf : c.WF) (plan : SlabPlan) (hplan : plan.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation c plan d pub Chat pubIo wTable)
    (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr d K * S.length ^ numChallengesZk d
      < ((tuples S (numChallengesZk d)).filter
        (RunGoodZk ι limb d pub Chat Gc Psi prover K)).length * S.length) :
    c.Sat pubIo (extractedSlabWitness plan wTable) := by
  have hsat : SatEval d pub Chat :=
    piop_zk_extract ι limb d pub Chat Gc Psi prover K hι hval hvalEv hp2 hK S hS hmany
  exact slabClaimsHold_implies_slabCircuitSat c hwf plan hplan pubIo hlen wTable
    (compilation.decode_sound hsat)

/-- Existential packaging of the same extracted witness. -/
theorem slab_circuit_knowledge_soundness_exists
    (c : SlabCircuit) (hwf : c.WF) (plan : SlabPlan) (hplan : plan.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation c plan d pub Chat pubIo wTable)
    (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr d K * S.length ^ numChallengesZk d
      < ((tuples S (numChallengesZk d)).filter
        (RunGoodZk ι limb d pub Chat Gc Psi prover K)).length * S.length) :
    ∃ w, c.Sat pubIo w := by
  exact ⟨extractedSlabWitness plan wTable,
    slab_circuit_knowledge_soundness_bridge ι limb d pub Chat Gc Psi prover K c hwf plan hplan
      pubIo hlen wTable compilation hι hval hvalEv hp2 hK S hS hmany⟩

end Bridge

/-! ## The public-I/O prefix is load-bearing -/

/-- The three private coprocessor relations plus every wiring relation *except* `pubIoWiring`.
This is precisely the weakened extractor obtained by dropping the public-I/O prefix. -/
def PrivateSlabClaimsHold (c : SlabCircuit) (plan : SlabPlan) (wTable : Nat → GF2_64) : Prop :=
  WordAndHolds c plan wTable ∧ IntMulHolds plan wTable ∧ ShoutHolds c plan wTable ∧
    AllHold (tableBit wTable) (mulWiring plan ++ readWiring c plan ++ shoutWiring c plan)

/-- One public word and no private constraints. Satisfaction requires `w 0 = pubIo[0]`. -/
def publicPinCircuit : SlabCircuit :=
  { numWords := 1, pubIoWords := [0], andRows := [] }

/-- Word zero occupies bits `0 ..< 64`; every other coprocessor layout is empty. -/
def publicPinPlan : SlabPlan :=
  { wordPos := fun i b => 64 * i + b
    projections := []
    mulSlots := []
    mulPos := fun _ _ _ => 0
    reads := []
    columns := []
    arenaPos := fun _ _ _ => 0
    addrPos := fun _ _ _ => 0
    valPos := fun _ _ _ => 0 }

/-- The all-zero packed table. -/
def publicPinTable : Nat → GF2_64 := fun _ => ⟨0, by decide⟩

theorem publicPinPlan_lowers : publicPinPlan.Lowers publicPinCircuit where
  mul_len := rfl
  mul_slot := by intro i r s hr; cases hr
  reads_len := rfl
  read_slot := by intro i rd s hr; cases hr
  read_table := by intro rd hrd; cases hrd
  read_column := by intro i rd hrd; cases hrd
  table_bits := by intro t ht; cases ht
  column_table := by intro col hcol; cases hcol

theorem publicPinCircuit_wf : publicPinCircuit.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    rw [List.mem_singleton.mp hidx]
    exact Nat.zero_lt_one
  · intro r hr; cases hr
  · intro r hr; cases hr
  · intro t ht; cases ht
  · intro rd hrd; cases hrd

theorem publicPinTrace_zero : slabTrace publicPinPlan publicPinTable 0 = 0#64 := by
  unfold slabTrace
  have hz : ∀ b, b < 64 →
      (fun b => tableBit publicPinTable (publicPinPlan.wordPos 0 b)) b = false := by
    intro b _hb
    simp [tableBit, publicPinTable]
  rw [natOfBits_zero 64 hz]

/-- **`#tooth` missing `pubIoWords` prefix.** The weakened private extractor accepts the all-zero
packed table: there are no AND, multiplication, lookup or non-public wiring obligations. Yet the
decoded witness is `w 0 = 0`, while the public statement demands `w 0 = 1`. Therefore no proof of
the weakened extraction statement can yield `SlabCircuit.Sat [1#64]`. -/
theorem tooth_missing_pubIoWords_prefix_breaks_sat_extraction :
    publicPinCircuit.WF ∧ publicPinPlan.Lowers publicPinCircuit ∧
    PrivateSlabClaimsHold publicPinCircuit publicPinPlan publicPinTable ∧
    ¬ publicPinCircuit.Sat [1#64] (extractedSlabWitness publicPinPlan publicPinTable) := by
  refine ⟨publicPinCircuit_wf, publicPinPlan_lowers, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro r hr; cases hr
      · intro k lin hk; cases hk
    · intro k hk; cases hk
    · intro col t hcol; cases hcol
    · intro constraint hconstraint
      simp [mulWiring, readWiring, shoutWiring, flatMapIdx, publicPinCircuit, publicPinPlan]
        at hconstraint
  · intro hsat
    have hp := hsat.2.1 0 (by simp) (by simp [publicPinCircuit])
    change slabTrace publicPinPlan publicPinTable 0 = 1#64 at hp
    rw [publicPinTrace_zero] at hp
    exact (by decide : (0#64 : BitVec 64) ≠ 1#64) hp

/--
info: 'Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slab_circuit_knowledge_soundness_bridge

/--
info: 'Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_soundness_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slab_circuit_knowledge_soundness_exists

/--
info: 'Dsig.Piop.SlabExtractorBridge.tooth_missing_pubIoWords_prefix_breaks_sat_extraction' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms tooth_missing_pubIoWords_prefix_breaks_sat_extraction

end Dsig.Piop.SlabExtractorBridge

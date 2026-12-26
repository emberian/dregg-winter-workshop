-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import Dsig.Compiler.SlabSupercompileCodec

/-!
# A public Word64 policy before and after a bounty

The publisher still has the region. Specialize its fixed arguments, check the
slotted rewrite and drive the remaining loops. Publish all remaining arguments
in order, followed by the results. A finder needs only the flat circuit and
schedule. The receiver can relate the replacement bytes to the original
program without recording the finder's search.
-/

namespace Dsig.Compiler.SlabSupercompilePolicy

open Dsig.Piop Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabSupercompileCodec

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

structure Policy where
  tables : List (List Word64)
  region : RvsdgRegion Word64
  fixed : List Word64

def residual (p : Policy) : RvsdgRegion Word64 :=
  let env := wordEnv p.tables
  specializePubPolicyOnly env p.region p.fixed (RvsdgRewrite.simplify env)

def given (p : Policy) : Nat := (residual p).numInputs

def compile (limit : Nat) (p : Policy) : Option SlabCircuit :=
  RvsdgLoops.ofRegion limit p.tables (List.range (given p)) (residual p)

/-- The arguments after specialization and the results of the *original* region. -/
def Statement (p : Policy) (pub : List Word64) : Prop :=
  ∃ args, args.length = given p ∧
    pub = args ++ (evalRegion (wordEnv p.tables) p.region (p.fixed ++ args) []).1

theorem compile_iff {limit : Nat} {p : Policy} {a : SlabCircuit}
    (ha : compile limit p = some a) (pub : List Word64) :
    (∃ w, a.Sat pub w) ↔ Statement p pub := by
  unfold compile at ha
  rw [RvsdgLoops.ofRegion_sat_iff ha]
  refine exists_congr fun args => and_congr_right fun hl => ?_
  have he := specializePubPolicyOnly_eval_eq (wordEnv p.tables) p.region p.fixed [] args
    (RvsdgRewrite.simplify (wordEnv p.tables)) []
  simp only [List.nil_append, List.append_nil] at he
  have positions : (List.range (given p)).map (fun i => args.getD i 0#64) = args := by
    change args.length = given p at hl
    apply List.ext_getElem (by simp [hl])
    intro i h h'
    simp [h']
  unfold RvsdgSlab.pubOf
  rw [positions, residual, he]

/-- The very schedule decoded from the offer computes the replacement's
witness from the argument prefix. Conversely, satisfying the replacement
requires the original outputs. -/
theorem upgrade_iff {limit : Nat} {p : Policy} {a : SlabCircuit}
    (ha : compile limit p = some a) (fits : a.FitsU32)
    {new ord passes : ByteArray} {costs}
    (ok : checkUpgradeFrom (given p) (encodeSlabCircuitSlbc a) new ord passes = some costs) :
    ∃ b ins ds, decodeSlabCircuitSlbc new = some b ∧ whole order ord = some (ins, ds) ∧
      (Circuit.mk b []).runOkFast (fun _ => none) (ins.map Prod.fst) ds = true ∧
      ∀ pub, Statement p pub ↔ ∃ w, b.Sat pub w ∧ ∀ i, i < b.numWords →
        (Circuit.mk b []).run (fun _ => none) ds (promptMemory b (given p) pub) i = w i := by
  have dec := decodeSlabCircuitSlbc_encode a fits
  obtain ⟨a', b, ins, ds, _, ea, eb, eo, _, _, same, hr, _⟩ :=
    checkUpgrade_same (checkUpgradeFrom_run ok).1
  rw [dec] at ea
  cases ea
  refine ⟨b, ins, ds, eb, eo, hr, fun pub => ?_⟩
  rw [← compile_iff ha]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨b', ins', ds', v, eb', eo', hv⟩ := checkUpgradeFrom_execute ok dec hw
    rw [eb] at eb'
    rw [eo] at eo'
    cases eb'
    cases eo'
    exact ⟨v, hv⟩
  · rintro ⟨w, hw, _⟩
    obtain ⟨v, hv, _⟩ := (same pub).mpr ⟨w, hw, by simp⟩
    exact ⟨v, hv⟩

#assert_std_axioms compile_iff upgrade_iff

/-- Emit a listing only when its own bytes pass the same prompt and
execution checks that a replacement must pass. -/
def listing (limit : Nat) (p : Policy) : Option (ByteArray × ByteArray) := do
  let a ← compile limit p
  let c := Circuit.mk a []
  let inputs := List.range (given p)
  let slbc := encodeSlabCircuitSlbc a
  let slrn := encodeRun c (inputs.map fun i => (i, i)) (c.schedule inputs)
  let _ ← checkUpgradeFrom (given p) slbc slbc slrn (pushU32LE ByteArray.empty 0)
  return (slbc, slrn)

private def products : Policy :=
  ⟨[], .mk 3 none [.simple (.mul (.input 0) (.input 2)), .simple (.mul (.input 1) (.input 2)),
    .simple (.add (.node 0) (.node 1))] [.node 2] none, []⟩

private def lengths : Policy :=
  ⟨[], lowerLcnfToRvsdg 2 StructuredKernels.lengths, []⟩

-- The checked common factor, and two tail-controlled loops driven before publication.
#guard StructuredKernels.size (compile 8 products) = some (1, 1, 0)
#guard (listing 8 products).isSome
#guard StructuredKernels.size (compile 64 lengths) = some (31, 0, 0)
#guard (listing 64 lengths).isSome

end Dsig.Compiler.SlabSupercompilePolicy

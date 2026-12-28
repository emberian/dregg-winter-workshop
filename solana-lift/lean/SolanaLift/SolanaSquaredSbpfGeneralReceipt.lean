-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneral
import PanZk.Zkvm.SbpfHostSound
import SolanaLift.SolanaSquaredSbpfEvidence
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRoots

/-!
# General sBPF receipts

The two tree-size identities are independent of instruction layout. The execution
root here uses the whole call tape, including its length block.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChipletSound (Stmt Clash zeroD)
open PanZk.Zkvm.SbpfSparseSound (treeTop sparseProgDigest sparseRoot sparseBlocks
  touchedDigest tapeDigest numTouched)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Dg Word recAt headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

/-- Read the two roots and the header fields from the nine image cells.
The v0 address and stack-gap flag are the ones checked by the outer book. -/
def programOf (H : Comp) (img : List Word) : Dg :=
  let v := img.getD 4 0#64
  let n := img.getD 5 0#64
  let l := img.getD 7 0#64
  programRootSpec H (leavesSpec n 3 <<< 1) v n (img.getD 6 0#64) l (img.getD 17 0#64)
    (if v = 0#64 then 0x100000000#64 else 0#64) (leavesSpec l 6 + (leavesSpec l 6 <<< 1))
    (if v = 0#64 then 1#64 else 0#64) (headDgOf (img.drop 8)) (headDgOf (img.drop 12))

variable {env : ExecEnv} (d : DeployedSparse env) (c : Call)

theorem DeployedSparse.program_eq (H : Comp) :
    dgToDig (programOf H (d.image H)) = sparseProgDigest (d.statement c) (compToH H) := by
  let s := d.statement c
  have ver0 : s.ver.toWord = 0#64 ↔ d.v0 = true := by
    change (if d.v0 then SbpfWordSem.Version.v0 else .v3).toWord = 0#64 ↔ _
    cases d.v0 <;> decide
  change dgToDig (programRootSpec H (leavesSpec s.numSlots 3 <<< 1)
      s.ver.toWord s.numSlots s.entry s.roLen s.textVaddr
      (if s.ver.toWord = 0#64 then 0x100000000#64 else 0#64)
      (leavesSpec s.roLen 6 + (leavesSpec s.roLen 6 <<< 1))
      (if s.ver.toWord = 0#64 then 1#64 else 0#64)
      (digToDg (treeTop s (compToH H)).1) (digToDg (treeTop s (compToH H)).2)) = _
  simp only [ver0]
  exact SbpfEvidence.programRootSpec_eq_sparseProgDigest H s d.code_lt d.ro_lt

theorem DeployedSparse.execution_eq (H : Comp) :
    dgToDig (executionRootSpec H (programOf H (d.image H))
      (digToDg (touchedDigest (d.statement c) (compToH H)))
      (digToDg (tapeDigest (d.statement c) (compToH H)))
      ((d.image H).getD 16 0#64) c.inputLen c.cu (numTouched (d.statement c))) =
    sparseRoot (d.statement c) (compToH H) zeroD := by
  rw [show programOf H (d.image H) = digToDg (sparseProgDigest (d.statement c) (compToH H))
    by rw [← d.program_eq c, digToDg_dgToDig]]
  rfl

/-- Inputs to the sparse soundness theorem. The image and return cells are
the ones named in the outer book. No claim about the runtime output occurs here. -/
structure Receipt (H : Comp) (mem : Heap) (sponge : SpongeRel) (c : Call) where
  base : Word
  ret : Word
  img : List Word
  len : img.length = 18
  even : base &&& 1#64 = 0#64
  ran : SparseLifted mem sponge base ret
  rows : c.dict.length < 2 ^ 64
  cells : (SbpfWordSem.tapeCells c.tape).length < 2 ^ 64
  small : ∀ r ∈ c.tape, r.Small
  root : recAt mem (base + ret) = executionRootSpec H (programOf H img)
    (digToDg (SbpfSparseSound.rowChain (compToH H) 0 zeroD c.dict))
    (digToDg (SbpfHost.tapeD (compToH H) c.tape))
    (img.getD 16 0#64) c.inputLen c.cu (BitVec.ofNat 64 c.dict.length)

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {c : Call}

noncomputable def Receipt.bookRun (r : Receipt H mem sponge c) (hs : IsComp H Q sponge)
    (image : r.img = d.image H) : BookRun (compToH H) where
  st := d.statement c
  mem := FpPcsLink.shifted mem r.base
  sponge := sponge
  a0 := 23#64
  a1 := 9#64
  fuelIn := r.ran.choose
  ret := r.ret
  fuelOut := r.ran.choose_spec.choose
  salt := zeroD
  hash := isHash_of_isComp hs
  sized := {
    some := Nat.lt_of_le_of_lt (Nat.zero_le _) d.entry_lt
    code := by change d.code.length < _; have := d.code_lt; omega
    ro := by change d.ro.length < _; have := d.ro_lt; omega
    dict := r.rows
    tape := r.cells
    records := r.small }
  fuel := r.ran.choose_spec.choose_spec.1
  ran := r.ran.choose_spec.choose_spec.2
  root := by
    rw [rec4_shifted_eq (even_of_and1 r.even), r.root, image]
    exact d.execution_eq c H

theorem Receipt.proves (r : Receipt H mem sponge c) (hs : IsComp H Q sponge)
    (named : headD50 (programNameSpec r.img) = d.name H) :
    (d.statement c).Proves ∨ d.NameClash H r.img ∨
      Clash (compToH H) sponge (sparseBlocks (d.statement c) (compToH H) zeroD) := by
  rcases d.image_of_name r.len named with eq | bad
  · let b := r.bookRun d hs eq
    exact (SbpfSparseSound.sparseCallBook_run_sound b.hash b.st b.sized b.fuel b.ran b.root).imp_right
      Or.inr
  · exact .inr (.inl bad)

#assert_std_axioms DeployedSparse.program_eq DeployedSparse.execution_eq Receipt.bookRun Receipt.proves

end SolanaLift.SolanaSquared.SbpfGeneral

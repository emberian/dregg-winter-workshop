-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralHeader
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceExecution
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCoverage

/-!
# Project the general machine run to one sparse receipt

The nonempty dictionary uses the digest and the change count of the same
call. The empty case has no region 26 call. The two tape calls use the same
address, with relocation only at the outer boundary.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg recAt)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {base segs len cu changes : Word} {img : List Word}

theorem dictionary {n dict : Word} {rows : Dg}
    (touch : Provides (BookSem sbpfEvidenceBook mem sponge) 26 7 (TouchesOk H Q mem))
    (read : RowsRead mem sponge n dict segs rows changes) :
    dgToDig rows = SbpfSparseSound.rowChain (compToH H) 0 SbpfChipletSound.zeroD
        (dictRowsFrom mem dict 0 n.toNat) ∧ TouchResult H Q mem dict segs n changes := by
  unfold RowsRead at read
  unfold TouchResult
  by_cases zero : n = 0#64
  · rw [if_pos zero] at read ⊢
    rw [read.1, zero]
    exact ⟨rfl, read.2⟩
  rw [if_neg zero] at read ⊢
  obtain ⟨r, ⟨fi, fo, run, _⟩, eq, cnt⟩ := read
  have ok : TouchesOk H Q mem 0#64 n ([dict, segs] ++ Dg.zero.words ++ [0#64]) r :=
    touch _ run rfl rfl rfl
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun e => zero (BitVec.eq_of_toNat_eq e)
  have summ : TouchSummary H Q mem segs 0 Dg.zero 0#64 r (dictRowsFrom mem dict 0 n.toNat) :=
    ok pos
  exact ⟨by rw [eq]; exact summ.1, r, ok, cnt.symm⟩

theorem records {off n : Word} {calls : Dg} (hs : IsComp H Q sponge)
    (asks : Provides (fun r => BookSem sbpfEvidenceBook mem sponge r ∧ r.fuelIn.toNat < 2 ^ 31)
      38 0 (AsksOk mem (2 ^ 31)))
    (even : base &&& 1#64 = 0#64) (read : TapeRead H Q mem sponge base off n calls) :
    ∃ t, RunTape H mem base off n calls t := by
  obtain ⟨a, fi, fo, walk, bound⟩ := read.walk
  obtain ⟨r, ⟨gi, go, hash, _⟩, _, eq⟩ := read.hash
  change fi.toNat + 256 < 2 ^ 31 at bound
  rw [eq]
  exact AsksOk.bind (asks _ ⟨walk, by change fi.toNat < _; omega⟩ rfl rfl rfl)
    (codeHash_provides hs _ hash rfl rfl rfl) (even_of_and1 even) read.positive

/-- The remaining region hypotheses concern every call of those regions,
and are independent of the deployment and of the desired outcome. -/
theorem machine_receipt {env : ExecEnv} (d : DeployedSparse env) (hs : IsComp H Q sponge)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2)
    (touch : Provides (BookSem sbpfEvidenceBook mem sponge) 26 7 (TouchesOk H Q mem))
    (asks : Provides (fun r => BookSem sbpfEvidenceBook mem sponge r ∧ r.fuelIn.toNat < 2 ^ 31)
      38 0 (AsksOk mem (2 ^ 31)))
    (m : MachineRun H Q mem sponge base segs len cu img changes) (length : img.length = 18) :
    TouchResult H Q mem m.dict segs (m.hdr.getD 18 0#64) changes ∧
    ∃ t, RunTape H mem base (m.hdr.getD 44 0#64) (m.hdr.getD 45 0#64) m.calls t ∧
      ∃ r : Receipt H mem sponge (callAt mem m.dict m.hdr len cu t),
        r.img = img ∧ r.base = base ∧ r.ret = m.ret := by
  obtain ⟨words, result⟩ := dictionary touch m.touched
  obtain ⟨t, tape⟩ := records hs asks m.checked.even m.tape
  exact ⟨result, t, tape,
    receiptOfHeader d m.checked length (m.lift tabs) tape words m.root, rfl, rfl, rfl⟩

#assert_std_axioms dictionary records machine_receipt

end SolanaLift.SolanaSquared.SbpfGeneral

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Composition
import PanZk.Zkvm.PublicHttpsTreeSound
import PanZk.Zkvm.PublicHttpsRecordClose

/-! # The signed response and decrypted stream in a mode 3 execution

Use the actual calls to regions 19 and 24. Region 19 fixes the last
close entry and canonical header bytes. Region 24 gives a consecutive
layout with no earlier close. The sentinel then fixes the signed list.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm mlDsaIsPerm_of_bookIsPerm)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (wd)
open PanZk.WitnessedCall (Bytes ByteRange leWords toU8 appStream realPrimitives)
open PanZk.WitnessedCall.RecordBook (adviceWord RecordsAt Secret32)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
variable {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

theorem WebEntryFacts.opening (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : HasPublicHttps directoryWebChildBook cWebWords) (hs : IsComp H Q sp)
    (hp : Book.IsPerm keccakP12Perm sp) :
    ∃ (s : Bytes) (opened : List Bytes) (tr : Word), Secret32 s ∧
      (List.range 4).map (wd m (v.x 69 + v.x 72)) = leWords 4 s ∧
      RecordsAt m (v.x 69 + v.loc 0) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) ∧
      (∃ i, opened.length = i + 1 ∧ (m (v.x 69 + v.loc 3 + w64 (6*i))).2 = 21#64) ∧
      (∀ rec ∈ opened, rec.take 5 = [23, 3, 3, (rec.length-5)/256, (rec.length-5)%256]) ∧
      PublicHttps.treeLayoutC m (v.x 69 + v.loc 0) (v.x 70)
        [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr ∧
      (m (m (m tr).2).1).1 = 0#64 ∧ recAt m (m tr).1 = v.blk 25 := by
  obtain ⟨r, _, fi, fo, run⟩ := f.record
  obtain ⟨tr, ⟨ti, t₀, tree⟩, sentinel, root⟩ := f.tree
  have w (i : Nat) :
      adviceWord (shifted m (v.x 69)) (v.x 72) i = wd m (v.x 69 + v.x 72) i := by
    simp only [adviceWord, wd, shifted, w64, BitVec.add_assoc]
  obtain ⟨s, rs, h32, hw, ho, ha, hc, hh⟩ := PublicHttps.response_run_close hb hs
    (r := ⟨19#64, v.x 72, 0#64, fi, r, fo, 0#64, [v.x 69]⟩) run rfl rfl rfl rfl f.rEven
  refine ⟨s, rs, tr, h32, ?_, ?_, ?_, ?_, hh, ?_, sentinel, root⟩
  · rw [← hw]
    exact List.map_congr_left fun i _ => (w i).symm
  · rw [f.locAt 0 (by decide), ← w]
    exact ho
  · rw [f.locAt 1 (by decide), f.locAt 2 (by decide), ← w, ← w]
    exact ha
  · rw [f.locAt 3 (by decide), ← w]
    exact hc
  · exact PublicHttps.treeLayout_sound hb (mlDsaIsPerm_of_bookIsPerm hp)
      (r := ⟨24#64, v.x 69 + v.loc 0, v.x 70, ti, tr, t₀, 0#64,
        [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71]⟩) tree rfl rfl

/-- The signed session binds the actual application secret and the entire
ordered list of encrypted records, including its authenticated close. -/
theorem WebEntryFacts.signed_response (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : HasPublicHttps directoryWebChildBook cWebWords) (hs : IsComp H Q sp)
    (hp : Book.IsPerm keccakP12Perm sp) :
    let stmt := arenaStatement (shifted m (v.x 68))
    let pol := pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16)
    DirectoryWebAttested.Signed87 pol stmt ∧
    ∃ sh commit s records, PqTlsn.Spec.Wire.parse stmt = some (.shared sh) ∧
      DirectoryWebAttested.StatementUnder pol sh ∧ sh.release = .relayed commit ∧
      Secret32 s ∧ sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 s) ∧
      (∀ rec ∈ records, ByteRange rec) ∧
      PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain sh.core.sid
        (records.map toU8) = some commit ∧
      appStream realPrimitives true s 0 records =
        some (streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) := by
  obtain ⟨s, records, tr, secret, hw, ho, ha, close, headers, tree, sentinel, root⟩ := f.opening hb hs hp
  obtain ⟨br, comm⟩ := f.committed_response hb hp ho ha close headers tree sentinel root
  obtain ⟨_, hq⟩ := f.quorum_ok hb hs hp
  obtain ⟨_, _, sig, sh, parsed, under, core, release⟩ := f.signed_fields hq
  have count : (v.x 49).toNat ≤ 4 := hq.2.2.1
  dsimp only
  rw [← f.pinnedPolicy_eq rfl rfl rfl rfl rfl count]
  refine ⟨sig, sh, _, s, records, parsed, under, release, secret, ?_, br, ?_, ha⟩
  · rw [core, f.fields.2.2.2.1]
    exact (f.secret_digest hb hp secret hw).symm
  · rw [core]
    exact comm

#assert_std_axioms WebEntryFacts.opening WebEntryFacts.signed_response
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

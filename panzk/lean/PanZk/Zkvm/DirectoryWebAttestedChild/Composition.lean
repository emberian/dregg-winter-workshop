-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumSound
import PanZk.Zkvm.DirectoryWebAttestedChild.Bound
import PanZk.Zkvm.DirectoryWebAttestedChild.Request
import PanZk.Zkvm.DirectoryWebAttestedChild.Records
import PanZk.Zkvm.DirectoryWebAttestedChild.Selection

/-! # Composing the results of the public HTTPS regions

The quorum contract comes from the actual call. Other inputs are the data opened
by the record, tree, HTTP and JSON readers. The entry determines the
heap, response pointer, record count, requested path, digest cells and
registration statement. In particular the response text does not come
from a separate call. Extracting the reader results from VM executions
is separate from this composition.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (wd)
open PanZk.WitnessedCall (Bytes ByteRange leWords appStream realPrimitives toU8 wordBytes)
open PanZk.WitnessedCall.RecordBook (RecordsAt Secret32)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.Quorum (quorumContracts quorumBook_regions)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

/-- Instantiate the quorum proof at the very seat count, threshold and heap
base passed by the compiled entry. Keep the returned pointer. -/
theorem WebEntryFacts.quorum_ok (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp) :
    ∃ r, quorumContracts H Q 0 (shifted m (v.x 68)) (v.x 49) (v.x 48) [] r := by
  obtain ⟨r, fi, fo, hd⟩ := f.quorum
  let pr : PublicHttps.QuorumProofs sp (quorumContracts H Q 0) :=
    ⟨quorumContracts H Q, rfl, rfl,
      quorumBook_regions (DirectoryEditChild.mlDsaIsPerm_of_bookIsPerm hp) hs⟩
  exact ⟨r, PublicHttps.quorumAt_sound hb pr
    (r := ⟨1#64, v.x 49, v.x 48, fi, r, fo, 0#64, [v.x 68]⟩) hd rfl rfl f.qEven⟩

/-- What is already known about the signed exchange before interpreting the
tree or either parser. The same signed statement fixes the request, the
opening secret, and a release digest made with this tree's return value.
The last step from the tree return to the list's MTH is in
`committed_response`. -/
def SignedOpening (sp : SpongeRel) (m : Heap) (v : WebVals) (pol : WebPolicy) : Prop :=
    let stmt := arenaStatement (shifted m (v.x 68))
    let ep := webEndpoint m v
    pol.Ok ∧ Signed87 pol stmt ∧
    ∃ sh spki s opened tr bs rj,
      PqTlsn.Spec.Wire.parse stmt = some (.shared sh) ∧ StatementUnder pol sh ∧
      spki.length = 32 ∧ PqTlsn.Spec.Wire.serverId (toU8 ep.host) spki = some sh.core.serverId ∧
      sh.core.template = requestTemplate (profileGet ep.host ep.path) ∧
      Secret32 s ∧ sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 s) ∧
      RecordsAt m (v.x 69 + v.loc 0) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) ∧
      ranAt sp 24#64 m (v.x 69 + v.loc 0) (v.x 70)
        [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr ∧
      sh.release = .relayed (PqTlsn.Spec.Keccak.keccak256Sponge
        (PqTlsn.Spec.Records.responseDomain ++ sh.core.sid ++ PqTlsn.Spec.Wire.le 4 (v.x 70).toNat ++
          toU8 ((recAt m (m tr).1).words.flatMap wordBytes))) ∧
      ranAt sp 27#64 m 0#64 (v.loc 2) [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs ∧
      ranAt sp 28#64 m bs (v.loc 2)
        ([v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, v.x 75, 1#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 1#64, 10#64, 66#64] ++ (v.acc0.words ++ [0#64])) rj

theorem WebEntryFacts.signed_opening (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp) :
    SignedOpening sp m v (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16)) := by
  unfold SignedOpening
  obtain ⟨_, hq⟩ := f.quorum_ok hb hs hp
  obtain ⟨ok, _, sig, sh, parsed, under, core, release⟩ := f.signed_fields hq
  obtain ⟨spki, spkiLen, server⟩ := f.server hb hp
  obtain ⟨s, opened, tr, bs, rj, h32, hw, ho, ha, ht, _, root, hh, hj⟩ := f.response
  have count : (v.x 49).toNat ≤ 4 := hq.2.2.1
  dsimp only
  rw [← f.pinnedPolicy_eq rfl rfl rfl rfl rfl count]
  refine ⟨ok, sig, sh, spki, s, opened, tr, bs, rj, parsed, under, spkiLen, ?_, ?_, h32, ?_, ho, ha, ht, ?_, hh, hj⟩
  · rw [core, f.fields.2.1]
    exact server
  · rw [core, f.fields.2.2.1]
    exact (f.template hb hp).symm
  · rw [core, f.fields.2.2.2.1]
    exact (f.secret_digest hb hp h32 hw).symm
  · rw [release, core, root, f.release_digest hb hp, f.fields.2.2.2.2]

/-- The response commitment in the signed message uses precisely the
records that open to the plaintext read at the entry's stream address. -/
theorem WebEntryFacts.committed_response (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm keccakP12Perm sp)
    {s : Bytes} {opened : List Bytes} {tr : Word}
    (ho : RecordsAt m (v.x 69 + v.loc 0) opened)
    (ha : appStream realPrimitives true s 0 opened =
      some (streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat))
    (close : ∃ i, opened.length = i + 1 ∧ (m (v.x 69 + v.loc 3 + w64 (6*i))).2 = 21#64)
    (headers : ∀ rec ∈ opened, rec.take 5 = [23, 3, 3, (rec.length-5)/256, (rec.length-5)%256])
    (tree : PublicHttps.treeLayoutC m (v.x 69 + v.loc 0) (v.x 70)
      [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr)
    (sentinel : (m (m (m tr).2).1).1 = 0#64) (root : recAt m (m tr).1 = v.blk 25) :
    let stmt := arenaStatement (shifted m (v.x 68))
    (∀ r ∈ opened, ByteRange r) ∧
      PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain
        (PqTlsn.Spec.Wire.Core.parse stmt).sid (opened.map toU8) =
          some (PqTlsn.Spec.Wire.slice stmt 355 32) := by
  have bound : (v.x 70).toNat < 2^16 := Nat.lt_succ_of_le f.count.2
  obtain ⟨_, br, commit⟩ := response_records ho ha close headers ⟨f.count.1, bound⟩ tree sentinel
  refine ⟨br, ?_⟩
  rw [commit, root, f.release_digest hb hp, f.fields.2.2.2.2]

/-- Translate the quorum and reader outputs into the public-request policy.
The passed value is compared at the single field selected by the entry.
The only alternative is a collision or zero output among the queried blocks. -/
theorem WebEntryFacts.compose (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm keccakP12Perm sp)
    (hs : IsComp H Q sp)
    {tr bs rj : Word} {s : Bytes} {opened : List Bytes} {R : Reading}
    (secret : Secret32 s)
    (hw : (List.range 4).map (wd m (v.x 69 + v.x 72)) = leWords 4 s)
    (ho : RecordsAt m (v.x 69 + v.loc 0) opened)
    (ha : appStream realPrimitives true s 0 opened =
      some (streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat))
    (close : ∃ i, opened.length = i + 1 ∧ (m (v.x 69 + v.loc 3 + w64 (6*i))).2 = 21#64)
    (headers : ∀ rec ∈ opened, rec.take 5 = [23, 3, 3, (rec.length-5)/256, (rec.length-5)%256])
    (tree : PublicHttps.treeLayoutC m (v.x 69 + v.loc 0) (v.x 70)
      [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr)
    (sentinel : (m (m (m tr).2).1).1 = 0#64) (root : recAt m (m tr).1 = v.blk 25)
    (head : httpHeadC R m 0#64 (v.loc 2)
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs)
    (json : jsonAtPathC R H Q m bs (v.loc 2)
      ([v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, v.x 75, 1#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 1#64, 10#64, 66#64] ++ (v.acc0.words ++ [0#64])) rj) :
    Book.Broken H Q ∨
    WebChildOk R (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16))
      (originAt m v) (handleAt m v) v.stmt (arenaStatement (shifted m (v.x 68))) := by
  rcases f.selection head json with broken | ⟨parsedHead, value⟩
  · exact .inl broken
  obtain ⟨_, hq⟩ := f.quorum_ok hb hs hp
  obtain ⟨ok, _, sig, sh, parsed, under, core, release⟩ := f.signed_fields hq
  have count : (v.x 49).toNat ≤ 4 := hq.2.2.1
  obtain ⟨spki, spkiLen, server⟩ := f.server hb hp
  obtain ⟨br, comm⟩ := f.committed_response hb hp ho ha close headers tree sentinel root
  right
  rw [← f.pinnedPolicy_eq rfl rfl rfl rfl rfl count]
  refine ⟨ok, f.originOk, f.handleOk, ⟨sh, parsed, under⟩, sig,
    sh, _, spki, s, opened, _, bs.toNat, spkiLen, secret.1, secret.2, br, parsed, release,
    ?_, ?_, ?_, ?_, ha, parsedHead, value⟩
  · rw [core, f.fields.2.1]
    exact server
  · rw [core, f.fields.2.2.1]
    exact (f.template hb hp).symm
  · rw [core]
    exact comm
  · rw [core, f.fields.2.2.2.1]
    exact (f.secret_digest hb hp secret hw).symm

#assert_std_axioms WebEntryFacts.quorum_ok WebEntryFacts.signed_opening WebEntryFacts.committed_response WebEntryFacts.compose
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

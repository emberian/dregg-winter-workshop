-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilLocations
import PanZk.Zkvm.AgentFulfilResponse
import PanZk.Zkvm.PublicHttpsHead
import PanZk.Zkvm.PublicHttpsHeadRun
import PanZk.Zkvm.PublicHttpsRecordClose
import PanZk.Zkvm.PublicHttpsTreeSound
import PanZk.Zkvm.DirectoryWebAttestedChild.Records

/-! # The agent parses the plaintext of the records used in its response tree

The authenticated close and the tree sentinel identify a single record
list. The HTTP body belongs to the plaintext of that list. The same quorum
message supplies the session ID, traffic-secret commitment and response
commitment. JSON selection is separate.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD)
open PanZk.Zkvm.MlDsaBook (IsPerm arrBytes)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall (leWords appStream realPrimitives readResponse toU8 wordBytes ByteRange)
open PanZk.WitnessedCall.RecordBook (Secret32 adviceWord RecordsAt bytesOfWords_leWords4)
open PanZk.WitnessedCall.Text (streamBytes)
open PqTlsn.Spec.Records (commitment responseDomain)

set_option autoImplicit false
set_option maxRecDepth 4096

theorem entry_http {H : Comp} {Q : Asked} {sp : SpongeRel}
    (hp : IsPerm sp) (hs : IsComp H Q sp)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    let msg := arrBytes (shifted mem f.a) 128#64 408
    let base := f.b + w 15
    let plain := streamBytes mem base 0 (w 16).toNat
    ∃ s opened tr pos resp,
      Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      (msg.drop 211).take 32 = PqTlsn.Spec.Wire.satsCommitment (toU8 s) ∧
      commitment responseDomain ((msg.drop 39).take 32) (opened.map toU8) =
        some ((msg.drop 376).take 32) ∧
      RecordsAt mem (f.b + w 14) opened ∧ opened.length = f.c.toNat ∧
      (∀ rec ∈ opened, ByteRange rec) ∧
      appStream realPrimitives true s 0 opened = some plain ∧
      ranAt sp 24#64 mem (f.b + w 14) f.c [0#64, 0#64, f.b + w 17, f.c, f.d] tr ∧
      (∀ sid, commitment responseDomain sid (opened.map toU8) =
        some (PqTlsn.Spec.Keccak.keccak256Sponge (responseDomain ++ sid ++
          PqTlsn.Spec.Wire.le 4 f.c.toNat ++ toU8 ((recAt mem (mem tr).1).words.flatMap wordBytes)))) ∧
      ranAt sp 27#64 mem 0#64 (w 16) [base, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] pos ∧
      pos.toNat ≤ (w 16).toNat ∧ readResponse plain = some resp ∧ resp.status = 200 ∧
      resp.body = plain.drop pos.toNat ∧
      resp.body = streamBytes mem base pos.toNat ((w 16).toNat - pos.toNat) := by
  obtain ⟨_, _, even, _, _, _, recRun⟩ := verifierCalls_of_run run hr ok
  obtain ⟨s, opened, h32, hw, ho, ha, close, headers⟩ :=
    PublicHttps.response_run_close verifier_sources hs recRun rfl rfl rfl rfl even
  obtain ⟨traffic, count, ⟨tr, ⟨ti, to_, tree⟩, sentinel, digest⟩, pos, pi, po, head⟩ :=
    responseCalls_of_run hp run hr ok
  have layout := PublicHttps.treeLayout_sound verifier_sources hp tree rfl rfl
  obtain ⟨len, bytes, commits⟩ :=
    DirectoryWebChild.response_records ho ha close headers count layout sentinel
  obtain ⟨le, resp, parsed, status, drop, body⟩ := PublicHttps.Head.runC_parsed
    (PublicHttps.Head.book_run verifier_sources head rfl rfl) rfl rfl rfl
  obtain ⟨_, sats, release, _⟩ := commitments_of_run run hr ok
  rw [hw, bytesOfWords_leWords4 s h32.1 h32.2] at traffic
  refine ⟨s, opened, tr, pos, resp, h32, hw, sats.trans traffic, ?_, ho, len, bytes, ha, ⟨ti, to_, tree⟩, commits,
    ⟨pi, po, head⟩, le, parsed, status, drop, body⟩
  exact (commits _).trans (congrArg some (release.trans digest).symm)

#assert_std_axioms entry_http
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Response
import PanZk.Zkvm.DirectoryWebAttestedChild.HttpHead
import PanZk.Zkvm.PublicHttpsJsonBook

/-! # Signed profile request, full response and actual JSON scan

The parsed body is the suffix beginning at the HTTP call's return.
The JSON scanner uses exactly that interval and the entry's selected
key. The interpretation of the scanner's captured value is separate.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (initialCarry)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (arrBytes)
open PanZk.WitnessedCall (Bytes ByteRange toU8 ofU8 appStream realPrimitives readResponse HttpResponse)
open PanZk.WitnessedCall.RecordBook (Secret32)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The same signed statement fixes the request, the secret and the
entire list of records opening to the response seen by the HTTP and
JSON calls. The selected key and expected challenge are fixed here. -/
def ProfileResponse (sp : SpongeRel) (m : Heap) (v : WebVals) (pol : WebPolicy) : Prop :=
  let stmt := arenaStatement (shifted m (v.x 68))
  let ep := webEndpoint m v
  let base := v.x 69 + v.loc 1
  let len := v.loc 2
  let plain := streamBytes m base 0 len.toNat
  pol.Ok ∧ Signed87 pol stmt ∧
  ∃ (sh : PqTlsn.Spec.Wire.Shared) (commit spki : List UInt8) (s : Bytes) (records : List Bytes)
      (resp : HttpResponse) (start scan : Word),
    PqTlsn.Spec.Wire.parse stmt = some (.shared sh) ∧ StatementUnder pol sh ∧
    spki.length = 32 ∧ PqTlsn.Spec.Wire.serverId (toU8 ep.host) spki = some sh.core.serverId ∧
    sh.core.template = requestTemplate (profileGet ep.host ep.path) ∧
    sh.release = .relayed commit ∧ Secret32 s ∧
    sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 s) ∧
    (∀ rec ∈ records, ByteRange rec) ∧
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain sh.core.sid
      (records.map toU8) = some commit ∧
    appStream realPrimitives true s 0 records = some plain ∧
    readResponse plain = some resp ∧ resp.status = 200 ∧ start.toNat ≤ len.toNat ∧
    resp.body = plain.drop start.toNat ∧
    PathAt m (v.x 75) [.key ep.field] ∧
    ofU8 (arrBytes m (v.x 81) 66) = challengeRaw v.stmt ∧
    ranAt sp 28#64 m start len (initialCarry base (v.x 75) 1#64 1#64 10#64 66#64 v.acc0) scan

theorem WebEntryFacts.profile_response {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked}
    {pre cfg : Dg} {ret : Word} {v : WebVals} (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : HasPublicHttps directoryWebChildBook cWebWords) (hs : IsComp H Q sp)
    (hp : Book.IsPerm keccakP12Perm sp) :
    ProfileResponse sp m v (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16)) := by
  obtain ⟨ok, sig, sh, spki, _, _, _, bs, rj, parsed, under, len, srv, tpl,
    _, _, _, _, _, _, ⟨fi, fo, head⟩, json⟩ := f.signed_opening hb hs hp
  obtain ⟨_, other, commit, s, records, parsed', _, release, secret, sats, br, comm, ha⟩ :=
    f.signed_response hb hs hp
  have same : sh = other := by
    have e := parsed.symm.trans parsed'
    cases e
    rfl
  subst other
  have h : httpHeadC strictReading m 0#64 (v.loc 2)
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs :=
    httpHeadProg_correct hb (r := ⟨27#64, 0#64, v.loc 2, fi, bs, fo, 0#64,
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]⟩) head rfl rfl
  obtain ⟨bound, resp, read, status, body⟩ := h rfl (by
    intro i lo hi
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  exact ⟨ok, sig, sh, commit, spki, s, records, resp, bs, rj, parsed, under, len, srv, tpl,
    release, secret, sats, br, comm, ha, read, status, bound, body, f.path, f.quoted, json⟩

#assert_std_axioms WebEntryFacts.profile_response
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Scan
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonResult
import PanZk.Zkvm.DirectoryWebAttestedChild.Verified
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonParsedField
import PanZk.WitnessedCall.ResponseBody

/-! # Strict profile reading at the checked challenge interval

The HTTP reader fixes the body of the response. Its nonempty suffix fixes
the offset too. This lets the scan and interval proofs share a contract
without identifying their existential fuel or return words.

`json_consumer` isolates the first-field obligation on that response.
`strict_profile` discharges it using the scanner's ordered parse and the
entry's checked quotation. The pinned theorem keeps the resulting object
alongside the signed opening and the strict policy.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm commitD50 dgBytes)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (initialCarry StartWitness AtToken OnRun)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length)
open PanZk.WitnessedCall (Bytes HttpResponse JObj JVal jsonLex ser parse_ser readResponse readJson ofU8 toU8)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.Resp (get_numsOk)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Evidence available to the parser at this entry, including the actual
region 27 return and the path to the captured token in region 28. -/
structure ChallengeScan (sp : SpongeRel) (H : Comp) (Q : Asked) (mem : Heap) (v : WebVals)
    (bs : Word) (resp : HttpResponse) (r : SRec) (before after : Bytes) : Prop where
  head : ranAt sp 27#64 mem 0#64 (v.loc 2)
    [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs
  parsed : readResponse (streamBytes mem (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) = some resp
  status : resp.status = 200
  body : resp.body = streamBytes mem (v.x 69 + v.loc 1) bs.toNat ((v.loc 2).toNat - bs.toNat)
  run : BookSem directoryWebChildBook mem sp r
  region : r.region = 28#64
  ok : r.status = 0#64
  pos : r.arg0 = bs
  len : r.arg1 = v.loc 2
  carry : r.carry = initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0
  start : StartWitness (AtToken mem (OnRun directoryWebChildBook mem sp r))
    (v.loc 2, v.x 69 + v.loc 1, v.x 75, 1#64, 10#64, 66#64) (bs.toNat + before.length)
  split : resp.body = before ++ challengeRaw v.stmt ++ after
  quoted : readJson (challengeRaw v.stmt) = some (.str (hexBytes (dgBytes (challengeDigest v.stmt))))
  path : PathAt mem (v.x 75) [.key (endpoint (originAt mem v) (handleAt mem v)).field]
  digest : recAt mem (w64 cWebWords) = chain H (jsonBlocks (challengeRaw v.stmt))
  asked : ChainIn H Q Dg.zero (jsonBlocks (challengeRaw v.stmt))
  nonempty : bs.toNat < (v.loc 2).toNat
  bound : (v.loc 2).toNat < 2^32

/-- The first-field obligation. The field, value and body
are fixed before the object is chosen. -/
def ChallengeField (mem : Heap) (v : WebVals) (resp : HttpResponse) : Prop :=
  ∃ obj : JObj, FirstField (endpoint (originAt mem v) (handleAt mem v)).field
      (.str (hexBytes (dgBytes (challengeDigest v.stmt)))) obj ∧
    obj.NumsOk ∧ jsonLex resp.body = some (ser (.obj obj))

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

/-- Only the first offset needs a strict bound. Equality of the two
response bodies then rules out truncation at the second offset. -/
private theorem same_start {base len a b : Word} {resp : HttpResponse}
    (head : httpHeadC strictReading mem 0#64 len [base, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] a)
    (lt : a.toNat < len.toNat)
    (parsed : readResponse (streamBytes mem base 0 len.toNat) = some resp)
    (body : resp.body = streamBytes mem base b.toNat (len.toNat - b.toNat)) : a = b := by
  obtain ⟨_, other, read, _, suffix⟩ := head rfl (by
    intro i lo hi
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have eq : other = resp := Option.some.inj (read.symm.trans parsed)
  subst other
  have sizes := congrArg List.length (suffix.symm.trans body)
  simp only [List.length_drop, streamBytes, List.length_map, List.length_range] at sizes
  exact BitVec.eq_of_toNat_eq (by omega)

/-- The consumer uses the actual entry's two reads. Only the scanner
inputs occur in the bounded contract, so no determinism of VM records
is needed to apply the interval result to the scan. -/
theorem WebEntryFacts.json_consumer (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp) :
    Book.Broken H Q ∨
    ∃ bs resp r before after, ChallengeScan sp H Q mem v bs resp r before after ∧
      (ChallengeField mem v resp → WebChildOk strictReading
        (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16))
        (originAt mem v) (handleAt mem v) v.stmt (arenaStatement (shifted mem (v.x 68)))) := by
  by_cases bad : Book.Broken H Q
  · exact .inl bad
  obtain ⟨s, _, _, _, size, lt, bound, args, head, finish⟩ :=
    facts.scan directoryWebChild_has hs hp
  rw [size] at lt bound head
  obtain ⟨bs, resp, r, before, after, parsed, status, body, run, reg, ok, pos, len, carry,
    start, split, quoted, path, digest, asked, close⟩ := (facts.challenge_interval hs).resolve_left bad
  have offset := same_start head lt parsed body
  refine .inr ⟨bs, resp, r, before, after,
    ⟨?_, parsed, status, body, run, reg, ok, pos, len, carry, start, split, quoted, path,
      digest, asked, offset ▸ lt, bound⟩, ?_⟩
  · obtain ⟨a, _, ⟨fi, fo, http⟩, _⟩ := facts.read
    obtain ⟨_, _, read, _, _, suffix⟩ := PublicHttps.Head.runC_parsed
      (PublicHttps.Head.book_run directoryWebChild_has http rfl rfl) rfl rfl rfl
    have same : s.arg0 = a := same_start head lt read suffix
    rw [← offset, same]
    exact ⟨fi, fo, http⟩
  · rintro ⟨obj, hit, nums, lex⟩
    have json := close obj hit nums lex
    rw [pos, len, carry] at json
    refine (finish ?_).resolve_left bad
    rw [offset, size, args]
    exact json

/-- The ordered parse is produced from the same scanner start and body
partition as the value commitment. Reading the selected text identifies
the value, including when the document repeats the key. -/
theorem WebEntryFacts.strict_profile (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp) :
    Book.Broken H Q ∨
    WebChildOk strictReading
      (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16))
      (originAt mem v) (handleAt mem v) v.stmt (arenaStatement (shifted mem (v.x 68))) ∧
    ∃ bs resp r before after, ChallengeScan sp H Q mem v bs resp r before after ∧
      ChallengeField mem v resp := by
  rcases facts.json_consumer hs hp with bad | ⟨bs, resp, r, before, after, scan, finish⟩
  · exact .inl bad
  have field : ChallengeField mem v resp := by
    have size : (challengeRaw v.stmt).length = 66 := by
      rw [← facts.quoted]
      simp only [ofU8, List.length_map, arrBytes_length]
    have bound : r.arg0.toNat ≤ r.arg1.toNat := by
      rw [scan.pos, scan.len]
      exact Nat.le_of_lt scan.nonempty
    have small : r.arg1.toNat < 2^32 := by rw [scan.len]; exact scan.bound
    have body := scan.body.symm.trans scan.split
    have start := scan.start
    rw [← scan.pos, ← scan.len] at body start
    obtain ⟨obj, value, hit, nums, whole, piece⟩ :=
      strictSelected directoryWebChild_has hs (r := r) (before := before) (raw := challengeRaw v.stmt)
        (after := after) scan.carry bound small scan.path.1 body size start
    have decoded : readJson (challengeRaw v.stmt) = some value := by
      simp only [readJson, piece, Option.bind_some]
      exact parse_ser value (get_numsOk obj _ value nums hit.get)
    have eq := Option.some.inj (decoded.symm.trans scan.quoted)
    rw [eq] at hit
    exact ⟨obj, hit, nums, by rw [scan.split]; exact whole⟩
  exact .inr ⟨finish field, bs, resp, r, before, after, scan, field⟩

/-- Reading the actual stream and looking up the endpoint key succeeds.
A different first value cannot be repaired by a later duplicate. -/
theorem WebEntryFacts.strict_lookup (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp) :
    Book.Broken H Q ∨
    ((readResponse (streamBytes mem (v.x 69 + v.loc 1) 0 (v.loc 2).toNat)).bind fun resp =>
      (readJson resp.body).bind fun doc =>
        doc.at? [.key (endpoint (originAt mem v) (handleAt mem v)).field]) =
      some (.str (hexBytes (dgBytes (challengeDigest v.stmt)))) := by
  rcases facts.strict_profile hs hp with bad | ⟨_, _, resp, _, _, _, scan, obj, hit, nums, lex⟩
  · exact .inl bad
  have parsed : readJson resp.body = some (.obj obj) := by
    simp only [readJson, lex, Option.bind_some]
    exact parse_ser _ nums
  exact .inr (by simp only [scan.parsed, Option.bind_some, parsed, JVal.at?, hit.get])

/-- With exactly the premises of `directoryWebChild_credential`, the
settled statement has a signed public profile call whose strict JSON
lookup at the pinned field returns that statement's challenge, or
compression broke among the queries. -/
theorem directoryWebChild_strict {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap)
    (r : SRec) (hder : BookSem directoryWebChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64)
    (policy p0 p1 p2 p3 webPin top home treasury lease roster credShape editPin gatePin studioPin : Dg)
    (hPin : dgAt r.carry 4 = chain H [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin])
    (hAskWeb : ChainIn H Q Dg.zero [policy, p0, p1, p2, p3, webPin])
    (hAskDir : ChainIn H Q Dg.zero [top, home, treasury, lease, roster, chain H [policy, p0, p1, p2, p3, webPin]])
    (hAskAuth : ChainIn H Q Dg.zero [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape])
    (hAskCfg : ChainIn H Q Dg.zero [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin])
    (name stmt : D50) (ident : Dg)
    (hn : Q ⟨name.a, name.b, name.c, name.d⟩ ⟨name.e, name.f, name.g, 0#64⟩)
    (ht : Q ⟨stmt.a, stmt.b, stmt.c, stmt.d⟩ ⟨stmt.e, stmt.f, stmt.g, 0#64⟩)
    (hc : ChainIn H Q Dg.zero [commitD50 H name, commitD50 H stmt, ident])
    (he : recAt mem (mem r.ret).1 = chain H [commitD50 H name, commitD50 H stmt, ident]) :
    Book.Broken H Q ∨
    ∃ v : WebVals, WebEntryFacts sponge H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret v ∧
      v.blk 4 = webPin ∧ v.nameKey = name ∧ v.stmt = stmt ∧ v.ident = ident ∧
      ident = webIdentity (toU8 (originAt mem v)) (toU8 (handleAt mem v)) ∧
      name = webNameKey (toU8 (originAt mem v)) (toU8 (handleAt mem v)) v.tag ∧
      ofU8 (arrBytes mem (v.x 81) 66) = challengeRaw stmt ∧
      SignedOpening sponge mem v (pinnedPolicy policy p0 p1 p2 p3) ∧
      WebChildOk strictReading (pinnedPolicy policy p0 p1 p2 p3)
        (originAt mem v) (handleAt mem v) stmt (arenaStatement (shifted mem (v.x 68))) ∧
      ∃ bs resp scan before after, ChallengeScan sponge H Q mem v bs resp scan before after ∧
        ChallengeField mem v resp := by
  by_cases bad : Book.Broken H Q
  · exact .inl bad
  obtain ⟨v, facts, pin, key, msg, idn, idEq, keyEq, quote, signed⟩ :=
    (directoryWebChild_credential hs hp mem r hder hreg hst policy p0 p1 p2 p3 webPin top home
      treasury lease roster credShape editPin gatePin studioPin hPin hAskWeb hAskDir hAskAuth hAskCfg
      name stmt ident hn ht hc he).resolve_left bad
  obtain ⟨pol, k0, k1, k2, k3, _⟩ := facts.pins_eq bad policy p0 p1 p2 p3 webPin top home
    treasury lease roster credShape editPin gatePin studioPin hPin hAskWeb hAskDir hAskAuth hAskCfg
  obtain ⟨profile, evidence⟩ := (facts.strict_profile hs hp).resolve_left bad
  rw [pol, k0, k1, k2, k3, msg] at profile
  exact .inr ⟨v, facts, pin, key, msg, idn, idEq, keyEq, quote, signed, profile, evidence⟩

#assert_std_axioms same_start WebEntryFacts.json_consumer WebEntryFacts.strict_profile
  WebEntryFacts.strict_lookup directoryWebChild_strict
#print axioms WebEntryFacts.json_consumer
#print axioms WebEntryFacts.strict_profile
#print axioms WebEntryFacts.strict_lookup
#print axioms directoryWebChild_strict

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

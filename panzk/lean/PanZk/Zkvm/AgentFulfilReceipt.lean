-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilPost
import PanZk.Zkvm.AgentFulfilSigned
import PanZk.Zkvm.AgentFulfilJson
import PanZk.Zkvm.AgentFulfilContext

/-! # The paid call and its signers

The payout, deleted obligation and verified message all belong to one
execution. The statement below hides its heap. The pins, server and
template are those in the unique opened request. The account, call number, request digest and
keeper give the signed context. The session ID and both commitments
belong to that same message. The records
open to an HTTP 200 response. The scanner captures bytes from this
body. Prefixing their length, packing them and applying the agent's quota
gives the actual letter and hence the exact updated agent. The interval
alone does not characterize lookup at the requested JSON path. A host
that returns these words takes this step.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.Quorum (pkLen87 sha3_256 mldsa87Decoded keccak256 asciiBytes)

open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (allWords)
open PanZk.WitnessedCall (Bytes toU8 ByteRange appStream realPrimitives readResponse HttpResponse)
open PanZk.WitnessedCall.RecordBook (Secret32)
open PqTlsn.Spec.Records (commitment responseDomain)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- All signers verify the same bytes. Both the message and the ordered set
of seats give the seat commitment in the paid request. -/
def attestedFields (n t : Nat) (pins server template : Dg)
    (context : List UInt8) (body : Bytes) : Prop :=
  1 ≤ t ∧ t ≤ n ∧ n ≤ 4 ∧ n < 2 * t ∧
  ∃ (msg : List UInt8) (seat : Nat → List UInt8) (signers : List Nat),
    msg.length = 408 ∧ (∀ i < n, (seat i).length = 32) ∧
    (∀ i < n, ∀ j < i, seat i ≠ seat j) ∧
    signers.Nodup ∧ t ≤ signers.length ∧
    (∀ i ∈ signers, i < n ∧ ∃ pk σ, pk.length = pkLen87 ∧
      sha3_256 pk = seat i ∧ mldsa87Decoded pk msg σ) ∧
    keccak256 (asciiBytes "pqtlsn/seat-keys" ++ ((List.range n).map seat).flatten) =
      blockBytes pins ∧
    (msg.drop 71).take 32 = context ∧
    (msg.drop 275).take 32 = blockBytes pins ∧
    (msg.drop 115).take 32 = blockBytes server ∧
    (msg.drop 147).take 32 = blockBytes template ∧
    ∃ (secret : Bytes) (records : List Bytes) (plain : Bytes) (resp : HttpResponse),
      Secret32 secret ∧ 1 ≤ records.length ∧ records.length < 2^16 ∧
      (∀ r ∈ records, ByteRange r) ∧
      (msg.drop 211).take 32 = PqTlsn.Spec.Wire.satsCommitment (toU8 secret) ∧
      commitment responseDomain ((msg.drop 39).take 32) (records.map toU8) =
        some ((msg.drop 376).take 32) ∧
      appStream realPrimitives true secret 0 records = some plain ∧
      readResponse plain = some resp ∧ resp.status = 200 ∧
      resp.body = body

/-- The updated agent and its commitment are determined before the host
is consulted. The last implication also covers any other opening of the
word commitment supplied by a host. -/
def SignedClosing (H : Comp) (Q : Asked) (T : Terms) (s : Agent Reflex)
    (post tx key : Dg) (gain amount slot : Word) : Prop :=
    ∃ (i : Nat) (d : Due) (ask : Ask) (header pins server template metadata path keeper salt wordRoot : Dg)
      (old new : List Dg) (fee : Word) (body raw left right : Bytes),
      let blocks := [header, pins, server, template, metadata, path]
      s.dues[i]? = some d ∧ d.way = .call ask ∧
      nar d.to = chain H blocks ∧ hi d.to = Dg.zero ∧ ChainIn H Q Dg.zero blocks ∧
      (∀ xs, ChainIn H Q Dg.zero xs → chain H xs = nar d.to → xs = blocks) ∧
      header.a = 0x2f5447412f515353#64 ∧ header.b = 9#64 ∧
      metadata.b = 1#64 ∧ 1 ≤ metadata.c.toNat ∧ metadata.c.toNat ≤ 8 ∧ metadata.d = 0#64 ∧
      attestedFields header.c.toNat header.d.toNat pins server template
        (askContext (wide key) ask d.to (wide keeper)) body ∧
      body = left ++ raw ++ right ∧ raw ≠ [] ∧ ByteRange raw ∧
      fee = w64 (T.reply d.lamports) ∧
      gain = BitVec.ofInt 64 (-((d.lamports - T.reply d.lamports : Nat) : Int)) ∧
      amount = 0#64 ∧ key ≠ keeper ∧ tx = chain H [H salt Dg.zero, key, keeper] ∧
      ChainIn H Q Dg.zero old ∧ chain H old = s.dg H ∧
      ChainIn H Q Dg.zero new ∧ chain H new = post ∧
      new.getD 8 Dg.zero = duesD H (s.dues.eraseIdx i) ∧
      (let letter := [nar d.to, (⟨0#64, 0#64, 0#64, fee⟩ : Dg), wordRoot]
       ChainIn H Q Dg.zero letter ∧ Q (old.getD 6 Dg.zero) (chain H letter) ∧
       new.getD 6 Dg.zero = H (old.getD 6 Dg.zero) (chain H letter)) ∧
      (let answer := raw.length :: (allWords raw).map BitVec.toNat
       let ws := answer.take T.words
       let letter : Letter := ⟨d.to, ws, T.reply d.lamports⟩
       let t := { s with dues := s.dues.eraseIdx i, inbox := s.inbox ++ [letter] }
       wordRoot = wordsD H ws ∧ WordsIn H Q ws ∧ post = t.dg H ∧ AgentIn H Q t ∧
       ∀ (host : Host Reflex) (receipt : List UInt8),
         host.answers receipt = some ⟨d.to, ask, wide keeper, answer⟩ →
         step host T slot.toNat s (.fulfil (wide keeper) receipt) = some t ∧
         (Move.fulfil (wide keeper) receipt).gain host T s = -((d.lamports - T.reply d.lamports : Nat) : Int)) ∧
      ∀ (host : Host Reflex) (receipt : List UInt8) (words : List Nat),
        host.answers receipt = some ⟨d.to, ask, wide keeper, words⟩ →
        wordsD H (words.take T.words) = wordRoot →
        ∃ t, step host T slot.toNat s (.fulfil (wide keeper) receipt) = some t ∧
          post = t.dg H ∧ (WordsIn H Q (words.take T.words) → AgentIn H Q t)

theorem signed_closing {H : Comp} {Q : Asked} {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s)
    {S : Nat → Word} {post tx key inst : Dg} {gain amount nonce slot : Word}
    (run : SaysFulfil H Q S)
    (g : Closing.Gains S (s.dg H) post (T.dg H) gain amount)
    (where_ : Closing.Where S tx key inst nonce slot) :
    SignedClosing H Q T s post tx key gain amount slot := by
  obtain ⟨mem, sp, r, hp, hs, hd, he, ok, rfl⟩ := run
  obtain ⟨d, ask, req, atDue, way, request, narrow, gainEq, zero, txEq, me,
    diff, _, _, slotEq, knownPost, postEq, removed⟩ := closing_of_run nb kt ft ks fit good hs hd he ok g where_
  obtain ⟨before, after, terms, _⟩ := statement_fields g where_
  obtain ⟨askedT, termsEq, knownOld, oldEq, _⟩ := prefix_of_run hs hd he ok
  obtain ⟨_, letterIn, linked, appended⟩ := inbox_of_run hs hd he ok
  obtain ⟨lo, le, hi, maj, distinct, ⟨signers, nodup, count, signed⟩, pins, server, template⟩ :=
    entry_majority hp hs hd he ok
  obtain ⟨_, _, field⟩ := fields_of_run hd he ok
  obtain ⟨secret, records, _, _, resp, h32, _, sats, release, _, len, ranged, opened,
    _, _, _, _, parsed, status, _⟩ := entry_http hp hs hd he ok
  have ht := chain_eq nb kt.whole askedT (terms.symm.trans termsEq.symm)
  have installed : IsTerms H (termD mem) T := isTerms_of (List.cons.inj ht).2.symm
  have size : (cellD mem (cT 1)).c.toNat = T.words := by
    change (termD mem 1).c.toNat = T.words
    rw [installed.b1, numD_c (by have := ft.words; omega)]
  have interval := entry_interval hs hd he ok resp parsed
  rw [size] at interval
  obtain ⟨raw, left, right, body, ne, bytes, root, wordsIn⟩ := interval
  obtain ⟨d', ask', here, call, _, _, which, fee, update⟩ :=
    updated_of_entry nb kt ft terms.symm ks fit good before.symm hs hd he ok
  have eq : d' = d := Option.some.inj (here.symm.trans atDue)
  subst d'
  have eqAsk : ask' = ask := Way.call.inj (call.symm.trans way)
  subst ask'
  refine ⟨(cellD mem cArg).c.toNat, d, ask, cellD mem (cCall 0), cellD mem (cCall 1),
    cellD mem (cCall 2), cellD mem (cCall 3), cellD mem (cCall 4), cellD mem (cCall 5),
    cellD mem cKeeper, cellD mem cSalt, cellD mem cWordsDg, oldCells mem, newCells mem,
    feeWord mem, resp.body, raw, left, right, atDue, way, request, narrow,
    req.asked, fun xs hx eq => chain_eq nb hx req.asked (eq.trans request),
    req.domain, req.kind, req.publicOnly, req.nonempty, req.short, req.reserved, ?_, body, ne, bytes, fee,
    gainEq, zero, diff, ?_, knownOld, oldEq.trans before, knownPost, postEq.symm,
    removed, ?_, ?_, ?_⟩
  · let arena := shifted mem (cellD mem cFulfil).a
    obtain ⟨_, bounds, _⟩ := responseCalls_of_run hp hd he ok
    refine ⟨lo, le, hi, maj, arrBytes arena 128#64 408,
      fun i => arrBytes arena (154#64 + w64 (2 * i)) 32, signers, arrBytes_length ..,
      fun _ _ => arrBytes_length .., distinct, nodup, count, signed, pins, ?_, field, server, template,
      secret, records, _, resp, h32, ?_, ?_, ranged, sats, release, opened, parsed, status, rfl⟩
    · have ctx := entry_context hp hd he ok
      have target : nar d.to = cellD mem (cX 1) := request.trans req.digest
      rw [which, ← target, wide_nar narrow, ← me] at ctx
      exact ctx.trans (context_numD _ _ _ _)
    · rw [len]; exact bounds.1
    · rw [len]; exact bounds.2
  · rw [me, txEq, req.transaction]
  · have reqEq : nar d.to = cellD mem (cX 1) := request.trans req.digest
    rw [reqEq]
    exact ⟨letterIn, linked, appended⟩
  · obtain ⟨postRoot, known, accepted⟩ := update (raw.length :: (allWords raw).map BitVec.toNat) root.symm
    refine ⟨root, wordsIn, after.symm.trans postRoot, known wordsIn, ?_⟩
    intro host receipt answer
    rw [slotEq]
    exact accepted host receipt _ answer
  · intro host receipt words answer wordEq
    obtain ⟨postRoot, known, accepted⟩ := update words wordEq
    rw [slotEq]
    exact ⟨_, (accepted host receipt _ answer).1, after.symm.trans postRoot, known⟩

#assert_std_axioms signed_closing
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

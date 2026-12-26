import PanZk.ToolCall.Journal
import PanZk.WitnessedCall.RunSound

/-! # `PanZk.ToolCall.JournalSound` — a verified run proof seals an agent's journal

`PanZk.ToolCall.Journal` says what follows from a sealed transcript of a journal
(`Transcript.Sealed`, `SealedToolRun`), for any primitives. `PanZk.WitnessedCall.RunSound.run_sealed`
proves that a transcript is sealed under the primitives that run, from a run of the run book and
the verifier's checks, unless a located hash break occurred (`RunBreak`). This module puts the
second under the first, so that no statement about a journal takes its seal as given.

The receiver of a journal `j` of run `id` holds, of the journal: that its witnessed records open
their contexts at their places (`Opened`), one item of verifier data for each witnessed record
that passes the verifier's checks of that call (`CallCheck.Ok`), and that every carry is written
in the records (`CarryOk`). Of the proof it holds a run of `Run.runBook` over the sponges that run
(`BookSem Run.runBook mem realSponge rec`) that entered `run_root` (58) with outcome `Ok`, counts
the journal's witnessed records and settles the root the receiver recomputes from `id` and the
verifier data (`Run.runRoot`). That run is what the soundness of the proof system gives of an
accepted proof of the run book (`SemVmLinkChecks.trace_sound_real`); it is the one hypothesis here
that is not a check of the receiver's.

* `journal_sealed`: the journal's transcript is sealed under `realPrimitives`, or `RunBreak`.
* `journal_witnessed`: every witnessed record's instance holds of a witness under
  `realPrimitives` (`Witnessed`), or `RunBreak`.
* `sealedToolRun_of_run`: with the receiver's checks of each record's grant and capability, the
  journal is a `SealedToolRun realPrimitives`, or `RunBreak`.
* `journal_established`: every witnessed call is then `Established`: delegated, admitted, its
  capability's, and witnessed; or `RunBreak`. -/

namespace PanZk.ToolCall

open PanZk.WitnessedCall PanZk.Bushel
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall.Text (digestAt)
open PanZk.WitnessedCall.Call (realSponge CallCheck)

set_option autoImplicit false

/-- The transcript of a journal whose witnessed records open their contexts is chained. -/
theorem journal_chained (id : Bytes) (j : List CallRecord) (carries : List Run.Carry)
    (hid : id.length = 32 ∧ ByteRange id) (hsize : (runCalls j).length < 2 ^ 64) (ho : Opened id 0 Run.zero32 j) :
    (journalTranscript id j carries).Chained :=
  ⟨hid.1, hid.2, hsize, opened_chained id j 0 Run.zero32 ho⟩

/-- **A verified proof of the run book seals the journal.** From what the receiver checks of the
journal (`ho`, `hd`, `hcarry`, one item of verifier data a witnessed record) and a run of the run
book that settles the root recomputed from the run's identifier and that data: the journal's
transcript is sealed under the primitives that run, or a located hash break occurred between that
run and the receiver's recomputation. -/
theorem journal_sealed (id : Bytes) (j : List CallRecord) (carries : List Run.Carry) (ds : List CallCheck)
    (hid : id.length = 32 ∧ ByteRange id) (hsize : (runCalls j).length < 2 ^ 64) (ho : Opened id 0 Run.zero32 j)
    (hlen : ds.length = (runCalls j).length)
    (hd : ∀ (k : Nat) (c : Run.CallRecord) (d : CallCheck), (runCalls j)[k]? = some c → ds[k]? = some d → d.Ok c.inst)
    (hcarry : ∀ k ∈ carries, Run.CarryOk (runCalls j) k)
    (mem : Heap) (rec : SRec) (hsem : BookSem Run.runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 58) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 (runCalls j).length)
    (hroot : digestAt mem rec.ret = Run.runRoot (journalTranscript id j carries) ds) :
    (journalTranscript id j carries).Sealed realPrimitives ∨ Run.RunBreak (journalTranscript id j carries) ds mem rec :=
  Run.run_sealed (journalTranscript id j carries) ds hlen hd (journal_chained id j carries hid hsize ho) hcarry
    mem rec hsem hentry hok hn hroot

/-- **Every witnessed record of a journal under a verified run proof holds of a witness**: its
request is the one its statement signs and its response is the server's, under the primitives that
run; or `RunBreak`. The seal that `sealed_witnessed` asks for is the run proof's (`journal_sealed`). -/
theorem journal_witnessed (id : Bytes) (j : List CallRecord) (carries : List Run.Carry) (ds : List CallCheck)
    (hid : id.length = 32 ∧ ByteRange id) (hsize : (runCalls j).length < 2 ^ 64) (ho : Opened id 0 Run.zero32 j)
    (hlen : ds.length = (runCalls j).length)
    (hd : ∀ (k : Nat) (c : Run.CallRecord) (d : CallCheck), (runCalls j)[k]? = some c → ds[k]? = some d → d.Ok c.inst)
    (hcarry : ∀ k ∈ carries, Run.CarryOk (runCalls j) k)
    (mem : Heap) (rec : SRec) (hsem : BookSem Run.runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 58) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 (runCalls j).length)
    (hroot : digestAt mem rec.ret = Run.runRoot (journalTranscript id j carries) ds)
    (p : Nat) (r : CallRecord) (c : Run.CallRecord) (hp : j[p]? = some r) (hr : r.witnessedCall = some c) :
    Witnessed realPrimitives c.inst ∨ Run.RunBreak (journalTranscript id j carries) ds mem rec :=
  (Classical.em (Run.RunBreak (journalTranscript id j carries) ds mem rec)).elim Or.inr fun nb =>
    Or.inl (sealed_witnessed realPrimitives id j carries
      ((journal_sealed id j carries ds hid hsize ho hlen hd hcarry mem rec hsem hentry hok hn hroot).resolve_right nb)
      p r c hp hr)

/-- **A journal under a verified run proof is a sealed tool run.** `hw` and `hrf` are the
receiver's checks of each record against the capabilities it knows (the grant's chain, the
admission, the instance's shape; a refusal's clause): they are `SealedToolRun`'s own fields. The
seal is the run proof's. -/
theorem sealedToolRun_of_run (caps : List Capability) (id : Bytes) (j : List CallRecord) (carries : List Run.Carry)
    (ds : List CallCheck)
    (hid : id.length = 32 ∧ ByteRange id) (hsize : (runCalls j).length < 2 ^ 64) (ho : Opened id 0 Run.zero32 j)
    (hlen : ds.length = (runCalls j).length)
    (hd : ∀ (k : Nat) (c : Run.CallRecord) (d : CallCheck), (runCalls j)[k]? = some c → ds[k]? = some d → d.Ok c.inst)
    (hcarry : ∀ k ∈ carries, Run.CarryOk (runCalls j) k)
    (mem : Heap) (rec : SRec) (hsem : BookSem Run.runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 58) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 (runCalls j).length)
    (hroot : digestAt mem rec.ret = Run.runRoot (journalTranscript id j carries) ds)
    (hw : ∀ r ∈ j, ∀ inst run index prev, r.outcome = .witnessed inst run index prev →
      ∃ cap ∈ caps, r.auth.capability = cap.digest ∧
        (∃ hops, chainValid (AuthGrant.self r.auth.root) hops ∧ chainLast (AuthGrant.self r.auth.root) hops = r.auth.grant) ∧
        callClause cap r.auth = none ∧ ∃ reveals, inst = cap.callInstance r.auth.args inst.statement reveals)
    (hrf : ∀ r ∈ j, ∀ c, r.outcome = .refused c →
      c = .capability ∨ ∃ cap ∈ caps, r.auth.capability = cap.digest ∧ callClause cap r.auth = some c) :
    SealedToolRun realPrimitives caps id j carries ∨ Run.RunBreak (journalTranscript id j carries) ds mem rec :=
  (journal_sealed id j carries ds hid hsize ho hlen hd hcarry mem rec hsem hentry hok hn hroot).imp
    (fun hs => ⟨ho, hs, hw, hrf⟩) fun nb => nb

/-- **Every witnessed call of a journal under a verified run proof is established**: delegated
from its root, admitted by its capability's clauses, of its capability's shape, and witnessed under
the primitives that run; or `RunBreak`. -/
theorem journal_established (caps : List Capability) (id : Bytes) (j : List CallRecord) (carries : List Run.Carry)
    (ds : List CallCheck)
    (hid : id.length = 32 ∧ ByteRange id) (hsize : (runCalls j).length < 2 ^ 64) (ho : Opened id 0 Run.zero32 j)
    (hlen : ds.length = (runCalls j).length)
    (hd : ∀ (k : Nat) (c : Run.CallRecord) (d : CallCheck), (runCalls j)[k]? = some c → ds[k]? = some d → d.Ok c.inst)
    (hcarry : ∀ k ∈ carries, Run.CarryOk (runCalls j) k)
    (mem : Heap) (rec : SRec) (hsem : BookSem Run.runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 58) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 (runCalls j).length)
    (hroot : digestAt mem rec.ret = Run.runRoot (journalTranscript id j carries) ds)
    (hw : ∀ r ∈ j, ∀ inst run index prev, r.outcome = .witnessed inst run index prev →
      ∃ cap ∈ caps, r.auth.capability = cap.digest ∧
        (∃ hops, chainValid (AuthGrant.self r.auth.root) hops ∧ chainLast (AuthGrant.self r.auth.root) hops = r.auth.grant) ∧
        callClause cap r.auth = none ∧ ∃ reveals, inst = cap.callInstance r.auth.args inst.statement reveals)
    (hrf : ∀ r ∈ j, ∀ c, r.outcome = .refused c →
      c = .capability ∨ ∃ cap ∈ caps, r.auth.capability = cap.digest ∧ callClause cap r.auth = some c)
    (p : Nat) (r : CallRecord) (inst : CallInstance) (run : Bytes) (index : Nat) (prev : Bytes)
    (hp : j[p]? = some r) (hout : r.outcome = .witnessed inst run index prev) :
    (∃ cap ∈ caps, Established realPrimitives cap r.auth inst) ∨ Run.RunBreak (journalTranscript id j carries) ds mem rec :=
  (Classical.em (Run.RunBreak (journalTranscript id j carries) ds mem rec)).elim Or.inr fun nb =>
    Or.inl (sealedToolRun_established
      (SealedToolRun.mk ho
        ((journal_sealed id j carries ds hid hsize ho hlen hd hcarry mem rec hsem hentry hok hn hroot).resolve_right nb) hw hrf)
      p r inst run index prev hp hout)

end PanZk.ToolCall

#assert_std_axioms
  PanZk.ToolCall.journal_chained
  PanZk.ToolCall.journal_sealed
  PanZk.ToolCall.journal_witnessed
  PanZk.ToolCall.sealedToolRun_of_run
  PanZk.ToolCall.journal_established

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.TakeReceipt
import SolanaLift.Whole.CheckedSettlement
import SolanaLift.Vault.CheckFlowSteps
import SolanaLift.Vault.CheckSettle

/-!
# Provenance of a single check through the recorded handlers

The history is supplied in the order used by Life, newest call first.
It permits successive FLOW calls, CHECKSETTLE and byte-preserving moves
between calls. The source and both vault readings are recovered from
members of this list. Establishing that every check in a program life
has such a history is a separate obligation.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Kit SolanaLift.Vault.Settle
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- The successful handler selected from this input, with the account
walk and memory conditions used to read its pre-state. -/
structure CheckCall (K : List UInt8 → Nat → UInt64) (r : Past_) (op : Nat) (handler : Stm)
    (g g' : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  tidy : Tidy' r.runtime
  hash : Hashes r.runtime K
  walked : Walks r.runtime r.input g
  began : ∃ c L, Began r.input g c A L D l
  whole : Whole g D l
  tag : (at_ tagAt).val g = some (.ofNat op)
  ran : ∃ n, handler.eval r.runtime statements (n+1) 1 g = .ok g'

variable {K : List UInt8 → Nat → UInt64} {rs : List Past_} {x : Acc}

/-- A history for one account. Skipping a call requires preservation of
its length and every data byte. The accounts may move in memory. -/
inductive CheckHistory (K : List UInt8 → Nat → UInt64) : List Past_ → Acc → Prop where
  | take_ {r rs g g'} {A : Nat → Nat} {D l} (call : CheckCall K r opTakeCheck take g g' A D l) :
      CheckHistory K (r :: rs) ⟨g', A 2⟩
  | flow_ {r rs g g'} {A : Nat → Nat} {D l} (was : CheckHistory K rs ⟨g,A 2⟩)
      (call : CheckCall K r opFlows flows g g' A D l) : CheckHistory K (r :: rs) ⟨g', A 2⟩
  | settled {r rs g g'} {A : Nat → Nat} {D l} (was : CheckHistory K rs ⟨g,A 2⟩)
      (call : CheckCall K r opCheckSettle checkSettle g g' A D l) : CheckHistory K (r :: rs) ⟨g', A 2⟩
  | moved {rs : List Past_} {x y : Acc} (was : CheckHistory K rs x) (same : Laid x.g x.a y.g y.a) :
      CheckHistory K rs y
  | kept {rs : List Past_} {x : Acc} (r : Past_) (was : CheckHistory K rs x) : CheckHistory K (r :: rs) x

def FromTake (K : List UInt8 → Nat → UInt64) (rs : List Past_) (x : Acc) : Prop :=
  ∃ r ∈ rs, ∃ g g' A D l, CheckCall K r opTakeCheck take g g' A D l ∧ x = ⟨g, A 1⟩

def StartedAt (K : List UInt8 → Nat → UInt64) (rs : List Past_) (V : Dg) (seq inbox : Nat)
    (ch : Dg) : Prop :=
  ∃ r ∈ rs, ∃ g g' A D l, CheckCall K r opFlows flows g g' A D l ∧
    IsVault ⟨g,A 1⟩ (progOf g D l) ∧ keyOf_ g A 1 = V ∧
    (∃ q i : UInt64, dw g (A 1) vSeq = some q ∧ dw g (A 1) vInbox = some i ∧
      q.toNat = seq ∧ i.toNat = inbox) ∧ dgOf g (.ofNat (A 1 + (aData + vInboxChain))) = ch

/-- The vault key, sequence, inbox and chain all come from the same
successful FLOW invocation in the given history. -/
theorem CheckCall.startedAt {r : Past_} {g g' : GuestMem} {A : Nat → Nat} {D l : Nat}
    (call : CheckCall K r opFlows flows g g' A D l) (atRun : r ∈ rs)
    (q i : UInt64) (vault : IsVault ⟨g,A 1⟩ (progOf g D l))
    (seq : dw g (A 1) vSeq = some q) (ib : dw g (A 1) vInbox = some i) :
    StartedAt K rs (keyOf_ g A 1) q.toNat i.toNat
      (dgOf g (.ofNat (A 1 + (aData + vInboxChain)))) :=
  ⟨r, atRun, g, g', A, D, l, call, vault, rfl, ⟨q, i, seq, ib, rfl, rfl⟩, rfl⟩

def ExecutionAt (K : List UInt8 → Nat → UInt64) (rs : List Past_) (V exec : Dg) : Prop :=
  ∃ r ∈ rs, ∃ g g' A D l, CheckCall K r opCheckSettle checkSettle g g' A D l ∧
    IsVault ⟨g,A 1⟩ (progOf g D l) ∧ keyOf_ g A 1 = V ∧
    dgOf g (.ofNat (A 1 + (aData + vExecution))) = exec

/-- The decoded lists arise by appending payloads of actual FLOW calls
in chronological order. The account history identifies the relevant calls.
Calls on other accounts need not contribute. -/
inductive FlowTranscript (K : List UInt8 → Nat → UInt64) :
    List Past_ → List PanZk.Zkvm.SolanaSquared.Book.Crossing → List Exit → Prop where
  | empty {rs : List Past_} : FlowTranscript K rs [] []
  | skip {rs ds es} (r : Past_) (prev : FlowTranscript K rs ds es) :
      FlowTranscript K (r :: rs) ds es
  | record {r rs g g' A D l ds es} (prev : FlowTranscript K rs ds es)
      (call : CheckCall K r opFlows flows g g' A D l)
      (size : ∃ j, l = 2 + 80 * j)
      (kind : g.load .b1 (.ofNat (D + 1)) = some 1 ∨ g.load .b1 (.ofNat (D + 1)) = some 2) :
      FlowTranscript K (r :: rs) (ds ++ entriesBy g D l) (es ++ toldBy g D l)

def InHistory (K : List UInt8 → Nat → UInt64) (rs : List Past_) (y : Acc) : Prop :=
  ∃ x, FromTake K rs x ∧ ∃ stmt ds es,
    FlowTranscript K rs ds es ∧
    CheckInfo K (TakeSource x) (StartedAt K rs) (ExecutionAt K rs) y.g y.a stmt ds es

private theorem earlier {P : Past_ → Prop} {rs : List Past_} {r : Past_}
    (h : ∃ z ∈ rs, P z) : ∃ z ∈ r :: rs, P z := by
  obtain ⟨z,mem,p⟩ := h
  exact ⟨z,List.mem_cons_of_mem _ mem,p⟩

theorem InHistory.cons (r : Past_) (h : InHistory K rs x) : InHistory K (r::rs) x := by
  obtain ⟨src,orig,stmt,ds,es,tr,info⟩ := h
  exact ⟨src,earlier orig,stmt,ds,es,.skip r tr,info.mono (fun _ _ _ => id)
    (fun _ _ _ _ => earlier) (fun _ _ => earlier)⟩

/-- The read of the verifier account, the initial inbox and the execution
key come from actual calls. Neither provenance predicate is left open. -/
theorem CheckHistory.info (h : CheckHistory K rs x) : InHistory K rs x := by
  induction h with
  | @take_ r rs g g' A D l call =>
    obtain ⟨_,_,B⟩ := call.began
    obtain ⟨_,run⟩ := call.ran
    exact ⟨⟨g,A 1⟩, ⟨r,List.mem_cons_self,g,g',A,D,l,call,rfl⟩, by
      obtain ⟨stmt, info⟩ := take_source (St := StartedAt K (r::rs)) (Ex := ExecutionAt K (r::rs))
        call.tidy call.hash B call.whole run
      exact ⟨stmt,[],[],.empty,info⟩⟩
  | @flow_ r rs g g' A D l _ call ih =>
    obtain ⟨_,_,B⟩ := call.began
    obtain ⟨_,run⟩ := call.ran
    obtain ⟨src, orig, stmt, ds, es, tr, info⟩ := ih
    have info' := info.mono (TF' := TakeSource src) (St' := StartedAt K (r::rs)) (Ex' := ExecutionAt K (r::rs))
      (fun _ _ _ => id) (fun _ _ _ _ => earlier) (fun _ _ => earlier)
    obtain ⟨_,size,kind,out⟩ := flows_full call.tidy call.hash B call.whole run info'
      (call.startedAt (rs := r :: rs) List.mem_cons_self)
    exact ⟨src,earlier orig,stmt,_,_,.record tr call size kind,out⟩
  | @settled r rs g g' A D l _ call ih =>
    obtain ⟨_,_,B⟩ := call.began
    obtain ⟨_,run⟩ := call.ran
    obtain ⟨src,orig,stmt,ds,es,tr,info⟩ := ih.cons r
    have out := checkSettle_full call.tidy call.hash B run info
      (fun vault => ⟨r,List.mem_cons_self,g,g',A,D,l,call,vault,rfl,rfl⟩)
    exact ⟨src,orig,stmt,ds,es,tr,out.2.2⟩
  | moved _ same ih =>
    obtain ⟨src,orig,stmt,ds,es,tr,info⟩ := ih
    exact ⟨src,orig,stmt,ds,es,tr,info.laid same⟩
  | kept r _ ih => exact ih.cons r

/-- At the point of settlement, the pre/post state, both flow digests,
the prior vault reads and the source account all refer to this statement. -/
theorem CheckHistory.checked {g : GuestMem} {A : Nat → Nat} {D l : Nat}
    (F : Flat g) (p : ProvedCheck g A D l) (h : CheckHistory K rs ⟨g,A 7⟩) :
    ∃ src, FromTake K rs src ∧ ∃ stmt ds es,
      FlowTranscript K rs ds es ∧
      CheckInfo K (TakeSource src) (StartedAt K rs) (ExecutionAt K rs) g (A 7) stmt ds es ∧
      CheckedFlows K (TakeSource src) (StartedAt K rs) (ExecutionAt K rs) g A D stmt ds es := by
  obtain ⟨src,origin,stmt,ds,es,tr,info⟩ := h.info
  exact ⟨src,origin,stmt,ds,es,tr,info,info.checked F p⟩

open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (ChainIn inBlocks)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Statement behind)
open Dsig.Piop

/-- A committee settlement consumes the check at index 7. Recover that
check's statement, verifier source and producer finality together. The
receipt for that statement needs the corresponding queue history,
stable inbox at this sequence, and bounds and queries for these entries. -/
theorem Setup.certified_of_history {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E]
    {s : Setup E ι M} {S : Runtime} {g0 g g' : GuestMem} {c n D l : Nat} {A L : Nat → Nat}
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S s.keccak)
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    {vn vf vq : UInt64} (sc : SoundCommittee g (A 1) vn vf vq)
    (history : CheckHistory s.keccak rs ⟨g, A 7⟩)
    {prior : Statement Block} {seat : ι → Nat} {unit : Nat}
    (previous : s.net.Final prior)
    (state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)))
    (votes : s.HeaderVotes g (A 5) (D + (2 + headerLen)) D seat prior)
    (floor_ : ∀ j, j < vn.toNat → unit ≤
      behind (s.net.table prior).stake (s.net.table prior).voters seat j)
    (threshold : 2 * (s.net.table prior).total < 3 * (vq.toNat * unit)) :
    ∃ src, FromTake s.keccak rs src ∧ ∃ stmt ds es,
      FlowTranscript s.keccak rs ds es ∧
      CheckInfo s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
        g (A 7) stmt ds es ∧
      CheckedFlows s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
        g A D stmt ds es ∧
      s.Certified (dgIn stmt atPost) ∧
      ∀ (W : World) (first : Nat) (initial : Dg),
        (∀ seq ib ch, StartedAt s.keccak rs (dgOf g (.ofNat (D + hInstance))) seq ib ch →
          dw g (A 1) vSeq = some (.ofNat seq) → ib = first ∧ ch = initial) →
        dw g (A 1) vInbox = some (.ofNat first) → first + ds.length < 2^64 →
        s.EntryHistory S W g A D l first initial →
        ChainIn turbo s.asked Dg.zero (inBlocks ds) →
        s.Receipt W first (dgIn stmt atIns) ∨ ∃ xs, LinkCollides s.keccak initial first xs ds := by
  obtain ⟨src,orig,stmt,ds,es,tr,info⟩ := history.info
  obtain ⟨checked,taken,cert⟩ := s.checked_committee_settlement T Y H B W0 r active sc info
    previous state votes floor_ threshold
  refine ⟨src,orig,stmt,ds,es,tr,info,checked,cert,?_⟩
  intro W first initial stable inbox fits entries asked
  exact s.receipt_of_checked B.flat checked taken stable inbox fits entries asked

#assert_std_axioms CheckCall.startedAt InHistory.cons CheckHistory.info CheckHistory.checked Setup.certified_of_history
end SolanaLift.SolanaSquared.Whole

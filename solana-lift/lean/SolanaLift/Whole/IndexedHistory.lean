-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CheckHistory
import SolanaLift.Whole.MovementEvidence

/-!
# From the checked input and queue history to indexed receipts

For an advancing inbox, observers identify the digest of each shown
proof with the input digest of the consumed check. The pre-state
record chain and the ordered FLOW transcript are compared at the
header endpoint. A mismatch identifies the two records of a conflicting
link. An unchanged inbox needs none of this evidence.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle SolanaLift.Vault.Kit
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg Port ChainIn chain inBlocks)
open Dsig.Piop

set_option autoImplicit false
variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- What the run log, account history and query log supply in the
advancing case. Only the input digest has to agree with the observer's
proof. The record payloads are independent of the check's payloads. -/
def Setup.QueueCall (s : Setup E ι M) (r : Past_) (first : Nat) (digest : Dg) : Prop :=
  ∃ rs g g' A L D l n Vs initial,
    (r :: rs).IsSuffix s.runs ∧
    Tidy' r.runtime ∧ SystemDoes r.runtime ∧ Hashes r.runtime s.keccak ∧
    Walks r.runtime r.input g ∧ Began r.input g 8 A L D l ∧
    (at_ tagAt).val g = some (.ofNat opSettle) ∧
    settle.eval r.runtime statements (n + 1) 1 g = .ok g' ∧
    Turn s.day r.runtime s.keccak s.program Vs s.asked r.before r.after g g' 8 A D l ∧
    keyOf_ g A 1 = s.vault ∧ IsVault (r.before s.vault) s.program ∧
    CheckHistory s.keccak rs ⟨g,A 7⟩ ∧
    dgOf g (.ofNat (A 7 + bw bTold)) = digest ∧
    (∀ seq ib ch, StartedAt s.keccak rs s.vault seq ib ch →
      dw g (A 1) vSeq = some (.ofNat seq) → ib = first ∧ ch = initial) ∧
    s.EntryHistory r.runtime r.before g A D l first initial ∧
    ∀ ds es, FlowTranscript s.keccak rs ds es → chain turbo (inBlocks ds) = digest →
      first + ds.length < 2^64 ∧ ChainIn turbo s.asked Dg.zero (inBlocks ds)

/-- The two lists have the same interval and endpoint. One is read
from the queue, the other decoded from recorded FLOW instructions. -/
def Setup.QueueConflict (s : Setup E ι M) (r : Past_) (first : Nat) (digest : Dg) : Prop :=
  ∃ rs, ∃ xs : List PanZk.Zkvm.SolanaSquared.Book.Crossing, ∃ ds es initial,
    (r :: rs).IsSuffix s.runs ∧
    FlowTranscript s.keccak rs ds es ∧ chain turbo (inBlocks ds) = digest ∧
    (∀ j (hj : j < xs.length), ∃ back salt, s.ReadEntry r.before (first + j) xs[j] back salt) ∧
    xs.length = ds.length ∧
    linkChain s.keccak initial first xs = linkChain s.keccak initial first ds ∧
    LinkCollides s.keccak initial first xs ds

theorem Setup.QueueCall.receipt {r : Past_} {u v : Port} {digest : Dg}
    (call : s.QueueCall r u.v.inbox digest) (took : s.Took r u v) :
    s.Receipt r.before u.v.inbox digest ∨ s.QueueConflict r u.v.inbox digest := by
  obtain ⟨rs,g,g',A,L,D,l,n,Vs,initial,suffix,T,Y,H,_,B,_,run,turn,key,vault,hist,
    input_,stable,entries,queries⟩ := call
  obtain ⟨_,_,_,_,_,_,books,_⟩ := took
  obtain ⟨word,read,wval⟩ := books.held.inbox
  have like := (turn.given_ 1 (by decide)).1
  rw [key] at like
  have inbox : dw g (A 1) vInbox = some (.ofNat u.v.inbox) := by
    rw [← wval, UInt64.ofNat_toNat]
    exact (like.data vInbox (by rw [vault.len]; decide)).trans read
  obtain ⟨_,_,inst,p,taken,_⟩ := settle_extract (Q := s.asked) T Y H B turn.whole run
  obtain ⟨src,_,stmt,ds,es,tr,info,checked⟩ := hist.checked B.flat p
  have eq : chain turbo (inBlocks ds) = digest := by
    rcases info.phase with done | ⟨_,_,ins,_⟩
    · exact absurd (Option.some.inj (done.symm.trans p.phase)) (by decide)
    · exact checked.ins.symm.trans (ins.symm.trans input_)
  obtain ⟨fits,asked⟩ := queries ds es tr eq
  obtain ⟨seq,ib,ch,st,atSeq,final,flow⟩ := checked.origin
  rw [inst,key] at st
  obtain ⟨rfl,rfl⟩ := stable seq ib ch st atSeq
  cases taken with
  | same old _ =>
    have len := congrArg UInt64.toNat (Option.some.inj (final.symm.trans (old.trans inbox)))
    rw [lit_toNat fits, lit_toNat (by omega)] at len
    exact .inl ⟨ds,asked,eq,fun j hj => by omega⟩
  | advanced next atHeader lt _ _ placed endpoint =>
    have count := congrArg UInt64.toNat (Option.some.inj (final.symm.trans atHeader))
    rw [lit_toNat fits] at count
    rw [wAt_load B.flat inbox, lit_toNat (by omega)] at lt
    obtain ⟨xs,len,link,reads⟩ := entries next atHeader lt placed
    have sameLen := Nat.add_left_cancel (len.trans count.symm)
    have sameEnd := (link.trans endpoint).trans flow.symm
    rcases linkChain_eq_or_collide s.keccak _ _ xs ds sameLen sameEnd with rfl | clash
    · exact .inl ⟨_,asked,eq,reads⟩
    · exact .inr ⟨rs,xs,ds,es,_,suffix,tr,eq,reads,sameLen,sameEnd,clash⟩

/-- The indexed field of Grants, with coverage required only when the
inbox advances. Conflicts are excluded only for the two witnessed lists
of the relevant run, interval and digest. -/
theorem Setup.indexed_of_queue_calls
    (coverage : ∀ r ∈ s.runs, ∀ u v, s.Took r u v → u.v.inbox < v.v.inbox →
      ∀ c ∈ s.checks, Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
        s.QueueCall r u.v.inbox (dgIn c.stmt atIns) ∧
        ¬ s.QueueConflict r u.v.inbox (dgIn c.stmt atIns)) :
    ∀ r ∈ s.runs, ∀ u v, s.Took r u v → Moved u.v v.v →
      ∀ c ∈ s.checks, Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
        s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) := by
  intro r hr u v took _ c hc sh
  by_cases same : v.v.inbox = u.v.inbox
  · exact s.indexed_stationary same sh
  have count := sh.inbox
  obtain ⟨call,no⟩ := coverage r hr u v took (by omega) c hc sh
  exact (call.receipt took).resolve_right no

#assert_std_axioms Setup.QueueCall.receipt Setup.indexed_of_queue_calls
end SolanaLift.SolanaSquared.Whole

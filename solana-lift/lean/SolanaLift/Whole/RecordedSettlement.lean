-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.PresentedHistory
import SolanaLift.Whole.IndexedHistory

/-!
# Whole-system statement with recorded settlement evidence

This version of the assumptions keeps the deployment and consensus
conditions of Supposed. The three movement fields of Grants are obtained
from records. Committee coverage, archive and queue completeness still
need evidence for a particular deployment. The unmatched branches of
SETTLE are outside this coverage unless Broke has already occurred.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared.Book (Dg Port rootOf)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika.Finality (SignsAhead)
open Dsig.LastProof.Ext

set_option autoImplicit false
variable {ι M : Type} {s : Setup Ext ι M}

/-- One settlement of this vault exhibits a conflicting queue link for
a proof in the archive. The interval and digest are the ones at stake. -/
def Setup.RecordedQueueConflict (s : Setup Ext ι M) : Prop :=
  ∃ r ∈ s.runs, ∃ u v, s.Took r u v ∧ u.v.inbox < v.v.inbox ∧
    ∃ c ∈ s.checks, Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v ∧
      s.QueueConflict r u.v.inbox (dgIn c.stmt atIns)

structure RecordedSettlement (s : Setup Ext ι M) : Prop where
  emitted : build = .ok s.file
  program_ : s.program ≠ Dg.zero
  one : ∀ V, s.vaults V → ∀ {t : Kind} {n : Nat} {x y : Dg},
    At s.day s.asked s.program V t n x → At s.day s.asked s.program V t n y → x = y
  system : s.Apart Dg.zero
  few : s.runs.length < 2 ^ 36
  soon : s.now < 2 ^ 62
  accounts : ∀ k, Full (s.world k) ∧ ∀ z, (s.world k).hw aLamports = some z → z.toNat < 2 ^ 62
  up : ∀ t, s.now ≤ t → t < 2 ^ 62 → s.Up t
  genesis : ∀ r ∈ s.runs, ¬ IsVault (r.before s.vault) s.program → IsVault (r.after s.vault) s.program →
    ∃ g, Genesis turbo s.asked s.cfg s.be g ∧ ∀ P Bs rent more,
      s.Books r.after P Bs rent more → P.v.root = rootOf turbo g
  carried : RunsAsSolana s.reading s.name s.reads
  third : ∀ h, (s.net.table h).Third s.off
  votes : ∀ h, PanZk.Zkvm.Samasika.Finality.Follows (s.net.table h) s.off (s.votes h)
  signs : SignsAhead s.net s.off s.votes
  life : Life s.day s.keccak s.asked s.program s.vaults s.file s.runs s.now s.world
  /-- All records refer to the same run and the same ports. Coverage
  includes every shown check when the inbox advances. -/
  coverage : ∀ r ∈ s.runs, ∀ u v, s.Took r u v → Moved u.v v.v →
    Broke s ∨ s.CommitteeCall r ∧ s.ArchivedCall r u v ∧
      (u.v.inbox < v.v.inbox → ∀ c ∈ s.checks,
        Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
        s.QueueCall r u.v.inbox (dgIn c.stmt atIns))

/-- The archive condition has a concrete consequence even before the
opening and key-conflict alternatives are split. -/
theorem RecordedSettlement.listed (data : RecordedSettlement s)
    (ok : ¬ Broke s) {r : Past_} {u v : Port} (mem : r ∈ s.runs)
    (step : s.Took r u v) (move : Moved u.v v.v) :
    s.Certified v.v.root ∧ ∃ c ∈ s.checks, MultiReceipt s.room c ∧ s.LedgerEffects c u v := by
  obtain ⟨committee,arch,_⟩ := (data.coverage r mem u v step move).resolve_left ok
  obtain ⟨rs,g,g',A,L,D,l,n,Vs,keys,_,_,_,_,_,_,_,_,_,_,_,hist,_,archive⟩ := arch
  obtain ⟨src,orig,stmt,ds,es,tr,info⟩ := hist.info
  obtain ⟨c,hc,multi,_,_,_,effects⟩ := archive src stmt ds es orig tr info
  exact ⟨committee.certified step,c,hc,multi,effects⟩

#tooth empty_archive_rejects_movement : ∀ {r : Past_} {u v : Port},
    ¬ Broke s → r ∈ s.runs → s.Took r u v → Moved u.v v.v →
    s.checks = [] → ¬ RecordedSettlement s := by
  intro r u v ok mem step move empty data
  obtain ⟨_,c,hc,_⟩ := data.listed ok mem step move
  rw [empty] at hc
  exact List.not_mem_nil hc

theorem RecordedSettlement.supposed (data : RecordedSettlement s)
    (secure : ¬ Broke s) (opening : ¬ s.OpeningBroke) (keys : ¬ s.KeyConflict)
    (queue : ¬ s.RecordedQueueConflict) : Supposed s where
  emitted := data.emitted
  program_ := data.program_
  one := data.one
  system := data.system
  few := data.few
  soon := data.soon
  accounts := data.accounts
  up := data.up
  genesis := data.genesis
  shown := s.shown_of_archived_calls
    (fun r hr u v took moved => (data.coverage r hr u v took moved).imp_right fun h => h.2.1)
    keys opening
  indexed := s.indexed_of_queue_calls (by
    intro r hr u v took advanced c hc sh
    have moved : Moved u.v v.v := by
      intro same
      rw [same.2.1] at advanced
      exact Nat.lt_irrefl _ advanced
    have cov := (data.coverage r hr u v took moved).resolve_left secure
    exact ⟨cov.2.2 advanced c hc sh,fun conflict => queue ⟨r,hr,u,v,took,advanced,c,hc,sh,conflict⟩⟩)
  certified := s.certified_of_committee_calls
    (fun r hr u v took moved => (data.coverage r hr u v took moved).imp_right And.left)
  carried := data.carried
  third := data.third
  votes := data.votes
  signs := data.signs
  life := data.life

/-- A failure case names the opening, execution-key encoding, or queue
link in question. No global injectivity assumption on digests is used. -/
theorem holds_of_recorded_settlement (data : RecordedSettlement s) :
    Broke s ∨ s.OpeningBroke ∨ s.KeyConflict ∨ s.RecordedQueueConflict ∨ Holds s := by
  by_cases secure : Broke s
  · exact .inl secure
  right
  by_cases opening : s.OpeningBroke
  · exact .inl opening
  right
  by_cases keys : s.KeyConflict
  · exact .inl keys
  right
  by_cases queue : s.RecordedQueueConflict
  · exact .inl queue
  exact .inr ((holds_of_life (data.supposed secure opening keys queue)).resolve_left secure)

#assert_std_axioms RecordedSettlement.listed RecordedSettlement.supposed holds_of_recorded_settlement
end SolanaLift.SolanaSquared.Whole

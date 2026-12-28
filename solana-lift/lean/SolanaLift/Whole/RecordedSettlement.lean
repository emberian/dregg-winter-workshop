-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.PresentedHistory
import SolanaLift.Whole.IndexedHistory
import SolanaLift.Whole.Witness

/-!
# Whole-system statement with recorded settlement evidence

This version of the assumptions keeps the deployment and consensus
conditions of Supposed. The three movement fields of Grants are obtained
from records. Committee coverage, archive and queue completeness still
need evidence for a particular deployment. The unmatched branches of
SETTLE are outside this coverage unless Broke has already occurred.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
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

private theorem history_of_member {r : Past_} {runs : List Past_} (hr : r ∈ runs) :
    ∃ rs, (r :: rs).IsSuffix runs := by
  induction runs with
  | nil => exact (List.not_mem_nil hr).elim
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with eq | mem
    · subst x
      exact ⟨xs, [], rfl⟩
    obtain ⟨rs, ys, eq⟩ := ih mem
    exact ⟨rs, x :: ys, congrArg (x :: ·) eq⟩

open SolanaLift.Vault.Settle Dsig.Piop
open PanZk.Zkvm.Samasika.Finality (behind)
open PanZk.Zkvm.SolanaSquared.Book (ChainIn chain inBlocks)

/-- A single SETTLE execution at a position in the history supplies all
three records. The header, archive and queue evidence share the input,
memory, vault address and earlier runs. When the inbox advances, one
observed digest and one queue history suffice for all shown checks with
that digest. The caller supplies the records for moving runs and the
deployment and consensus facts. -/
theorem RecordedSettlement.of_history
    (emitted : build = .ok s.file)
    (program_ : s.program ≠ Dg.zero)
    (one : ∀ V, s.vaults V → ∀ {t : Kind} {n : Nat} {x y : Dg},
    At s.day s.asked s.program V t n x → At s.day s.asked s.program V t n y → x = y)
    (system : s.Apart Dg.zero)
    (few : s.runs.length < 2 ^ 36)
    (soon : s.now < 2 ^ 62)
    (accounts : ∀ k, Full (s.world k) ∧ ∀ z, (s.world k).hw aLamports = some z → z.toNat < 2 ^ 62)
    (up : ∀ t, s.now ≤ t → t < 2 ^ 62 → s.Up t)
    (genesis : ∀ r ∈ s.runs, ¬ IsVault (r.before s.vault) s.program → IsVault (r.after s.vault) s.program →
    ∃ g, Genesis turbo s.asked s.cfg s.be g ∧ ∀ P Bs rent more,
      s.Books r.after P Bs rent more → P.v.root = rootOf turbo g)
    (carried : RunsAsSolana s.reading s.name s.reads)
    (third : ∀ h, (s.net.table h).Third s.off)
    (votes : ∀ h, PanZk.Zkvm.Samasika.Finality.Follows (s.net.table h) s.off (s.votes h))
    (signs : SignsAhead s.net s.off s.votes)
    (life : Life s.day s.keccak s.asked s.program s.vaults s.file s.runs s.now s.world)
    (log : ¬ Broke s → ∀ r rs, (r :: rs).IsSuffix s.runs → ∀ u v, s.Took r u v →
      Moved u.v v.v →
      ∃ g g' A L D l n Vs keys vn vf vq prior seat unit,
        Tidy' r.runtime ∧ SystemDoes r.runtime ∧ Hashes r.runtime s.keccak ∧
        Walks r.runtime r.input g ∧ Began r.input g 8 A L D l ∧
        (at_ tagAt).val g = some (.ofNat opSettle) ∧
        settle.eval r.runtime statements (n + 1) 1 g = .ok g' ∧
        Turn s.day r.runtime s.keccak s.program Vs s.asked r.before r.after g g' 8 A D l ∧
        keyOf_ g A 1 = s.vault ∧ IsVault (r.before s.vault) s.program ∧
        CheckHistory s.keccak rs ⟨g,A 7⟩ ∧
        g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1 ∧
        SoundCommittee g (A 1) vn vf vq ∧ s.net.Final prior ∧
        s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
          dgOf g (.ofNat (D + hPost)) ∧
        s.HeaderVotes g (A 5) (D + (2 + headerLen)) D seat prior ∧
        (∀ j, j < vn.toNat → unit ≤ behind (s.net.table prior).stake (s.net.table prior).voters seat j) ∧
        2 * (s.net.table prior).total < 3 * (vq.toNat * unit) ∧
        (∀ d, ExecutionAt s.keccak rs s.vault d → d = K4 s.keccak (keysBytes s.instance_ keys)) ∧
        (∀ src stmt ds es, FromTake s.keccak rs src → FlowTranscript s.keccak rs ds es →
          CheckInfo s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
            g (A 7) stmt ds es →
          ∃ c ∈ s.checks, MultiReceipt s.room c ∧ c.stmt = stmt ∧ c.ins = ds ∧
            c.outs = es.map exitToCrossing ∧ s.LedgerEffects c u v) ∧
        (u.v.inbox < v.v.inbox →
          ∃ initial,
            (∀ c ∈ s.checks, Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
              dgOf g (.ofNat (A 7 + bw bTold)) = dgIn c.stmt atIns) ∧
            (∀ seq ib ch, StartedAt s.keccak rs s.vault seq ib ch →
              dw g (A 1) vSeq = some (.ofNat seq) → ib = u.v.inbox ∧ ch = initial) ∧
            s.EntryHistory r.runtime r.before g A D l u.v.inbox initial ∧
            ∀ ds es, FlowTranscript s.keccak rs ds es →
              chain turbo (inBlocks ds) = dgOf g (.ofNat (A 7 + bw bTold)) →
              u.v.inbox + ds.length < 2^64 ∧ ChainIn turbo s.asked Dg.zero (inBlocks ds))) :
    RecordedSettlement s where
  emitted := emitted
  program_ := program_
  one := one
  system := system
  few := few
  soon := soon
  accounts := accounts
  up := up
  genesis := genesis
  carried := carried
  third := third
  votes := votes
  signs := signs
  life := life
  coverage := by
    intro r hr u v step moved
    by_cases broken : Broke s
    · exact .inl broken
    obtain ⟨rs, suffix⟩ := history_of_member hr
    obtain ⟨g,g',A,L,D,l,n,Vs,keys,vn,vf,vq,prior,seat,unit,
      tidy,sys,hashes,walk,began,tag,run,turn,key,vault,hist,active,committee,
      final_,state,votes_,stake,threshold,binding,archive,queue⟩ :=
      log broken r rs suffix u v step moved
    refine .inr ⟨⟨g,g',A,L,D,l,n,Vs,vn,vf,vq,prior,seat,unit,tidy,sys,hashes,
      walk,began,tag,run,turn,key,active,committee,final_,state,votes_,stake,threshold⟩,
      ⟨rs,g,g',A,L,D,l,n,Vs,keys,suffix,tidy,sys,hashes,walk,began,tag,run,turn,key,
        vault,hist,binding,archive⟩, ?_⟩
    intro advanced c hc shown
    obtain ⟨initial,digest,started,entries,flow⟩ := queue advanced
    have hd := digest c hc shown
    refine ⟨rs,g,g',A,L,D,l,n,Vs,initial,suffix,tidy,sys,hashes,walk,began,tag,
      run,turn,key,vault,hist,hd,started,entries,?_⟩
    intro ds es tr eq
    exact flow ds es tr (eq.trans hd.symm)

/-- With no checks on file, the existing accounting condition rules out
every movement unless the execution already broke. This implication only
covers empty archives. A live settlement needs separate call records. -/
theorem RecordedSettlement.of_empty_archive (a : Supposed s) (empty : s.checks = []) :
    RecordedSettlement s where
  emitted := a.emitted
  program_ := a.program_
  one := a.one
  system := a.system
  few := a.few
  soon := a.soon
  accounts := a.accounts
  up := a.up
  genesis := a.genesis
  carried := a.carried
  third := a.third
  votes := a.votes
  signs := a.signs
  life := a.life
  coverage := by
    intro r hr u v step moved
    rcases a.shown r hr u v step moved with broken | ⟨c,hc,_⟩
    · exact .inl broken
    rw [empty] at hc
    exact (List.not_mem_nil hc).elim

/-- In the three runs of `a_world` the vault opens, accepts a deposit
and freezes. There is no settled movement in this example. -/
theorem a_recorded_world {out : Assembled} (b : build = .ok out)
    (K : List UInt8 → Nat → UInt64) (cost : UInt32 → VmState → Int64)
    (rate : Meter.Rates Meter.tariff cost) (room : Room Ext) (reading : Reading) :
    ∃ a : Setup Ext Nat M, RecordedSettlement a ∧ a.runs.length = 3 ∧
      a.checks = [] ∧ IsVault (a.world a.vault) a.program := by
  obtain ⟨w₁,w₂,w,a,three,_,empty,vault,_⟩ := a_world (M := M) b K cost rate room reading
  exact ⟨_, RecordedSettlement.of_empty_archive a empty, three, empty, vault⟩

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

#assert_std_axioms RecordedSettlement.of_history RecordedSettlement.of_empty_archive a_recorded_world
  RecordedSettlement.listed RecordedSettlement.supposed holds_of_recorded_settlement
end SolanaLift.SolanaSquared.Whole

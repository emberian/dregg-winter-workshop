-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.SettlementArchive
import SolanaLift.Whole.RecordedSettlement

/-!
# One execution and opening per movement

Program life supplies the run. The observer identifies SETTLE, the earlier check
history and the final state of one verifier run. For an advancing inbox
a scan of the listed statements checks that all candidates with these
roots and instance name the same input digest. Query coverage and
the observations of the queue, stake and signed bytes remain external.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open SolanaLift.Vault.Settle SolanaLift.LastProof
open PanZk.Zkvm.SolanaSquared.Book (Dg Port rootOf Broken ChainIn chain inBlocks outBlocks
  inBlocks_inj chain_eq Discharge)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Statement SignsAhead behind)
open Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
variable {ι M : Type} {s : Setup Ext ι M} {u v : Port}

/-- Run the consistency check on the finite archive, without deciding
whether a candidate has a valid proof. -/
def Setup.inputsAgree (s : Setup Ext ι M) (u v : Port) (digest : Dg) : Bool :=
  s.checks.all fun c => decide (dgIn c.stmt atPre = u.v.root → dgIn c.stmt atPost = v.v.root →
    dgIn c.stmt atInstance = s.instance_ → dgIn c.stmt atIns = digest)

#tooth tooth_disagreeing_input : ∀ {digest : Dg} {c : Check Ext (Evident M)},
    c ∈ s.checks → Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
    dgIn c.stmt atIns ≠ digest → s.inputsAgree u v digest ≠ true := by
  intro digest c mem sh wrong ok
  exact wrong (of_decide_eq_true (List.all_eq_true.mp ok c mem) sh.pre sh.post sh.instance_)

/-- Reads for the non-failure branch, indexed by the actual account walk.
The program life supplies execution and the runtime turn separately. -/
structure MovementInputs (s : Setup Ext ι M) (r : Past_) (rs : List Past_) (u v : Port)
    (g : GuestMem) (A : Nat → Nat) (D l : Nat) where
  key : keyOf_ g A 1 = s.vault
  vault : IsVault (r.before s.vault) s.program
  history : CheckHistory s.keccak rs ⟨g,A 7⟩
  active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1
  vn : UInt64
  vf : UInt64
  vq : UInt64
  numbers : SoundCommittee g (A 1) vn vf vq
  prior : Statement Block
  seat : ι → Nat
  unit : Nat
  previous : s.net.Final prior
  state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
    dgOf g (.ofNat (D + hPost))
  valid : Dg → List UInt8 → Prop
  voterKey : ι → Dg
  auth : verifiedRecords valid g (headerSignatures g (A 5) D)
  roster : ∀ i ∈ (s.net.table prior).voters,
    dgOf g (.ofNat (D + (2 + headerLen) + 32 * seat i)) = voterKey i
  policy : ∀ i ∈ (s.net.table prior).voters,
    valid (voterKey i) (tagB "SSQCERT1" ++ dgB (headerDigest s.keccak g D)) →
    s.net.signs i ((s.producers (dgOf g (.ofNat (D + hPost)))).run.cert :: prior)
  floor_ : ∀ j, j < vn.toNat → unit ≤
    behind (s.net.table prior).stake (s.net.table prior).voters seat j
  threshold : 2 * (s.net.table prior).total < 3 * (vq.toNat * unit)
  keys : List Dg
  pin : ∀ d, ExecutionAt s.keccak rs s.vault d → d = K4 s.keccak (keysBytes s.instance_ keys)
  check : Check Ext (Evident M)
  listed : check ∈ s.checks
  plan : Plan
  start : LastProof.Bytes
  final_ : LastProof.Bytes
  base : UInt64
  opening : MultiEvidence s.room check plan start final_ base
  read : ∀ j, j < 32 → wd g (A 7 + bw j) = some (get64 final_ (base + adr (saidAt + 8*j)))
  ins : dgIn check.stmt atIns = chain turbo (inBlocks check.ins)
  outs : dgIn check.stmt atOuts = chain turbo (outBlocks check.outs)
  claims : dgIn check.stmt atClaims = chain turbo (check.shows_.map (Discharge.claim turbo s.instance_))
  closed : s.room.closed = true → check.shows_ = []
  good : check.shows_.all (Discharge.ok (H := turbo) s.be) = true
  nested : ∀ pair ∈ check.shows_.flatMap (dischargeQueries s.instance_), s.asked pair.1 pair.2
  asked : ∀ pair ∈ chainQueries Dg.zero (check.shows_.map (Discharge.claim turbo s.instance_)) ++
      chainQueries Dg.zero (inBlocks check.ins) ++ chainQueries Dg.zero (outBlocks check.outs),
    s.asked pair.1 pair.2
  deposits : ∀ i (hi : i < check.ins.length), ∃ back salt d,
    (check.ins[i].kind ≠ PanZk.Zkvm.SolanaSquared.Book.kValue →
      s.asked back salt ∧ check.ins[i].data = turbo back salt) ∧ depositFor check.ins[i] salt = some d ∧
    s.cfg.deposits[u.v.inbox + i]? = some d
  past : List (Dg × Nat)
  paid : List (Dg × Nat)
  left : List (Dg × Nat)
  right : List (Dg × Nat)
  pre : u.v.deposits = past ++ left
  old : u.v.inbox = past.length
  post : v.v.deposits = (past ++ paid) ++ right
  new_ : v.v.inbox = (past ++ paid).length
  amounts : paid.map Prod.snd = (flows_ check.ins).map Prod.snd
  exits : v.v.exits = u.v.exits ++ flows_ check.outs
  logged : ∀ ds es, FlowTranscript s.keccak rs ds es →
    ∀ pair ∈ chainQueries Dg.zero (inBlocks ds) ++
      chainQueries Dg.zero (outBlocks (es.map exitToCrossing)), s.asked pair.1 pair.2
  queue : List PanZk.Zkvm.SolanaSquared.Book.Crossing
  agree : u.v.inbox < v.v.inbox → s.inputsAgree u v (dgIn check.stmt atIns) = true
  reads : u.v.inbox < v.v.inbox → ∀ i (hi : i < queue.length), u.v.inbox ≤ i →
    ∃ back salt, s.ReadEntry r.before i queue[i] back salt
  resolved : u.v.inbox < v.v.inbox →
    ∀ next : UInt64, wd g (D + hInbox) = some next → next.toNat ≤ queue.length
  last : u.v.inbox < v.v.inbox → ∀ i, u.v.inbox ≤ i → i < queue.length →
    At r.runtime s.asked (progOf g D l) (keyOf_ g A 1) .entry i (keyOf_ g A 3) →
    dgOf g (.ofNat (A 3 + (aData + dChain))) = linkChain s.keccak Dg.zero 0 (queue.take (i+1))
  stable : u.v.inbox < v.v.inbox → ∀ a ∈ rs, ∀ b b' C d k, CheckCall s.keccak a opFlows flows b b' C d k →
    IsVault ⟨b,C 1⟩ (progOf b d k) → keyOf_ b C 1 = s.vault →
    dw b (C 1) vSeq = dw g (A 1) vSeq →
    dw b (C 1) vInbox = some (.ofNat u.v.inbox) ∧
    dgOf b (.ofNat (C 1 + (aData + vInboxChain))) =
      linkChain s.keccak Dg.zero 0 (queue.take u.v.inbox)

variable {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

/-- Recover the ledger comparison for the listed verifier execution. -/
theorem MovementInputs.effects {r : Past_} {rs : List Past_} (x : MovementInputs s r rs u v g A D l) :
    s.LedgerEffects x.check u v :=
  s.effects_of_prefixes x.claims x.closed x.good x.nested x.asked x.deposits
    x.pre x.old x.post x.new_ x.amounts x.exits

/-- One movement already gives a certificate for the after-root and a
presented opening or a concrete key conflict. This uses no assumption
about how many other movements were observed. -/
theorem MovementInputs.certified_presented {r : Past_} {rs : List Past_}
    (x : MovementInputs s r rs u v g A D l)
    (call : CheckCall s.keccak r opSettle settle g m A D l) (system : SystemDoes r.runtime)
    (turn : Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g m 8 A D l)
    (suffix : (r :: rs).IsSuffix s.runs)
    (took : s.Took r u v) (nb : ¬ Broken turbo s.asked) :
    s.Certified v.v.root ∧ (s.KeyConflict ∨ ∃ c ∈ s.checks, MultiReceipt s.room c ∧
      Presented turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v) := by
  have committee := s.committee_of_inputs call system turn x.key x.active x.numbers
    x.previous x.state x.auth x.roster x.policy x.floor_ x.threshold
  have archive := s.archived_of_execution suffix call system turn x.key x.vault
    x.history x.pin x.listed x.opening x.read x.ins x.outs x.effects x.logged nb
  exact ⟨committee.certified took,archive.presented took⟩

/-- For the single observed verifier run one can compare the two
lists even before deciding whether its proof opens. -/
theorem MovementInputs.receipt {r : Past_} {rs : List Past_}
    (x : MovementInputs s r rs u v g A D l)
    (call : CheckCall s.keccak r opSettle settle g m A D l) (system : SystemDoes r.runtime)
    (turn : Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g m 8 A D l)
    (suffix : (r :: rs).IsSuffix s.runs)
    (took : s.Took r u v) (nb : ¬ Broken turbo s.asked) (advanced : u.v.inbox < v.v.inbox) :
    s.Receipt r.before u.v.inbox (dgIn x.check.stmt atIns) ∨
      s.QueueConflict r u.v.inbox (dgIn x.check.stmt atIns) := by
  have queue := s.queue_of_records suffix call system turn x.key x.vault x.history took
    x.effects x.ins x.opening x.read (x.reads advanced) (x.resolved advanced) (x.last advanced)
    (x.stable advanced) (fun ds es tr p hp => x.logged ds es tr p (List.mem_append_left _ hp)) nb
  exact queue.receipt took

/-- Keep every deployment, consensus and movement obligation of the
history theorem. Derive its three observations from the shared inputs. -/
theorem RecordedSettlement.of_inputs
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
    (observed : ¬ Broke s → ∀ r rs, (r :: rs).IsSuffix s.runs → ∀ u v, s.Took r u v →
      Moved u.v v.v → ∀ g c A L D l, Began r.input g c A L D l →
        InputOpcode r.runtime r.input g D l →
        r.input.load .b1 (.ofNat D) = some (.ofNat opSettle) ∧
        ∀ m, CheckCall s.keccak r opSettle settle g m A D l →
          Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g m 8 A D l →
          Nonempty (MovementInputs s r rs u v g A D l)) : RecordedSettlement s := by
  refine RecordedSettlement.of_history emitted program_ one system few soon accounts up genesis
    carried third votes signs life ?_
  intro secure r rs suffix a b took moved
  have mem : r ∈ s.runs := by
    obtain ⟨xs,hx⟩ := suffix
    rw [← hx]
    exact List.mem_append_right xs List.mem_cons_self
  obtain ⟨g,m,c,A,L,D,l,B,op,actual⟩ := s.dispatch_of_member emitted life mem
  obtain ⟨tag,reads⟩ := observed secure r rs suffix a b took moved g c A L D l B op
  obtain ⟨sys,call,turn⟩ := actual tag
  obtain ⟨x⟩ := reads m call turn
  have nb : ¬ Broken turbo s.asked := fun bad => secure (.inl bad)
  obtain ⟨n,ran⟩ := call.ran
  obtain rfl := settle_requires_eight call.tidy sys B ran
  obtain ⟨_,_,_,proved,_⟩ := settle_extract (Q := s.asked) call.tidy sys call.hash B turn.whole ran
  refine ⟨g,m,A,L,D,l,n,s.vaults,x.keys,x.vn,x.vf,x.vq,x.prior,x.seat,x.unit,
    call.tidy,sys,call.hash,call.walked,B,call.tag,ran,turn,x.key,x.vault,x.history,
    x.active,x.numbers,x.previous,x.state,s.headerVotes_of_verified x.auth x.roster x.policy,
    x.floor_,x.threshold,x.pin,
    s.matches_opening B.flat proved x.listed x.opening x.read x.ins x.outs x.effects x.logged nb,?_⟩
  intro advanced
  obtain ⟨_,_,stmt,_,_,_,info,_⟩ := x.history.checked B.flat proved
  have eq := statement_of_reads x.opening x.read info
  have digest : dgOf g (.ofNat (A 7 + bw bTold)) = dgIn x.check.stmt atIns := by
    rw [eq]
    rcases info.phase with done | ⟨_,_,ins,_⟩
    · exact absurd (Option.some.inj (done.symm.trans proved.phase)) (by decide)
    exact ins
  obtain ⟨_,_,_,_,_,_,before,after,_⟩ := took
  obtain ⟨i,_,hi⟩ := before.held.inbox
  obtain ⟨j,_,hj⟩ := after.held.inbox
  refine ⟨_,?_,s.started_of_reads (by rw [← hi]; exact i.toNat_lt) (x.stable advanced),
    s.entryHistory_of_queue (x.reads advanced) (x.resolved advanced) (x.last advanced),?_⟩
  · intro c mem sh
    have agree := of_decide_eq_true (List.all_eq_true.mp (x.agree advanced) c mem)
    exact digest.trans (agree sh.pre sh.post sh.instance_).symm
  · intro ds es tr match_
    have asked : ChainIn turbo s.asked Dg.zero (inBlocks ds) :=
      chainIn_of_queries fun pair hp => x.logged ds es tr pair (List.mem_append_left _ hp)
    have same := inBlocks_inj (chain_eq nb asked x.effects.insIn (match_.trans (digest.trans x.ins)))
    have count : b.v.inbox = a.v.inbox + x.check.ins.length := by
      simpa only [List.length_map,List.length_take,List.length_append,Nat.min_eq_left x.effects.old,
        Nat.min_eq_left x.effects.new_,flows_] using congrArg List.length x.effects.amounts
    exact ⟨by rw [same,← count,← hj]; exact j.toNat_lt,asked⟩

#assert_std_axioms tooth_disagreeing_input MovementInputs.effects MovementInputs.certified_presented
  MovementInputs.receipt RecordedSettlement.of_inputs
end SolanaLift.SolanaSquared.Whole

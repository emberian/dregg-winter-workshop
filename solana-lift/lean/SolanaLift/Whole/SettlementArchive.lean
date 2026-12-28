-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.SettlementInputs

/-!
# A verifier copy and the retained FLOW inputs

One recorded opening, the 32 words at the check account and the observed
chain queries identify the statement and both lists for every history
consistent with the settled account. The queue observation for an advancing
inbox covers each shown statement. It still requires stability at the
recorded sequence, the entry records and the link at the selected account.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Kit
open SolanaLift.Vault.Settle SolanaLift.Vault.Life SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked Port Broken chain ChainIn chain_eq inBlocks outBlocks
  inBlocks_inj outBlocks_inj Discharge NextDeposits)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
variable {ι M : Type} {s : Setup Ext ι M} {r : Past_} {rs : List Past_}
  {g g' : GuestMem} {A : Nat → Nat} {D l : Nat} {u v : Port} {c : Check Ext (Evident M)}

/-- Ordered query pairs for one list of blocks, including the starting state. -/
def chainQueries (x : Dg) : List Dg → List (Dg × Dg)
  | [] => []
  | y :: ys => (x,y) :: chainQueries (turbo x y) ys

theorem chainIn_of_queries {Q : Asked} {x : Dg} {ys : List Dg}
    (asked : ∀ p ∈ chainQueries x ys, Q p.1 p.2) : ChainIn turbo Q x ys := by
  induction ys generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    exact ⟨asked (x,y) List.mem_cons_self, ih fun p hp => asked p (List.mem_cons_of_mem _ hp)⟩

open PanZk.Zkvm.SolanaSquared.Book (EvItem leafOf enc wide callOf handoverOf EntryIs
  kToken bridgeOf mintAsset bridgeReg)
open PanZk.Zkvm.SolanaSquared (Deposit native)

/-- Extract the hash inputs of a write (including the optional old
account) or a call. The remaining items have no nested chain. -/
def itemQueries (tx : Dg) : EvItem → List (Dg × Dg)
  | .write key old new =>
      chainQueries Dg.zero [leafOf turbo key old, leafOf turbo key (some new)] ++
      chainQueries Dg.zero (enc (wide key) new) ++
      (old.toList.flatMap fun a => chainQueries Dg.zero (enc (wide key) a))
  | .call key com d0 a d1 => chainQueries Dg.zero (callOf tx key com d0 a d1)
  | _ => []

theorem item_hashed {Q : Asked} {tx : Dg} {x : EvItem}
    (log : ∀ p ∈ itemQueries tx x, Q p.1 p.2) : x.Hashed turbo Q tx := by
  cases x with
  | write key old new =>
    simp only [itemQueries,List.mem_append] at log
    refine ⟨chainIn_of_queries (fun p h => log p (.inl (.inl h))),
      chainIn_of_queries (fun p h => log p (.inl (.inr h))),?_⟩
    intro a ha
    subst old
    exact chainIn_of_queries fun p h => log p (.inr (by simpa using h))
  | call => exact chainIn_of_queries log
  | _ => exact True.intro

def dischargeQueries {P : Type} (inst : Dg) (x : Discharge P) : List (Dg × Dg) :=
  chainQueries Dg.zero (x.blocks turbo inst) ++
  match x with
  | .consent _ key next n _ => chainQueries Dg.zero (handoverOf key next n)
  | .evidence tx _ _ items _ => items.flatMap (itemQueries tx)
  | _ => []

theorem discharge_hashed {P : Type} {Q : Asked} {inst : Dg} {x : Discharge P}
    (log : ∀ p ∈ dischargeQueries inst x, Q p.1 p.2) : x.Hashed turbo Q inst := by
  unfold dischargeQueries at log
  refine ⟨chainIn_of_queries (fun p h => log p (List.mem_append_left _ h)),?_,?_⟩
  · rintro _ key next n _ rfl
    exact chainIn_of_queries fun p h => log p (List.mem_append_right _ h)
  · rintro tx _ _ items _ rfl y hy
    exact item_hashed fun p h =>
      log p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,hy,h⟩))

/-- Decode the deposit the configuration must contain. Unknown kinds
fail. For a token the upper bits of the kind participate in the asset. -/
def depositFor (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) (salt : Dg) : Option Deposit :=
  if x.kind = PanZk.Zkvm.SolanaSquared.Book.kValue then some ⟨native,x.n.toNat,wide x.to,none,none,none⟩
  else if x.kind = PanZk.Zkvm.SolanaSquared.Book.kCall then some ⟨native,x.n.toNat,wide x.to,some (wide salt),none,none⟩
  else if x.kind = PanZk.Zkvm.SolanaSquared.Book.kAccount then some ⟨native,x.n.toNat,wide x.to,none,some (wide salt),none⟩
  else if x.kind &&& 0xff#64 = kToken then
    some ⟨mintAsset turbo x.kind salt,x.n.toNat,wide x.to,none,none,
      some (bridgeReg (bridgeOf turbo salt x.kind))⟩
  else none

theorem entry_of_deposit {Q : Asked} {x : PanZk.Zkvm.SolanaSquared.Book.Crossing} {d : Deposit}
    {back salt : Dg}
    (logged : x.kind ≠ PanZk.Zkvm.SolanaSquared.Book.kValue → Q back salt ∧ x.data = turbo back salt)
    (decoded : depositFor x salt = some d) : EntryIs turbo Q d x := by
  unfold depositFor at decoded
  split at decoded
  · exact .inl ⟨by assumption,(Option.some.inj decoded).symm⟩
  obtain ⟨query,data⟩ := logged (by assumption)
  split at decoded
  · exact .inr (.inl ⟨by assumption,back,salt,query,data,(Option.some.inj decoded).symm⟩)
  split at decoded
  · exact .inr (.inr (.inl ⟨by assumption,back,salt,query,data,(Option.some.inj decoded).symm⟩))
  split at decoded
  · exact .inr (.inr (.inr ⟨by assumption,back,salt,query,data,(Option.some.inj decoded).symm⟩))
  cases decoded

#tooth tooth_unknown_deposit :
    depositFor ⟨Dg.zero,1#64,4#64,Dg.zero⟩ Dg.zero = none := by decide +kernel

/-- Match all words, even the ones the vault does not compare against
the header. The statement is the prefix copied by the recorded verifier. -/
theorem statement_of_reads {src : Acc} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    {p : Plan} {I state : LastProof.Bytes} {base : UInt64}
    (e : MultiEvidence s.room c p I state base)
    (read : ∀ j, j < 32 → wd g (A 7 + bw j) = some (get64 state (base + adr (saidAt + 8 * j))))
    (info : CheckInfo s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
      g (A 7) stmt ds es) : c.stmt = stmt := by
  rw [e.statement]
  refine List.ext_getElem (by simp [info.stmtLen, copiedStatement, statementWords]) fun j _ hj => ?_
  have lt : j < 32 := by rwa [info.stmtLen] at hj
  obtain ⟨x,word,eq⟩ := info.stmtAt j lt
  rw [Option.some.inj (word.symm.trans (read j lt)), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some] at eq
  simpa only [copiedStatement, List.getElem_take, List.getElem_map, List.getElem_range] using eq

/-- The effects can be read from two deposit prefixes and the appended
exits. Only amounts are required to agree on the new deposit interval. -/
theorem Setup.effects_of_prefixes
    (claims : dgIn c.stmt atClaims = chain turbo (c.shows_.map (Discharge.claim turbo s.instance_)))
    (closed : s.room.closed = true → c.shows_ = [])
    (good : c.shows_.all (Discharge.ok (H := turbo) s.be) = true)
    (nested : ∀ pair ∈ c.shows_.flatMap (dischargeQueries s.instance_), s.asked pair.1 pair.2)
    (asked : ∀ pair ∈ chainQueries Dg.zero (c.shows_.map (Discharge.claim turbo s.instance_)) ++
        chainQueries Dg.zero (inBlocks c.ins) ++ chainQueries Dg.zero (outBlocks c.outs),
      s.asked pair.1 pair.2)
    (deposits : ∀ i (hi : i < c.ins.length), ∃ back salt d,
      (c.ins[i].kind ≠ PanZk.Zkvm.SolanaSquared.Book.kValue →
        s.asked back salt ∧ c.ins[i].data = turbo back salt) ∧ depositFor c.ins[i] salt = some d ∧
      s.cfg.deposits[u.v.inbox + i]? = some d)
    {past paid left right : List (Dg × Nat)}
    (pre : u.v.deposits = past ++ left) (old : u.v.inbox = past.length)
    (post : v.v.deposits = (past ++ paid) ++ right) (new_ : v.v.inbox = (past ++ paid).length)
    (amounts : paid.map Prod.snd = (flows_ c.ins).map Prod.snd)
    (exits : v.v.exits = u.v.exits ++ flows_ c.outs) : s.LedgerEffects c u v := by
  simp only [List.mem_append] at asked
  have next : NextDeposits turbo s.asked s.cfg u.v.inbox c.ins := by
    intro i hi
    obtain ⟨_,_,d,q,decoded,read⟩ := deposits i hi
    exact ⟨d,read,entry_of_deposit q decoded⟩
  refine ⟨claims,closed,good,
    fun d hd => discharge_hashed fun p hp => nested p (List.mem_flatMap.mpr ⟨d,hd,hp⟩),
    chainIn_of_queries fun p hp => asked p (.inl (.inl hp)),
    chainIn_of_queries fun p hp => asked p (.inl (.inr hp)),
    chainIn_of_queries fun p hp => asked p (.inr hp), next, ?_, ?_, ?_, exits⟩
  · simp [pre,old]
  · simp [post,new_]
  · rw [post,pre,new_,old,List.take_left,List.take_left,List.map_append,amounts]

/-- Holding the account fixed also fixes the check selected by every
consistent reconstruction. The observer supplies one opening. -/
theorem Setup.matches_opening
    (flat : Flat g) (proved : ProvedCheck g A D l)
    (listed : c ∈ s.checks) {p : Plan} {I state : LastProof.Bytes} {base : UInt64}
    (e : MultiEvidence s.room c p I state base)
    (read : ∀ j, j < 32 → wd g (A 7 + bw j) = some (get64 state (base + adr (saidAt + 8 * j))))
    (ins : dgIn c.stmt atIns = chain turbo (inBlocks c.ins))
    (outs : dgIn c.stmt atOuts = chain turbo (outBlocks c.outs))
    (effects : s.LedgerEffects c u v)
    (logged : ∀ ds es, FlowTranscript s.keccak rs ds es →
      ∀ pair ∈ chainQueries Dg.zero (inBlocks ds) ++
        chainQueries Dg.zero (outBlocks (es.map exitToCrossing)), s.asked pair.1 pair.2)
    (nb : ¬ Broken turbo s.asked) :
    ∀ src stmt ds es, FromTake s.keccak rs src → FlowTranscript s.keccak rs ds es →
      CheckInfo s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
        g (A 7) stmt ds es →
      ∃ c ∈ s.checks, MultiReceipt s.room c ∧ c.stmt = stmt ∧ c.ins = ds ∧
        c.outs = es.map exitToCrossing ∧ s.LedgerEffects c u v := by
  intro src stmt ds es _ tr info
  have statement := statement_of_reads e read info
  have checked := info.checked flat proved
  have pairs := logged ds es tr
  simp only [List.mem_append] at pairs
  refine ⟨c,listed,⟨p,I,state,base,⟨e⟩⟩,statement,?_,?_,effects⟩
  · exact inBlocks_inj (chain_eq nb effects.insIn
      (chainIn_of_queries fun z hz => pairs z (.inl hz))
      (by rw [← ins,statement,checked.ins]))
  · exact outBlocks_inj (chain_eq nb effects.outsIn
      (chainIn_of_queries fun z hz => pairs z (.inr hz))
      (by rw [← outs,statement,checked.outs]))

/-- A single verifier run suffices for the entire archive obligation of
this movement. The two lists need only match the digests in its statement.
A collision or zero block is already an explicit alternative in Broke. -/
theorem Setup.archived_of_execution
    (suffix : (r :: rs).IsSuffix s.runs)
    (call : CheckCall s.keccak r opSettle settle g g' A D l) (system : SystemDoes r.runtime)
    (turn : Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g g' 8 A D l)
    (key : keyOf_ g A 1 = s.vault) (vault : IsVault (r.before s.vault) s.program)
    (hist : CheckHistory s.keccak rs ⟨g,A 7⟩)
    {keys : List Dg}
    (pin : ∀ d, ExecutionAt s.keccak rs s.vault d → d = K4 s.keccak (keysBytes s.instance_ keys))
    (listed : c ∈ s.checks) {p : Plan} {I state : LastProof.Bytes} {base : UInt64}
    (e : MultiEvidence s.room c p I state base)
    (read : ∀ j, j < 32 → wd g (A 7 + bw j) = some (get64 state (base + adr (saidAt + 8 * j))))
    (ins : dgIn c.stmt atIns = chain turbo (inBlocks c.ins))
    (outs : dgIn c.stmt atOuts = chain turbo (outBlocks c.outs))
    (effects : s.LedgerEffects c u v)
    (logged : ∀ ds es, FlowTranscript s.keccak rs ds es →
      ∀ pair ∈ chainQueries Dg.zero (inBlocks ds) ++
        chainQueries Dg.zero (outBlocks (es.map exitToCrossing)), s.asked pair.1 pair.2)
    (nb : ¬ Broken turbo s.asked) : s.ArchivedCall r u v := by
  obtain ⟨_,L,B⟩ := call.began
  obtain ⟨n,ran⟩ := call.ran
  obtain rfl := settle_requires_eight call.tidy system B ran
  obtain ⟨_,_,_,proved,_⟩ := settle_extract (Q := s.asked) call.tidy system call.hash B turn.whole ran
  refine ⟨rs,g,g',A,L,D,l,n,s.vaults,keys,suffix,call.tidy,system,call.hash,call.walked,B,
    call.tag,ran,turn,key,vault,hist,pin,?_⟩
  exact s.matches_opening B.flat proved listed e read ins outs effects logged nb

/-- Stability of the two actual reads at equal sequence numbers carries
over to every reconstructed starting position. -/
theorem Setup.started_of_reads {first : Nat}
    {qs : List PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (small : first < 2^64)
    (stable : ∀ a ∈ rs, ∀ b b' C d k, CheckCall s.keccak a opFlows flows b b' C d k →
      IsVault ⟨b,C 1⟩ (progOf b d k) → keyOf_ b C 1 = s.vault →
      dw b (C 1) vSeq = dw g (A 1) vSeq →
      dw b (C 1) vInbox = some (.ofNat first) ∧
      dgOf b (.ofNat (C 1 + (aData + vInboxChain))) =
        linkChain s.keccak Dg.zero 0 (qs.take first)) :
    ∀ seq ib ch, StartedAt s.keccak rs s.vault seq ib ch →
      dw g (A 1) vSeq = some (.ofNat seq) →
      ib = first ∧ ch = linkChain s.keccak Dg.zero 0 (qs.take first) := by
  rintro seq ib ch ⟨a,mem,b,b',C,d,k,f,va,ky,⟨q,z,sq,ib_,rfl,rfl⟩,rfl⟩ eq
  rw [UInt64.ofNat_toNat] at eq
  obtain ⟨old,link⟩ := stable a mem b b' C d k f va ky (sq.trans eq.symm)
  exact ⟨by rw [Option.some.inj (ib_.symm.trans old),lit_toNat small],link⟩

/-- Use the after-world's actual inbox word for the no-wrap bound. A
matching transcript has exactly the archived inputs by the query log. -/
theorem Setup.queue_of_records
    (suffix : (r :: rs).IsSuffix s.runs)
    (call : CheckCall s.keccak r opSettle settle g g' A D l) (system : SystemDoes r.runtime)
    (turn : Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g g' 8 A D l)
    (key : keyOf_ g A 1 = s.vault) (vault : IsVault (r.before s.vault) s.program)
    (hist : CheckHistory s.keccak rs ⟨g,A 7⟩)
    (took : s.Took r u v)
    (effects : s.LedgerEffects c u v)
    (ins : dgIn c.stmt atIns = chain turbo (inBlocks c.ins))
    {p : Plan} {I state : LastProof.Bytes} {base : UInt64}
    (e : MultiEvidence s.room c p I state base)
    (read : ∀ j, j < 32 → wd g (A 7 + bw j) = some (get64 state (base + adr (saidAt + 8 * j))))
    {qs : List PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (reads : ∀ i (hi : i < qs.length), u.v.inbox ≤ i → ∃ back salt, s.ReadEntry r.before i qs[i] back salt)
    (resolved : ∀ next : UInt64, wd g (D + hInbox) = some next → next.toNat ≤ qs.length)
    (last : ∀ i, u.v.inbox ≤ i → i < qs.length →
      At r.runtime s.asked (progOf g D l) (keyOf_ g A 1) .entry i (keyOf_ g A 3) →
      dgOf g (.ofNat (A 3 + (aData + dChain))) = linkChain s.keccak Dg.zero 0 (qs.take (i+1)))
    (stable : ∀ a ∈ rs, ∀ b b' C d k, CheckCall s.keccak a opFlows flows b b' C d k →
      IsVault ⟨b,C 1⟩ (progOf b d k) → keyOf_ b C 1 = s.vault →
      dw b (C 1) vSeq = dw g (A 1) vSeq →
      dw b (C 1) vInbox = some (.ofNat u.v.inbox) ∧
      dgOf b (.ofNat (C 1 + (aData + vInboxChain))) =
        linkChain s.keccak Dg.zero 0 (qs.take u.v.inbox))
    (logged : ∀ ds es, FlowTranscript s.keccak rs ds es →
      ∀ pair ∈ chainQueries Dg.zero (inBlocks ds), s.asked pair.1 pair.2)
    (nb : ¬ Broken turbo s.asked) : s.QueueCall r u.v.inbox (dgIn c.stmt atIns) := by
  obtain ⟨_,L,B⟩ := call.began
  obtain ⟨n,ran⟩ := call.ran
  obtain rfl := settle_requires_eight call.tidy system B ran
  obtain ⟨_,_,_,proved,_⟩ := settle_extract (Q := s.asked) call.tidy system call.hash B turn.whole ran
  obtain ⟨_,_,stmt,_,_,_,info,_⟩ := hist.checked B.flat proved
  obtain ⟨_,_,_,_,_,_,before,after,_⟩ := took
  obtain ⟨i,_,hi⟩ := before.held.inbox
  obtain ⟨j,_,hj⟩ := after.held.inbox
  refine ⟨rs,g,g',A,L,D,l,n,s.vaults,_,suffix,call.tidy,system,call.hash,call.walked,B,
    call.tag,ran,turn,key,vault,hist,?_,?_,s.entryHistory_of_queue reads resolved last,?_⟩
  · rcases info.phase with done | ⟨_,_,ins,_⟩
    · exact absurd (Option.some.inj (done.symm.trans proved.phase)) (by decide)
    rw [ins,statement_of_reads e read info]
  · exact s.started_of_reads (by rw [← hi]; exact i.toNat_lt) stable
  · intro ds es tr eq
    have asked := chainIn_of_queries (logged ds es tr)
    have same := inBlocks_inj (chain_eq nb asked effects.insIn (eq.trans ins))
    have count : v.v.inbox = u.v.inbox + c.ins.length := by
      simpa only [List.length_map,List.length_take,List.length_append,Nat.min_eq_left effects.old,
        Nat.min_eq_left effects.new_,flows_] using congrArg List.length effects.amounts
    rw [same,← count,← hj]
    exact ⟨j.toNat_lt,effects.insIn⟩

#assert_std_axioms item_hashed discharge_hashed entry_of_deposit tooth_unknown_deposit
  chainIn_of_queries statement_of_reads Setup.effects_of_prefixes
  Setup.matches_opening Setup.started_of_reads Setup.archived_of_execution Setup.queue_of_records
end SolanaLift.SolanaSquared.Whole

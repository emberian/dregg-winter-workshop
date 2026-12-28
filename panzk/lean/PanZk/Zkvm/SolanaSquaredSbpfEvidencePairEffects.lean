-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairReplay
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairCursors
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairJoinBody
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignTail
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceEffects
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceText
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccount
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceProgram
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWallet
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSound

/-! Region 45 after joining the two invocations. The account pass uses the
same allocated program pointer and the net change count returned by 47.
The transaction and one paid claim cover the whole message. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {j budget : Nat} {es : ESt}

def pairTx (mem : Heap) (p : Word) : Dg := headDgOf ((heapWords mem p 7).drop 8)
def pairSlot (mem : Heap) (p : Word) := (mem (p + 1#64)).1
def pairOrder (mem : Heap) (p : Word) := (mem (p + 3#64)).2

/-- A successful call in the isolated book, with its fuel below the
parent's. No assumption about a call in the ordinary book. -/
def Subcall (mem : Heap) (sponge : SpongeRel) (budget rid : Nat) : RegionPost := fun a b cs ret =>
  ∃ fi fo, BookSem book mem sponge ⟨w64 rid,a,b,fi,ret,fo,0#64,cs⟩ ∧ fi.toNat < budget

private theorem subcall (sub : ∀ c, C c → BookSem book mem sponge c ∧ c.fuelIn.toNat < budget)
    (rid nc : Nat) : Provides C rid nc (Subcall mem sponge budget rid) := by
  rintro ⟨reg, a, b, fi, ret, fo, st, cs⟩ run ok eq _
  dsimp only at eq ok
  subst reg st
  exact ⟨fi,fo,sub _ run⟩

def Successor (mem : Heap) (sponge : SpongeRel) (budget : Nat) : RegionPost :=
  fun p left cs ret =>
    Subcall mem sponge budget 25 p left cs ret ∨ Subcall mem sponge budget 44 p left cs ret

structure Paid (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (budget : Nat)
    (p remaining : Word) (acc : Dg) (ret : Word) where
  pair : Paired H Q mem sponge p
  distinct : ∃ r, Subcall mem sponge budget 33 0#64 (pairOrder mem p)
    ([inputMsg mem p,keysOf mem p] ++ Dg.zero.words) r
  salt : Dg
  textCall : ∃ r, Subcall mem sponge budget 30 (inputMsg mem p) (byteCount mem p + 8#64)
    (List.replicate 26 0#64 ++ [textOne (byteCount mem p + 8#64).toNat, maskOf true]) r ∧
    salt = recAt mem (mem r).1
  saltAsked : Q salt Dg.zero
  txAsked : ChainIn H Q Dg.zero [H salt Dg.zero]
  claimAsked : ChainIn H Q Dg.zero [pairTx mem p, Book.posted]
  result : Word
  accounts : Subcall mem sponge budget 31 0#64 p
    ((txSeed H salt).words ++ (claimSeed H (pairTx mem p)).words ++ [0#64,0#64,pair.invoked,0#64])
    result
  balanced : mem (mem result).2 = (0#64,pair.changes)
  txEq : recAt mem (mem (mem result).1).1 = pairTx mem p
  claim : Dg
  endAsked : Q (recAt mem (mem (mem result).1).2) (evEnd feeW (pairSlot mem p))
  claimEq : claim = H (recAt mem (mem (mem result).1).2) (evEnd feeW (pairSlot mem p))
  asked : Q acc claim
  tail : if remaining - 1#64 = 0#64 then
      (mem p).2 = 0#64 ∧ recAt mem ret = H acc claim
    else Successor mem sponge budget (mem p).2 (remaining - 1#64) (H acc claim).words ret

def PaidPost (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (budget : Nat) : RegionPost :=
  fun p remaining cs ret => Nonempty (Paid H Q mem sponge budget p remaining (dgAt cs 0) ret)

/-- Open the exact region-30 call, before interpreting its sponge trace.
Only the first of the two digest records enters the transaction. -/
private theorem readText (sub : ∀ c, C c → BookSem book mem sponge c ∧ c.fuelIn.toNat < budget)
    {inbox : W .mask} {p len : Wire} (hi : inbox.id < j) (bp : p.id < j) (bl : len.id < j) :
    SemBWP mem sponge C V g true j es (digestOf inbox p len)
      (fun o m _ => j ≤ m ∧ o.1.Lt m ∧
        ∃ r, Subcall mem sponge budget 30 (V p.id) (V len.id)
          (List.replicate 26 0#64 ++ [textOne (V len.id).toNat,V inbox.id]) r ∧
          o.1.v V = recAt mem (mem r).1) := by
  unfold digestOf k
  bstep z vz
  bstep u vu
  refine (bwp_byteShl (by omega) (by omega)).step ?_
  intro one _ _ _ ⟨_, bo, vo⟩
  bstep rid vrid
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain rfl := (List.mem_replicate.mp hw).2
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)
  intro ptr _ _ _ ⟨_, bp, call, _⟩
  have hc := subcall sub 30 28 _ (call rfl) rfl vrid (by simp)
  have eone : V one.id = textOne (V len.id).toNat := by rw [vo, vu]; rfl
  simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,vz,eone] at hc
  refine (bwp_consReadW (p := ptr.toConsPtr) bp).step ?_
  intro ⟨a,b⟩ _ _ _ ⟨_, ba, bb, hrp, _⟩
  obtain ⟨va, _⟩ := hrp rfl
  dsimp only [W.toConsPtr] at ba bb va ⊢
  refine (readD_bwp ba).step ?_
  intro da _ _ _ ⟨_, bda, vda⟩
  refine (readD_bwp (by omega)).step ?_
  intro db _ _ _ _
  exact .pure fun _ _ _ => ⟨by omega,bda.mono (by omega),V ptr.id,hc,by
    dsimp only; rw [vda rfl,va]⟩

/-- The success assertion is unconditional here. -/
private theorem success {tx : DW} {result claim slot : Wire}
    (hs : IsComp H Q sponge) (bt : tx.Lt j) (br : result.id < j) (bc : claim.id < j) (bs : slot.id < j) :
    SemBWP mem sponge C V g true j es (successfulClaim tx result claim slot)
      (fun o m _ => j ≤ m ∧ o.Lt m ∧ recAt mem (V result.id) = tx.v V ∧
        Q (recAt mem (V claim.id)) (evEnd feeW (V slot.id)) ∧
        o.v V = H (recAt mem (V claim.id)) (evEnd feeW (V slot.id))) := by
  unfold successfulClaim k
  refine (readD_bwp br).step ?_
  intro got _ _ _ ⟨_, bgot, vgot⟩
  refine (sameD_bwp bgot (bt.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine (readD_bwp (by wlt)).step ?_
  intro before _ _ _ ⟨_, bbefore, beforeEq⟩
  bstep nine vnine
  bstep fee vfee
  bstep zero vz
  refine (hashD_bwp hs (bbefore.mono (by omega))
    (dwLt (by wlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, bfinal, final⟩
  obtain ⟨v, q⟩ := final rfl
  have last : DW.v V ⟨nine,fee,slot,zero⟩ = evEnd feeW (V slot.id) := by
    simp only [DW.v, vnine, vfee, vz, evEnd]
  rw [beforeEq rfl, last] at v q
  exact ⟨by omega,bfinal,(vgot rfl).symm.trans (same rfl),q,v⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
theorem afterJoin_bwp (hs : IsComp H Q sponge)
    (sub : ∀ c, C c → BookSem book mem sponge c ∧ c.fuelIn.toNat < budget) :
    AfterJoin H Q mem sponge C (PaidPost H Q mem sponge budget) := by
  intro V j es p remaining cs a z one n stop invoked changes _ vp vr hv bound ba la va
    bz bone bn bstop bi bc vz vo vn vstop pair vi vc
  have acc : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have atIx := idx_lt ba (by omega)
  have i1 := atIx 1
  have i2 := atIx 2
  have i4 := atIx 4
  have i7 := atIx 7
  have i12 := atIx 12
  have bt := headD_lt' (drop_lt ba 8) (by simp [la])
  have val (i : Nat) (h : i < 14) : V (idx a i).id = (heapWords mem p 7).getD i 0#64 :=
    (idx_v a (by omega)).trans (congrArg (fun l : List Word => l.getD i 0#64) va)
  have next : V (idx a 1).id = (mem p).2 := val 1 (by decide)
  have slot : V (idx a 2).id = pairSlot mem p :=
    (val 2 (by decide)).trans (heapWords_getD mem p 7 1 (by decide)).1
  have msg : V (idx a 4).id = inputMsg mem p :=
    (val 4 (by decide)).trans (heapWords_getD mem p 7 2 (by decide)).1
  have order : V (idx a 7).id = pairOrder mem p :=
    (val 7 (by decide)).trans (heapWords_getD mem p 7 3 (by decide)).2
  have tx : (headD (a.drop 8)).v V = pairTx mem p := by
    rw [headD_v' (by simp [la]),show vs V (a.drop 8) = (vs V a).drop 8 from List.map_drop ..,va]
    rfl
  unfold afterJoin k
  dsimp only
  have zero : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  have zlt : (zeroD z).Lt j := ⟨bz,bz,bz,bz⟩
  bstep k33 v33
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.cons_append, List.nil_append, zeroD, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro distinctRet _ _ _ ⟨_, _, checked, _⟩
  have d := subcall sub 33 6 _ (checked rfl) rfl v33 rfl
  simp only [List.map_append, List.map_cons, List.map_nil, zeroD, DW.wires, vz] at d
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro inbox _ _ _ ⟨_, _, _, vin⟩
  refine (readText sub (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨salt, aux⟩ _ _ _ ⟨_, saltLt, digest⟩
  dsimp only at saltLt digest ⊢
  rw [vin, vz, msg, vstop] at digest
  refine (hashD_bwp hs saltLt (zlt.mono (by omega))).step ?_
  intro h _ _ _ ⟨_, bh, hh⟩
  obtain ⟨vh, qh⟩ := hh rfl
  rw [zero] at vh qh
  refine (chainM_bwp hs [h] (zlt.mono (by omega))
    (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact bh)).step ?_
  intro tx0 _ _ _ ⟨_, btx, txInit⟩
  obtain ⟨vtx, qtx⟩ := txInit rfl
  simp only [zero, List.map_cons, List.map_nil, vh] at vtx qtx
  bstep ten vten
  refine (chainM_bwp hs [headD (a.drop 8), ⟨ten,z,z,z⟩] (zlt.mono (by omega)) (by dall)).step ?_
  intro claim0 _ _ _ ⟨_, bclaim, clInit⟩
  obtain ⟨vcl, qcl⟩ := clInit rfl
  have tag : DW.v V ⟨ten,z,z,z⟩ = ⟨10#64,0#64,0#64,0#64⟩ := by simp only [DW.v, vten, vz]
  simp only [zero, List.map_cons, List.map_nil, tag] at vcl qcl
  bstep k31 v31
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact Nat.lt_of_lt_of_le (wires_lt btx _ hw) (by omega)
      · exact Nat.lt_of_lt_of_le (wires_lt bclaim _ hw) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro r _ _ _ ⟨_, br, run, _⟩
  have accounts := subcall sub 31 12 _ (run rfl) rfl v31 rfl
  have vals (x : DW) : x.wires.map (fun w => V w.id) = (x.v V).words := rfl
  simp only [List.map_append, vals, List.map_cons, List.map_nil, vtx, vcl, vz] at accounts
  refine (bwp_consReadW (p := r.toConsPtr) br).step ?_
  intro ⟨did, sums⟩ _ _ _ ⟨_, bd, bsum, results, _⟩
  dsimp only [W.toConsPtr] at bd bsum results ⊢
  obtain ⟨vdid, vsums⟩ := results rfl
  refine (bwp_consReadW (p := did.toConsPtr) bd).step ?_
  intro ⟨txPtr, claimPtr⟩ _ _ _ ⟨_, btxp, bcp, ptrs, _⟩
  dsimp only [W.toConsPtr] at btxp bcp ptrs ⊢
  obtain ⟨vtxp, vcp⟩ := ptrs rfl
  refine (bwp_consReadW (p := sums.toConsPtr) (by wlt)).step ?_
  intro ⟨lost, differ⟩ _ _ _ ⟨_, bloss, bdiff, sum, _⟩
  dsimp only [W.toConsPtr] at bloss bdiff sum ⊢
  obtain ⟨vloss, vdiff⟩ := sum rfl
  bstep lostTest loss
  bstep diffTest diff
  rw [vloss, vsums, vz] at loss
  rw [vdiff, vsums] at diff
  rw [msg,vn,order] at d
  rw [vp,vi,tx] at accounts
  rw [tx] at qcl
  rw [vc] at diff
  refine (success hs (bt.mono (by omega)) (by wlt) (by wlt) (by wlt)).step ?_
  intro claim _ _ _ ⟨_,bpaid,same,endAsked,claimEq⟩
  rw [vtxp,vdid,tx] at same
  rw [vcp,vdid,slot] at endAsked claimEq
  refine (hashD_bwp hs (dwAt_lt (by omega)) bpaid).step ?_
  intro after _ _ _ ⟨_,baft,answer⟩
  obtain ⟨vafter,asked⟩ := answer rfl
  rw [acc] at vafter asked
  have h25 : Provides C 25 4 (Successor mem sponge budget) :=
    fun c hc ok id ar => .inl (subcall sub 25 4 c hc ok id ar)
  have h44 : Provides C 44 4 (Successor mem sponge budget) :=
    fun c hc ok id ar => .inr (subcall sub 44 4 c hc ok id ar)
  refine (bwp_messageTail h25 h44 baft (by wlt) (by wlt) vo (by wlt) (by wlt) (by wlt) vz).weaken ?_
  intro ret _ _ _ ⟨_,_,tail⟩
  rw [vr,vafter,next] at tail
  exact ⟨⟨pair,⟨V distinctRet.id,d⟩,salt.v V,digest,qh,qtx,qcl,V r.id,accounts,Prod.ext loss diff,
    same,claim.v V,endAsked,claimEq,asked,tail⟩⟩

theorem runPair_bwp (hs : IsComp H Q sponge)
    (sub : ∀ c, C c → BookSem book mem sponge c ∧ c.fuelIn.toNat < budget) :
    RegionBWP mem sponge C 4 runPair (PaidPost H Q mem sponge budget) :=
  runPair_then hs (fun c hc => (sub c hc).1) (afterJoin_bwp hs sub)

/-- No global fuel limit is needed to read the suffix. The strict child
bounds come from this very region and the costs of the isolated book. -/
theorem runPair_effects (hs : IsComp H Q sponge) {r : SRec}
    (run : BookSem book mem sponge r) (ok : r.status = 0#64)
    (id : r.region = 45#64) (arity : r.carry.length = 4) :
    Nonempty (Paid H Q mem sponge r.fuelIn.toNat r.arg0 r.arg1 (dgAt r.carry 0) r.ret) := by
  cases run with
  | mk r calls runs sub =>
    obtain ⟨s,hs',hr,_,rs,ret,_,st,log,rep⟩ := runs
    have eq := Replay.source s hs' (hr.trans id)
    subst s
    have small : ∀ c ∈ calls, c.fuelIn.toNat < r.fuelIn.toNat := by
      rw [← log] at sub ⊢
      exact SemBookFuel.runs_subcall_fuel_lt (Replay.costs _ hs') Replay.runPair_noLook
        (fun c hc => SemBookFuel.bookSem_fuel_le Replay.costs (sub c hc)) (st.trans ok)
    have env : ∀ qr ∈ (evalSrc (SemM.regionC 45 "run_pair" 1 4 runPair)
        r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (fun c => c ∈ calls) qr := by
      intro qr hqr
      refine ⟨rep qr hqr,fun c hc => ?_⟩
      rw [← log]
      exact List.mem_filterMap.mpr ⟨qr,hqr,hc⟩
    have body : RegionBWP mem sponge (fun c => c ∈ calls) 4 runPair
        (PaidPost H Q mem sponge r.fuelIn.toNat) :=
      runPair_bwp hs (fun c hc => ⟨sub c hc,small c hc⟩)
    rw [← ret]
    exact (SemM.evalSrcC_wp 45 "run_pair" 1 4 runPair r.arg0 r.arg1 r.fuelIn r.carry arity rs
      (fun v l => (∀ qr ∈ l, EnvLogOk mem sponge (fun c => c ∈ calls) qr) →
        PaidPost H Q mem sponge r.fuelIn.toNat r.arg0 r.arg1 r.carry v)
      (fun V es h0 h1 hvc _ => ⟨fun len lt bit ag status logOk =>
        (body (es := es) arity h0 h1 hvc).hold len lt bit ag status logOk⟩)
      (st.trans ok)).2 env

variable {p remaining ret : Word} {acc : Dg}

theorem Paid.last (w : Paid H Q mem sponge budget p 1#64 acc ret) :
    (mem p).2 = 0#64 ∧ recAt mem ret = H acc w.claim := by
  simpa only [BitVec.sub_self,ite_true] using w.tail

theorem Paid.counts (w : Paid H Q mem sponge budget p remaining acc ret) :
    w.pair.ca.toNat = (differences mem (leftPtr mem p)).length ∧
    w.pair.cb.toNat = (differences mem (rightPtr mem p)).length ∧
    w.pair.changes.toNat = (differences mem p).length := by
  have a := (w.pair.checked join_provides).accounting (Nat.lt_trans (by decide) w.pair.lower)
    w.pair.first.message w.pair.second.message
  exact a.exact w.pair.first.message w.pair.second.message

theorem Paid.digest (w : Paid H Q mem sponge budget p remaining acc ret)
    (hp : MlDsaBook.IsPerm sponge) :
    ∃ b, DigestOk mem sponge (maskOf true) (inputMsg mem p) (byteCount mem p + 8#64) w.salt b := by
  obtain ⟨r,⟨fi,fo,h,_⟩,eq⟩ := w.textCall
  have text := text_provides hp _ (Replay.original h (show w64 30 ∈ Replay.ids by decide)) rfl rfl rfl
  rw [eq]
  exact ⟨_,text (List.replicate 25 0#64) 0#64 (maskOf true) (by simp) rfl⟩

theorem Paid.sorted (w : Paid H Q mem sponge budget p remaining acc ret) :
    ∃ r, DistinctOk mem 0#64 (pairOrder mem p)
      ([inputMsg mem p,keysOf mem p] ++ Dg.zero.words) r := by
  obtain ⟨r,fi,fo,sort,_⟩ := w.distinct
  exact ⟨r,provides_distinct _ (Replay.original sort (show w64 33 ∈ Replay.ids by decide)) rfl rfl rfl⟩

/-- The account and distinctness results are available without any fuel
margin. Keep the transaction, posted item, fee and change count together. -/
theorem Paid.rows (w : Paid H Q mem sponge budget p remaining acc ret)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) :
    ∃ rows : List AccountRow,
      AccountSequence H Q mem (ProgramOk mem) (CurveOk mem) p w.pair.invoked rows ∧
      Effects H Q (pairTx mem p) (pairSlot mem p) w.claim (.posted :: rows.flatMap AccountRow.items) ∧
      ChainIn H Q (txSeed H w.salt) (rows.flatMap AccountRow.keys) ∧
      pairTx mem p = chainFrom H (txSeed H w.salt) (rows.flatMap AccountRow.keys) ∧
      w.pair.changes.toNat = (rows.map (AccountRow.changed mem)).sum ∧
      (((rows.flatMap AccountRow.items).filterMap EvItem.write?).map (·.1)).Nodup ∧
      (let st := stOf (pairTx mem p) (pairSlot mem p) feeW (.posted :: rows.flatMap AccountRow.items)
       SolanaSquared.net (st.before.flatMap fun x => heldBy x.2) native =
         SolanaSquared.net (st.after.flatMap fun x => x.2.holds) native + st.fee) := by
  obtain ⟨_,sorted⟩ := w.sorted
  obtain ⟨fi',fo',call,_⟩ := w.accounts
  have checked := account_provides hs hp program_provides curve_provides _
    (Replay.original call (show w64 31 ∈ Replay.ids by decide)) rfl rfl rfl
  have pos := Nat.lt_trans (by decide : 0 < 1) w.pair.lower
  obtain ⟨rs,eff,seq,asks,tx,_⟩ :=
    AccountOk.effects (tx0 := txSeed H w.salt) (tx := pairTx mem p) (slot := pairSlot mem p)
      checked pos sorted w.claimAsked w.txEq w.balanced w.endAsked w.claimEq
  exact ⟨rs,seq,eff,asks,tx,w.counts.2.2.trans seq.differences_eq,seq.nodup sorted,
    seq.statement_balance pos w.pair.upper _ _⟩

/-- The extra fuel margin belongs to the ordinary book's Called type.
Each child has strictly less fuel than region 45, so equality at the
parent's upper bound suffices. -/
theorem Subcall.called {rid : Nat} {a b out : Word} {cs : List Word}
    (c : Subcall mem sponge budget rid a b cs out)
    (shared : w64 rid ∈ Replay.ids) (fuel : budget + 256 ≤ 2^31) :
    Called mem sponge rid a b cs out := by
  obtain ⟨fi,fo,h,lt⟩ := c
  exact ⟨fi,fo,Replay.original h shared,show fi.toNat + 256 < 2^31 by omega⟩

/-- Exactly the ordinary AccountCall used by the pair receiver, with
the invoked pointer, salt and result of this particular execution. -/
def Paid.accountCall (w : Paid H Q mem sponge budget p remaining acc ret)
    (hp : MlDsaBook.IsPerm sponge) (fuel : budget + 256 ≤ 2^31) :
    AccountCall H Q mem sponge p (inputMsg mem p) (byteCount mem p) (keysOf mem p)
      (pairOrder mem p) (pairSlot mem p) 0#64 w.pair.changes
      (keyAtSpec mem (inputMsg mem p) w.pair.program) (pairTx mem p) w.claim :=
  { distinct := w.distinct.imp (fun _ c => c.called (by decide) fuel)
    salt := w.salt
    digest := w.digest hp
    saltAsked := w.saltAsked
    txAsked := w.txAsked
    claimAsked := w.claimAsked
    invoked := w.pair.invoked
    keyEq := w.pair.address
    ret := w.result
    accounts := w.accounts.called (by decide) fuel
    txEq := w.txEq
    balanced := w.balanced
    endAsked := w.endAsked
    claimEq := w.claimEq }

#assert_std_axioms afterJoin_bwp runPair_bwp runPair_effects Paid.last Paid.counts Paid.digest
  Paid.sorted Paid.rows Subcall.called Paid.accountCall

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairInvokeBody
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairAccounting
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountAccess

/-! The two calls in runPair, up to and including the join. The rest of
region 45 can add checks but cannot change the two consumed slices. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem regionNumber (r ar : Nat) (nm : String) (body : SemM Wire) :
    (SemM.regionC r nm 1 ar body).regionId = r := by
  rw [(semRegionC_no_slots r nm 1 ar body).1]

private theorem wasSet {α : Type} {y : α} {l : List α} {n : Nat} {x : α}
    (h : y ∈ l.set n x) : y ∈ l ∨ y = x := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih =>
    cases n with
    | zero =>
      rcases List.mem_cons.mp h with e | h
      · exact .inr e
      · exact .inl (List.mem_cons_of_mem a h)
    | succ n =>
      rcases List.mem_cons.mp h with e | h
      · exact .inl (List.mem_cons.mpr (.inl e))
      · exact (ih h).imp_left (List.mem_cons_of_mem a)

private theorem beforePair (s : SemSrc) (h : s ∈ sbpfEvidenceBook.srcs) : s.regionId ≤ 44 := by
  simp only [sbpfEvidenceBook,List.mem_append] at h
  rcases h with h | h
  · exact Nat.le_of_lt (Nat.lt_trans (relocate_mem_regionId_lt _ h) (by decide))
  · exact (outerSrcs_meta s h).2.1

private theorem classify {s d p a b c e : SemSrc} {xs : List SemSrc}
    (hd : d.regionId = 25) (hp : p.regionId = 32) (ha : a.regionId = 45)
    (hb : b.regionId = 46) (hc : c.regionId = 47) (he : e.regionId = 48)
    (h : s ∈ ((xs.set 25 d).set 32 p) ++ [a,b,c,e]) :
    s ∈ xs ∨ (s.regionId = 25 ∨ s.regionId = 32 ∨ s.regionId = 47 ∨ s.regionId = 48) ∨
      (s.regionId = 45 ∧ s = a) ∨ (s.regionId = 46 ∧ s = b) := by
  rcases List.mem_append.mp h with h | h
  · rcases wasSet h with h | rfl
    · rcases wasSet h with h | rfl
      · exact .inl h
      · exact .inr (.inl (.inl hd))
    · exact .inr (.inl (.inr (.inl hp)))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl ⟨ha,rfl⟩))
    · exact .inr (.inr (.inr ⟨hb,rfl⟩))
    · exact .inr (.inl (.inr (.inr (.inl hc))))
    · exact .inr (.inl (.inr (.inr (.inr he))))

private theorem selection (s : SemSrc) (h : s ∈ book.srcs) :
    (w64 s.regionId = w64 45 → s = SemM.regionC 45 "run_pair" 1 4 runPair) ∧
    (w64 s.regionId = w64 46 → s = SemM.regionC 46 "invoke" 1 2 invoke) ∧
    (w64 s.regionId = w64 35 → s = tailSrc) := by
  have k := classify (xs := sbpfEvidenceBook.srcs) (s := s)
    (regionNumber 25 4 "dispatch" dispatch) (regionNumber 32 2 "position" positionForMessage)
    (regionNumber 45 4 "run_pair" runPair) (regionNumber 46 2 "invoke" invoke)
    (regionNumber 47 8 "join_accounts" joinAccounts) (regionNumber 48 7 "join_data" dataWords) h
  have old : s ∈ sbpfEvidenceBook.srcs → s.regionId ≤ 44 := beforePair s
  have tailId : tailSrc.regionId = 35 := regionNumber 35 7 "tail" tail
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> have v := congrArg BitVec.toNat eq <;>
    simp only [w64,BitVec.toNat_ofNat] at v
  · rcases k with h | other | one | two
    · have := old h; omega
    · omega
    · exact one.2
    · have := two.1; omega
  · rcases k with h | other | one | two
    · have := old h; omega
    · omega
    · have := one.1; omega
    · exact two.2
  · rcases k with h | other | one | two
    · exact outer_unique (s := tailSrc) (by simp [outerSrcs]) s h (by rw [tailId]; exact eq)
    · omega
    · have := one.1; omega
    · have := two.1; omega

theorem invoke_provides (hs : IsComp H Q sponge) :
    Provides (BookSem book mem sponge) 46 2 (InvokeOk H Q mem sponge) :=
  provides (name := "invoke") (prog := invoke)
    (fun s h => (selection s h).2.1) (fun sub _ => invoke_bwp hs sub)

theorem pairTail_provides :
    Provides (BookSem book mem sponge) 35 7 (TailOk mem) :=
  provides (name := "tail") (prog := tail)
    (fun s h => (selection s h).2.2) (fun _ ih => tail_bwp ih)

def startAt (n : Word) := (n <<< 5) + 44#64 + 1#64
def byteCount (mem : Heap) (p : Word) := (mem (p + 2#64)).2

/-- The cursor returned in cell one of the first answer is the actual
argument of the second call. Both counts are passed to the join. -/
structure Paired (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (p : Word) where
  bound : (byteCount mem p).toNat ≤ 3584
  lower : 1 < (keysOf mem p).toNat
  upper : (keysOf mem p).toNat < 128
  count : byteAtSpec mem (inputMsg mem p) ((keysOf mem p <<< 5) + 44#64) = 2#64
  program : Word
  valid : program.toNat < (keysOf mem p).toNat
  mid : Word
  beforeEnd : mid.toNat < (byteCount mem p + 8#64).toNat
  ca : Word
  cb : Word
  first : Invocation H Q mem sponge (leftPtr mem p) (inputMsg mem p) program
    (startAt (keysOf mem p)) mid ca
  second : Invocation H Q mem sponge (rightPtr mem p) (inputMsg mem p) program
    mid (byteCount mem p + 8#64) cb
  invoked : Word
  address : recAt mem invoked = keyAtSpec mem (inputMsg mem p) program
  changes : Word
  join : Child mem sponge 47 0#64 (keysOf mem p)
    [inputKeys mem (leftPtr mem p),inputKeys mem (rightPtr mem p),inputKeys mem p,invoked,
      0#64,0#64-ca,0#64-cb,0#64] changes

theorem Paired.checked {p : Word} (r : Paired H Q mem sponge p)
    (join : Provides (BookSem book mem sponge) 47 8 (Checked mem sponge)) :
    JoinChecks mem sponge p r.invoked r.ca r.cb r.changes := by
  obtain ⟨fi,fo,call⟩ := r.join
  exact join _ call rfl rfl rfl

private theorem invokeAt_bwp (calls : Provides C 46 2 (InvokeOk H Q mem sponge))
    {p pos msg program : Wire}
    (hp : p.id < n) (hi : pos.id < n) (hm : msg.id < n) (hk : program.id < n) :
    SemBWP mem sponge C V g true n es
      (do consReadW (← callW (← k 46) p pos [msg,program]).toConsPtr)
      (fun o m _ => n ≤ m ∧ o.1.id < m ∧ o.2.id < m ∧
        Nonempty (Invocation H Q mem sponge (V p.id) (V msg.id) (V program.id)
          (V pos.id) (V o.1.id) (V o.2.id))) := by
  unfold k
  bstep rid vr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> wlt)).step ?_
  intro ret _ _ _ ⟨_,br,call,_⟩
  have ok := calls _ (call rfl) rfl vr rfl
  refine (bwp_consReadW (p := ret.toConsPtr) br).weaken ?_
  intro ⟨next,changes⟩ _ _ _ ⟨_,bn,bc,rd,_⟩
  obtain ⟨vn,vc⟩ := rd rfl
  refine ⟨by omega,bn,bc,?_⟩
  dsimp only
  rw [vn,vc]
  exact ok

local macro "skipApart " h:ident : tactic => `(tactic| (
  refine (constD_bwp _).step ?_
  intro fixed _ _ _ ⟨_,bf,_⟩
  refine (apartM_bwp (($h).mono (by omega)) bf).step ?_
  intro _ _ _ _ _))

/-- The continuation of runPair after the region-47 reply. Keep the
actual allocated pointer and the returned net count available to region 31. -/
def afterJoin (p remaining : Wire) (a : Words) (z one n stop invoked changes : Wire) : SemM Wire := do
  let msg := idx a 4
  let tx := headD (a.drop 8)
  let zero := zeroD z
  let _ ← callW (← k 33) z (idx a 7) ([msg,n] ++ zero.wires)
  let (salt, _) ← digestOf (← isZeroW z) msg stop
  let tx0 ← chainM zero [← hashD salt zero]
  let claim0 ← chainM zero [tx, ⟨← k 10,z,z,z⟩]
  let (did, sums) ← consReadW (← callW (← k 31) z p
    (tx0.wires ++ claim0.wires ++ [z,z,invoked,z])).toConsPtr
  let (tx', claim') ← consReadW did.toConsPtr
  let (lost, differ) ← consReadW sums.toConsPtr
  requireEqW lost z
  requireEqW differ changes
  let claim ← successfulClaim tx tx' claim' (idx a 2)
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w one
  sem_if (← neZeroW left) then do
    messageM (idx a 12) (idx a 1) left after
  else do
    requireEqW (idx a 1) z
    return (← allocD after).fromHashPtr

def AfterJoin (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (C : SRec → Prop) (P : RegionPost) : Prop :=
  ∀ {V : Nat → Word} {j : Nat} {es : ESt} {p remaining : Word} {cs : List Word}
    {a : Words} {z one n stop invoked changes : Wire},
    cs.length = 4 → V 0 = p → V 1 = remaining → (∀ i < 4, V (2+i) = cs.getD i 0#64) →
    7 ≤ j → Below a j → a.length = 14 → vs V a = heapWords mem p 7 →
    z.id < j → one.id < j → n.id < j → stop.id < j → invoked.id < j → changes.id < j →
    V z.id = 0#64 → V one.id = 1#64 → V n.id = keysOf mem p →
    V stop.id = byteCount mem p + 8#64 →
    ∀ q : Paired H Q mem sponge p, V invoked.id = q.invoked → V changes.id = q.changes →
    SemBWP mem sponge C V ⟨6⟩ true j es (afterJoin ⟨0⟩ ⟨1⟩ a z one n stop invoked changes)
      (fun w _ _ => P p remaining cs (V w.id))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem runPair_then {P : RegionPost} (hs : IsComp H Q sponge)
    (sub : ∀ c, C c → BookSem book mem sponge c) (cont : AfterJoin H Q mem sponge C P) :
    RegionBWP mem sponge C 4 runPair P := by
  intro V es p remaining cs arity hp hr hv
  have calls := (invoke_provides (mem := mem) hs).restrict sub
  unfold runPair arg0W arg1W countAt atCell k
  simp only [sem_pure_bind]
  refine (bwp_cellsM_val rfl 7 (by wlt)).step ?_
  intro a _ _ _ ⟨_,ba,la,va⟩
  try dsimp only
  rw [hp] at va
  have atIx := idx_lt ba (by omega)
  have i0 := atIx 0
  have i3 := atIx 3
  have i4 := atIx 4
  have i5 := atIx 5
  have i6 := atIx 6
  have val (i : Nat) (h : i < 14) : V (idx a i).id = (heapWords mem p 7).getD i 0#64 :=
    (idx_v a (by omega)).trans (congrArg (fun l : List Word => l.getD i 0#64) va)
  have left : V (idx a 0).id = leftPtr mem p := val 0 (by decide)
  have right : V (idx a 3).id = rightPtr mem p :=
    (val 3 (by decide)).trans (heapWords_getD mem p 7 1 (by decide)).2
  have msg : V (idx a 4).id = inputMsg mem p :=
    (val 4 (by decide)).trans (heapWords_getD mem p 7 2 (by decide)).1
  have bytes : V (idx a 5).id = byteCount mem p :=
    (val 5 (by decide)).trans (heapWords_getD mem p 7 2 (by decide)).2
  have table : V (idx a 6).id = inputKeys mem p :=
    (val 6 (by decide)).trans (heapWords_getD mem p 7 3 (by decide)).1
  bstep z vz
  bstep one vo
  bstep limit vlimit
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,size⟩
  rw [vlimit,bytes] at size
  accRead domain head read
  refine (bwp_literal "SSQPLD01").step ?_
  intro label _ _ _ ⟨_,bLabel,_,_⟩
  have lit := idx_lt bLabel (by omega) 0
  bstep domainTest tag
  bstep mask vm
  bstep flags vf
  bstep signerTest signer
  bstep sh16 v16
  bstep mask8 v8
  bstep ro vro
  bstep sh24 v24
  bstep mask8' v8'
  bstep n vn
  bstep lowerTest lower
  bstep bound vbound
  bstep upperTest upper
  bstep roTest readonly
  rw [v24,read.2,msg,v8'] at vn
  have keys : V n.id = keysOf mem p := vn
  rw [vo,keys] at lower
  rw [vbound,keys] at upper
  refine (bwp_keyAt rfl (by wlt) (by wlt)).step ?_
  intro life _ _ _ ⟨_, blife, _⟩
  bstep four vfour
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro chainName _ _ _ ⟨_, bName, lName, _⟩
  refine (bwp_sameL_eq rfl (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le blife.a (by omega)
    · exact Nat.lt_of_lt_of_le blife.b (by omega)
    · exact Nat.lt_of_lt_of_le blife.c (by omega)) (drop_lt bName 1) (by simp [lName])).step ?_
  intro _ _ _ _ _
  rw [sem_bind_assoc]
  bstep width vw
  bstep count vc
  rw [vw,keys] at vc
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with cnt vcnt
  bstep two vt
  bstep twoTest num
  rw [vcnt,vc,msg,vt] at num
  bstep cursor vcursor
  rw [vc] at vcursor
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with prog vprog
  bstep validTest valid
  rw [keys] at valid
  bstep idxEnd ve
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ _
  refine (bwp_keyAt rfl (by wlt) (by wlt)).step ?_
  intro key _ _ _ ⟨_,bk,vkey⟩
  rw [msg] at vkey
  refine bwp_tokenId.step ?_
  intro token _ _ _ ⟨_,bt,_⟩
  refine (apartM_bwp (bk.mono (by omega)) bt).step ?_
  intro _ _ _ _ _
  refine token2022_bwp.step ?_
  intro token' _ _ _ ⟨_,bt',_⟩
  refine (apartM_bwp (bk.mono (by omega)) bt').step ?_
  intro _ _ _ _ _
  skipApart bk
  skipApart bk
  skipApart bk
  skipApart bk
  refine (invokeAt_bwp calls (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨mid,ca⟩ _ _ _ ⟨_,bm,ba',first⟩
  dsimp only at bm ba' first ⊢
  rw [left,msg,vcursor] at first
  bstep stop vstop
  rw [bytes] at vstop
  bstep midTest lt
  rw [vstop] at lt
  refine (invokeAt_bwp calls (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨last,cb⟩ _ _ _ ⟨_,bl,bb,second⟩
  dsimp only at bl bb second ⊢
  bstep finalTest eq
  rw [right,msg,eq,vstop] at second
  bstep ptrA eA
  accRead ta discardA aRead
  bstep ptrB eB
  accRead tb discardB bRead
  rw [eA,left] at aRead
  rw [eB,right] at bRead
  refine (allocD_bwp (bk.mono (by omega))).step ?_
  intro invoked _ _ _ ⟨_,bi,addr⟩
  bstep joinId ej
  bstep negA ea
  bstep negB eb
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro changes j state _ ⟨_,bch,join,_⟩
  have run := sub _ (join rfl)
  simp only [List.map_cons,List.map_nil,ej,keys,aRead.1,bRead.1,table,ea,eb,vz] at run
  obtain ⟨fst⟩ := first
  obtain ⟨snd⟩ := second
  let q : Paired H Q mem sponge p := ⟨size rfl,lower,upper,num,_,valid,_,lt,_,_,fst,snd,
    V invoked.id,(addr rfl).trans vkey,V changes.id,⟨_,_,run⟩⟩
  exact cont (V := V) (j := j) (es := state) (a := a) (z := z) (one := one) (n := n)
    (stop := stop) (invoked := invoked.fromHashPtr) (changes := changes) arity hp hr hv
    (by omega) (below_mono ba (by omega)) la va (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) bch vz vo keys vstop q rfl rfl

theorem runPair_provides {P : RegionPost} (hs : IsComp H Q sponge)
    (cont : ∀ {Sub : SRec → Prop}, (∀ c, Sub c → BookSem book mem sponge c) →
      AfterJoin H Q mem sponge Sub P) :
    Provides (BookSem book mem sponge) 45 4 P :=
  provides (name := "run_pair") (prog := runPair)
    (fun s h => (selection s h).1) (fun sub _ => runPair_then hs sub (cont sub))

theorem runPair_cursors_bwp (hs : IsComp H Q sponge) (sub : ∀ c, C c → BookSem book mem sponge c) :
    RegionBWP mem sponge C 4 runPair (fun p _ _ _ => Nonempty (Paired H Q mem sponge p)) := by
  apply runPair_then hs sub
  unfold AfterJoin
  intros
  exact ⟨fun _ _ _ _ _ _ => ⟨by assumption⟩⟩

theorem runPair_cursors (hs : IsComp H Q sponge) :
    Provides (BookSem book mem sponge) 45 4
      (fun p _ _ _ => Nonempty (Paired H Q mem sponge p)) :=
  provides (name := "run_pair") (prog := runPair)
    (fun s h => (selection s h).1) (fun sub _ => runPair_cursors_bwp hs sub)

#assert_std_axioms invoke_provides pairTail_provides Paired.checked runPair_then runPair_provides
  runPair_cursors_bwp runPair_cursors

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairAccounting
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBind

/-! Region 47 of the two-instruction evidence book. Factor the actual program
at the wire boundaries and recover a checked row from each successful call. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

namespace Join

private def pointers (i ta tb tn : Wire) : SemM (Wire × Wire × Wire) := do
  let recAt_ := fun (t : Wire) => do t +w (← shlW i 2)
  let (a, _) ← consReadW (← recAt_ ta).toConsPtr
  let (b, _) ← consReadW (← recAt_ tb).toConsPtr
  let (net, _) ← consReadW (← recAt_ tn).toConsPtr
  let mark := fun t => do cellsM (← atCell (← recAt_ t) 1) 1
  sameL (← mark ta) (← mark tn)
  sameL (← mark tb) (← mark tn)
  return (a,b,net)

private def headerM (a b net : Wire) : SemM (Wire × Wire × Wire × Wire × Words) := do
  let z ← k 0
  -- Word zero is rebuilt at each serialization. The loader supplies the
  -- flags. The entrypoint may store the original byte length in bits 32..63.
  let (flags, aEnd) ← consReadW a.toConsPtr
  let (bStart, bEnd) ← consReadW b.toConsPtr
  let (before, after) ← consReadW net.toConsPtr
  sameL [flags, flags, flags] [bStart, before, after]
  let mut header : Words := [flags]
  for j in [1,2,3,4,5,6,7,8,10] do
    let (x, y, u) ← triple a b net (← k j)
    sameL [x,x] [y,u]
    header := header ++ [x]
  return (z,flags,aEnd,bEnd,header)

private def programM (i tn invoked : Wire) (header : Words) : SemM DW := do
  let recAt_ := fun (t : Wire) => do t +w (← shlW i 2)
  let key := headD (header.drop 1)
  -- Sysvar1nstructions is synthesized by the runtime, never a ledger image.
  apartM key (← constD ⟨0x66d17b1817d5a706#64, 0xc0c2fd5504d4da35#64, 0xa57556218fc624c1#64, 0x000000085fcbbadb#64⟩)
  let program ← readD invoked
  let executable ← bit0W (← shrW (idx header 0) 24)
  requireEqW executable (← sameDW key program)
  let (_, came) ← consReadW (← atCell (← recAt_ tn) 1).toConsPtr
  impliesM (← (← isZeroW i) ||w executable) (← isZeroW came)
  return program

private def permissions (flags aEnd bEnd : Wire) (header : Words) (program : DW) :
    SemM (W .mask × W .mask) := do
  let owner := headD (header.drop 5)
  let len := idx header 9
  requireLtW len (← k (2^23))
  requireLtW flags (← k (2^32))
  let stamped ← flags ^w (← shlW len 32)
  requireW (← (← aEnd === flags) ||w (← aEnd === stamped))
  requireW (← (← bEnd === flags) ||w (← bEnd === stamped))
  let writable ← bit0W (← shrW (idx header 0) 16)
  let own ← writable &&w (← sameDW owner program)
  return (writable,own)

private def lamports (a b net z : Wire) (writable own : W .mask) :
    SemM (Wire × Wire × Wire) := do
  let (x, y, u) ← triple a b net (← k 9)
  requireLtW y (← k (2^57))
  requireLtW z u
  impliesM (← notW writable) (← (← x === y) &&w (← y === u))
  impliesM (← notW own) (← (← x <=w y) &&w (← y <=w u))
  return (x,y,u)

private def totals (flags aEnd bEnd x y u : Wire) : SemM (Wire × Wire × Wire × Wire) := do
  let lost ← (← (← carryInW 4) +w x) -w y
  -- Count both physical writes. Only the canonical flags reach region 31.
  let ca ← countChange (← countChange (← carryInW 5) flags aEnd) x y
  let cb ← countChange (← countChange (← carryInW 6) flags bEnd) y u
  let cn ← countChange (← carryInW 7) x u
  return (lost,ca,cb,cn)

private def readCounts (a b net z len ca cb cn : Wire) (own : W .mask) : SemM DW := do
  let some_ ← neZeroW len
  let data ← withGuard some_ (do
    readD (← callW (← k 48) z len [a,b,net,⟨own.id⟩,ca,cb,cn]))
  muxD some_ data ⟨ca,cb,cn,z⟩

private def finish (i n ta tb tn invoked lost z : Wire) (counts : DW) : SemM Wire := do
  let next ← atCell i 1
  sem_if (← next <w n) then
    callNextW (← k 47) next n [ta,tb,tn,invoked,lost,counts.a,counts.b,counts.c]
  else do
    sameL [lost,counts.a,counts.b] [z,z,z]
    pure counts.c

private def factored : SemM Wire := do
  let i ← arg0W
  let n ← arg1W
  let ta ← carryInW 0
  let tb ← carryInW 1
  let tn ← carryInW 2
  let invoked ← carryInW 3
  let (a,b,net) ← pointers i ta tb tn
  let (z,flags,aEnd,bEnd,header) ← headerM a b net
  let program ← programM i tn invoked header
  let (writable,own) ← permissions flags aEnd bEnd header program
  let (x,y,u) ← lamports a b net z writable own
  let (lost,ca,cb,cn) ← totals flags aEnd bEnd x y u
  let counts ← readCounts a b net z (idx header 9) ca cb cn own
  finish i n ta tb tn invoked lost z counts

-- First match identical operations on both sides. In particular the nested
-- table address computations agree as they stand. Reassociate a bind only
-- when the right side still has a fragment boundary.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem factor : joinAccounts = factored := by
  unfold joinAccounts factored pointers headerM programM permissions lamports totals readCounts finish
  open BindProof in
    repeat
      first
      | (with_reducible refine pairEq ?_); intro x y
      | (with_reducible refine bindEq ?_); intro x
      | with_reducible refine pushBind ?_
      | with_reducible refine pushPure ?_
    try with_reducible rfl

local macro "pairMark " eq:ident : tactic => `(tactic| (
  bstep x vx
  bstep p vp
  bstep a va
  refine (bwp_cellsM_val rfl 1 (by wlt)).step ?_
  intro l _ _ _ ⟨_,bl,ll,el⟩
  bstep y vy
  bstep q vq
  bstep b vb
  refine (bwp_cellsM_val rfl 1 (by wlt)).step ?_
  intro r _ _ _ ⟨_,br,lr,er⟩
  refine (bwp_sameL_eq rfl (bl.mono (by omega)) br (ll.trans lr.symm)).step ?_
  intro _ _ _ _ ⟨_, rawEq⟩
  simp only [el,er,va,vb,vp,vq,vx,vy,heapWords,List.cons.injEq,and_true] at rawEq
  have $eq := rawEq))

set_option maxHeartbeats 1000000 in
private theorem pointers_bwp {i ta tb tn : Wire} (hi : i.id < n)
    (ha : ta.id < n) (hb : tb.id < n) (hn : tn.id < n) :
    SemBWP mem sponge C V g true n es (pointers i ta tb tn)
      (fun r m _ => r.1.id < m ∧ r.2.1.id < m ∧ r.2.2.id < m ∧
        V r.1.id = cells mem (V ta.id) (V i.id) ∧ V r.2.1.id = cells mem (V tb.id) (V i.id) ∧
        V r.2.2.id = cells mem (V tn.id) (V i.id) ∧
        markAt mem (V ta.id) (V i.id) = markAt mem (V tn.id) (V i.id) ∧
        markAt mem (V tb.id) (V i.id) = markAt mem (V tn.id) (V i.id)) := by
  unfold pointers atCell
  simp only [sem_bind_assoc]
  bstep ai eai
  bstep pa epa
  accRead a af ora
  bstep bi ebi
  bstep pb epb
  accRead b bf orb
  bstep ni eni
  bstep pn epn
  accRead net nf orn
  rw [epa,eai] at ora
  rw [epb,ebi] at orb
  rw [epn,eni] at orn
  pairMark fstMark
  pairMark sndMark
  exact .pure fun _ _ _ => ⟨by wlt,by wlt,by wlt,ora.1,orb.1,orn.1,
    Prod.ext fstMark.1 fstMark.2,Prod.ext sndMark.1 sndMark.2⟩

private theorem header_bwp {a b net : Wire} (ha : a.id < n) (hb : b.id < n) (hn : net.id < n) :
    SemBWP mem sponge C V g true n es (headerM a b net)
      (fun r m _ =>
        let (z,f,ae,be,ws) := r
        z.id < m ∧ f.id < m ∧ ae.id < m ∧ be.id < m ∧ Below ws m ∧
        V z.id = 0#64 ∧ V f.id = (mem (V a.id)).1 ∧ V ae.id = (mem (V a.id)).2 ∧
        V be.id = (mem (V b.id)).2 ∧ (mem (V a.id)).1 = (mem (V b.id)).1 ∧
        (mem (V a.id)).1 = (mem (V net.id)).1 ∧ (mem (V a.id)).1 = (mem (V net.id)).2 ∧
        vs V ws = (mem (V a.id)).1 :: fixed.map (field mem (V a.id)) ∧
        ∀ j ∈ fixed, Stable mem (V a.id) (V b.id) (V net.id) j) := by
  unfold headerM k
  bstep z ez
  accRead flags aEnd fa
  accRead bStart bEnd fb
  accRead before after fn
  refine (bwp_sameL_eq (xs := [flags,flags,flags]) (ys := [bStart,before,after]) rfl
    (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil)))
    (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil))) rfl).step ?_
  intro _ _ _ _ ⟨_,same⟩
  simp only [vs,List.map_cons,List.map_nil,List.cons.injEq,and_true,fa.1,fb.1,fn.1,fn.2] at same
  refine (fixed_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro header _ _ _ ⟨_,bh,eh,stable⟩
  rw [fa.1] at eh
  exact .pure fun _ _ _ => ⟨by wlt,by wlt,by wlt,by wlt,bh,ez,fa.1,fa.2,fb.2,
    same.1,same.2.1,same.2.2,eh,stable⟩

private theorem program_bwp {i tn invoked : Wire} {header : Words} {a : Word}
    (hi : i.id < n) (hn : tn.id < n) (hp : invoked.id < n)
    (bh : Below header n) (eh : vs V header = (mem a).1 :: fixed.map (field mem a)) :
    SemBWP mem sponge C V g true n es (programM i tn invoked header)
      (fun p m _ => p.Lt m ∧ p.v V = recAt mem (V invoked.id) ∧
        ((mem a).1 >>> 24).getLsbD 0 = decide (keyOf mem a = recAt mem (V invoked.id))) := by
  have len : header.length = 10 := (vsSize eh).trans rfl
  have bk := headD_lt' (drop_lt bh 1) (by simp [len])
  have bf0 := idx_lt bh (by omega) 0
  have ef : V (idx header 0).id = (mem a).1 := by
    rw [idx_v (V := V) (i := 0) header (by omega),eh]; rfl
  have ek : (headD (header.drop 1)).v V = keyOf mem a := by
    rw [headD_v' (by simp [len]),show vs V (header.drop 1) = (vs V header).drop 1 from
      List.map_drop ..,eh]; rfl
  unfold programM atCell
  simp only [sem_bind_assoc]
  refine (constD_bwp _).step ?_
  intro sys _ _ _ ⟨_,bs,_⟩
  refine (apartM_bwp (bk.mono (by omega)) bs).step ?_
  intro _ _ _ _ _
  refine (readD_bwp (by wlt)).step ?_
  intro prog _ _ _ ⟨_,bp,hp'⟩
  have vp := hp' rfl
  bstep sh esh
  bstep exe eexe
  bfrag bwp_sameDW (bk.mono (by omega)) (bp.mono (by omega)) with atKey eatKey
  bstep req exec
  have ex := congrArg (fun w : Word => w.getLsbD 0) exec
  simp only [eexe,esh,ef,eatKey,ek,vp,maskOf_getLsbD_zero] at ex
  bstep inc einc
  bstep ptr eptr
  bstep mark emark
  accRead ignored came marks
  bone (wp_isZeroW (by wlt)) with payer epayer
  bstep test etest
  bone (wp_isZeroW (by wlt)) with clean eclean
  accImp cameOK
  exact .pure fun _ _ _ => ⟨bp.mono (by omega),vp,ex⟩

set_option maxHeartbeats 800000 in
private theorem permissions_bwp {flags aEnd bEnd : Wire} {header : Words} {program : DW}
    {a b net invoked : Word}
    (hf : flags.id < n) (ha : aEnd.id < n) (hb : bEnd.id < n)
    (bh : Below header n) (bp : program.Lt n) (vp : program.v V = recAt mem invoked)
    (eh : vs V header = (mem a).1 :: fixed.map (field mem a))
    (vf : V flags.id = (mem a).1) (va : V aEnd.id = (mem a).2) (vb : V bEnd.id = (mem b).2)
    (same : (mem a).1 = (mem b).1) (before : (mem a).1 = (mem net).1) (after : (mem a).1 = (mem net).2) :
    SemBWP mem sponge C V g true n es (permissions flags aEnd bEnd header program)
      (fun r m _ => r.1.id < m ∧ r.2.id < m ∧ (idx header 9).id < m ∧
        V (idx header 9).id = byteLen mem a ∧ (byteLen mem a).toNat < 2^23 ∧
        Flags (mem a) (mem b) (mem net) (byteLen mem a) ∧
        V r.1.id = maskOf (writableAt mem a) ∧ V r.2.id = ownAt mem a invoked) := by
  have len : header.length = 10 := (vsSize eh).trans rfl
  have bo := headD_lt' (drop_lt bh 5) (by simp [len])
  have bf0 := idx_lt bh (by omega) 0
  have bl := idx_lt bh (by omega) 9
  have ef : V (idx header 0).id = (mem a).1 := by
    rw [idx_v (V := V) (i := 0) header (by omega),eh]; rfl
  have el : V (idx header 9).id = byteLen mem a := by
    rw [idx_v (V := V) (i := 9) header (by omega),eh]; rfl
  have eowner : (headD (header.drop 5)).v V = ownerOf mem a := by
    rw [headD_v' (by simp [len]),show vs V (header.drop 5) = (vs V header).drop 5 from
      List.map_drop ..,eh]; rfl
  unfold permissions k
  dsimp only
  bstep lim elim
  bstep req small
  rw [el,elim] at small
  bstep max_ emax
  bstep req low
  rw [vf,emax] at low
  bstep high ehigh
  bone (wp_xorW (by wlt) (by wlt)) with stamped est
  have stampEq : V stamped.id = stamp (mem a).1 (byteLen mem a) := by
    rw [est,ehigh,el,vf]; rfl
  bstep a1 ea1
  bstep a2 ea2
  bstep a3 ea3
  bstep req first
  bstep b1 eb1
  bstep b2 eb2
  bstep b3 eb3
  bstep req second
  simp only [ea3,ea1,ea2,eb3,eb1,eb2,vf,va,vb,stampEq,maskOf_or_maskOf,
    maskOf_getLsbD_zero,Bool.or_eq_true,decide_eq_true_eq] at first second
  bstep ws ews
  bstep wr ewr
  have wrEq : V wr.id = maskOf (writableAt mem a) := by rw [ewr,ews,ef]; rfl
  bfrag bwp_sameDW (bo.mono (by omega)) (bp.mono (by omega)) with eqo eeqo
  bstep own eown
  have ownEq : V own.id = ownAt mem a invoked := by
    rw [eown,wrEq,eeqo,eowner,vp,maskOf_and]; rfl
  exact .pure fun _ _ _ => ⟨by wlt,by wlt,by wlt,el,small,
    ⟨same,before,after,low,first,second⟩,wrEq,ownEq⟩

set_option maxHeartbeats 800000 in
private theorem lamports_bwp {a b net z : Wire} {writable own : W .mask} {program : Word}
    (ha : a.id < n) (hb : b.id < n) (hn : net.id < n) (hz : z.id < n)
    (hw : writable.id < n) (ho : own.id < n) (ez : V z.id = 0#64)
    (wrEq : V writable.id = maskOf (writableAt mem (V a.id)))
    (ownEq : V own.id = ownAt mem (V a.id) program) :
    SemBWP mem sponge C V g true n es (lamports a b net z writable own)
      (fun r m _ =>
        let l := mem (V a.id+9#64)
        let u := (mem (V b.id+9#64)).2
        r.1.id < m ∧ r.2.1.id < m ∧ r.2.2.id < m ∧
        V r.1.id = l.1 ∧ V r.2.1.id = l.2 ∧ V r.2.2.id = u ∧
        linkedCell mem (V a.id) (V b.id) (V net.id) 9#64 ∧ l.2.toNat < 2^57 ∧ 0 < u.toNat ∧
        (writableAt mem (V a.id) = false → l.1 = l.2 ∧ l.2 = u) ∧
        ((ownAt mem (V a.id) program).getLsbD 0 = false →
          l.1.toNat ≤ l.2.toNat ∧ l.2.toNat ≤ u.toNat)) := by
  unfold lamports k
  bstep nine enine
  refine (triple_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨x,y,u⟩ _ _ _ ⟨_,bx,by',bu,vx,vy,vu,link⟩
  dsimp only at bx by' bu vx vy vu link ⊢
  rw [enine] at vx vy vu link
  bstep maxLam eml
  bstep req bound
  bstep req live
  rw [vy,eml] at bound
  rw [ez,vu] at live
  bstep ro ero
  bstep xy exy
  bstep yu eyu
  bstep no eno
  accImp readonly
  bstep foreign eforeign
  bone (wp_leW (by wlt) (by wlt)) with up eup
  bone (wp_leW (by wlt) (by wlt)) with up' eup'
  bstep both eboth
  accImp debit
  simp only [ero,wrEq,eno,exy,eyu,eforeign,ownEq,eboth,eup,eup',vx,vy,vu,BitVec.getLsbD_not,
    BitVec.getLsbD_and,maskOf_getLsbD_zero,decide_eq_true_eq,Bool.and_eq_true] at readonly debit
  exact .pure fun _ _ _ => ⟨by wlt,by wlt,by wlt,vx,vy,vu,link,bound,live,
    by simpa using readonly,by simpa using debit⟩

private theorem totals_bwp {flags aEnd bEnd x y u : Wire} {a b : Word}
    (h : 11 ≤ n) (hf : flags.id < n) (ha : aEnd.id < n) (hb : bEnd.id < n)
    (hx : x.id < n) (hy : y.id < n) (hu : u.id < n)
    (vf : V flags.id = (mem a).1) (va : V aEnd.id = (mem a).2) (vb : V bEnd.id = (mem b).2)
    (vx : V x.id = (mem (a+9#64)).1) (vy : V y.id = (mem (a+9#64)).2)
    (vu : V u.id = (mem (b+9#64)).2) :
    SemBWP mem sponge C V g true n es (totals flags aEnd bEnd x y u)
      (fun r m _ => r.1.id < m ∧ r.2.1.id < m ∧ r.2.2.1.id < m ∧ r.2.2.2.id < m ∧
        V r.1.id = V 6 + (mem (a+9#64)).1 - (mem (a+9#64)).2 ∧
        (⟨V r.2.1.id,V r.2.2.1.id,V r.2.2.2.id,0#64⟩ : Dg) = startCounts mem a b (V 7) (V 8) (V 9)) := by
  unfold totals
  refine (SemBWP.of_semWP (wp_carryInW 4 _ (by omega))).step ?_
  intro loss _ _ _ ⟨_,_,_,_,eloss⟩
  bstep total etotal
  bstep lost elost
  refine (SemBWP.of_semWP (wp_carryInW 5 _ (by omega))).step ?_
  intro a0 _ _ _ ⟨_,_,_,_,ea0⟩
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with wa ewa
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with ca eca
  refine (SemBWP.of_semWP (wp_carryInW 6 _ (by omega))).step ?_
  intro b0 _ _ _ ⟨_,_,_,_,eb0⟩
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with wb ewb
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with cb ecb
  refine (SemBWP.of_semWP (wp_carryInW 7 _ (by omega))).step ?_
  intro c0 _ _ _ ⟨_,_,_,_,ec0⟩
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with cn ecn
  refine .pure fun _ _ _ => ⟨by wlt,by wlt,by wlt,by wlt,?_,?_⟩
  · dsimp only
    rw [elost,etotal,vx,vy,eloss]
  · dsimp only
    rw [eca,ecb,ecn,ewa,ewb,vf,va,vb,vx,vy,vu,ea0,eb0,ec0]
    rfl

/-- The guard controls both the child and selection of its result. Retain
the actual call, including its fuel values, only on the nonempty arm. -/
private theorem readCounts_bwp {a b net z len ca cb cn : Wire} {own : W .mask}
    {program x y u : Word}
    (sub : ∀ c, C c → BookSem book mem sponge c)
    (ha : a.id < n) (hb : b.id < n) (hn : net.id < n) (hz : z.id < n) (hl : len.id < n)
    (hc : ca.id < n) (hd : cb.id < n) (he : cn.id < n) (ho : own.id < n)
    (ez : V z.id = 0#64) (el : V len.id = byteLen mem (V a.id))
    (eo : V own.id = ownAt mem (V a.id) program)
    (start : (⟨V ca.id,V cb.id,V cn.id,0#64⟩ : Dg) = startCounts mem (V a.id) (V b.id) x y u) :
    SemBWP mem sponge C V g true n es (readCounts a b net z len ca cb cn own)
      (fun out m _ => out.Lt m ∧ ReadData mem sponge (V a.id) (V b.id) (V net.id)
        program x y u (out.v V)) := by
  unfold readCounts k
  bstep nonzero enz
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep rid erid
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro r _ _ _ ⟨_,br,call,_⟩
  refine (readD_bwp br).weaken ?_
  intro data _ _ _ ⟨_,bd,ed⟩
  refine (muxD_bwp (by wlt) bd (dwLt (by wlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_,bo,ev⟩
  refine ⟨bo,?_⟩
  unfold ReadData
  dsimp only
  rw [← start, ev, enz, el, maskOf_getLsbD_zero]
  split
  · rename_i zero
    simp only [zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,DW.v,ez]
  · rename_i nz
    have on : (true && (V nonzero.id).getLsbD 0) = true := by
      rw [enz,el,maskOf_getLsbD_zero,decide_eq_true nz]; rfl
    have child := call on
    simp only [List.map_cons,List.map_nil,erid,ez,el,eo] at child
    exact ⟨_,_,_,sub _ child,by rw [decide_eq_true nz,ite_eq_left rfl]; exact ed on⟩

private theorem guardedEq {gv : Bool} {xs ys : Words} (hx : Below xs n) (hy : Below ys n)
    (len : xs.length = ys.length) :
    SemBWP mem sponge C V g gv n es (sameL xs ys)
      (fun _ _ _ => gv = true → vs V xs = vs V ys) :=
  ⟨fun l lt v ag st log on =>
    ((bwp_sameL_eq (mem := mem) (sponge := sponge) (CallOk := C) (V := V) (g := g)
      (es := es) on hx hy len).hold l lt v ag st log).2⟩

private theorem finish_bwp {i stop ta tb tn invoked lost z : Wire} {cnt : DW}
    (ih : Provides C 47 8 (Checked mem sponge))
    (hi : i.id < n) (hs : stop.id < n) (ha : ta.id < n) (hb : tb.id < n) (hn : tn.id < n)
    (hp : invoked.id < n) (hl : lost.id < n) (hz : z.id < n) (bc : cnt.Lt n)
    (ez : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (finish i stop ta tb tn invoked lost z cnt)
      (fun w _ _ =>
        (¬ (V i.id + 1#64).toNat < (V stop.id).toNat →
          V lost.id = 0#64 ∧ V cnt.a.id = 0#64 ∧ V cnt.b.id = 0#64 ∧ V w.id = V cnt.c.id) ∧
        ((V i.id + 1#64).toNat < (V stop.id).toNat →
          Checked mem sponge (V i.id + 1#64) (V stop.id)
            [V ta.id,V tb.id,V tn.id,V invoked.id,V lost.id,V cnt.a.id,V cnt.b.id,V cnt.c.id] (V w.id))) := by
  have ba := bc.a
  have bb := bc.b
  have bn := bc.c
  unfold finish atCell k
  bstep next enext
  bstep more emore
  bstep self eself
  refine (bwp_inputNext (stop := fun v => V lost.id = 0#64 ∧ V cnt.a.id = 0#64 ∧
      V cnt.b.id = 0#64 ∧ v = V cnt.c.id) ih (by wlt) (by wlt) (by wlt) (by wlt)
      (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt)
        (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil)))))))) eself rfl ?_).weaken ?_
  · intro _ _ _ _
    refine (guardedEq (xs := [lost,cnt.a,cnt.b]) (ys := [z,z,z])
      (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil)))
      (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil))) rfl).step ?_
    intro _ _ _ _ eq
    refine .pure fun _ _ _ => ⟨by omega,by wlt,fun off => ?_⟩
    have e := eq (by rw [off]; rfl)
    simp only [vs,List.map_cons,List.map_nil,List.cons.injEq,and_true,ez] at e
    exact ⟨e.1,e.2.1,e.2.2,rfl⟩
  · intro ret _ _ _ h
    simp only [emore,maskOf_getLsbD_zero,decide_eq_true_eq,enext,vs,List.map_cons,List.map_nil] at h
    exact ⟨fun ge => by rw [ite_eq_right ge] at h; exact h,fun lt => by rw [ite_eq_left lt] at h; exact h⟩

private theorem carryEight {cs : List Word} (sz : cs.length = 8)
    (hv : ∀ j < 8, V (2+j) = cs.getD j 0#64) :
    cs = [V 2,V 3,V 4,V 5,V 6,V 7,V 8,V 9] := by
  have vals : cs = [cs.getD 0 0#64,cs.getD 1 0#64,cs.getD 2 0#64,cs.getD 3 0#64,
      cs.getD 4 0#64,cs.getD 5 0#64,cs.getD 6 0#64,cs.getD 7 0#64] := by
    clear hv
    revert sz
    match cs with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tail => simp
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] => simp
  rw [← hv 0 (by decide),← hv 1 (by decide),← hv 2 (by decide),← hv 3 (by decide),
    ← hv 4 (by decide),← hv 5 (by decide),← hv 6 (by decide),← hv 7 (by decide)] at vals
  exact vals

end Join

open Join in
set_option maxHeartbeats 1600000 in
theorem joinAccounts_bwp (sub : ∀ c, C c → BookSem book mem sponge c)
    (ih : Provides C 47 8 (Checked mem sponge)) :
    RegionBWP mem sponge C 8 joinAccounts (Checked mem sponge) := by
  rw [factor]
  intro V es i n cs sz hi hn hv
  rw [carryEight sz hv,← hi,← hn]
  unfold factored arg0W arg1W carryInW
  iterate 6 rw [sem_pure_bind]
  refine (pointers_bwp (by decide) (by decide) (by decide) (by decide)).step ?_
  intro ⟨a,b,net⟩ _ _ _ ⟨ba,bb,bn,va,vb,vn,first,second⟩
  dsimp only at ba bb bn va vb vn first second ⊢
  refine (header_bwp ba bb bn).step ?_
  intro ⟨z,f,ae,be,ws⟩ _ _ _ ⟨bz,bf,bae,bbe,bh,ez,ef,eae,ebe,same,before,after,eh,stable⟩
  dsimp only at bz bf bae bbe bh ez ef eae ebe same before after eh stable ⊢
  refine (program_bwp (by wlt) (by wlt) (by wlt) bh eh).step ?_
  intro prog _ _ _ ⟨bp,vp,ex⟩
  refine (permissions_bwp (by wlt) (by wlt) (by wlt) (bh.mono (by omega))
    bp vp eh ef eae ebe same before after).step ?_
  intro ⟨wr,own⟩ _ _ _ ⟨bw,bo,bl,el,small,flags,ew,eo⟩
  dsimp only at bw bo ew eo ⊢
  refine (lamports_bwp (by wlt) (by wlt) (by wlt) (by wlt) bw bo ez ew eo).step ?_
  intro ⟨x,y,u⟩ _ _ _ ⟨bx,by',bu,vx,vy,vu,link,bound,live,ro,debit⟩
  dsimp only at bx by' bu vx vy vu link bound live ro debit ⊢
  have head : HeaderChecks mem (V a.id) (V b.id) (V net.id) (V 5) :=
    ⟨stable,small,flags,ex,link,bound,live,ro,debit⟩
  refine (totals_bwp (by omega) (by wlt) (by wlt) (by wlt) bx by' bu ef eae ebe vx vy vu).step ?_
  intro ⟨lost,ca,cb,cn⟩ _ _ _ ⟨blost,bca,bcb,bcn,elost,start⟩
  dsimp only at blost bca bcb bcn elost start ⊢
  refine (readCounts_bwp sub (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    bca bcb bcn (by wlt) ez el eo start).step ?_
  intro cnt _ _ _ ⟨bc,rd⟩
  refine (finish_bwp ih (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) bc ez).weaken ?_
  intro w _ _ _ h
  rw [elost,va] at h
  rw [va,vb,vn] at head rd
  exact .step (out := cnt.v V) first second head rd h.1 h.2

/-- Any successful region-47 derivation gives all header checks and the
guarded region-48 derivations at the actual counters, through the last row. -/
theorem join_provides : Provides (BookSem book mem sponge) 47 8 (Checked mem sponge) :=
  provides (name := "join_accounts") (prog := joinAccounts)
    (fun s hs => (pairIds s hs).1) (fun sub ih => joinAccounts_bwp sub ih)

theorem walk_provides : Provides (BookSem book mem sponge) 47 8 (Walk mem) :=
  fun r run ok rid ar => (join_provides r run ok rid ar).walk

/-- Specialize to the call made by runPair, including both negated counters.
This is the premise used by JoinChecks.accounting and the pair receiver. -/
theorem joinChecks_of_call {p program ca cb cn fi fo : Word}
    (run : BookSem book mem sponge
      ⟨47#64,0#64,keysOf mem p,fi,cn,fo,0#64,
        [inputKeys mem (leftPtr mem p),inputKeys mem (rightPtr mem p),inputKeys mem p,program,
         0#64,0#64-ca,0#64-cb,0#64]⟩) :
    JoinChecks mem sponge p program ca cb cn :=
  join_provides _ run rfl rfl rfl

#assert_std_axioms joinAccounts_bwp join_provides walk_provides joinChecks_of_call

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

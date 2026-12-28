-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountHead

/-! The emitted first block (region 27), including both serialized headers. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 1200

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem packSize (ps : List (Nat × List Word)) :
    (packSpec ps).2.length = (ps.foldl (fun n p => n + p.1) 0 + 7) / 8 := by
  have ls : ∀ (n : Nat) (x : Word) (l : List Word), (setSpec n x l).length = l.length ∧
      (setXorSpec n x l).length = l.length := by
    intro n x l
    induction l generalizing n with
    | nil => simp [setXorSpec,setSpec]
    | cons a l ih =>
      cases n with
      | zero => exact ⟨rfl,rfl⟩
      | succ i => exact ⟨congrArg Nat.succ (ih i).1, congrArg Nat.succ (ih i).2⟩
  have lw : ∀ (n : Nat) (xs l : List Word), (packWordsSpec n xs l).length = l.length := by
    intro n xs l
    induction xs generalizing n l with
    | nil => rfl
    | cons x xs ih => rw [packWordsSpec, ih, (ls ..).1, (ls ..).2]
  have lp : ∀ (n : Nat) (parts : List (Nat × List Word)) (l : List Word),
      (packPartsSpec n parts l).2.length =
      min ((parts.foldl (fun i p => i + p.1) n + 7) / 8) l.length := by
    intro n parts l
    induction parts generalizing n l with
    | nil => simp [packPartsSpec]
    | cons h ps ih =>
      cases h
      rw [packPartsSpec, ih, lw]; rfl
  unfold packSpec
  rw [lp, List.length_replicate, Nat.min_eq_left (by omega)]

private theorem pickPrefix {a b : Words} {came : W .mask} (ba : Below a n) (bb : Below b n)
    (ha : a.length = 12) (hb : b.length = 12) (hc : came.id < n) :
    SemBWP mem sponge CallOk V g gVal n es
      ((List.range 12).mapM fun i => muxW came (idx a i) (idx b i))
      (fun o j _ => n ≤ j ∧ Below o j ∧ o.length = 12 ∧
        vs V o = if (V came.id).getLsbD 0 then vs V a else vs V b) := by
  refine (accountMap _ (fun i => if (V came.id).getLsbD 0 then (vs V a).getD i 0#64
    else (vs V b).getD i 0#64) ?_).weaken ?_
  · intro i hi m s le
    have hi' := List.mem_range.1 hi
    refine (SemBWP.of_semWP (wp_muxW (by omega) (idx_lt (ba.mono le) (by omega) i)
      (idx_lt (bb.mono le) (by omega) i))).weaken ?_
    intro w _ _ _ ⟨_,bnd,_,e⟩
    exact ⟨by omega, bnd, by rw [e,idx_v (V := V) (i := i) a (by omega),idx_v (V := V) (i := i) b (by omega)]⟩
  intro o _ _ _ ⟨le,bo,eo⟩
  have lo : o.length = 12 := by rw [vsSize eo,List.length_map,List.length_range]
  refine ⟨le,bo,lo,?_⟩
  rw [eo]
  cases (V came.id).getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine List.ext_getElem (by simp [vs,ha,hb]) (fun i _ hi => ?_) <;>
    simp [List.getD_eq_getElem?_getD, hi]


private theorem readField {c after there : Wire} {bits : Word}
    (hc : c.id < n) (ha : after.id < n) (ht : there.id < n)
    (ea : (V after.id).getLsbD 0 = bits.getLsbD 0) (et : V there.id = maskOf (!(dataBit bits 4))) (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (do
      let (b,a) ← consReadW (← atCell c i).toConsPtr
      andW (← muxW ⟨after.id⟩ a b) there)
      (fun r m _ => n ≤ m ∧ r.id < m ∧ V r.id = dataField mem (V c.id) bits i) := by
  unfold atCell
  bstep p e
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨b,a⟩ _ _ _ ⟨_,bb,ba,h,_⟩
  obtain ⟨vb,va⟩ := h rfl
  dsimp only [W.toConsPtr] at bb ba vb va ⊢
  bstep x ex
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_,bnd,_,eq⟩
  refine ⟨by omega,bnd,?_⟩
  dsimp only at ex
  rw [eq,ex,va,vb,e,et,ea]; rfl

private theorem packSizePlain (owner : List Word) (len : Word) :
    (plainPrefix owner len).length = 12 := by unfold plainPrefix; rw [packSize]; simp only [List.foldl_cons,List.foldl_nil]; decide +kernel

private theorem packSizeGuest (mark : Word) (owner : List Word) (len : Word) :
    (guestPrefix mark owner len).length = 12 := by unfold guestPrefix; rw [packSize]; simp only [List.foldl_cons,List.foldl_nil]; decide +kernel

private theorem bwp_headFix {mint : W .mask} (bm : mint.id < n) (q : Nat) {w : Wire} (bw : w.id < n) :
    SemBWP mem sponge CallOk V g true n es (if q == 4 then do muxW mint (← andW w (← k 0xffffffff)) w
    else if q == 5 then do muxW mint (← andW w (← k 0xffffffff00000000)) w
    else pure w) (fun r j _ => n ≤ j ∧ r.id < j ∧
      V r.id = headFix ((V mint.id).getLsbD 0) q (V w.id)) := by
  unfold headFix k
  split
  · bstep c e
    bstep a eq
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_,b,_,h⟩
    exact ⟨by omega,b,by rw [h,eq,e]⟩
  split
  · bstep c e
    bstep a eq
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_,b,_,h⟩
    exact ⟨by omega,b,by rw [h,eq,e]⟩
  exact .pure fun _ _ _ => ⟨Nat.le_refl _,bw,rfl⟩

theorem dataHead_bwp (hp : MlDsaBook.IsPerm sponge) (block : Provides CallOk 28 30 (DataBlockOk mem)) :
    RegionBWP mem sponge CallOk 1 dataHead (DataHeadOk mem) := by
  intro V es c bits cs _ h0 h1 hv
  unfold dataHead k atCell
  mstep atW eAt
  mstep bitW eBits
  mstep markW eMark
  replace h0 := eAt.trans h0
  replace h1 := eBits.trans h1
  have mark := eMark.trans (hv 0 (by decide))
  bstep z ez
  bstep after ea
  bstep r1 e1
  bstep came eca
  bstep r2 e2
  bstep token et
  bstep r3 e3
  bstep mint emi
  bstep r4 e4
  bstep gone eg
  bstep there eth
  have eafter : (V after.id).getLsbD 0 = bits.getLsbD 0 := by rw [ea,h1,maskOf_getLsbD_zero]
  have ethere : V there.id = maskOf (!(dataBit bits 4)) := by
    rw [eth,eg,e4,h1,maskOf_not_eq]; rfl
  have ecame : (V came.id).getLsbD 0 = dataBit bits 1 := by
    rw [eca,e1,h1,maskOf_getLsbD_zero]; rfl
  have emint : (V mint.id).getLsbD 0 = dataBit bits 3 := by
    rw [emi,e3,h1,maskOf_getLsbD_zero]; rfl
  refine (accountMap _ (dataField mem (V atW.id) bits) ?_).step ?_
  · intro i _ m s le
    exact readField (after := ⟨after.id⟩) (there := ⟨there.id⟩) (c := atW)
      (by wlt) (by wlt) (by wlt) eafter ethere i
  intro owner _ _ _ ⟨_,bo,eo⟩
  bfrag readField (after := ⟨after.id⟩) (there := ⟨there.id⟩) (c := atW)
    (by wlt) (by wlt) (by wlt) eafter ethere 10 with len el
  rw [h0] at eo
  change V len.id = dataField mem (V atW.id) bits 10 at el
  rw [h0] at el
  bstep pl epl
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨oldLen,_⟩ _ _ _ ⟨_,bol,_,pair,_⟩
  have eol := (pair rfl).1
  dsimp only [W.toConsPtr] at bol eol ⊢
  rw [epl,h0] at eol
  bstep c25 h25
  refine (bwp_literal _).step ?_
  intro lab _ _ _ ⟨_,bla,ll,vl⟩
  bstep c32 h32
  bstep c1 hc1
  refine (bwp_pack _ (by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact bla.mono (by omega) | exact bo.mono (by omega) |
      exact .cons (by wlt) .nil)).step ?_
  intro plain _ _ _ ⟨_,bp,ep⟩
  have ep' : vs V plain.2 = plainPrefix ([5,6,7,8].map (dataField mem c bits)) (dataField mem c bits 10) := by
    have h := congrArg Prod.snd ep
    simp only [List.map_cons,List.map_nil,ll,vl,eo] at h
    rw [h]
    simp only [plainPrefix,vs,List.map_cons,List.map_nil,h25,h32,hc1,ez,el]
  bstep c23 h23
  refine (bwp_literal _).step ?_
  intro guestLabel _ _ _ ⟨_,bgL,gl,vg⟩
  bstep c8 h8
  bstep k32 ek32
  refine (bwp_pack _ (by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact bgL.mono (by omega) | exact bo.mono (by omega) |
      exact .cons (by wlt) .nil)).step ?_
  intro guest _ _ _ ⟨_,bg,eguest⟩
  have eg' : vs V guest.2 = guestPrefix (cs.getD 0 0#64)
      ([5,6,7,8].map (dataField mem c bits)) (dataField mem c bits 10) := by
    have h := congrArg Prod.snd eguest
    simp only [List.map_cons,List.map_nil,gl,vg,eo] at h
    rw [h]
    simp only [guestPrefix,vs,List.map_cons,List.map_nil,h23,h8,ek32,mark,el]
  refine (pickPrefix bg (bp.mono (by omega)) ((vsSize eg').trans (packSizeGuest ..))
    ((vsSize ep').trans (packSizePlain ..)) (by wlt)).step ?_
  intro pre _ _ _ ⟨_,bpre,lpre,epre⟩
  rw [eg',ep',ecame] at epre
  change vs V pre = dataPrefix mem c bits (cs.getD 0 0#64) at epre
  bstep unitW eu
  bfrag bwp_byteShl (by wlt) (by wlt) with one eone
  bstep left eleft
  bstep old eold
  bstep cells ecells
  bfrag bwp_padOf (by wlt) with pad epad
  refine (bwp_column 6 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (headFix ((V mint.id).getLsbD 0)) (fun q w _ _ _ hw =>
      bwp_headFix (mint := mint) (by omega) q hw)).step ?_
  intro ⟨ws,cnt⟩ _ _ _ ⟨_,bw,bc,ew,ec,safe⟩
  dsimp only at bw bc ew ec safe ⊢
  have lw : ws.length = 6 := by rw [vsSize ew, List.length_map, List.length_range]
  refine (bwp_moved ws (by wlt) (idx_lt (bpre.mono (by omega)) (by omega) 11) bw).step ?_
  intro ⟨l,spill⟩ _ _ _ ⟨_,bl,bs,ll,eshift⟩
  dsimp only at bl bs ll eshift ⊢
  bstep lim7 ev7
  bstep lim2 ev2
  bstep lim ev
  bstep last elt
  bstep msb em
  bstep extra ee
  bone (wp_xorW (idx_lt (bl.mono (by omega)) (by omega) 5) (by wlt)) with top eT
  refine (vsPerm hp (by simp [lpre,ll,lw]) (belowJoin (belowJoin
    (take_lt (bpre.mono (by omega)) 11) (set_lt l top 5 (bl.mono (by omega)) (by wlt)))
    (fun w h => by rw [(List.mem_replicate.1 h).2]; omega))).step ?_
  intro st _ _ _ ⟨_,bst,lst,est⟩
  rw [eu,el] at eone
  rw [el] at eleft
  rw [eol] at eold
  rw [h0] at ecells
  have step : HeadStep mem c bits (cs.getD 0 0#64) (vs V st) (V spill.id)
      (V cnt.id) ((V last.id).getLsbD 0) := by
    refine ⟨?_,?_,?_,?_,by simp [vs,lst]⟩
    · rw [eafter,ecells,eleft,eold,eone] at safe; exact safe
    · rw [ez,BitVec.zero_add,ecells,eleft] at ec; exact ec
    · rw [elt,maskOf_getLsbD_zero,eleft,ev,ev7,ev2,ecame]
      cases dataBit bits 1 <;> rfl
    · rw [ecame,idx_v (V := V) (i := 11) pre (by omega),epre,ew,eafter,ecells,eleft,epad,eone,emint] at eshift
      rw [idx_v (V := V) (i := 5) l (by omega),ee,em,ez] at eT
      have vpre : vs V (pre.take 11) = (vs V pre).take 11 := List.map_take ..
      have vzero : vs V (List.replicate 8 z) = List.replicate 8 0#64 := by simp [vs,ez]
      have vjoin (a b : Words) : vs V (a++b) = vs V a ++ vs V b := List.map_append
      dsimp only
      have lval := congrArg Prod.fst eshift
      have rval := congrArg Prod.snd eshift
      dsimp only at lval rval
      rw [est,vjoin,vjoin,vpre,epre,vsSet,eT,vzero,lval,rval]
      exact ⟨rfl,rfl⟩
  bstep u48 eu48
  bone (wp_leW (by wlt) (by wlt)) with enough een
  bstep s48 es48
  bstep sub esub
  bstep prev eprev
  bstep three ethree
  bstep low elow
  bstep four efour
  bstep high ehigh
  bone (wp_xorW (by wlt) (by wlt)) with flags eflags
  bstep more emore
  bstep rid erid
  bstep next enext
  bstep sz esz
  bstep rem erem
  have cond : (V more.id).getLsbD 0 = !((V last.id).getLsbD 0) := by
    rw [emore,BitVec.getLsbD_not]; simp
  refine accountIf (P := DataHeadOk mem c bits cs) (by wlt) ?_ ?_
  · intro g' m s h
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (belowJoin (bst.mono (by omega))
      (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil))))))).weaken ?_
    intro o j _ _ ⟨_,bo',call,_⟩
    refine ⟨by omega,bo',fun ht => ?_⟩
    have subcall := block _ (call ht) rfl erid (by simp [lst])
    have heq : (V last.id).getLsbD 0 = false := by simpa only [cond,Bool.not_eq_true'] using ht
    rw [heq] at step
    refine .more step ?_
    dsimp only at subcall
    rw [List.map_append] at subcall
    simp only [enext,h0,erem,eleft,esz,List.map_cons,List.map_nil,eone,eprev,een,
      eu48,esub,es48,eold,maskOf_getLsbD_zero,decide_eq_true_eq,ez,eflags,elow,h1,ethree,
      ehigh,et,e2,efour] at subcall
    exact subcall
  · intro g' m s h
    refine (bwp_dataFinish (bst.mono (by omega)) lst (by wlt)).weaken ?_
    intro o j _ _ ⟨le,b,output⟩
    refine ⟨le,b,fun hf => ?_⟩
    have heq : (V last.id).getLsbD 0 = true := by simpa only [cond,Bool.not_eq_false'] using hf
    rw [heq] at step
    exact .finish step (output (by rw [hf]; rfl))

#assert_std_axioms accountMap dataHead_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

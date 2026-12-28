-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceOpening
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceNames
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDirectory
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextDigest
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRoots
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord

/-! Entry 24 binds the opening, the directory, the byte slices of the
manifest and the verified opcode tables to the same heap as the messages. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (opTable_row)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

private theorem setLen (i : Nat) (x : Word) (l : List Word) :
    (setSpec i x l).length = l.length ∧ (setXorSpec i x l).length = l.length := by
  induction l generalizing i with
  | nil => simp [setSpec, setXorSpec]
  | cons w ws ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => simp [setSpec, setXorSpec, (ih j).1, (ih j).2]

private theorem packWordsLen (off : Nat) (xs acc : List Word) :
    (packWordsSpec off xs acc).length = acc.length := by
  induction xs generalizing off acc with
  | nil => rfl
  | cons x xs ih =>
    rw [packWordsSpec]
    dsimp only
    rw [ih, (setLen ..).1, (setLen ..).2]

private theorem packLen (ps : List (Nat × List Word)) :
    (packSpec ps).2.length = (ps.foldl (fun n p => n + p.1) 0 + 7) / 8 := by
  have aux (qs : List (Nat × List Word)) (n : Nat) (acc : List Word) :
      (packPartsSpec n qs acc).2.length =
        min ((qs.foldl (fun a q => a + q.1) n + 7) / 8) acc.length := by
    induction qs generalizing n acc with
    | nil => simp [packPartsSpec]
    | cons q qs ih =>
      rcases q with ⟨sz, xs⟩
      rw [packPartsSpec, ih, packWordsLen]
      rfl
  unfold packSpec
  dsimp only
  rw [aux, List.length_replicate, Nat.min_eq_left (by omega)]

def chainStart (opening : List Word) (n : Word) : List Word :=
  (packSpec [(8, [23#64]), literalWords "solana-squared.chain/v1", (8, [50#64]),
    (50, opening.take 7), (8, [0#64]), (8, [0#64]),
    (8, [(n <<< 5) + ((n <<< 4) + (n <<< 1))])]).2

def chainStop (profile : Word) : List Word :=
  (packSpec [(8, [32#64]), (32, tokenIdSpec.words), (8, [1#64]), (1, [profile]), (8, [17#64]),
    (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]).2

def openingLogged (sponge : SpongeRel) (opening book : List Word) : Prop :=
  let sol := solanaBlocks (d50OfList (opening.take 7)) (d50OfList (opening.drop 7))
  ∀ s ∈ twoBlocksStates sol ++ twoBlocksStates (instanceBlocks (headD50 (twoBlocks p12List sol)) book),
    s.length = 25 ∧ sponge (s ++ p12List s)

structure Manifest (mem : Heap) (sponge : SpongeRel) (inst : Dg) : Prop where
  idSmall : ((heapWords mem 1#64 7).getD 6 0#64).toNat < 2^16
  chainSmall : ((heapWords mem 1#64 7).getD 13 0#64).toNat < 2^16
  instanceEq : inst = instanceOfOpening ((heapWords mem 1#64 7).take 7)
    ((heapWords mem 1#64 7).drop 7) (heapWords mem 8#64 3)
  logged : openingLogged sponge (heapWords mem 1#64 7) (heapWords mem 8#64 3)
  profile : (mem 11#64).1.toNat < 4
  features : (mem 11#64).2 = 0#64
  bounded : (mem 12#64).1.toNat < 256
  start : (heapWords mem (mem 13#64).2 8).take 14 =
    (chainStart (heapWords mem 1#64 7) (mem 12#64).1).take 14
  lastByte : (heapWords mem (mem 13#64).2 8).getD 14 0#64 &&& 255#64 =
    (chainStart (heapWords mem 1#64 7) (mem 12#64).1).getD 14 0#64
  names : ∀ j : Word, j.toNat < (mem 12#64).1.toNat → NamedAt mem sponge (mem 13#64).2 j
  stop : ∀ i < 10, (chainStop (mem 11#64).1).getD i 0#64 =
    textSliceWord mem (mem 13#64).2 (nameOffset (mem 12#64).1) 9 i
  digest : ∃ a b : Dg, DigestOk mem sponge 0#64 (mem 13#64).2
      (nameOffset (mem 12#64).1 + 74#64) a b ∧
    a.words ++ [b.a, b.b, b.c &&& 0xffff#64] = (heapWords mem 1#64 7).drop 7
  firstRow : (heapWords mem (entryAtSpec mem 0#64) 3).take 5 = List.replicate 5 0#64
  lastRow : heapWords mem (entryAtSpec mem ((mem 12#64).1 + 1#64)) 2 =
    List.replicate 4 0xffffffffffffffff#64
  directory : DirectoryOk mem 1#64 0#64 Dg.zero.words 0#64
  tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {M : RegionPost}

/-- The four outputs after count are the root of the initial ledger.
The argument to `begins` below is discharged by `bwp_begins`. -/
def initialRoot (mem : Heap) (ret : Word) : Dg :=
  let ptr := (mem (mem ret).2).2
  ⟨(mem ptr).1, (mem (mem ptr).2).1, (mem (mem (mem ptr).2).2).1,
    (mem (mem (mem (mem ptr).2).2).2).1⟩

def Deployment (H : Comp) (Q : Asked) (mem : Heap) (root : Dg) : Prop :=
  ∃ t : Top, root = chain H (t.high H) ∧ ChainIn H Q Dg.zero t.low ∧ ChainIn H Q Dg.zero (t.high H) ∧
    ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
      InAccounts H Q t.accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))

def EntryOk (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (M : RegionPost) : RegionPost := fun _ _ cs ret =>
  Deployment H Q mem (initialRoot mem ret) ∧ Manifest mem sponge (dgAt cs 4) ∧ 0 < (mem 0#64).1.toNat ∧ (mem 0#64).1.toNat < 65 ∧
  (mem (mem ret).2).1 = (mem 0#64).1 ∧
  M (mem 0#64).2 (mem 0#64).1 (dgAt cs 0).words (mem ret).1

private theorem tabs_checked {a b fi ret fo : Word}
    (der : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, a, fi, ret, fo, 0#64, [b]⟩) :
    OpTabBothOk mem a b := by
  intro i hi
  rw [opTable_row i hi 0 (by decide), opTable_row i hi 3 (by decide)]
  exact opTabBoth_sound der i hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem entry_bwp {H : Comp} {Q : Asked} (hp : MlDsaBook.IsPerm sponge)
    (beginsOk : ∀ {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt},
      SemBWP mem sponge C V g true n es begins
        (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ Deployment H Q mem (o.v V)))
    (sub : ∀ c, C c → BookSem sbpfEvidenceBook mem sponge c)
    (texts : Provides C 30 28 (TextOk mem sponge))
    (messages : Provides C 25 4 M) (assignments : Provides C 44 4 M) : RegionBWP mem sponge C 8 entry (EntryOk H Q mem sponge M) := by
  intro V es _ _ cs _ _ _ hv
  have pre : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have inst : (dwAt 6).v V = dgAt cs 4 :=
    Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  unfold entry k atCell
  bstep z vz
  refine (bwp_consReadW (p := z.toConsPtr) (by wlt)).step ?_
  intro ⟨count, first⟩ _ _ _ ⟨_, hc, hf, rd, _⟩
  obtain ⟨vc, vf⟩ := rd rfl
  dsimp only [W.toConsPtr] at hc hf vc vf ⊢
  rw [vz] at vc vf
  bstep posTest positive
  bstep top vtop
  bstep limitTest bounded
  rw [vc, vz] at positive
  rw [vc, vtop] at bounded
  bstep op vop
  refine (hereM_exact_bwp hp (by wlt) (dwAt_lt (by omega)) (by wlt) vz).step ?_
  intro _ _ _ _ ⟨_, _, _, idSmall, chainSmall, ieq, logged⟩
  rw [vop] at idSmall chainSmall ieq logged
  rw [inst] at ieq
  refine (bwp_cellsM_val rfl 7 (by wlt)).step ?_
  intro opening _ _ _ ⟨_, bo, lo, vo⟩
  rw [vop] at vo
  bstep c11 v11
  refine (bwp_cellsM_val rfl 4 (by wlt)).step ?_
  intro l m _ _ ⟨_, bl, ll, vl⟩
  rw [v11] at vl
  have lidx := fun i => idx_lt bl (by omega) i
  have i0 := lidx 0
  have i1 := lidx 1
  have i2 := lidx 2
  have i5 := lidx 5
  have v0 : V (idx l 0).id = (mem 11#64).1 := by rw [idx_v (V := V) (i := 0) l (by omega), vl]; rfl
  have v1 : V (idx l 1).id = (mem 11#64).2 := by rw [idx_v (V := V) (i := 1) l (by omega), vl]; rfl
  have v2 : V (idx l 2).id = (mem 12#64).1 := by rw [idx_v (V := V) (i := 2) l (by omega), vl]; rfl
  have v5 : V (idx l 5).id = (mem 13#64).2 := by rw [idx_v (V := V) (i := 5) l (by omega), vl]; rfl
  bstep four vfour
  bstep profileTest profile
  bstep featuresTest features
  bstep limit vlimit
  bstep maxTest maxCount
  rw [v0, vfour] at profile
  rw [v1, vz] at features
  rw [v2, vlimit] at maxCount
  bstep a va
  bstep b vb
  bstep c vc'
  bstep bc vbc
  bstep size vsz
  rw [va, vbc, vb, vc', v2] at vsz
  bstep w23 v23
  refine (bwp_literal "solana-squared.chain/v1").step ?_
  intro label _ _ _ ⟨_, bLabel, llab, vlab⟩
  bstep w50 v50
  refine (bwp_pack [(8, [w23]), label, (8, [w50]), (50, opening.take 7),
      (8, [z]), (8, [z]), (8, [size])] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · exact below_mono bLabel (by omega)
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · exact take_lt (below_mono bo (by omega)) 7
    all_goals intro w hw; rcases List.mem_singleton.mp hw with rfl; omega)).step ?_
  intro start _ _ _ ⟨_, bs, packed⟩
  have vs0 : vs V start.2 = chainStart (heapWords mem 1#64 7) (mem 12#64).1 := by
    have lab : (label.1, vs V label.2) = literalWords "solana-squared.chain/v1" := Prod.ext llab vlab
    have h := congrArg Prod.snd packed
    simp only [List.map_cons, List.map_nil, lab, show vs V (opening.take 7) = (vs V opening).take 7 by simp [vs], vo] at h
    simp only [vs, List.map_cons, List.map_nil, v23, v50, vz, vsz] at h
    exact h
  have ls : start.2.length = 15 := by
    have h := congrArg List.length vs0
    rw [vs, List.length_map, chainStart, packLen] at h
    simp only [List.foldl_cons, List.foldl_nil, show (literalWords "solana-squared.chain/v1").1 = 23 by decide +kernel] at h
    exact h
  refine (bwp_cellsM_val rfl 8 (by wlt)).step ?_
  intro had _ _ _ ⟨_, bh, lh, vh⟩
  rw [v5] at vh
  refine (bwp_sameL_eq rfl (take_lt bh 14) (take_lt (below_mono bs (by omega)) 14)
    (by simp [lh, ls])).step ?_
  intro _ _ _ _ ⟨_, startEq⟩
  rw [show vs V (had.take 14) = (vs V had).take 14 by simp [vs],
    show vs V (start.2.take 14) = (vs V start.2).take 14 by simp [vs], vh, vs0] at startEq
  have h14 := idx_lt bh (by omega) 14
  have s14 := idx_lt bs (by omega) 14
  bstep maskByte vbyte
  bstep cut vcut
  bstep lastTest lastByte
  rw [vcut, vbyte, idx_v (V := V) (i := 14) had (by omega), idx_v (V := V) (i := 14) start.2 (by omega), vh, vs0] at lastByte
  bstep hasNames has
  have bit : (V hasNames.id).getLsbD 0 = decide ((mem 12#64).1 ≠ 0#64) := by
    rw [has, v2, maskOf_getLsbD_zero]
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k36 v36
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).weaken ?_
  intro _ _ _ _ ⟨_, _, namesCall, _⟩
  have nms : ∀ j : Word, j.toNat < (mem 12#64).1.toNat → NamedAt mem sponge (mem 13#64).2 j := by
    intro j hj
    have ne : (mem 12#64).1 ≠ 0#64 := by
      intro h; rw [h, show (0#64 : Word).toNat = 0 by decide] at hj; omega
    have call := names_provides hp _ (sub _ (namesCall (by simp [bit, ne]))) rfl v36 rfl
    dsimp only at call
    rw [vz, v5] at call
    exact call.2 j (Nat.zero_le _) hj
  refine bwp_tokenId.step ?_
  intro token _ _ _ ⟨_, bt, vt⟩
  bstep w32 v32
  bstep one vone
  bstep w17 v17
  bstep rate vrate
  bstep threshold vth
  bstep burn vburn
  refine (bwp_pack [(8, [w32]), (32, token.wires), (8, [one]), (1, [idx l 0]),
      (8, [w17]), (17, [rate, threshold, burn])] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · exact wires_lt (bt.mono (by omega))
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · intro w hw; rcases List.mem_singleton.mp hw with rfl; omega
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega)).step ?_
  intro stop _ _ _ ⟨_, bstop, pstop⟩
  have vst : vs V stop.2 = chainStop (mem 11#64).1 := by
    have h := congrArg Prod.snd pstop
    simp only [List.map_cons, List.map_nil, show vs V token.wires = (token.v V).words from rfl, vt] at h
    simp only [vs, List.map_cons, List.map_nil, v32, vone, v17, v0, vrate, vth, vburn] at h
    exact h
  have lst : stop.2.length = 10 := by
    have h := congrArg List.length vst
    rw [vs, List.length_map, chainStop, packLen] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    exact h
  bstep from_ vfrom
  rw [vsz] at vfrom
  refine (bwp_textSlice (p := idx l 5) (start := from_) 9 (List.range 10) (by wlt)
    (by wlt) (below_mono bstop (by omega)) (by simp [lst])).step ?_
  intro _ _ _ _ ⟨_, stopEq⟩
  rw [vst, vfrom, v5] at stopEq
  bstep total vtotal
  refine (bwp_digestOf hp texts rfl (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨d, d'⟩ _ _ _ ⟨_, hd, hd', digest⟩
  dsimp only at hd hd' digest ⊢
  rw [vz, v5, vtotal, vfrom] at digest
  have dc := hd'.c
  bstep mask16 v16
  bstep last vlast
  refine (bwp_sameL_eq rfl (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_of_lt_of_le (wires_lt hd _ hw) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Nat.lt_of_lt_of_le hd'.a (by omega)
      · exact Nat.lt_of_lt_of_le hd'.b (by omega)
      · omega) (drop_lt (below_mono bo (by omega)) 7) (by simp [lo, DW.wires])).step ?_
  intro _ _ _ _ ⟨_, hdigest⟩
  have digestEq : (d.v V).words ++ [(d'.v V).a, (d'.v V).b, (d'.v V).c &&& 0xffff#64] =
      (heapWords mem 1#64 7).drop 7 := by
    rw [show vs V (opening.drop 7) = (vs V opening).drop 7 by simp [vs], vo] at hdigest
    simp only [vs, List.map_append, List.map_cons, List.map_nil, vlast, v16] at hdigest
    exact hdigest
  bfrag bwp_entryAt (by wlt) with lo vlo
  refine (bwp_cellsM_val rfl 3 (by wlt)).step ?_
  intro firstRow _ _ _ ⟨_, bf, lf, vfirst⟩
  refine (bwp_sameL_eq rfl (take_lt bf 5)
    (fun w hw => by rw [(List.mem_replicate.mp hw).2]; omega) (by simp [lf])).step ?_
  intro _ _ _ _ ⟨_, low⟩
  rw [show vs V (firstRow.take 5) = (vs V firstRow).take 5 by simp [vs], vfirst, vlo, vz,
    show vs V (List.replicate 5 z) = List.replicate 5 0#64 by simp [vs, vz]] at low
  bstep ones vones
  bstep next vnext
  bfrag bwp_entryAt (by wlt) with hi vhi
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro lastRow _ _ _ ⟨_, blast, llast, vlastRow⟩
  refine (bwp_sameL_eq rfl blast
    (fun w hw => by rw [(List.mem_replicate.mp hw).2]; omega) (by simp [llast])).step ?_
  intro _ _ _ _ ⟨_, high⟩
  rw [vlastRow, vhi, vnext, v2, show vs V (List.replicate 4 ones) =
      List.replicate 4 0xffffffffffffffff#64 by simp [vs, vones]] at high
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k37 v37
  bstep firstIx vix
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (fun w hw => by rw [(List.mem_replicate.mp hw).2]; omega)).weaken ?_
  intro dirRet _ _ _ ⟨_, _, dirCall, _⟩
  have dir : DirectoryOk mem 1#64 0#64 Dg.zero.words 0#64 := by
    by_cases no : (mem 12#64).1 = 0#64
    · refine ⟨rfl, fun i lo hi => ?_⟩
      rw [no, show (0#64 : Word).toNat = 0 by decide] at hi
      rw [show (1#64 : Word).toNat = 1 by decide] at lo
      omega
    have d := directory_provides _ (sub _ (dirCall (by simp [bit, no]))) rfl v37 (by simp)
    dsimp only at d
    rw [List.map_replicate, vix, vz] at d
    have d0 := d.1
    rw [d0] at d
    exact d
  have btab := drop_lt bl 6
  have ltab : (l.drop 6).length = 2 := by simp [ll]
  have tab0 := idx_lt btab (by omega) 0
  have tab1 := idx_lt btab (by omega) 1
  bstep k29 v29
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (fun w hw => by rcases List.mem_singleton.mp hw with rfl; omega)).step ?_
  intro _ _ _ _ ⟨_, _, tabCall, _⟩
  have tc := sub _ (tabCall rfl)
  have vt0 : V (idx (l.drop 6) 0).id = (mem 14#64).1 := by
    rw [idx_v (V := V) (i := 0) (l.drop 6) (by omega), show vs V (l.drop 6) = (vs V l).drop 6 by simp [vs], vl]; rfl
  have vt1 : V (idx (l.drop 6) 1).id = (mem 14#64).2 := by
    rw [idx_v (V := V) (i := 1) (l.drop 6) (by omega), show vs V (l.drop 6) = (vs V l).drop 6 by simp [vs], vl]; rfl
  simp only [List.map_cons, List.map_nil, v29, vz, vt0, vt1] at tc
  have manifest : Manifest mem sponge (dgAt cs 4) :=
    ⟨idSmall, chainSmall, ieq, logged, profile, features, maxCount,
      startEq, lastByte, nms,
      fun i hi => stopEq i (List.mem_range.mpr hi), ⟨_, _, digest, digestEq⟩,
      low, high, dir, tabs_checked tc⟩
  refine SemBWP.step beginsOk ?_
  intro root _ _ _ ⟨_, broot, deploy⟩
  have ⟨ra, rb, rc, rd⟩ := broot
  bstep k27 v27
  refine SemBWP.step (cellsM_words 1 (by wlt)) ?_
  intro kind nk _ _ ⟨_, bkind, _, _⟩
  have kind0 := idx_lt bkind (show 0 < nk by omega) 0
  bstep k25 v25
  bstep is25 is25v
  bstep k44 v44
  bstep is44 is44v
  bstep either eitherv
  bstep known region
  rw [eitherv, is25v, is44v, v25, v44, BitVec.getLsbD_or, maskOf_getLsbD_zero, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at region
  refine (bwp_callW (by omega) (by wlt) (by wlt) (wires_lt (dwAt_lt (by omega)))).step ?_
  intro post _ _ _ ⟨_, hpost, msg, _⟩
  have run : M (V first.id) (V count.id) ((dwAt 2).v V).words (V post.id) :=
    region.elim (fun r => messages _ (msg rfl) rfl r rfl) (fun r => assignments _ (msg rfl) rfl r rfl)
  rw [vf, vc, pre] at run
  bstep o4 v4o
  bstep o3 v3o
  bstep o2 v2o
  bstep o1 v1o
  bstep out vout
  bstep result vresult
  refine .pure fun _ _ _ => ?_
  have resultEq : mem (V result.id) = (V post.id, V out.id) := vresult
  have rootEq : initialRoot mem (V result.id) = root.v V := by
    simp only [initialRoot, resultEq, vout, W.fromConsPtr, v1o, v2o, v3o, v4o, DW.v]
  refine ⟨?_, manifest, positive, bounded, ?_, ?_⟩
  · change Deployment H Q mem (initialRoot mem (V result.id))
    rwa [rootEq]
  · change (mem (mem (V result.id)).2).1 = _
    rw [resultEq, show (V post.id, V out.id).2 = V out.id from rfl, vout]
    exact vc
  · change M _ _ _ (mem (V result.id)).1
    rw [resultEq]
    exact run

#assert_std_axioms entry_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

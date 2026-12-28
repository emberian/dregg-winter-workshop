-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairBook
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCalls

/-! Region 46 in the isolated two-instruction book. Keep the actual child
derivations. In particular, the second position walk uses the pair's region
32, which takes its index offset from the invocation's own advice. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open Run (layoutM executeM headerM header_bwp)

set_option autoImplicit false

def Child (mem : Heap) (sponge : SpongeRel) (rid : Nat) : RegionPost := fun a b cs ret =>
  ∃ fi fo, BookSem book mem sponge ⟨w64 rid, a, b, fi, ret, fo, 0#64, cs⟩

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem child (sub : ∀ r, C r → BookSem book mem sponge r)
    (rid nc : Nat) : Provides C rid nc (Child mem sponge rid) := by
  rintro ⟨reg, a, b, fi, ret, fo, st, cs⟩ run ok eq _
  dsimp only at eq ok
  subst reg st
  exact ⟨fi, fo, sub _ run⟩

/- The fragment proofs follow Run.layout_bwp and Run.execute_bwp. Those
rules require every child to have run in sbpfEvidenceBook, including 32.
Here every child, even the sparse machine, comes from PairBook.book. -/
structure PairLayout (mem : Heap) (sponge : SpongeRel)
    (p msg segs lastWords row later programAt nacc len dataAt : Word)
    (key : Dg) (image : List Word) (inputLen : Word) where
  address : key = keyAtSpec mem msg programAt
  notSystem : key ≠ Dg.zero
  notBridge : key ≠ bridgeIdSpec
  ptr : Word
  lookup : Child mem sponge 34 row later key.words ptr
  present : ptr ≠ 0#64
  selected : image = heapWords mem ptr 9
  firstSeg : heapWords mem segs 2 = [0#64, 1#64, 0#64, nacc]
  endPos : Word
  places : if nacc = 0#64 then endPos = 1#64 else
    Child mem sponge 32 0#64 p [1#64, segs + 2#64] endPos
  lastSeg : heapWords mem (segs + (nacc <<< 1) + 2#64) 2 =
    [endPos, BitVec.ofNat 64 (2^29), (((len + 39#64) >>> 3) + 1#64) ^^^ BitVec.ofNat 64 (2^32), lastWords]
  length : (mem lastWords).1 = len
  tail : ∃ r, Child mem sponge 35 0#64 msg ([lastWords + 1#64, dataAt, len] ++ key.words) r
  input : inputLen = (endPos <<< 3) + (len + 40#64)

set_option maxHeartbeats 900000 in
private theorem pairLayout_bwp {j : Nat}
    (sub : ∀ c, C c → BookSem book mem sponge c)
    {p msg segs lastWords row later programAt nacc len dataAt z one : Wire}
    (bp : p.id < j) (bm : msg.id < j) (bs : segs.id < j) (bw : lastWords.id < j)
    (br : row.id < j) (bd : later.id < j) (bi : programAt.id < j) (bn : nacc.id < j)
    (bl : len.id < j) (ba : dataAt.id < j) (bz : z.id < j) (bo : one.id < j)
    (vz : V z.id = 0#64) (vo : V one.id = 1#64) :
    SemBWP mem sponge C V g true j es
      (layoutM p msg segs lastWords row later programAt nacc len dataAt z one)
      (fun o j' _ => j ≤ j' ∧ o.1.Lt j' ∧ Below o.2.1 j' ∧ o.2.1.length = 18 ∧ o.2.2.id < j' ∧
        Nonempty (PairLayout mem sponge (V p.id) (V msg.id) (V segs.id) (V lastWords.id) (V row.id)
          (V later.id) (V programAt.id) (V nacc.id) (V len.id) (V dataAt.id)
          (o.1.v V) (vs V o.2.1) (V o.2.2.id))) := by
  unfold layoutM bridgeId k atCell
  have zero : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  have zlt : (zeroD z).Lt j := ⟨bz,bz,bz,bz⟩
  refine (bwp_keyAt rfl bm bi).step ?_
  intro key _ _ _ ⟨_, bk, vk⟩
  refine (apartM_bwp bk (zlt.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, system⟩
  have system := system rfl
  rw [zero] at system
  rw [sem_bind_assoc]
  simp only [sem_pure_bind]
  refine (bwp_literal "SolanaSquared bridge program v1.").step ?_
  intro lit _ _ _ ⟨_, bLit, _, vLit⟩
  have l : 4 ≤ lit.2.length := by
    have eq := congrArg List.length vLit
    rw [vs, List.length_map] at eq
    rw [eq]; decide
  refine (apartM_bwp (bk.mono (by omega)) (headD_lt' bLit l)).step ?_
  intro _ _ _ _ ⟨_, bridge⟩
  have bridge := bridge rfl
  rw [headD_v' l, vLit] at bridge
  bstep k34 v34
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (wires_lt (bk.mono (by omega)))).step ?_
  intro ptr _ _ _ ⟨_, bptr, query, _⟩
  have lookup := child sub 34 4 _ (query rfl) rfl v34 rfl
  bstep nz vnz
  bstep check present
  rw [vnz, maskOf_getLsbD_zero, decide_eq_true_eq] at present
  refine (bwp_cellsM_val rfl 9 (by wlt)).step ?_
  intro image _ _ _ ⟨_, bimg, limg, vimg⟩
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro head _ _ _ ⟨_, bh, lh, vh⟩
  refine (bwp_sameL_eq rfl bh (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega) (by simp [lh])).step ?_
  intro _ _ _ _ ⟨_, first⟩
  rw [vh] at first
  have first : heapWords mem (V segs.id) 2 = [0#64,1#64,0#64,V nacc.id] := by
    simpa only [vs, List.map_cons, List.map_nil, vz, vo] using first
  bstep active vact
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k32 v32
  bstep seg vseg
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).weaken ?_
  intro pos _ _ _ ⟨_, _, position, _⟩
  bstep end_ vend
  have places : if V nacc.id = 0#64 then V end_.id = 1#64 else
      Child mem sponge 32 0#64 (V p.id) [1#64,V segs.id + 2#64] (V end_.id) := by
    split
    · rename_i eq
      simp [vend, vact, eq, vo]
    · rename_i ne
      have on : (V active.id).getLsbD 0 = true := by simp [vact, ne]
      rw [vend, on, ite_eq_left rfl]
      have h := child sub 32 2 _ (position (by simp [on])) rfl v32 rfl
      simpa only [List.map_cons, List.map_nil, vo, vz, vseg] using h
  bstep twice vtwice
  bstep offset voff
  bstep last vlast
  bstep paddedLen vpad
  bstep span vspan
  bstep size vsize
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro tailSeg _ _ _ ⟨_, btail, ltail, vtail⟩
  bstep bound vbound
  bstep mask vmask
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro size' _ _ _ ⟨_, _, _, vsize'⟩
  refine (bwp_sameL_eq rfl (below_mono btail (by omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega) (by simp [ltail])).step ?_
  intro _ _ _ _ ⟨_, back⟩
  rw [vtail, vlast, voff, vtwice] at back
  simp only [vs, List.map_cons, List.map_nil, vbound, vsize', vmask, vsize, vspan, vpad] at back
  refine (bwp_consReadW (p := lastWords.toConsPtr) (by wlt)).step ?_
  intro ⟨lenWord, _⟩ _ _ _ ⟨_, bLen, _, got, _⟩
  dsimp only [W.toConsPtr] at bLen got ⊢
  bstep lenCheck lenOk
  rw [(got rfl).1] at lenOk
  bstep k35 v35
  bstep lastPtr vp
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · exact wires_lt (bk.mono (by omega)) _ hw)).step ?_
  intro r _ _ _ ⟨_, _, tailCall, _⟩
  have tail := child sub 35 7 _ (tailCall rfl) rfl v35 rfl
  simp only [List.map_append, List.map_cons, List.map_nil, vz, vp] at tail
  bstep bytes vbytes
  bstep extra vex
  bstep lenIn vin
  rw [vbytes, vex] at vin
  exact .pure fun _ _ _ => ⟨by omega, bk.mono (by omega), below_mono bimg (by omega),
    limg, by wlt, ⟨⟨vk, system, bridge, V ptr.id, lookup, present, vimg,
      first, V end_.id, places, back, lenOk, ⟨_, tail⟩, vin⟩⟩⟩

def PairRows (mem : Heap) (sponge : SpongeRel) (n dict segs : Word) (rows : Dg) (changes : Word) : Prop :=
  if n = 0#64 then rows = Dg.zero ∧ changes = 0#64 else
    ∃ r, Child mem sponge 26 0#64 n ([dict, segs] ++ Dg.zero.words ++ [0#64]) r ∧
      rows = recAt mem (mem r).1 ∧ changes = (mem r).2

structure PairTape (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (base off cells : Word) (calls : Dg) : Prop where
  positive : 0 < cells.toNat
  walk : ∃ r, Child mem sponge 38 (base + off) (base + off + (cells - 1#64)) [] r
  hash : ∃ r, Child mem sponge 7 0#64 cells
      [off, SbpfChiplets.domSbpfCalls, 0#64, 0#64, 0#64, base] r ∧
    Q (recAt mem (base + r)) ⟨cells, SbpfChiplets.domSbpfCalls, 0#64, 0#64⟩ ∧
    calls = H (recAt mem (base + r)) ⟨cells, SbpfChiplets.domSbpfCalls, 0#64, 0#64⟩

structure PairMachine (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (base segs len cu : Word) (image : List Word) (changes exit : Word) where
  hdr : List Word
  dict : Word
  program : Dg
  checked : HeaderOk H mem base len image hdr dict program
  ret : Word
  ran : Child mem sponge 0 23#64 9#64 [base] ret
  rows : Dg
  touched : PairRows mem sponge (hdr.getD 18 0#64) dict segs rows changes
  calls : Dg
  tape : PairTape H Q mem sponge base (hdr.getD 44 0#64) (hdr.getD 45 0#64) calls
  root : recAt mem (base + ret) = executionRootWithExitSpec H program rows calls
    (hdr.getD 39 0#64) len cu (hdr.getD 18 0#64) exit

set_option maxHeartbeats 1200000 in
private theorem pairExecute_bwp (hs : IsComp H Q sponge) (sub : ∀ r, C r → BookSem book mem sponge r)
    {base one z segs inputLen cu exit : Wire} {image : Words}
    (hb : base.id < n) (ho : one.id < n) (hz : z.id < n) (hseg : segs.id < n)
    (hl : inputLen.id < n) (hcu : cu.id < n) (hexit : exit.id < n) (bi : Below image n) (li : image.length = 18)
    (vo : V one.id = 1#64) (vz : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (executeM base one z segs inputLen cu exit image)
      (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
        ∃ m : PairMachine H Q mem sponge (V base.id) (V segs.id) (V inputLen.id) (V cu.id)
          (vs V image) (V o.1.id) (V exit.id), V o.2.id = m.hdr.getD 45 0#64) := by
  unfold executeM k
  have zero : (zeroD z).v V = Dg.zero := by simp [DW.v, zeroD, vz, Dg.zero]
  have bz : (zeroD z).Lt n := ⟨hz, hz, hz, hz⟩
  refine (header_bwp hs hb ho hz hl bi li vo vz).step ?_
  intro ⟨hdr, dict, prog⟩ m _ _ ⟨_, bh, lh, hd, hprog, header⟩
  dsimp only at bh lh hd hprog header ⊢
  have i18 := idx_lt bh (by omega) 18
  have i39 := idx_lt bh (by omega) 39
  have i44 := idx_lt bh (by omega) 44
  have i45 := idx_lt bh (by omega) 45
  have word (i : Nat) (hi : i < 62) : V (idx hdr i).id = (vs V hdr).getD i 0#64 :=
    idx_v hdr (by omega)
  bstep op vop
  bstep dec vdec
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (fun w hw => by rcases List.mem_singleton.mp hw with rfl; omega)).step ?_
  intro ret _ _ _ ⟨_, hret, run, _⟩
  have ran := child sub 0 1 _ (run rfl) rfl vz rfl
  rw [vop, vdec] at ran
  bstep ptr vptr
  bfrag readD_bwp (by wlt) with root vroot
  rw [vptr] at vroot
  bstep touched vt
  have bit : (V touched.id).getLsbD 0 = decide ((vs V hdr).getD 18 0#64 ≠ 0#64) := by
    rw [vt, maskOf_getLsbD_zero, word 18 (by decide)]
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k26 v26
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, zeroD, DW.wires] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro point _ _ _ ⟨_, hp, walk, _⟩
  refine (bwp_consReadW (p := point.toConsPtr) hp).step ?_
  intro ⟨rowPtr, cnt⟩ _ _ _ ⟨_, br, bc, pair, _⟩
  dsimp only [W.toConsPtr] at br bc pair ⊢
  refine (readD_bwp br).step ?_
  intro rows _ _ _ ⟨_, brow, vrow⟩
  refine .pure fun _ _ _ => ?_
  bstep changes vchanges
  bstep tape vtape
  bstep cellTest pos
  rw [vz, word 45 (by decide)] at pos
  rw [word 44 (by decide)] at vtape
  bstep k38 v38
  bstep span vspan
  bstep stop vstop
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
  intro endPtr _ _ _ ⟨_, _, ask, _⟩
  have asking := child sub 38 0 _ (ask rfl) rfl v38 rfl
  change Child mem sponge 38 (V tape.id) (V stop.id) [] (V endPtr.id) at asking
  rw [vstop, vspan, vo, vtape, word 45 (by decide)] at asking
  bstep dom vdom
  bstep tag vtag
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro hashed _ _ _ ⟨_, _, hash, _⟩
  have hashing := child sub 7 6 _ (hash rfl) rfl vtag rfl
  simp only [List.map_cons, List.map_nil, vz, vdom, word 44 (by decide), word 45 (by decide)] at hashing
  bstep address vaddr
  bfrag readD_bwp (by wlt) with asked vasked
  rw [vaddr] at vasked
  refine (hashD_bwp hs (by dlt) (dwLt (by wlt) (by wlt) (by wlt) (by wlt))).step ?_
  intro calls _ _ _ ⟨_, hcalls, value⟩
  obtain ⟨vcalls, q⟩ := value rfl
  have block : DW.v V ⟨idx hdr 45,dom,z,z⟩ =
      ⟨(vs V hdr).getD 45 0#64,SbpfChiplets.domSbpfCalls,0#64,0#64⟩ := by
    simp only [DW.v, vdom, vz, word 45 (by decide)]
  rw [vasked, block] at vcalls q
  refine (muxD_bwp (by wlt) (brow.mono (by omega)) (bz.mono (by omega))).step ?_
  intro selected _ _ _ ⟨_, hsel, vsell⟩
  have touch : PairRows mem sponge ((vs V hdr).getD 18 0#64) (V dict.id)
      (V segs.id) (selected.v V) (V changes.id) := by
    unfold PairRows
    rw [vsell, vchanges, zero, vz, bit]
    split
    · rename_i h
      simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, and_self]
      <;> exact ⟨rfl,rfl⟩
    · rename_i h
      have active : (true && (V touched.id).getLsbD 0) = true := by rw [Bool.true_and, bit, decide_eq_true h]
      have tr := child sub 26 7 _ (walk active) rfl v26 rfl
      simp only [List.map_append, List.map_cons, List.map_nil,
        DW.wires, zeroD, vz, word 18 (by decide)] at tr
      refine ⟨V point.id, tr, ?_, ?_⟩
      · simpa only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, (pair active).1]
          using vrow active
      · simpa only [decide_eq_true h, ↓reduceIte] using (pair active).2
  refine (bwp_executionRootWithExit hs rfl (hprog.mono (by omega)) hsel (hcalls.mono (by omega))
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) vz).step ?_
  intro expected _ _ _ ⟨_, he, ve⟩
  refine (sameD_bwp (by dlt) he).step ?_
  intro _ _ _ _ ⟨_, same⟩
  have eq := same rfl
  rw [vroot, ve, word 39 (by decide), word 18 (by decide)] at eq
  refine .pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; wlt, ⟨vs V hdr, V dict.id, prog.v V, header, V ret.id,
    ran, selected.v V, touch, calls.v V, ⟨pos, ⟨_, asking⟩, ⟨_, hashing, q, vcalls⟩⟩, eq⟩, word 45 (by decide)⟩

/-- Byte positions include the eight-byte payload domain. A short length
does not constrain the following byte, even at the end of the message. -/
structure Cursor (mem : Heap) (msg program pos nacc len dataAt next : Word) : Prop where
  index : byteAtSpec mem msg pos = program
  accounts : nacc = byteAtSpec mem msg (pos + 1#64)
  small : nacc.toNat < 128
  size : let at_ := pos + 2#64 + nacc
    let lo := byteAtSpec mem msg at_
    let hi := byteAtSpec mem msg (at_ + 1#64)
    let long := 128 ≤ lo.toNat
    (long → hi ≠ 0#64 ∧ hi.toNat < 128) ∧
      len = (if long then (lo &&& 127#64) ^^^ (hi <<< 7) else lo) ∧
      dataAt = (if long then at_ + 2#64 else at_ + 1#64)
  stop : next = dataAt + len

structure Invocation (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (p msg program pos next changes : Word) where
  message : inputMsg mem p = msg
  indices : (mem (p + 1#64)).2 = pos + 2#64
  meter : (mem p).2.toNat ≤ 200000
  nacc : Word
  len : Word
  dataAt : Word
  cursor : Cursor mem msg program pos nacc len dataAt next
  key : Dg
  image : List Word
  inputLen : Word
  layout : PairLayout mem sponge p msg (mem (p + 3#64)).2 (mem (p + 2#64)).2
    (mem (p + 1#64)).1 0#64 program nacc len dataAt key image inputLen
  machine : PairMachine H Q mem sponge (mem p).1 (mem (p + 3#64)).2 inputLen (mem p).2
    image changes 0#64
  single : machine.hdr.getD 45 0#64 = 1#64

def InvokeOk (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) : RegionPost :=
  fun p pos cs ret => Nonempty (Invocation H Q mem sponge p (cs.getD 0 0#64) (cs.getD 1 0#64)
    pos (mem ret).1 (mem ret).2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem invoke_bwp (hs : IsComp H Q sponge) (sub : ∀ r, C r → BookSem book mem sponge r) :
    RegionBWP mem sponge C 2 invoke (InvokeOk H Q mem sponge) := by
  intro V es p pos cs _ hp hpos hv
  unfold invoke arg0W arg1W carryInW atCell k
  simp only [sem_pure_bind]
  refine (bwp_cellsM_val rfl 4 (by wlt)).step ?_
  intro a _ _ _ ⟨_, ba, la, va⟩
  rw [hp] at va
  have atIx := idx_lt ba (by omega)
  have i0 := atIx 0
  have i1 := atIx 1
  have i2 := atIx 2
  have i3 := atIx 3
  have i4 := atIx 4
  have i5 := atIx 5
  have i7 := atIx 7
  have val (i : Nat) (h : i < 8) : V (idx a i).id = (heapWords mem p 4).getD i 0#64 :=
    (idx_v a (by omega)).trans (congrArg (fun l : List Word => l.getD i 0#64) va)
  have v0 : V (idx a 0).id = (mem p).1 := val 0 (by decide)
  have v1 : V (idx a 1).id = (mem p).2 := val 1 (by decide)
  have v2 := (val 2 (by decide)).trans (heapWords_getD mem p 4 1 (by decide)).1
  have v3 := (val 3 (by decide)).trans (heapWords_getD mem p 4 1 (by decide)).2
  have v4 := (val 4 (by decide)).trans (heapWords_getD mem p 4 2 (by decide)).1
  have v5 := (val 5 (by decide)).trans (heapWords_getD mem p 4 2 (by decide)).2
  have v7 := (val 7 (by decide)).trans (heapWords_getD mem p 4 3 (by decide)).2
  bstep z vz
  bstep one vo
  bstep msgTest message
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with program vprog
  bstep progTest index
  bstep at_ vat
  bstep ptrTest indices
  bstep accByte vab
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with acc vacc
  bstep maxAcc vmax
  bstep accTest placesLt
  rw [vmax] at placesLt
  bstep lenAt vlenAt
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with lo vlo
  bstep nxt vnext
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with hi vhi
  bstep minLong vmin
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro long _ _ _ ⟨_, _, _, vlong⟩
  bstep nonzero vnz
  bstep top vtop
  bstep small vsmall
  bstep both vboth
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, valid⟩
  bstep seven vmask7
  bstep low vlow
  bstep high vhigh
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro full _ _ _ ⟨_, _, _, vfull⟩
  bstep len vlen
  bstep after2 vafter2
  bstep after1 vafter1
  bstep dataAt vdata
  refine (pairLayout_bwp sub (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) vz vo).step ?_
  intro ⟨key,image,inputLen⟩ _ _ _ ⟨_,_,bi,li,bil,⟨layout⟩⟩
  dsimp only at bi li bil layout ⊢
  rw [hp,v7,v5,v2,vz] at layout
  bstep limit vlimit
  bstep cuTest cu
  rw [v1,vlimit] at cu
  refine (pairExecute_bwp hs sub (base := idx a 0) (segs := idx a 7) (cu := idx a 1) (inputLen := inputLen) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) (below_mono bi (by omega)) li vo vz).step ?_
  intro ⟨changes,cells⟩ _ _ _ ⟨_,bch,bcell,exec⟩
  dsimp only at bch bcell exec ⊢
  rw [v0,v7,v1,vz] at exec
  obtain ⟨machine,vcell⟩ := exec
  bstep tapeTest single
  rw [vcell,vo] at single
  bstep last vlast
  refine (bwp_consAllocW (by wlt) (by wlt)).step ?_
  intro ret _ _ _ ⟨_,_,alloc,_⟩
  have result := alloc rfl
  rw [vlast] at result
  rw [v4] at message
  rw [v3,vat,hpos] at indices
  rw [vprog,hpos] at index
  rw [vab,hpos] at vacc
  rw [vat,hpos] at vlenAt
  rw [vlenAt] at vlo
  rw [vnext,vlenAt] at vhi
  simp only [vlong,vmin,vlo,vboth,BitVec.getLsbD_and,vnz,vsmall,vtop,vhi,
    maskOf_getLsbD_zero,Bool.and_eq_true,decide_eq_true_eq] at valid
  simp only [vlong,vmin,vfull,vlow,vhigh,vmask7,vlo,vhi,maskOf_getLsbD_zero,
    decide_eq_true_eq] at vlen
  simp only [vlong,vmin,vlo,vafter2,vafter1,vlenAt,maskOf_getLsbD_zero,decide_eq_true_eq] at vdata
  refine .pure fun _ _ _ => ?_
  dsimp only [InvokeOk,W.fromConsPtr]
  rw [result,← hv 0 (by decide),← hv 1 (by decide)]
  exact ⟨⟨message,indices,Nat.le_of_lt_succ cu,_,_,_,⟨index,vacc,placesLt,⟨valid,vlen,vdata⟩,rfl⟩,
    _,_,_,layout,machine,single⟩⟩

#assert_std_axioms invoke_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

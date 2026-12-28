-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairCells
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction

/-! Header and carry checks for region 47 of the isolated pair book. Offsets 1–8 and 10 stay fixed.
Offset 9 and each data cell trace two physical transitions. Only offset
zero can differ between the returned buffer and the next serialization. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def fixed : List Nat := [1,2,3,4,5,6,7,8,10]

def Stable (mem : Heap) (a b net : Word) (j : Nat) : Prop :=
  let u := w64 j
  linkedCell mem a b net u ∧ (mem (a+u)).1 = (mem (a+u)).2 ∧ (mem (a+u)).1 = (mem (b+u)).2

def field (mem : Heap) (a : Word) (j : Nat) := (mem (a + w64 j)).1

def keyOf (mem : Heap) (a : Word) := headDgOf ([1,2,3,4].map (field mem a))
def ownerOf (mem : Heap) (a : Word) := headDgOf ([5,6,7,8].map (field mem a))
def byteLen (mem : Heap) (a : Word) := field mem a 10

def stamp (flags len : Word) := flags ^^^ (len <<< 32)

def Flags (a b net : Word × Word) (len : Word) : Prop :=
  a.1 = b.1 ∧ a.1 = net.1 ∧ a.1 = net.2 ∧ a.1.toNat < 2^32 ∧
  (a.2 = a.1 ∨ a.2 = stamp a.1 len) ∧ (b.2 = a.1 ∨ b.2 = stamp a.1 len)

def record (t i : Word) := t + (i <<< 2)
def cells (mem : Heap) (t i : Word) := (mem (record t i)).1
def markAt (mem : Heap) (t i : Word) := mem (record t i + 1#64)

def writableAt (mem : Heap) (a : Word) := ((mem a).1 >>> 16).getLsbD 0
def ownAt (mem : Heap) (a program : Word) :=
  maskOf (writableAt mem a && decide (ownerOf mem a = recAt mem program))

structure HeaderChecks (mem : Heap) (a b net program : Word) : Prop where
  header : ∀ j ∈ fixed, Stable mem a b net j
  small : (byteLen mem a).toNat < 2^23
  flags : Flags (mem a) (mem b) (mem net) (byteLen mem a)
  executable : ((mem a).1 >>> 24).getLsbD 0 = decide (keyOf mem a = recAt mem program)
  lam : linkedCell mem a b net 9#64
  bound : (mem (a+9#64)).2.toNat < 2^57
  live : 0 < (mem (b+9#64)).2.toNat
  readonly : writableAt mem a = false →
    (mem (a+9#64)).1 = (mem (a+9#64)).2 ∧ (mem (a+9#64)).2 = (mem (b+9#64)).2
  debit : (ownAt mem a program).getLsbD 0 = false →
    (mem (a+9#64)).1.toNat ≤ (mem (a+9#64)).2.toNat ∧ (mem (a+9#64)).2.toNat ≤ (mem (b+9#64)).2.toNat

structure Joined (mem : Heap) (a b net program : Word) : Prop extends HeaderChecks mem a b net program where
  data : ∀ k, k < ((byteLen mem a).toNat + 7) / 8 →
    DataCell mem a b net (byteLen mem a) (ownAt mem a program) k

structure Row (mem : Heap) (ta tb tn program i : Word) : Prop where
  firstMark : markAt mem ta i = markAt mem tn i
  secondMark : markAt mem tb i = markAt mem tn i
  joined : Joined mem (cells mem ta i) (cells mem tb i) (cells mem tn i) program

def changed (mem : Heap) (p : Word) := w64 (differentCells mem p (accountWords mem p))

def advance (mem : Heap) (ta tb tn program i loss ca cb cn : Word) : List Word :=
  let a := cells mem ta i
  [ta,tb,tn,program,loss + (mem (a+9#64)).1 - (mem (a+9#64)).2,
    ca + changed mem a,cb + changed mem (cells mem tb i),cn + changed mem (cells mem tn i)]

inductive Walk (mem : Heap) : RegionPost where
  | more {i n ta tb tn program loss ca cb cn ret}
      (row : Row mem ta tb tn program i)
      (lt : (i + 1#64).toNat < n.toNat)
      (next : Walk mem (i+1#64) n (advance mem ta tb tn program i loss ca cb cn) ret) :
      Walk mem i n [ta,tb,tn,program,loss,ca,cb,cn] ret
  | last {i n ta tb tn program loss ca cb cn ret}
      (row : Row mem ta tb tn program i)
      (ge : ¬ (i + 1#64).toNat < n.toNat)
      (done_ : let cs := advance mem ta tb tn program i loss ca cb cn
        cs.getD 4 0#64 = 0#64 ∧ cs.getD 5 0#64 = 0#64 ∧ cs.getD 6 0#64 = 0#64 ∧ ret = cs.getD 7 0#64) :
      Walk mem i n [ta,tb,tn,program,loss,ca,cb,cn] ret

variable {a b net program : Word}

theorem stable_fields (h : ∀ j ∈ fixed, Stable mem a b net j) (j : Nat) (hj : j ∈ fixed) :
    let u := w64 j
    mem (a+u) = (field mem a j,field mem a j) ∧
    mem (b+u) = (field mem a j,field mem a j) ∧
    mem (net+u) = (field mem a j,field mem a j) := by
  obtain ⟨⟨first,mid,last⟩,x,y⟩ := h j hj
  exact ⟨Prod.ext rfl x.symm,Prod.ext (mid.symm.trans x.symm) y.symm,
    Prod.ext first.symm (last.symm.trans y.symm)⟩

theorem Joined.sizes (j : Joined mem a b net program) :
    cellLengths mem a = (byteLen mem a,byteLen mem a) ∧
    cellLengths mem b = (byteLen mem a,byteLen mem a) ∧
    cellLengths mem net = (byteLen mem a,byteLen mem a) :=
  stable_fields j.header 10 (by decide)

private theorem headerCounts {p len : Word} (c : Word)
    (size : cellLengths mem p = (len,len))
    (fixed_ : ∀ j ∈ fixed, (mem (p + w64 j)).1 = (mem (p + w64 j)).2) :
    addSpan mem p 11 ((len.toNat+7)/8)
      (c + change (mem p).1 (mem p).2 + change (mem (p+9#64)).1 (mem (p+9#64)).2) =
      c + changed mem p := by
  have stable (j : Nat) (hj : j ∈ fixed) : cellDiff mem p j = false := by
    simp [cellDiff,fixed_ j hj]
  have head : differentCells mem p 11 = (cellDiff mem p 0).toNat + (cellDiff mem p 9).toNat := by
    simp only [differentCells_succ, stable 1 (by decide), stable 2 (by decide), stable 3 (by decide),
      stable 4 (by decide), stable 5 (by decide), stable 6 (by decide), stable 7 (by decide),
      stable 8 (by decide), stable 10 (by decide), Bool.toNat_false, Nat.add_zero]
    rw [show differentCells mem p 0 = 0 from rfl,Nat.zero_add]
  simp only [changed,accountWords,size,Nat.max_self,differentCells_add,head,MlDsaBook.w64_add,
    cellDiff,addSpan,change,show w64 0 = 0#64 from rfl,BitVec.add_zero,BitVec.add_assoc,show w64 9 = 9#64 from rfl]

def startCounts (mem : Heap) (a b : Word) (ca cb cn : Word) : Dg :=
  let x := mem (a+9#64)
  let y := mem (b+9#64)
  ⟨ca + change (mem a).1 (mem a).2 + change x.1 x.2,
   cb + change (mem a).1 (mem b).2 + change x.2 y.2,cn + change x.1 y.2,0#64⟩

theorem Joined.counts (j : Joined mem a b net program) (ca cb cn : Word) :
    let s := startCounts mem a b ca cb cn
    countSpan mem a b net 11 (((byteLen mem a).toNat + 7)/8) s.a s.b s.c =
      ⟨ca + changed mem a,cb + changed mem b,cn + changed mem net,0#64⟩ := by
  obtain ⟨sa,sb,sn⟩ := j.sizes
  obtain ⟨f,g,h,_⟩ := j.flags
  obtain ⟨old,mid,last⟩ := j.lam
  refine Dg.ext (headerCounts ca sa (fun i hi => (j.header i hi).2.1)) ?_ ?_ rfl
  · dsimp only [countSpan,startCounts]
    rw [f, mid]
    exact headerCounts cb sb fun i hi => by rw [(stable_fields j.header i hi).2.1]
  · have zero : change (mem net).1 (mem net).2 = 0#64 := by
      rw [← g,← h]; simp [change,w64]
    dsimp only [countSpan,startCounts]
    rw [old,last,← headerCounts cn sn (fun i hi => by rw [(stable_fields j.header i hi).2.2]),
      zero,BitVec.add_zero]

theorem fixed_bwp {a b net f : Wire}
    (ha : a.id < n) (hb : b.id < n) (hn : net.id < n) (hf : f.id < n) :
    SemBWP mem sponge C V g true n es
      (forIn fixed ([f] : Words) fun j acc => do
        let (x,y,u) ← triple a b net (← k j)
        sameL [x,x] [y,u]
        pure (ForInStep.yield (acc ++ [x])))
      (fun ws m _ => n ≤ m ∧ Below ws m ∧
        vs V ws = V f.id :: fixed.map (field mem (V a.id)) ∧
        ∀ j ∈ fixed, Stable mem (V a.id) (V b.id) (V net.id) j) := by
  let I := fun (pre : List Nat) (ws : Words) (m : Nat) =>
    n ≤ m ∧ Below ws m ∧ vs V ws = V f.id :: pre.map (field mem (V a.id)) ∧
      ∀ j ∈ pre, Stable mem (V a.id) (V b.id) (V net.id) j
  refine (KvLeg.bwp_forIn_list fixed _ I [] [f]
    ⟨Nat.le_refl _,.cons hf .nil,rfl,by simp⟩ ?_).weaken ?_
  · intro pre j post acc m s _ ⟨le,bd,eq,done_⟩
    unfold k
    bstep off eoff
    refine (triple_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
    intro ⟨x,y,u⟩ _ _ _ ⟨_,bx,by',bu,vx,vy,vu,link⟩
    dsimp only at bx by' bu vx vy vu link ⊢
    refine (bwp_sameL_eq (xs := [x,x]) (ys := [y,u]) rfl
      (.cons (by wlt) (.cons (by wlt) .nil)) (.cons (by wlt) (.cons (by wlt) .nil)) rfl).step ?_
    intro _ _ _ _ ⟨_,same⟩
    rw [eoff] at vx vy vu link
    refine .pure fun _ _ _ => ⟨by omega,by omega,belowJoin (bd.mono (by omega)) (.cons (by omega) .nil),?_,?_⟩
    · change vs V (acc ++ [x]) = _
      rw [show vs V (acc ++ [x]) = vs V acc ++ [V x.id] from List.map_append,eq,vx,List.map_append]
      rfl
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact done_ i hi
      rw [List.mem_singleton.mp hi]
      simp only [vs,List.map_cons,List.map_nil,List.cons.injEq,and_true,vx,vy,vu] at same
      exact ⟨link,same⟩
  · intro _ _ _ _ h
    exact h.2

private theorem dataResult {len ca cb cn own : Word} {out : Dg}
    (small : len.toNat < 2^23)
    (read : len ≠ 0#64 → ∃ r, DataOk mem 0#64 len [a,b,net,own,ca,cb,cn] r ∧ out = recAt mem r)
    (skip : len = 0#64 → out = ⟨ca,cb,cn,0#64⟩) :
    (∀ k, k < (len.toNat+7)/8 → DataCell mem a b net len own k) ∧
    out = countSpan mem a b net 11 ((len.toNat+7)/8) ca cb cn := by
  by_cases eq : len = 0#64
  · rw [skip eq,eq]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _),by
      simp [countSpan,addSpan,differentCells,w64]⟩
  obtain ⟨r,h,er⟩ := read eq
  have pos : 0 < len.toNat := Nat.pos_of_ne_zero fun e => eq (BitVec.eq_of_toNat_eq e)
  obtain ⟨ok,cnt⟩ := h small pos
  exact ⟨fun k hk => ok k (Nat.zero_le _) hk,er.trans cnt⟩

private theorem region_id (r ar : Nat) (nm : String) (body : SemM Wire) :
    (SemM.regionC r nm 1 ar body).regionId = r := by
  rw [(semRegionC_no_slots r nm 1 ar body).1]

private theorem fromSet {α : Type} {y : α} {l : List α} {n : Nat} {x : α}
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

private theorem tableSources (xs : List SemSrc) (d p a b c e : SemSrc)
    (lo : ∀ x ∈ xs, x.regionId < 47)
    (hd : d.regionId = 25) (hp : p.regionId = 32) (ha : a.regionId = 45) (hb : b.regionId = 46)
    (s : SemSrc) (hs : s ∈ ((xs.set 25 d).set 32 p) ++ [a,b,c,e]) :
    s.regionId < 47 ∨ s = c ∨ s = e := by
  rcases List.mem_append.mp hs with h | h
  · left
    rcases fromSet h with h | rfl
    · rcases fromSet h with h | rfl
      · exact lo s h
      · omega
    · omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | last
    · left; omega
    · left; omega
    · exact .inr last

private theorem oldIds (s : SemSrc) (hs : s ∈ sbpfEvidenceBook.srcs) : s.regionId < 47 := by
  simp only [sbpfEvidenceBook,List.mem_append] at hs
  rcases hs with h | h
  · exact Nat.lt_trans (relocate_mem_regionId_lt _ h) (by decide)
  · exact Nat.lt_of_le_of_lt (outerSrcs_meta s h).2.1 (by decide)

/-- Use the actual table with its two replacements and four appended regions.
Identify the two new account regions without evaluating any instruction body. -/
private theorem sources (s : SemSrc) (hs : s ∈ book.srcs) :
    s.regionId < 47 ∨ s = SemM.regionC 47 "join_accounts" 1 8 joinAccounts ∨
      s = SemM.regionC 48 "join_data" 1 7 dataWords :=
  tableSources sbpfEvidenceBook.srcs _ _ _ _ (SemM.regionC 47 "join_accounts" 1 8 joinAccounts)
    (SemM.regionC 48 "join_data" 1 7 dataWords) oldIds (region_id 25 4 "dispatch" dispatch)
    (region_id 32 2 "position" positionForMessage) (region_id 45 4 "run_pair" runPair)
    (region_id 46 2 "invoke" invoke) s hs

/-- Induction on actual child calls for a uniquely identified region of a book. -/
theorem provides {bk : SemBook} {rid nc : Nat} {name : String} {prog : SemM Wire} {P : RegionPost}
    (unique : ∀ s ∈ bk.srcs, w64 s.regionId = w64 rid → s = SemM.regionC rid name 1 nc prog)
    (body : ∀ {Sub : SRec → Prop}, (∀ c, Sub c → BookSem bk mem sponge c) →
      Provides Sub rid nc P → RegionBWP mem sponge Sub nc prog P) :
    Provides (BookSem bk mem sponge) rid nc P := by
  intro r der
  induction der with
  | mk r calls run sub ih =>
    intro ok idEq arity
    obtain ⟨s,hs,hr,_,rs,ret,_,st,log,rep⟩ := run
    have eq := unique s hs (hr.trans idEq)
    subst s
    have env : ∀ qr ∈ (evalSrc (SemM.regionC rid name 1 nc prog)
        r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (fun c => c ∈ calls) qr := by
      intro qr hqr
      refine ⟨rep qr hqr, fun c hc => ?_⟩
      rw [← log]
      exact List.mem_filterMap.mpr ⟨qr,hqr,hc⟩
    rw [← ret]
    exact (SemM.evalSrcC_wp rid name 1 nc prog r.arg0 r.arg1 r.fuelIn r.carry arity rs
      (fun v l => (∀ qr ∈ l, EnvLogOk mem sponge (fun c => c ∈ calls) qr) →
        P r.arg0 r.arg1 r.carry v)
      (fun V es h0 h1 hvc _ => ⟨fun len lt bit ag status logOk =>
        (body (Sub := fun c => c ∈ calls) sub ih (es := es) arity h0 h1 hvc).hold
          len lt bit ag status logOk⟩)
      (st.trans ok)).2 env

private theorem distinctIds {s a b : SemSrc} (aId : a.regionId = 47) (bId : b.regionId = 48)
    (cases_ : s.regionId < 47 ∨ s = a ∨ s = b) :
    (w64 s.regionId = w64 47 → s = a) ∧ (w64 s.regionId = w64 48 → s = b) := by
  constructor <;> intro eq <;> have hh := congrArg BitVec.toNat eq <;>
    simp only [w64,BitVec.toNat_ofNat] at hh <;> rcases cases_ with low | rfl | rfl <;>
      first | rfl | omega

theorem pairIds (s : SemSrc) (hs : s ∈ book.srcs) :
    (w64 s.regionId = w64 47 → s = SemM.regionC 47 "join_accounts" 1 8 joinAccounts) ∧
    (w64 s.regionId = w64 48 → s = SemM.regionC 48 "join_data" 1 7 dataWords) :=
  distinctIds (region_id 47 8 "join_accounts" joinAccounts) (region_id 48 7 "join_data" dataWords)
    (sources s hs)

theorem data_provides : Provides (BookSem book mem sponge) 48 7 (DataOk mem) :=
  provides (name := "join_data") (prog := dataWords)
    (fun s hs => (pairIds s hs).2) (fun _ ih => dataWords_bwp ih)

/-- A single comparison in region 47. The raw counters at entry to
region 48 include the two physical flag writes and the lamport changes.
The zero-length arm has no child. -/
def ReadData (mem : Heap) (sponge : SpongeRel) (a b net program ca cb cn : Word) (out : Dg) : Prop :=
  let s := startCounts mem a b ca cb cn
  let len := byteLen mem a
  if len = 0#64 then out = s
  else ∃ fi fo r, BookSem book mem sponge
    ⟨48#64,0#64,len,fi,r,fo,0#64,[a,b,net,ownAt mem a program,s.a,s.b,s.c]⟩ ∧ out = recAt mem r

theorem ReadData.check {ca cb cn : Word} {out : Dg}
    (rd : ReadData mem sponge a b net program ca cb cn out)
    (h : HeaderChecks mem a b net program) :
    Joined mem a b net program ∧
    out = ⟨ca + changed mem a,cb + changed mem b,cn + changed mem net,0#64⟩ := by
  let s := startCounts mem a b ca cb cn
  unfold ReadData at rd
  dsimp only at rd
  obtain ⟨valid,counts⟩ := dataResult (a := a) (b := b) (net := net)
    (own := ownAt mem a program) (ca := s.a) (cb := s.b) (cn := s.c)
    (mem := mem) (len := byteLen mem a) (out := out) h.small (by
      intro nz
      rw [if_neg nz] at rd
      obtain ⟨fi,fo,r,call,eq⟩ := rd
      exact ⟨r,data_provides _ call rfl rfl rfl,eq⟩)
    (by intro eq; rw [if_pos eq] at rd; exact rd)
  have j : Joined mem a b net program := ⟨h,valid⟩
  exact ⟨j,counts.trans (j.counts ca cb cn)⟩

/-- Checks performed by each region-47 lane. The last lane checks
the final accumulator values. For each nonempty
account the child has to execute in the *pair* book at this exact carry. -/
inductive Checked (mem : Heap) (sponge : SpongeRel) : RegionPost where
  | step {i n ta tb tn program loss ca cb cn ret} {out : Dg}
      (first : markAt mem ta i = markAt mem tn i)
      (second : markAt mem tb i = markAt mem tn i)
      (head : HeaderChecks mem (cells mem ta i) (cells mem tb i) (cells mem tn i) program)
      (data : ReadData mem sponge (cells mem ta i) (cells mem tb i) (cells mem tn i) program ca cb cn out)
      (stop : let lam := mem (cells mem ta i + 9#64)
        ¬ (i+1#64).toNat < n.toNat →
        loss + lam.1 - lam.2 = 0#64 ∧ out.a = 0#64 ∧ out.b = 0#64 ∧ ret = out.c)
      (next : (i+1#64).toNat < n.toNat →
        Checked mem sponge (i+1#64) n [ta,tb,tn,program,
          loss + (mem (cells mem ta i + 9#64)).1 - (mem (cells mem ta i + 9#64)).2,
          out.a,out.b,out.c] ret) :
      Checked mem sponge i n [ta,tb,tn,program,loss,ca,cb,cn] ret

theorem Checked.walk {i n cs ret} (c : Checked mem sponge i n cs ret) : Walk mem i n cs ret := by
  induction c with
  | @step i n ta tb tn program loss ca cb cn ret out first second head data stop _ ih =>
    obtain ⟨joined,eq⟩ := data.check head
    have row : Row mem ta tb tn program i := ⟨first,second,joined⟩
    subst out
    by_cases more : (i+1#64).toNat < n.toNat
    · exact .more row more (ih more)
    · exact .last row more (stop more)

#assert_std_axioms provides pairIds data_provides fixed_bwp Joined.counts ReadData.check Checked.walk

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

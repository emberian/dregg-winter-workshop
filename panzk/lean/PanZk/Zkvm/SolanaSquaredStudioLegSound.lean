-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredStudioLeg
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Zkvm.TransparentMachineIs
import PanZk.Zkvm.MlDsaBook.Rules
import PanZk.Zkvm.SolanaSquaredKvLegBwp

/-! The child of a bound Studio leg. The proof below concerns the
actual receiveM call and its returned statement. The account supplies
the request and descriptor name. The registered circuit and layout
determine how many statement words the machine must return. -/
namespace PanZk.Zkvm.SolanaSquared.Studio

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (IsMachine describes nameOf readBy Child IsProof statedWords)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound
set_option autoImplicit false

def OutputField.Lt (n : Nat) : OutputField → Prop
  | .byte x _ => ∀ w, x = some w → w.id < n
  | .whole x => x.id < n

def OutputField.value (V : Nat → Word) : OutputField → Word
  | .byte x s => ((x.map fun w => V w.id).getD 0#64 >>> s.toNat) &&& 255#64
  | .whole x => V x.id

theorem OutputField.mono {f : OutputField} {n m : Nat} (h : f.Lt n) (le : n ≤ m) : f.Lt m := by
  cases f with
  | whole x => exact Nat.lt_of_lt_of_le h le
  | byte _ _ => exact fun w e => Nat.lt_of_lt_of_le (h w e) le

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem field_bwp {z m : W .u64} (hz : z.id < n) (hm : m.id < n)
    (ez : V z.id = 0#64) (em : V m.id = 255#64) {f : OutputField} (hf : f.Lt n) :
    SemBWP mem sponge C V g true n es (f.readM z m)
      (fun w l _ => w.id < l ∧ V w.id = f.value V) := by
  cases f with
  | whole x => exact .pure fun _ _ _ => ⟨hf, rfl⟩
  | byte x s =>
    have hx : (x.getD z).id < n := by
      cases x with
      | some a => exact hf a rfl
      | none => exact hz
    have ex : V (x.getD z).id = (x.map fun w => V w.id).getD 0#64 := by
      cases x <;> simp [ez]
    unfold OutputField.readM
    refine SemBWP.step (SemBWP.of_semWP (wp_shrW (s := s) hx)) ?_
    intro a _ _ _ ⟨_,ha,_,ea⟩
    refine (SemBWP.of_semWP (wp_andW (b := m) ha (by omega))).weaken ?_
    intro w _ _ _ ⟨_,hw,_,ew⟩
    exact ⟨hw, by rw [ew, ea, ex, em]; rfl⟩

def Agrees (s : Nat → Word) (V : Nat → Word) (i : Nat) (fs : List OutputField) : Prop :=
  ∀ j f, fs[j]? = some f → s (i+j) = f.value V

theorem compareM_bwp {out z m : W .u64} (ho : out.id < n) (hz : z.id < n) (hm : m.id < n)
    (ez : V z.id = 0#64) (em : V m.id = 255#64) (i : Nat) (fs : List OutputField)
    (hf : ∀ f ∈ fs, f.Lt n) :
    SemBWP mem sponge C V g true n es (compareM out z m i fs)
      (fun _ _ _ => Agrees (heapStream mem (V out.id)) V i fs) := by
  induction fs generalizing i n es with
  | nil => exact .pure fun _ _ _ => by simp [Agrees]
  | cons x xs ih =>
    unfold compareM
    refine SemBWP.step (field_bwp (f := x) hz hm ez em (hf x List.mem_cons_self)) ?_
    intro y _ _ _ ⟨hy,ey⟩
    refine SemBWP.step (wordM_bwp (p := out) (by omega) i) ?_
    intro w _ _ _ ⟨_,hw,ew⟩
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (a := y) (by omega) hw)) ?_
    intro _ _ _ _ ⟨_,_,eq⟩
    refine (ih (by omega) (by omega) (by omega) (i+1) (fun f h => OutputField.mono
      (hf f (List.mem_cons_of_mem x h)) (by omega))).weaken ?_
    intro _ _ _ _ tail j f h
    cases j with
    | zero =>
      have hx : x = f := by simpa using h
      subst f
      exact ew.symm.trans ((eq rfl).symm.trans ey)
    | succ j =>
      rw [show i + (j+1) = i+1+j by omega]
      exact tail j f (by simpa using h)

def Received (C : SRec → Prop) (mem : Heap) (base : Word) (shape : Dg)
    (V : Nat → Word) (r : Request) : Prop :=
  Closing.Checked C mem base shape ∧ Agrees (Closing.outOf mem base) V nameWords r.fields

/-- One verifier call, the four descriptor words, every public byte and
the entire context, all at the very same returned pointer. -/
theorem receiveM_bwp {base : W .u64} {shape : DW} {r : Request}
    (hb : base.id < n) (hs : shape.Lt n) (hr : ∀ f ∈ r.fields, f.Lt n) :
    SemBWP mem sponge C V g true n es (receiveM base shape r)
      (fun _ _ _ => Received C mem (V base.id) (shape.v V) V r) := by
  unfold receiveM
  refine SemBWP.step (childM_bwp hb) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  have stream : heapStream mem (V o.id) = Closing.outOf mem (V base.id) := by rw [ho]; rfl
  bfrag fourM_bwp (by omega) 0 0 with name e
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_constW 0#64)) ?_
  intro z _ _ _ ⟨_,_,_,ez⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_constW 255#64)) ?_
  intro m _ _ _ ⟨_,hm,_,em⟩
  refine (compareM_bwp (out := o) (z := z) (by omega) (by omega) hm ez em nameWords r.fields
    (fun f hf => OutputField.mono (hr f hf) (by omega))).weaken ?_
  intro _ _ _ _ agree
  rw [stream] at agree e
  exact ⟨⟨ev,lt,call,((h rfl).trans e).symm⟩, agree⟩

/-- With the registered shape and arity, verification is of the request's
own words. The other outcome gives the pair of descriptor hashes from
the shared machine theorem. -/
theorem received_hiding {b : SemBook} {dom : UInt8} {base : Word} {shape : Dg} {r : Request}
    (machine : IsMachine b)
    (received : Received (BookSem b mem (realSponge 12 dom)) mem base shape V r)
    (D : List Word) (child : Child) (desc : describes D child = true)
    (pin : shape = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : PanZk.Zkvm.TransparentHiding.Circuit) (p : Dsig.Spine.BinPcsShape)
    (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (size : child.stated.length = r.fields.length) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p
        (r.fields.map fun f => (f.value V).toNat) S := by
  obtain ⟨h, ha⟩ := received
  rcases called_proof machine h.even h.low h.call (h.name.trans pin) child desc with err | ⟨S,hp,hout⟩
  · exact .inl err
  have heq : statedWords child S = r.fields.map fun f => (f.value V).toNat := by
    unfold statedWords
    apply List.ext_getElem (by simp [size])
    intro i hi hj
    have hl : i < child.stated.length := by simpa using hi
    have hr : i < r.fields.length := by simpa using hj
    rw [List.getElem_map, List.getElem_map, ← hout i _ (List.getElem?_eq_getElem hl)]
    exact congrArg BitVec.toNat (ha i _ (List.getElem?_eq_getElem hr))
  exact .inr ⟨S,hp,heq ▸ hiding_isProof_verified c p child hc hwf hsh S hp⟩

#assert_std_axioms receiveM_bwp received_hiding

open PanZk.Zkvm.MlDsaBook (vs bwp_sameL)
open PanZk.Zkvm.ProofFission.Book (Below)

/-- The guard in climbM checks both lengths before using sameL. At that
length its prefix check compares the entire two seven-word digests. -/
theorem root_eq_bwp {a b : List (W .u64)} (ha : Below a n) (hb : Below b n)
    (la : a.length = 7) (lb : b.length = 7) :
    SemBWP mem sponge C V g true n es (MlDsaBook.sameL a b)
      (fun _ _ _ => vs V a = vs V b) := by
  refine (bwp_sameL rfl a b ha hb).weaken ?_
  intro _ _ _ _ ⟨_,eq⟩
  apply List.ext_getElem (by simp [vs, la, lb])
  intro i hi hj
  have h := eq i (by simpa [vs] using hi) (by simpa [vs] using hj)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using h

/-- An actual successful region 10 call. The old and new paths have
the same cell address and index. Their carried values have the complete
two digests in positions 0..6 and 8..14. -/
def ClimbCall (C : SRec → Prop) (p i : Word) (leaf root : List Word) : Prop :=
  ∃ f r f', C ⟨10#64,p,10#64,f,r,f',0#64,leaf ++ [i] ++ root⟩

theorem pairedCallsM_bwp {a b pre post : List (W .u64)} {i : W .u64} (p : Word)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n) :
    SemBWP mem sponge C V g true n es (pairedCallsM p i a b pre post)
      (fun result _ _ => result = post ∧
        ClimbCall C p (V i.id) (vs V a) (vs V pre) ∧
        ClimbCall C p (V i.id) (vs V b) (vs V post)) := by
  unfold pairedCallsM
  refine SemBWP.step (SemBWP.of_semWP (wp_constW p)) ?_
  intro ptr _ _ _ ⟨_,hp,_,ep⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_constW 10#64)) ?_
  intro ten _ beforeCall _ ⟨_,ht,_,et⟩
  refine (bwp_callW (a0 := ptr) (carry := a ++ [i] ++ pre) ht (by omega) ht
    (fun w h => Nat.lt_of_lt_of_le (ha w h) (by omega))).step ?_
  intro r _ e _ ⟨_,_,c1,_⟩
  refine (bwp_callW (callee := ten) (a0 := ptr) (a1 := ten) (carry := b ++ [i] ++ post)
    (by omega) (by omega) (by omega) (fun w h => Nat.lt_of_lt_of_le (hb w h) (by omega))).step ?_
  intro r' _ e' _ ⟨_,_,c2,_⟩
  refine .pure fun _ _ _ => ⟨rfl, ⟨beforeCall.fuel, V r.id, e.fuel, ?_⟩, ⟨e.fuel, V r'.id, e'.fuel, ?_⟩⟩
  · simpa [vs, ep, et] using c1 rfl
  · simpa [vs, ep, et] using c2 rfl

/-- Composition with the region contract. Its path is a function of the
read-only heap and address, so the two accepting calls cannot choose
different openings or invent a shorter path for one side. -/
theorem pairedCallsM_write {a b pre post : List (W .u64)} {i : W .u64} (p : Word)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n)
    (up : Nat → List Word → List Word → List Word)
    (siblings : Heap → Word → List (List Word))
    (climb : ∀ x y, ClimbCall C p (V i.id) x y →
      Paired.accepts up 10 (V i.id).toNat x (siblings mem p) y) :
    SemBWP mem sponge C V g true n es (pairedCallsM p i a b pre post)
      (fun result _ _ => result = post ∧ (siblings mem p).length = 20 ∧
        Paired.both up (V i.id).toNat (vs V a) (vs V b) (siblings mem p) =
          (vs V pre, vs V post)) := by
  refine (pairedCallsM_bwp p ha hb).weaken ?_
  intro _ _ _ _ ⟨r,c1,c2⟩
  exact ⟨r, (Paired.same_write up 10 _ _ _ _ _ _).mp ⟨climb _ _ c1, climb _ _ c2⟩⟩

#assert_std_axioms root_eq_bwp pairedCallsM_bwp pairedCallsM_write

open PanZk.Zkvm.TransparentMachine (ids machineBook has_of)
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp regionC_id)
open PanZk.Zkvm.MlDsaBook (carried wd bwp_cellsW getD_vs)
set_option maxHeartbeats 450000
set_option Elab.async false
attribute [local irreducible] SP.regionC SemM.regionC boundEntry

theorem bound_ids (mint : Bool) :
    (boundBook mint).srcs.map (·.regionId) = List.range (if mint then 11 else 10) := by
  cases mint
  · change (machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry false)]).map (·.regionId) = List.range 10
    rw [List.map_append, ids]
    simp only [List.map_cons, List.map_nil, regionC_id]
    rfl
  · change (machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry true)] ++ [SemM.regionC 10 "studio_climb" 1 15 climbM]).map (·.regionId) = List.range 11
    rw [List.map_append, List.map_append, ids]
    simp only [List.map_cons, List.map_nil, regionC_id]
    rfl

private theorem machine_length : machineBook.srcs.length = 9 := by
  have h := congrArg List.length ids
  simpa using h

private theorem bound_dispatch (mint : Bool) (k : Nat) (h : k < 9) :
    (boundBook mint).srcs[k]? = machineBook.srcs[k]? := by
  have lt : k < machineBook.srcs.length := by rw [machine_length]; exact h
  unfold boundBook
  dsimp only
  rw [List.append_assoc, List.getElem?_append_left lt]

theorem bound_machine (mint : Bool) : IsMachine (boundBook mint) := by
  have key := has_of (boundBook mint) (if mint then 11 else 10) (by cases mint <;> decide) (bound_ids mint)
  exact ⟨key 0 _ (bound_dispatch mint 0 (by decide)), key 1 _ (bound_dispatch mint 1 (by decide)), key 2 _ (bound_dispatch mint 2 (by decide)), key 3 _ (bound_dispatch mint 3 (by decide)), key 4 _ (bound_dispatch mint 4 (by decide)),
    key 5 _ (bound_dispatch mint 5 (by decide)), key 6 _ (bound_dispatch mint 6 (by decide)), key 7 _ (bound_dispatch mint 7 (by decide)), key 8 _ (bound_dispatch mint 8 (by decide))⟩

#assert_std_axioms bound_ids bound_machine

private theorem liftBelow {a : List (W .u64)} {m : Nat} (ha : Below a n) (hn : n ≤ m) :
    Below a m := fun w h => Nat.lt_of_lt_of_le (ha w h) hn

private theorem chooseM_bwp {r : W .mask} (hr : r.id < n) (flip : Bool)
    {s x : List (W .u64)} (hs : Below s n) (hx : Below x n) (len : s.length = x.length) :
    SemBWP mem sponge C V g true n es (chooseM r flip s x)
      (fun o m _ => n ≤ m ∧ Below o m ∧ o.length = x.length ∧
        vs V o = if (V r.id).getLsbD 0 = flip then vs V x else vs V s) := by
  induction s generalizing x n es with
  | nil =>
    cases x with
    | nil => exact .pure fun _ _ _ => ⟨(Nat.le_refl _), hs, rfl, by simp⟩
    | cons => simp at len
  | cons s ss ih =>
    cases x with
    | nil => simp at len
    | cons x xs =>
      have hs' := hs s List.mem_cons_self
      have hx' := hx x List.mem_cons_self
      have hsel : SemBWP mem sponge C V g true n es
          (if flip then muxW r x s else muxW r s x)
          (fun y m _ => n < m ∧ y.id < m ∧
            V y.id = if (V r.id).getLsbD 0 = flip then V x.id else V s.id) := by
        cases flip
        · refine (SemBWP.of_semWP (wp_muxW hr hs' hx')).weaken ?_
          intro y _ _ _ ⟨h,hy,_,ey⟩
          exact ⟨h,hy, by rw [ey]; cases (V r.id).getLsbD 0 <;> rfl⟩
        · refine (SemBWP.of_semWP (wp_muxW hr hx' hs')).weaken ?_
          intro y _ _ _ ⟨h,hy,_,ey⟩
          exact ⟨h,hy,ey⟩
      unfold chooseM
      refine hsel.step ?_
      intro y m _ _ ⟨h,hy,ey⟩
      refine (ih (x := xs) (by omega)
        (fun w hw => Nat.lt_trans (hs w (List.mem_cons_of_mem _ hw)) h)
        (fun w hw => Nat.lt_trans (hx w (List.mem_cons_of_mem _ hw)) h)
        (by simpa using len)).step ?_
      intro ys _ _ _ ⟨l,b,sz,e⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [sz], ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with t | t
        · subst w; omega
        · exact b w t
      · simp only [vs, List.map_cons] at e ⊢
        rw [ey,e]
        split <;> rfl

abbrev NodeHash := List Word → List Word → List Word

/-- The remaining compression premise concerns a single fixed two-input
digest, independent of the path, program counter and tree depth. -/
def Compresses (sponge : SpongeRel) (hash : NodeHash) : Prop :=
  ∀ {mem : Heap} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {a b : List (W .u64)}, Below a n → Below b n → a.length = 7 → b.length = 7 →
    SemBWP mem sponge C V g true n es (branchM a b) (fun o m _ =>
      n ≤ m ∧ Below o m ∧ o.length = 7 ∧ vs V o = hash (vs V a) (vs V b))

def ascend (hash : NodeHash) (i : Nat) (x s : List Word) :=
  if (BitVec.ofNat 64 i).getLsbD 0 then hash s x else hash x s

private theorem riseM_bwp {hash : NodeHash} (hc : Compresses sponge hash)
    {z i : W .u64} {x s : List (W .u64)} (hz : z.id < n) (hi : i.id < n)
    (ez : V z.id = 0#64) (hx : Below x n) (hs : Below s n) (lx : x.length = 7)
    (ls : s.length = 7) :
    SemBWP mem sponge C V g true n es (riseM z i x s) (fun out m _ =>
      n ≤ m ∧ Below out.1 m ∧ out.1.length = 7 ∧ out.2.id < m ∧
      ((vs V s).getD 6 0#64 >>> 16) = 0#64 ∧
      vs V out.1 = ascend hash (V i.id).toNat (vs V x) (vs V s) ∧
      V out.2.id = V i.id >>> 1) := by
  have hs6 := hs (s.getD 6 z) (by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 6 < s.length by omega),
      Option.getD_some]
    exact List.getElem_mem _)
  unfold riseM
  mstep high eh
  mstep _guard eg
  mstep r er
  refine (chooseM_bwp (r := r) (by omega) false (liftBelow hs (by omega))
    (liftBelow hx (by omega)) (by omega)).step ?_
  intro a _ _ _ ⟨_,ha,la,ea⟩
  refine (chooseM_bwp (r := r) (by omega) true (liftBelow hs (by omega))
    (liftBelow hx (by omega)) (by omega)).step ?_
  intro b _ _ _ ⟨_,hb,lb,eb⟩
  refine (hc (liftBelow ha (by omega)) hb (by omega) (by omega)).step ?_
  intro out _ _ _ ⟨_,ho,lo,eo⟩
  mstep j ej
  refine .pure fun _ _ _ => ⟨by omega, liftBelow ho (by omega), lo, by omega, ?_, ?_, ej⟩
  · rw [getD_vs s z (by omega)]
    exact eh.symm.trans (eg.trans ez)
  · dsimp only
    rw [eo, ea, eb, er]
    simp only [ascend, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases (V i.id).getLsbD 0 <;> rfl

#assert_std_axioms riseM_bwp

private theorem guardedSame_bwp {guard : Bool} {a b : List (W .u64)}
    (ha : Below a n) (hb : Below b n) (len : a.length = b.length) :
    SemBWP mem sponge C V g guard n es (MlDsaBook.sameL a b)
      (fun _ m _ => n ≤ m ∧ (guard = true → vs V a = vs V b)) := by
  induction a generalizing b n es with
  | nil =>
    cases b with
    | nil => exact .pure fun _ _ _ => ⟨(Nat.le_refl _), fun _ => rfl⟩
    | cons => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      unfold MlDsaBook.sameL
      refine (SemBWP.of_semWP (wp_requireEqW (ha x List.mem_cons_self)
        (hb y List.mem_cons_self))).step ?_
      intro _ _ _ _ ⟨l,_,h⟩
      refine (ih (b := ys) (fun w t => Nat.lt_trans (ha w (List.mem_cons_of_mem _ t)) l)
        (fun w t => Nat.lt_trans (hb w (List.mem_cons_of_mem _ t)) l)
        (by simpa using len)).weaken ?_
      intro _ _ _ _ ⟨_,ht⟩
      exact ⟨by omega, fun ok => by simp only [vs, List.map_cons] at *; rw [h ok,ht ok]⟩

def sibling (mem : Heap) (p : Word) (off : Nat) : List Word :=
  (((List.range 16).map (wd mem p)).drop off).take 7

def pathAt (mem : Heap) (p : Word) : Nat → List (List Word)
  | 0 => []
  | d+1 => sibling mem p 1 :: sibling mem p 8 :: pathAt mem (p + 7#64) d

def padded (s : List Word) := (s.getD 6 0#64 >>> 16) = 0#64

def advanced (hash : NodeHash) (mem : Heap) (p i : Word) (x : List Word) :=
  ascend hash (i >>> 1).toNat (ascend hash i.toNat x (sibling mem p 1)) (sibling mem p 8)

def ClimbStep (C : SRec → Prop) (hash : NodeHash) (mem : Heap)
    (p d i : Word) (x root : List Word) : Prop :=
  let next := advanced hash mem p i x
  padded (sibling mem p 1) ∧ padded (sibling mem p 8) ∧ next.length = 7 ∧
  (d = 1#64 → next = root) ∧
  (d ≠ 1#64 → ∃ f r f', C ⟨10#64,p + 7#64,d - 1#64,f,r,f',0#64,
    next ++ [i >>> 1 >>> 1] ++ root⟩)

private theorem dropTakeBelow {ws : List (W .u64)} (hw : Below ws n) (off : Nat) :
    Below ((ws.drop off).take 7) n :=
  fun w h => hw w (List.mem_of_mem_drop (List.mem_of_mem_take h))

private theorem carryBelow (i : Nat) (h : i ≤ 8) : Below (carried i 7) 18 := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hj
  dsimp; omega

private theorem climbBody_bwp {hash : NodeHash} (hc : Compresses sponge hash) :
    SemBWP mem sponge C V ⟨17⟩ true 18 es climbM (fun _ _ _ =>
      ClimbStep C hash mem (V 0) (V 1) (V 9) (vs V (carried 0 7)) (vs V (carried 8 7))) := by
  unfold climbM
  mstep p ep
  mstep left el
  mstep i ei
  refine (bwp_cellsW (p := p) (n := 18) (by omega) 8 0 (by omega)).step ?_
  intro ws _ _ _ ⟨_,hw,lw,ew⟩
  have wE : vs V ws = (List.range 16).map (wd mem (V 0)) := by
    apply List.ext_getElem (by simp [vs,lw])
    intro j hj _
    have hj' : j < 16 := by simpa [vs,lw] using hj
    have h := ew j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ep] at h
    simpa [hj'] using h
  have sibE (off : Nat) : vs V ((ws.drop off).take 7) = sibling mem (V 0) off := by
    unfold sibling
    rw [← wE]
    simp only [vs, List.map_take, List.map_drop]
  mstep z ez
  refine (riseM_bwp hc (z := z) (i := i) (by omega) (by omega) ez
    (liftBelow (carryBelow 0 (by decide)) (by omega)) (liftBelow (dropTakeBelow hw 1) (by omega))
    rfl (by simp [lw])).step ?_
  intro a _ _ _ ⟨_,ha,la,ia,padA,ea,idxA⟩
  refine (riseM_bwp hc (z := z) (i := a.2) (by omega) ia ez
    ha (liftBelow (dropTakeBelow hw 8) (by omega)) la (by simp [lw])).step ?_
  intro b _ _ _ ⟨_,hb,lb,ib,padB,eb,idxB⟩
  have eb' : vs V b.1 = advanced hash mem (V 0) (V 9) (vs V (carried 0 7)) := by
    rw [eb, ea, idxA, ei, sibE, sibE]; rfl
  rw [sibE] at padA padB
  mstep one eone
  mstep last elast
  have hr : (carried 8 7).length = 7 := rfl
  simp only [lb, hr, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, if_false]
  refine bwp_whenW_bind (cond := last) (body := MlDsaBook.sameL b.1 (carried 8 7)) (by omega) (fun _ _ _ _ _ => ?_)
  refine (guardedSame_bwp (liftBelow hb (by omega))
    (liftBelow (carryBelow 8 (by decide)) (by omega)) (by omega)).weaken ?_
  intro _ _ _ _ ⟨_,hsame⟩
  mstep more emore
  refine bwp_withGuard_bind (cond := more) (by omega) (fun _ _ _ _ _ => ?_)
  mstep ten eten
  mstep nextP eP
  mstep nextD eD
  refine (bwp_callNextW (callee := ten) (a0 := nextP) (a1 := nextD)
    (carry := b.1 ++ [b.2] ++ carried 8 7) (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro w hw'
    rcases List.mem_append.mp hw' with t | t
    · rcases List.mem_append.mp t with u | u
      · exact Nat.lt_of_lt_of_le (hb w u) (by omega)
      · have : w = b.2 := by simpa using u
        subst w; omega
    · exact Nat.lt_of_lt_of_le (carryBelow 8 (by decide) w t) (by omega)
  intro _ _ _ _ ⟨_,_,call,_⟩
  refine .pure fun _ _ _ => ?_
  have lastB : (V last.id).getLsbD 0 = decide (V 1 = 1#64) := by
    rw [elast, el, eone]; simp
  refine ⟨padA,padB,?_,?_,?_⟩
  · rw [← eb']; simp [vs,lb]
  · intro h
    exact eb'.symm.trans (hsame (by simp [lastB,h]))
  · intro h
    have c := call (by rw [emore, BitVec.getLsbD_not, lastB]; simp [h])
    have ei' : V b.2.id = V 9 >>> 1 >>> 1 := by rw [idxB,idxA,ei]
    rw [eten, eP, ep, eD, el, eone, List.map_append, List.map_append, List.map_cons,
      List.map_nil, ei'] at c
    rw [← eb']
    exact ⟨_,_,_,c⟩

#assert_std_axioms climbBody_bwp

private theorem getCarry (cs : List Word) (hv : ∀ j < 15, V (2+j) = cs.getD j 0#64)
    {x root : List Word} {i : Word} (lx : x.length = 7) (lr : root.length = 7)
    (eq : cs = x ++ [i] ++ root) :
    vs V (carried 0 7) = x ∧ V 9 = i ∧ vs V (carried 8 7) = root := by
  subst cs
  have len : (x ++ [i]).length = 8 := by simp [lx]
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem (by simp [vs,MlDsaBook.carried,lx])
    intro j _ hj
    have hj' : j < 7 := by omega
    have ej := hv j (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.getD_some] at ej
    simpa [vs,MlDsaBook.carried,hj'] using ej
  · have e := hv 7 (by decide)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega), lx] at e
    exact e
  · apply List.ext_getElem (by simp [vs,MlDsaBook.carried,lr])
    intro j _ hj
    have hj' : j < 7 := by omega
    have ej := hv (8+j) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some] at ej
    rw [← Nat.add_assoc 2 8 j] at ej
    simpa [vs,MlDsaBook.carried,hj'] using ej

private theorem dispatch_climb :
    (boundBook true).srcs[10]? = some (SemM.regionC 10 "studio_climb" 1 15 climbM) := by
  change (machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry true)] ++
    [SemM.regionC 10 "studio_climb" 1 15 climbM])[10]? = _
  rw [List.append_assoc, List.getElem?_append_right (by rw [machine_length]; decide), machine_length]
  rfl

attribute [local irreducible] boundBook climbM

theorem climb_step {hash : NodeHash} (hc : Compresses sponge hash)
    {x root : List Word} {p d i f r f' : Word} (lx : x.length = 7) (lr : root.length = 7)
    (run : BookSem (boundBook true) mem sponge
      ⟨10#64,p,d,f,r,f',0#64,x ++ [i] ++ root⟩) :
    ClimbStep (BookSem (boundBook true) mem sponge) hash mem p d i x root := by
  cases run with
  | mk _ calls runs sub =>
    obtain ⟨src,hs,hid,len,rs,_,_,status,fil,log⟩ := runs
    have key := has_of (boundBook true) 11 (by decide) (bound_ids true) 10 _ dispatch_climb
    have eq := key.unique src hs hid
    subst src
    refine meets_of_bwp (mem := mem) (sponge := sponge)
      (K := BookSem (boundBook true) mem sponge)
      (P := fun a b cs _ => cs = x ++ [i] ++ root →
        ClimbStep (BookSem (boundBook true) mem sponge) hash mem a b i x root)
      10 "studio_climb" 1 15 climbM ?_ p d f _ rs len status ?_ rfl
    · intro a b cs _ V' es' h0 h1 hv
      refine (climbBody_bwp hc).weaken ?_
      intro _ _ _ _ step eq
      obtain ⟨hX,hI,hR⟩ := getCarry cs hv lx lr eq
      rw [h0,h1,hX,hI,hR] at step
      exact step
    · intro qr hqr
      exact ⟨log qr hqr, fun c h => sub c (by
        rw [← fil]; exact List.mem_filterMap.mpr ⟨qr,hqr,h⟩)⟩

/-- Each successful call must account for precisely two padded siblings,
including the final call. The continuation carries the computed digest,
the index shifted twice, and the original seven-word target. -/
theorem climb_sound {hash : NodeHash} (hc : Compresses sponge hash) (d : Nat)
    {x root : List Word} {p count i f r f' : Word} (lx : x.length = 7) (lr : root.length = 7)
    (depth : count.toNat = d+1)
    (run : BookSem (boundBook true) mem sponge
      ⟨10#64,p,count,f,r,f',0#64,x ++ [i] ++ root⟩) :
    (∀ s ∈ pathAt mem p (d+1), padded s) ∧
      Paired.accepts (ascend hash) (d+1) i.toNat x (pathAt mem p (d+1)) root := by
  induction d generalizing p count i f r f' x with
  | zero =>
    obtain ⟨sa,sb,_,last,_⟩ := climb_step hc lx lr run
    have he : count = 1#64 := BitVec.eq_of_toNat_eq depth
    constructor
    · simpa [pathAt] using And.intro sa sb
    · simpa only [pathAt,Paired.accepts,advanced, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.pow_one] using last he
  | succ d ih =>
    obtain ⟨sa,sb,ln,_,more⟩ := climb_step hc lx lr run
    obtain ⟨_,_,_,sub⟩ := more (by intro h; rw [h] at depth; simp at depth)
    have hd : (count - 1#64).toNat = d+1 := by
      have one : 1#64 ≤ count := by rw [BitVec.le_def,depth]; simp
      rw [BitVec.toNat_sub_of_le one,depth]
      simp
    obtain ⟨pads,ok⟩ := ih ln hd sub
    constructor
    · rw [pathAt, List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨sa,sb,pads⟩
    · rw [pathAt, Paired.accepts]
      simpa only [advanced,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.pow_one] using ok

theorem climb_call {hash : NodeHash} (hc : Compresses sponge hash)
    {x root : List Word} {p i : Word} (lx : x.length = 7) (lr : root.length = 7)
    (call : ClimbCall (BookSem (boundBook true) mem sponge) p i x root) :
    (∀ s ∈ pathAt mem p 10, padded s) ∧
      Paired.accepts (ascend hash) 10 i.toNat x (pathAt mem p 10) root := by
  obtain ⟨_,_,_,run⟩ := call
  exact climb_sound hc 9 lx lr rfl run

theorem paired_write {hash : NodeHash} (hc : Compresses sponge hash)
    {a b pre post : List (W .u64)} {i : W .u64} (p : Word)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n)
    (la : a.length = 7) (lb : b.length = 7) (ll : pre.length = 7) (lr : post.length = 7) :
    SemBWP mem sponge (BookSem (boundBook true) mem sponge) V g true n es
      (pairedCallsM p i a b pre post)
      (fun result _ _ => result = post ∧ (pathAt mem p 10).length = 20 ∧
        (∀ s ∈ pathAt mem p 10, padded s) ∧
        Paired.both (ascend hash) (V i.id).toNat (vs V a) (vs V b) (pathAt mem p 10) =
          (vs V pre, vs V post)) := by
  refine (pairedCallsM_bwp p ha hb).weaken ?_
  intro _ _ _ _ ⟨e,c,d⟩
  obtain ⟨pads,x⟩ := climb_call hc (by simp [vs,la]) (by simp [vs,ll]) c
  obtain ⟨_,y⟩ := climb_call hc (by simp [vs,lb]) (by simp [vs,lr]) d
  obtain ⟨len,both⟩ := (Paired.same_write _ 10 _ _ _ _ _ _).mp ⟨x,y⟩
  exact ⟨e,len,pads,both⟩

#assert_std_axioms climb_step climb_sound climb_call paired_write


open Dsig.Compiler.SlabKeccak (keccakP12)
open PanZk.Zkvm.MlDsaBook (bwp_xorL bwp_permW IsPerm)

def splice (carry : Word) : List Word → List Word
  | [] => []
  | x :: xs => (carry ^^^ (x <<< 16)) :: splice (x >>> 48) xs

def branchBlock (a b : List Word) : List Word :=
  let y := splice (a.getD 6 0#64) b
  a.take 6 ++ y.take 6 ++ [(y.getD 6 0#64) ^^^ (27#64 <<< 32),
    0#64, 0#64, 0#64, 0x8000000000000000#64]

def branchHash (a b : List Word) : List Word :=
  let result := keccakP12 (fun i => (branchBlock a b).getD i 0#64)
  (List.range 6).map result ++ [result 6 &&& 65535#64]

private theorem spliceM_bwp {carry : W .u64} {xs : List (W .u64)}
    (hc : carry.id < n) (hx : Below xs n) :
    SemBWP mem sponge C V g true n es (spliceM carry xs) (fun ys m _ =>
      n ≤ m ∧ Below ys m ∧ ys.length = xs.length ∧ vs V ys = splice (V carry.id) (vs V xs)) := by
  induction xs generalizing carry n es with
  | nil => exact .pure fun _ _ _ => ⟨(Nat.le_refl _),hx,rfl,rfl⟩
  | cons x xs ih =>
    have h := hx x List.mem_cons_self
    unfold spliceM
    mstep lo elo
    mstep hi ehi
    mstep w ew
    refine (ih (carry := hi) (by omega) (fun a ha =>
      Nat.lt_of_lt_of_le (hx a (List.mem_cons_of_mem _ ha)) (by omega))).step ?_
    intro ys _ _ _ ⟨_,b,l,e⟩
    refine .pure fun _ _ _ => ⟨by omega,?_,by simp [l],?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with t | t
      · subst a; omega
      · exact b a t
    · change V w.id :: vs V ys = splice (V carry.id) (V x.id :: vs V xs)
      rw [e,ew,elo,ehi]; rfl

private theorem repBelow {x : W .u64} (h : x.id < n) (k : Nat) :
    Below (List.replicate k x) n := by
  intro w hw
  rw [(List.mem_replicate.mp hw).2]
  exact h

private theorem zeroRep {x : W .u64} (h : V x.id = 0#64) (k i : Nat) :
    (vs V (List.replicate k x)).getD i 0#64 = 0#64 := by
  simp only [vs, List.map_replicate, h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem d6_lt {a : List (W .u64)} {z : W .u64} (h : Below a n) (l : a.length ≥ 7) :
    (a.getD 6 z).id < n := by
  apply h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 6 < a.length by omega),
    Option.getD_some]
  exact List.getElem_mem _

private theorem take_hash (xs : List (W .u64)) (f : Nat → Word) (l : xs.length = 25)
    (h : ∀ j, j < 25 → (vs V xs).getD j 0#64 = f j) :
    vs V (xs.take 6) = (List.range 6).map f := by
  unfold vs
  rw [List.map_take]
  apply List.ext_getElem (by simp [l])
  intro j hj hk
  have hj' : j < 6 := by simpa using hk
  have e := h j (by omega)
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < (vs V xs).length by simp [vs,l]; omega),
    Option.getD_some] at e
  simpa only [vs,List.getElem_take,List.getElem_map,List.getElem_range] using e

theorem branchM_bwp (hp : IsPerm sponge) : Compresses sponge branchHash := by
  intro mem' C' V' g' n' es' a b ha hb la lb
  unfold branchM
  mstep dom edom
  mstep z ez
  refine (bwp_xorL _ _ (repBelow (x := z) (by omega) 7) (liftBelow ha (by omega))
    (by simp [la])).step ?_
  intro x _ _ _ ⟨_,hx,lx,ex⟩
  have ex' : vs V' x = vs V' a := by
    apply List.ext_getElem (by simp [vs,lx])
    intro i hi hj
    have e := ex i
    rw [zeroRep ez, BitVec.zero_xor, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at e
    exact e
  refine (spliceM_bwp (carry := x.getD 6 z) (d6_lt hx (by omega)) (liftBelow hb (by omega))).step ?_
  intro y _ _ _ ⟨_,hy,ly,ey⟩
  rw [← getD_vs (V := V') x z (i := 6) (by omega), ex'] at ey
  have hy6 := d6_lt (z := z) hy (by omega)
  mstep tag etag
  mstep ignored eig
  mstep endWord eend
  mstep pad epad
  mstep high ehigh
  mstep last elast
  let block := x.take 6 ++ y.take 6 ++ [endWord,pad,pad,pad,last]
  have blockE : vs V' block = branchBlock (vs V' a) (vs V' b) := by
    have e6 := getD_vs (V := V') y z (i := 6) (by omega)
    rw [ey] at e6
    have endE := eend
    rw [← e6,etag,edom] at endE
    have lastE := elast
    rw [epad,ehigh] at lastE
    have tx : vs V' (x.take 6) = (vs V' a).take 6 := by rw [← ex']; exact List.map_take
    have ty : vs V' (y.take 6) = (splice ((vs V' a).getD 6 0#64) (vs V' b)).take 6 := by
      rw [← ey]; exact List.map_take
    simp only [vs] at tx ty ⊢
    simp only [block,List.map_append,tx,ty,List.map_cons,List.map_nil,endE,epad,lastE]
    rfl
  have bl : block.length = 17 := by simp [block,lx,la,ly,lb]
  refine (bwp_xorL block _ ?_ (repBelow (x := pad) (by omega) 25)
    (by simp [bl])).step ?_
  · intro w h
    rcases List.mem_append.mp h with t | t
    · rcases List.mem_append.mp t with u | u
      · exact Nat.lt_of_lt_of_le (hx w (List.mem_of_mem_take u)) (by omega)
      · exact Nat.lt_of_lt_of_le (hy w (List.mem_of_mem_take u)) (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl | rfl | rfl | rfl | rfl <;> omega
  intro input _ _ _ ⟨_,hin,lin,ein⟩
  have inputE : (fun j => (vs V' input).getD j 0#64) =
      (fun j => (branchBlock (vs V' a) (vs V' b)).getD j 0#64) := by
    funext j; rw [ein,zeroRep epad,BitVec.xor_zero,blockE]
  refine (bwp_permW hp hin (by simpa using lin)).step ?_
  intro st _ _ _ ⟨_,hs,ls,est⟩
  rw [inputE] at est
  have hs6 := d6_lt (z := pad) hs (by omega)
  mstep mask emask
  mstep low elow
  refine .pure fun _ _ _ => ⟨by omega,?_,by simp [ls],?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Nat.lt_of_lt_of_le (hs w (List.mem_of_mem_take h)) (by omega)
    · have : w = low := by simpa using h
      subst w; omega
  · have e6 := est 6 (by decide)
    rw [getD_vs st pad (by omega)] at e6
    have first := take_hash st _ ls est
    unfold vs at first ⊢
    rw [List.map_append,first,List.map_cons,List.map_nil,elow,emask,e6]
    rfl

attribute [local irreducible] branchHash

theorem studio_paths {p i : Word} {a b pre post : List Word}
    (hp : IsPerm sponge) (la : a.length = 7) (lb : b.length = 7)
    (ll : pre.length = 7) (lr : post.length = 7)
    (old : ClimbCall (BookSem (boundBook true) mem sponge) p i a pre)
    (new : ClimbCall (BookSem (boundBook true) mem sponge) p i b post) :
    (pathAt mem p 10).length = 20 ∧ (∀ s ∈ pathAt mem p 10, padded s) ∧
    Paired.both (ascend branchHash) i.toNat a b (pathAt mem p 10) = (pre,post) := by
  have hc : Compresses sponge branchHash := branchM_bwp hp
  obtain ⟨pads,h1⟩ := climb_call hc la ll old
  obtain ⟨_,h2⟩ := climb_call hc lb lr new
  obtain ⟨len,both⟩ := (Paired.same_write _ 10 _ _ _ _ _ _).mp ⟨h1,h2⟩
  exact ⟨len,pads,both⟩

#assert_std_axioms branchM_bwp studio_paths

private theorem rounds_eq :
    keccakPRounds 12 12 = keccakP12 := by
  unfold keccakPRounds keccakP12 Dsig.Compiler.SlabKeccak.keccakRounds
  rfl

theorem real_perm (dom : UInt8) : IsPerm (realSponge 12 dom) := by
  intro xs ys lx _ ok i hi
  rcases ok with h | ⟨_,h⟩
  · have len := h.1
    rw [List.length_append,lx] at len
    omega
  · have e := h i hi
    rw [TransparentDuplex.getD_append_25 xs ys lx, TransparentDuplex.lanes_eq xs ys lx, rounds_eq] at e
    exact e

/-- Read both actual region-10 calls from a successful evaluation of the
pair. The log requires a book derivation for each reply. -/
theorem climbs_of_run {dom : UInt8} {a b pre post : List (W .u64)} {i : W .u64} (p : Word)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n)
    (len : es.vals.length = n) (guard : g.id < n) (on : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (pairedCallsM p i a b pre post) g n).2.2 es))
    (ok : (evalSOps (runSem (pairedCallsM p i a b pre post) g n).2.2 es).status = 0#64)
    (log : ∀ q ∈ (evalSOps (runSem (pairedCallsM p i a b pre post) g n).2.2 es).log,
      EnvLogOk mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom)) q) :
    (runSem (pairedCallsM p i a b pre post) g n).1 = post ∧
    ClimbCall (BookSem (boundBook true) mem (realSponge 12 dom)) p (V i.id) (vs V a) (vs V pre) ∧
    ClimbCall (BookSem (boundBook true) mem (realSponge 12 dom)) p (V i.id) (vs V b) (vs V post) :=
  (pairedCallsM_bwp p ha hb).hold len guard on agree ok log

/-- In the actual mint book, old and new agree on the index, all 20
padded heap siblings and the domain-27 Keccak-p[1600,12] compression. -/
theorem studio_write {dom : UInt8}
    {a b pre post : List (W .u64)} {i : W .u64} (p : Word)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n)
    (la : a.length = 7) (lb : b.length = 7) (ll : pre.length = 7) (lr : post.length = 7) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true n es (pairedCallsM p i a b pre post)
      (fun result _ _ => result = post ∧ (pathAt mem p 10).length = 20 ∧
        (∀ s ∈ pathAt mem p 10, padded s) ∧
        Paired.both (ascend branchHash) (V i.id).toNat (vs V a) (vs V b) (pathAt mem p 10) =
          (vs V pre,vs V post)) :=
  ⟨by
    intro len guard on agree ok log
    obtain ⟨ret,old,new⟩ := climbs_of_run p ha hb len guard on agree ok log
    exact ⟨ret, studio_paths (real_perm dom) (by simp [vs,la]) (by simp [vs,lb])
      (by simp [vs,ll]) (by simp [vs,lr]) old new⟩⟩

#assert_std_axioms real_perm studio_write

/-- The branch used by every mint write, including the 20-bit check.
The address parameter is a word offset, while the VM reads pairs of words. -/
theorem replaceM_bwp {dom : UInt8} {a b pre post : List (W .u64)} {i : W .u64}
    (off : Nat) (odd : off % 2 = 1)
    (ha : Below (a ++ [i] ++ pre) n) (hb : Below (b ++ [i] ++ post) n)
    (la : a.length = 7) (lb : b.length = 7) (ll : pre.length = 7) (lr : post.length = 7) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true n es (replaceM pre i off a b post)
      (fun result _ _ => result = post ∧ (V i.id).toNat < 2^20 ∧
        let ss := pathAt mem (BitVec.ofNat 64 (off / 2)) 10
        ss.length = 20 ∧ (∀ s ∈ ss, padded s) ∧
          Paired.both (ascend branchHash) (V i.id).toNat (vs V a) (vs V b) ss =
            (vs V pre,vs V post)) := by
  have hi := ha i (by simp)
  unfold replaceM
  mstep cap ec
  mstep ok e
  mstep guard eg
  have h : (V i.id).toNat < 1048576 := by
    rw [e,ec] at eg
    simpa using eg
  rw [if_pos odd]
  refine (studio_write (i := i) _ (liftBelow ha (by omega)) (liftBelow hb (by omega))
    la lb ll lr).weaken ?_
  intro out _ _ _ ⟨r,rest⟩
  exact ⟨r,h,rest⟩

#assert_std_axioms replaceM_bwp

/-- A digest contains exactly seven words already in scope. -/
structure DigestAt (d : List (W .u64)) (n : Nat) : Prop where
  below : Below d n
  len : d.length = 7

theorem DigestAt.later {d : List (W .u64)} {m : Nat} (h : DigestAt d n)
    (le : n ≤ m) : DigestAt d m :=
  ⟨liftBelow h.below le,h.len⟩

private theorem DigestAt.withIndex {d root : List (W .u64)} {i : W .u64}
    (hd : DigestAt d n) (hi : i.id < n) (hr : DigestAt root n) :
    Below (d ++ [i] ++ root) n := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · rcases List.mem_append.mp h with t | t
    · exact hd.below w t
    · have : w = i := by simpa using t
      exact this.symm ▸ hi
  · exact hr.below w h

structure WriteData.Ready (d : WriteData) (n : Nat) : Prop where
  old : DigestAt d.old n
  fresh : DigestAt d.fresh n
  post : DigestAt d.post n

/-- A contract for the computation of the leaves. The relation P may
add the identities of the two computed leaves. It says nothing about
opening either tree or the link between the writes. -/
def Produces (mem : Heap) (dom : UInt8) (V : Nat → Word) (g : W .mask)
    (n : Nat) (program : SemM WriteData) (P : WriteData → Prop) :=
  ∀ {m : Nat} {es : ESt}, n ≤ m →
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true m es program (fun d k _ => d.Ready k ∧ P d)

def OpenedWrite (mem : Heap) (V : Nat → Word) (off : Nat) (i : W .u64)
    (pre : List (W .u64)) (d : WriteData) :=
  (V i.id).toNat < 2^20 ∧
    let ss := pathAt mem (BitVec.ofNat 64 (off / 2)) 10
    ss.length = 20 ∧ (∀ s ∈ ss, padded s) ∧
      Paired.both (ascend branchHash) (V i.id).toNat (vs V d.old) (vs V d.fresh) ss =
        (vs V pre, vs V d.post)

private theorem replace_data {dom : UInt8} {i : W .u64} {d : WriteData}
    {pre : List (W .u64)} (off : Nat) (odd : off % 2 = 1)
    (read : d.Ready n) (h : DigestAt pre n) (hi : i.id < n) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true n es (replaceM pre i off d.old d.fresh d.post)
      (fun result _ _ => result = d.post ∧ OpenedWrite mem V off i pre d) :=
  replaceM_bwp off odd (read.old.withIndex hi h) (read.fresh.withIndex hi read.post)
    read.old.len read.fresh.len h.len read.post.len

/-- All three writes of the actual bound program, at its word offset 68.
In particular the two openings at 515 use the same path, the openings
at 655 use their own path starting at a.post, and the final write at
353 starts at the original piece root. The returned record is the
fresh leaf checked against that piece tree. -/
theorem mintWritesM_bwp {dom : UInt8} {processes pieces : List (W .u64)}
    {slot free count : W .u64} {head tail append : SemM WriteData}
    {A B R : WriteData → Prop}
    (hp : DigestAt processes n) (hq : DigestAt pieces n)
    (hs : slot.id < n) (hf : free.id < n) (hc : count.id < n)
    (ha : Produces mem dom V g n head A)
    (hb : Produces mem dom V g n tail B)
    (hr : Produces mem dom V g n append R) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true n es (mintWritesM 68 processes pieces slot free count head tail append)
      (fun result m _ => ∃ a b c : WriteData, A a ∧ B b ∧ R c ∧
        OpenedWrite mem V 515 slot processes a ∧
        OpenedWrite mem V 655 free a.post b ∧ OpenedWrite mem V 353 count pieces c ∧
        result = (b.post,c.post,c.fresh) ∧ DigestAt b.post m ∧
          DigestAt c.post m ∧ DigestAt c.fresh m) := by
  unfold mintWritesM
  refine (ha (Nat.le_refl _)).step ?_
  intro a _ _ l₁ ⟨ra,pa⟩
  refine (replace_data (i := slot) 515 (by decide) ra (hp.later l₁) (by omega)).step ?_
  intro mid _ _ l₂ ⟨rfl',oa⟩
  subst mid
  refine (hb (by omega)).step ?_
  intro b _ _ l₃ ⟨rb,pb⟩
  refine (replace_data (i := free) 655 (by decide) rb (ra.post.later (by omega)) (by omega)).step ?_
  intro inserted _ _ l₄ ⟨ins,ob⟩
  subst inserted
  refine (hr (by omega)).step ?_
  intro c _ _ l₅ ⟨rc,pc⟩
  refine (replace_data (i := count) 353 (by decide) rc (hq.later (by omega)) (by omega)).step ?_
  intro appended _ _ l₆ ⟨app,oc⟩
  subst appended
  exact .pure fun _ _ _ => ⟨a,b,c,pa,pb,pc,oa,ob,oc,rfl,rb.post.later (by omega),
    rc.post.later l₆,rc.fresh.later l₆⟩

#assert_std_axioms mintWritesM_bwp

/-- A mint writes five digests as bytes. A handover writes the 39 full
words of the delivery statement. Both append seven binding words, for
257 and 46 output words respectively. -/
theorem fields_length (r : Request) :
    r.fields.length = 50 * r.publicIO.length + (r.whole.length + r.binding.length) := by
  unfold Request.fields
  rw [List.length_append,List.length_map,List.length_append]
  congr 1
  induction r.publicIO with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem studio_receiver {mint : Bool} {dom : UInt8} {base : Word} {shape : Dg} {r : Request}
    (received : Received (BookSem (boundBook mint) mem (realSponge 12 dom)) mem base shape V r)
    (D : List Word) (child : Child) (desc : describes D child = true)
    (pin : shape = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : PanZk.Zkvm.TransparentHiding.Circuit) (p : Dsig.Spine.BinPcsShape)
    (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (pub : c.publicWords = if mint then 250 else 39) (context : c.contextBytes = 50)
    (io : r.publicIO.length = if mint then 5 else 0) (whole : r.whole.length = if mint then 0 else 39)
    (binding : r.binding.length = 7) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p
        (r.fields.map fun f => (f.value V).toNat) S := by
  refine received_hiding (bound_machine mint) received D child desc pin c p hc hwf hsh ?_
  rw [hc.stated,fields_length,io,whole,binding]
  simp only [PanZk.Zkvm.TransparentHiding.Circuit.stated,List.length_append,List.length_range',
    PanZk.Zkvm.TransparentHiding.Circuit.contextWords,context,pub]
  cases mint <;> rfl

#assert_std_axioms fields_length studio_receiver

/-- The status and log belong to the whole receiver, including all
statement comparisons after the verification call. -/
theorem received_of_run {mint : Bool} {dom : UInt8} {base : W .u64} {shape : DW} {r : Request}
    (hb : base.id < n) (hs : shape.Lt n) (hr : ∀ f ∈ r.fields, f.Lt n)
    (len : es.vals.length = n) (guard : g.id < n) (on : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (receiveM base shape r) g n).2.2 es))
    (ok : (evalSOps (runSem (receiveM base shape r) g n).2.2 es).status = 0#64)
    (log : ∀ q ∈ (evalSOps (runSem (receiveM base shape r) g n).2.2 es).log,
      EnvLogOk mem (realSponge 12 dom) (BookSem (boundBook mint) mem (realSponge 12 dom)) q) :
    Received (BookSem (boundBook mint) mem (realSponge 12 dom)) mem (V base.id) (shape.v V) V r :=
  (receiveM_bwp hb hs hr).hold len guard on agree ok log

/-- Use the registered child at the receiver in either bound program. -/
theorem receiveM_verified {mint : Bool} {dom : UInt8} {base : W .u64} {shape : DW} {r : Request}
    (hb : base.id < n) (hs : shape.Lt n) (hr : ∀ f ∈ r.fields, f.Lt n)
    (D : List Word) (child : Child) (desc : describes D child = true)
    (pin : shape.v V = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : PanZk.Zkvm.TransparentHiding.Circuit) (p : Dsig.Spine.BinPcsShape)
    (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (pub : c.publicWords = if mint then 250 else 39) (context : c.contextBytes = 50)
    (io : r.publicIO.length = if mint then 5 else 0) (whole : r.whole.length = if mint then 0 else 39)
    (binding : r.binding.length = 7) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook mint) mem (realSponge 12 dom))
      V g true n es (receiveM base shape r) (fun _ _ _ =>
        (readBy mem (V base.id).toNat ≠ D ∧ nameOf 12 (readBy mem (V base.id).toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof child S ∧ HidingVerified c p
          (r.fields.map fun f => (f.value V).toNat) S) :=
  ⟨fun len guard on agree ok log =>
    studio_receiver (received_of_run hb hs hr len guard on agree ok log)
      D child desc pin c p hc hwf hsh pub context io whole binding⟩

#assert_std_axioms climbs_of_run received_of_run receiveM_verified

open KvLeg (bwp_mono_any bwp_forIn_range array_push_two)

/-- A permutation allocates its 25 output wires as one block. This
scope fact is independent of how the input bytes were packed. -/
private theorem perm_scope (xs : List (W .u64)) :
    SemBWP mem sponge C V g true n es (MlDsaBook.permW xs)
      (fun st k _ => Below st k ∧ st.length = 25) := by
  constructor
  intro _ _ _ _ _ _
  change Below ((List.range 25).map fun j => ⟨n+j⟩) (n+25) ∧ _
  refine ⟨?_, (List.length_map _).trans List.length_range⟩
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  exact Nat.add_lt_add_left (List.mem_range.mp hj) n

private theorem sponge_scope (domain : Nat) (parts : List (Nat × List (W .u64))) :
    SemBWP mem sponge C V g true n es (Studio.sponge domain parts)
      (fun d k _ => DigestAt d k ∧ padded (vs V d)) := by
  have state : SemBWP mem sponge C V g true n es (spongeState domain parts)
      (fun out k _ => Below out.1 k ∧ out.1.length = 25) := by
    unfold spongeState
    refine (bwp_mono_any _).step ?_
    intro _ _ _ _ _
    refine (bwp_mono_any _).step ?_
    intro packed _ _ _ _
    refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
    intro z _ _ _ ⟨_,hz,_,_⟩
    refine (bwp_forIn_range 0 _ (List.replicate 25 z) _
      (fun _ st k => Below st k ∧ st.length = 25)
      ⟨repBelow hz 25, List.length_replicate⟩ ?_).step ?_
    · intro i st _ _ _ _ _
      refine (bwp_mono_any _).step ?_
      intro block _ _ _ _
      refine (bwp_mono_any _).step ?_
      intro input _ _ _ _
      refine (perm_scope input).step ?_
      intro out _ _ _ h
      exact .pure fun _ _ _ => ⟨by omega,h⟩
    · intro st _ _ _ ⟨_,h⟩
      exact .pure fun _ _ _ => h
  unfold Studio.sponge
  refine state.step ?_
  intro st _ _ _ ⟨h,l⟩
  refine (SemBWP.of_semWP (wp_constW 65535#64)).step ?_
  intro mask _ _ _ ⟨_,hm,_,em⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le
    (d6_lt (z := st.2) h (by omega)) (by omega)) hm)).step ?_
  intro last _ _ _ ⟨_,hl,_,el⟩
  refine .pure fun _ _ _ => ⟨⟨?_, by simp [l]⟩, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_of_lt_of_le (h w (List.mem_of_mem_take hw)) (by omega)
    · have e : w = last := by simpa using hw
      exact e.symm ▸ hl
  · have len : (vs V (st.1.take 6)).length = 6 := by simp [vs,l]
    change padded (vs V (st.1.take 6 ++ [last]))
    have e : vs V (st.1.take 6 ++ [last]) = vs V (st.1.take 6) ++ [V last.id] := by
      simp [vs]
    rw [e, padded, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      len, Nat.sub_self]
    change (V last.id >>> 16) = 0#64
    rw [el,em]
    exact (show ∀ x : Word, ((x &&& 65535#64) >>> 16) = 0#64 by intro x; bv_decide) _

private theorem leaf_scope (fields : List (List (W .u64))) (kind shown : W .u64)
    (holder : List (W .u64)) (moves : W .u64) :
    SemBWP mem sponge C V g true n es (leaf fields kind shown holder moves)
      (fun d k _ => DigestAt d k ∧ padded (vs V d)) := by
  unfold leaf framed
  refine (bwp_mono_any _).step ?_
  intro _ _ _ _ _
  refine (bwp_mono_any _).step ?_
  intro _ _ _ _ _
  refine (bwp_mono_any _).step ?_
  intro _ _ _ _ _
  exact sponge_scope _ _

/-- Seven consecutive words of the claimed root, including the odd
word alignment of the second process write. -/
def rootWords (mem : Heap) (start : Nat) :=
  (List.range 7).map fun j => wd mem 0#64 (start+j)

private theorem readSeven (start : Nat) :
    SemBWP mem sponge C V g true n es (readWords start 7)
      (fun d k _ => DigestAt d k ∧ vs V d = rootWords mem start) := by
  unfold readWords
  let I : Nat → Array (W .u64) → Nat → Prop := fun i arr k =>
    arr.size + 2 * (start / 2) = 2 * i ∧
    ∀ j (hj : j < arr.size), (arr[j]'hj).id < k ∧
      V (arr[j]'hj).id = wd mem 0#64 (2 * (start / 2) + j)
  refine (bwp_forIn_range _ _ #[] _ I ⟨by simp, by simp⟩ ?_).step ?_
  · intro i arr _ _ _ _ ⟨sz,read⟩
    refine (SemBWP.of_semWP (wp_constW (w64 i))).step ?_
    intro p _ _ _ ⟨_,hp,_,ep⟩
    mstep ab eab
    refine .pure fun _ _ _ => ⟨by omega, by simp [Array.size_push]; omega, ?_⟩
    intro j hj
    rw [array_push_two arr ab.1 ab.2 hj]
    split
    · rename_i lt
      exact ⟨Nat.lt_of_lt_of_le (read j lt).1 (by omega), (read j lt).2⟩
    · split
      · rename_i eq
        rw [show 2 * (start / 2) + j = 2 * i by omega]
        exact ⟨by omega, by simp [wd, eab.1, W.toConsPtr, ep]⟩
      · have : j = arr.size + 1 := by simp [Array.size_push] at hj; omega
        rw [show 2 * (start / 2) + j = 2 * i + 1 by omega]
        exact ⟨by omega, by simp [wd, eab.2, W.toConsPtr, ep,
          show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]⟩
  · intro arr _ _ _ ⟨_,sz,read⟩
    have len : ((arr.toList.drop (start % 2)).take 7).length = 7 := by
      simp only [List.length_take,List.length_drop,Array.length_toList]; omega
    refine .pure fun _ _ _ => ⟨⟨?_,len⟩,?_⟩
    · intro w hw
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      exact (read j (by simpa using hj)).1
    · unfold vs rootWords
      apply List.ext_getElem (by simp only [List.length_map,len,List.length_range])
      intro j _ hj
      have lt : j < 7 := by simpa using hj
      simp only [List.getElem_map,List.getElem_take,List.getElem_drop,Array.getElem_toList,
        List.getElem_range]
      have e := (read (start % 2 + j) (by omega)).2
      rwa [show 2 * (start / 2) + (start % 2 + j) = start + j by omega] at e

private theorem digest_bwp (start : Nat) :
    SemBWP mem sponge C V g true n es (digest start)
      (fun d k _ => DigestAt d k ∧ vs V d = rootWords mem start ∧ padded (vs V d)) := by
  have form : digest start = (do
      let xs ← readWords start 7
      let z ← constW 0#64
      for i in [0:1] do
        requireEqW (← shrW (xs.getD (i*7+6) z) 16) z
      return xs) := by rfl
  rw [form]
  have one : List.range' ([0:1] : Std.Legacy.Range).start ([0:1] : Std.Legacy.Range).size
      ([0:1] : Std.Legacy.Range).step = [0] := by decide
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', one, List.forIn_cons,
    List.forIn_nil, bind_assoc, pure_bind, Nat.zero_mul, Nat.zero_add]
  refine (readSeven start).step ?_
  intro xs _ _ _ ⟨h,e⟩
  mstep z ez
  have h6 := d6_lt (z := z) h.below (by rw [h.len]; decide)
  mstep high eh
  mstep check ec
  refine .pure fun _ _ _ => ⟨h.later (by omega), e, ?_⟩
  rw [padded, getD_vs xs z (by rw [h.len]; decide)]
  exact eh.symm.trans (ec.trans ez)

/-- Every supplied root is read from the tape, and all three digests
are canonical before the calls are made. -/
def RootRead (mem : Heap) (V : Nat → Word) (off : Nat) (d : WriteData) : Prop :=
  vs V d.post = rootWords mem off ∧ padded (vs V d.post) ∧
  padded (vs V d.old) ∧ padded (vs V d.fresh)

theorem gap_produces {dom : UInt8} (lo hi lo' hi' : List (W .u64)) (off : Nat) :
    Produces mem dom V g n (gapWriteM lo hi lo' hi' off) (RootRead mem V off) := by
  intro m es' _
  unfold gapWriteM pair
  refine (sponge_scope _ _).step ?_
  intro a _ _ _ ⟨ha,pa⟩
  refine (sponge_scope _ _).step ?_
  intro b _ _ _ ⟨hb,pb⟩
  refine (digest_bwp off).step ?_
  intro post _ _ _ ⟨hp,e,p⟩
  exact .pure fun _ _ _ => ⟨⟨ha.later (by omega),hb.later (by omega),hp⟩,e,p,pa,pb⟩

theorem piece_produces {dom : UInt8} (fields : List (List (W .u64))) (kind shown : W .u64)
    (holder : List (W .u64)) {z : W .u64} (hz : z.id < n) (ez : V z.id = 0#64) (off : Nat) :
    Produces mem dom V g n (pieceWriteM fields kind shown holder z off)
      (fun d => RootRead mem V off d ∧ vs V d.old = List.replicate 7 0#64) := by
  intro m es' _
  unfold pieceWriteM
  refine (leaf_scope _ _ _ _ _).step ?_
  intro b _ _ _ ⟨hb,pb⟩
  refine (digest_bwp off).step ?_
  intro post _ _ _ ⟨hp,e,p⟩
  have zero : vs V (List.replicate 7 z) = List.replicate 7 0#64 := by simp [vs,ez]
  exact .pure fun _ _ _ =>
    ⟨⟨⟨repBelow (by omega) 7, List.length_replicate⟩,hb.later (by omega),hp⟩,
      ⟨e,p,show padded (vs V (List.replicate 7 z)) by rw [zero]; rfl,pb⟩,zero⟩

/-- The bound transition starts at word 68. It checks the two process
roots at 1132 and 1139 in order, then the piece root at 1146. -/
theorem bound_mint_writes {dom : UInt8} {processes pieces : List (W .u64)}
    {slot free count z : W .u64} (lo hi process : List (W .u64))
    (fields : List (List (W .u64))) (kind shown : W .u64) (holder : List (W .u64))
    (hp : DigestAt processes n) (hq : DigestAt pieces n)
    (hs : slot.id < n) (hf : free.id < n) (hc : count.id < n)
    (hz : z.id < n) (ez : V z.id = 0#64) :
    SemBWP mem (realSponge 12 dom) (BookSem (boundBook true) mem (realSponge 12 dom))
      V g true n es (mintWritesM 68 processes pieces slot free count
        (gapWriteM lo hi lo process 1132)
        (gapWriteM (List.replicate 7 z) (List.replicate 7 z) process hi 1139)
        (pieceWriteM fields kind shown holder z 1146))
      (fun result m _ => ∃ a b c : WriteData,
        RootRead mem V 1132 a ∧ RootRead mem V 1139 b ∧
        (RootRead mem V 1146 c ∧ vs V c.old = List.replicate 7 0#64) ∧
        OpenedWrite mem V 515 slot processes a ∧
        OpenedWrite mem V 655 free a.post b ∧ OpenedWrite mem V 353 count pieces c ∧
        result = (b.post,c.post,c.fresh) ∧ DigestAt b.post m ∧
          DigestAt c.post m ∧ DigestAt c.fresh m) :=
  mintWritesM_bwp hp hq hs hf hc (gap_produces _ _ _ _ _) (gap_produces _ _ _ _ _)
    (piece_produces _ _ _ _ hz ez _)

#assert_std_axioms digest_bwp gap_produces piece_produces bound_mint_writes

end PanZk.Zkvm.SolanaSquared.Studio

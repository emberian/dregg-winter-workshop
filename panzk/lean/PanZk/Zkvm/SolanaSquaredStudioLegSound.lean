-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredStudioLeg
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Zkvm.MlDsaBook.Rules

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

end PanZk.Zkvm.SolanaSquared.Studio

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenWiring
import PanZk.Zkvm.SemVmHiddenSolanaSquared

/-! The step book's statement pins and root copy in word units. Wiring::fix_word
and equal_run place aligned 64-bit runs in fixedWords and wordCopies.
The step book has no positional readers requiring extra anchor bits. -/

namespace PanZk.Zkvm.HiddenStatement
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmLinks SemVmState
open HiddenBookSound HiddenPlacement HiddenLayoutWf HiddenPointer HiddenWiring HiddenSponge
open SolanaSquared.Book
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringSpec (Wiring)
open Dsig.Verifier.WiringCover (Layout)
set_option autoImplicit false

/-- The public words beyond the roots, outcome, argument block and outputs.
The last fuel word is the envelope in oblivious mode. -/
structure Params where
  arg0 : Word
  arg1 : Word
  fuelIn : Word
  ret : Word
  fuel : Word

structure Batch where
  pre : Dg
  inst : Dg
  post : Dg
  n : Word
  ds : List (Dg × Word)
  es : List (Dg × Word)
  claims : Dg

def Batch.out (p : Batch) : List Word :=
  p.n :: (p.claims.words ++ ((chain turbo (inBlocks p.ds)).words ++ (chain turbo (outBlocks p.es)).words))

def headPins (sh : Shape) (a : Params) : List (Nat × Word) :=
  [(entryWEn,BitVec.allOnes 64),(entryWRegion,0#64),(entryWArg0,a.arg0),(entryWArg1,a.arg1),
   (entryWFuelIn,a.fuelIn),(entryWRet0,a.ret),(if sh.obl then entryWFuelEnv else entryWFuelOut,a.fuel),
   (entryWStatus,0#64)]

def rootPins (p : Batch) := (List.range 4).flatMap fun j =>
  [(entryWPreRoot j,p.pre.words.getD j 0#64),(entryWSettledRoot j,p.post.words.getD j 0#64)]

def pins (sh : Shape) (a : Params) (p : Batch) :=
  headPins sh a ++ (rootPins p ++ ((stateEntryArgs stepAbi sh.obl).zip p.inst.words ++
    (stateEntryOuts stepAbi sh.obl).zip p.out))

def entryAt (G : Geom) (sh : Shape) (w : Nat) :=
  hostWord G.nv (entryHost G (shapeTrace G solanaSquaredStepBook sh (fun _ => 0))) w 0

def regionAt (G : Geom) (lv : Nat) (w : Nat) :=
  hostWord G.nv ⟨lv,wordVars (compile entrySrc),G.sel entrySrc,[]⟩ w 0

theorem no_anchors : chainedRegions solanaSquaredStepBook = [] :=
  (SemBookLookFree.chainedRegions_nil_of_noLook _ book_noLook).1

def statement (G : Geom) (sh : Shape) (lv : Nat) (a : Params) (p : Batch) : Wiring :=
  { bitVars := G.nv
    fixedWords := (pins sh a p).map fun e => (entryAt G sh e.1,e.2.toNat)
    wordCopies := ((stateEntryRecord stepAbi sh.obl).zip (compile entrySrc).record).map
      fun e => (entryAt G sh e.1, regionAt G lv e.2) }

def tableBits (W : Nat → Nat) (x : Nat) := (W (x/64)).testBit (x%64)
def read (W : Nat → Nat) (x : Nat) := BitVec.ofNat 64 (W x)

theorem read_bit (W : Nat → Nat) (x b : Nat) (hb : b < 64) :
    (read W x).getLsbD b = tableBits W (x*64+b) := by
  rw [read,BitVec.getLsbD_ofNat,tableBits, show (x*64+b)/64 = x by omega, show (x*64+b)%64 = b by omega]
  simp [hb]

theorem fixed {w : Wiring} {W : Nat → Nat} (h : w.Holds (tableBits W)) {i : Nat} {v : Word}
    (hm : (i,v.toNat) ∈ w.fixedWords) : read W i = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [read_bit W i b hb]
  exact h.2.2.2.1 _ hm b hb

theorem copied {w : Wiring} {W : Nat → Nat} (h : w.Holds (tableBits W)) {i j : Nat}
    (hm : (i,j) ∈ w.wordCopies) : read W i = read W j := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [read_bit W i b hb,read_bit W j b hb]
  exact h.2.2.1 _ hm b hb

theorem map_zip {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (l : List α) (r : List β), l.length = r.length →
      (∀ e ∈ l.zip r, f e.1 = g e.2) → l.map f = r.map g
  | [], [], _, _ => rfl
  | [], _::_, h, _ | _::_, [], h, _ => by simp at h
  | _::l, _::r, h, hm => congrArg₂_cons (hm _ List.mem_cons_self)
      (map_zip f g l r (Nat.succ.inj h) (fun e he => hm e (List.mem_cons_of_mem _ he)))
where
  congrArg₂_cons {a b : γ} {l r : List γ} (e : a = b) (h : l = r) : a::l = b::r := by rw [e,h]

theorem root_length (obl : Bool) :
    (stateEntryRecord stepAbi obl).length = (compile entrySrc).record.length := by
  rw [record_length]
  cases obl <;> kernel_decide

/-- The entry is region zero and its table has at least one lane. -/
structure Root (sh : Shape) (lv : Nat) : Prop where
  abi : sh.stateAbi = some stepAbi
  id : sh.root = 0
  active : ∃ ls, sh.lvs = some lv :: ls

theorem root_copy {G : Geom} {sh : Shape} {lv : Nat} {a : Params} {p : Batch} {W : Nat → Nat}
    (root : Root sh lv) (hw : (statement G sh lv a p).Holds (tableBits W)) :
    (readTrace G solanaSquaredStepBook sh W).RootCopy (stateEntryRecord stepAbi sh.obl) := by
  obtain ⟨ls,he⟩ := root.active
  have hs : srcTab (readTrace G solanaSquaredStepBook sh W).tabs (readTrace G solanaSquaredStepBook sh W).root =
      some (readTab G W entrySrc lv) := by
    change srcTab (readTabs G W solanaSquaredStepBook.srcs sh.lvs) sh.root = _
    rw [he, root.id]
    rfl
  have first : ∃ rest, (readTab G W entrySrc lv).2 = (fun w => read W (regionAt G lv w)) :: rest := by
    have e : 2^lv = (2^lv - 1) + 1 := by have := Nat.two_pow_pos lv; omega
    unfold readTab
    rw [e,List.range_succ_eq_map,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨rest,hr⟩ := first
  have ht : readTab G W entrySrc lv = (entrySrc, (fun w => read W (regionAt G lv w)) :: rest) := Prod.ext rfl hr
  rw [Trace.RootCopy,hs,ht]
  exact map_zip _ _ _ _ (root_length sh.obl) fun e hm => copied hw (List.mem_map.mpr ⟨e,hm,rfl⟩)

theorem dg_words (d : Dg) : dgAt d.words 0 = d := rfl

theorem pins_of_holds {G : Geom} {sh : Shape} {lv : Nat} {a : Params} {p : Batch} {W : Nat → Nat}
    (root : Root sh lv) (hw : (statement G sh lv a p).Holds (tableBits W)) :
    BatchPins turbo (readTrace G solanaSquaredStepBook sh W) p.pre p.inst p.post p.n p.ds p.es p.claims := by
  let T := readTrace G solanaSquaredStepBook sh W
  have h : ∀ e ∈ pins sh a p, T.entry e.1 = e.2 :=
    fun e hm => fixed hw (List.mem_map.mpr ⟨e,hm,rfl⟩)
  have hd : ∀ e ∈ headPins sh a, T.entry e.1 = e.2 := fun e hm => h e (List.mem_append_left _ hm)
  have hr : ∀ e ∈ rootPins p, T.entry e.1 = e.2 :=
    fun e hm => h e (List.mem_append_right _ (List.mem_append_left _ hm))
  have rr : ∀ j, j < 4 → T.entry (entryWPreRoot j) = p.pre.words.getD j 0#64 ∧
      T.entry (entryWSettledRoot j) = p.post.words.getD j 0#64 :=
    fun j hj => ⟨hr _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_cons_self⟩),
      hr _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  have rd : ∀ (idx : Nat → Nat) (d : Dg), (∀ j, j < 4 → T.entry (idx j) = d.words.getD j 0#64) →
      dgAt (((List.range 4).map idx).map T.entry) 0 = d := by
    intro idx d eq
    have hdg : ((List.range 4).map idx).map T.entry = d.words := by
      rw [List.map_map]
      exact List.ext_getElem (by simp [Dg.words]) fun i hi _ => by
        have hi' : i < 4 := by simpa using hi
        rw [List.getElem_map,List.getElem_range,Function.comp_apply,eq i hi']
        simp [List.getD_eq_getElem?_getD,show i < d.words.length from hi']
    rw [hdg,dg_words]
  refine ⟨root.abi,root_copy root hw,hd _ List.mem_cons_self,hd (entryWRegion,0#64) (by simp [headPins]),
    hd (entryWStatus,0#64) (by simp [headPins]),rd _ _ (fun j hj => (rr j hj).1),?_,
    rd _ _ (fun j hj => (rr j hj).2),?_⟩
  · have e := map_zip T.entry id (stateEntryArgs stepAbi sh.obl) p.inst.words rfl fun e hm =>
      h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hm)))
    rw [List.map_id] at e
    exact (congrArg (fun xs => dgAt xs 0) e).trans (dg_words _)
  · have e := map_zip T.entry id (stateEntryOuts stepAbi sh.obl) p.out rfl fun e hm =>
      h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    rw [List.map_id] at e
    exact e

#tooth tooth_forged_root : ∀ (G : Geom) (sh : Shape) (lv : Nat) (a : Params) (p : Batch) (W : Nat → Nat),
    Root sh lv → ¬ (readTrace G solanaSquaredStepBook sh W).RootCopy (stateEntryRecord stepAbi sh.obl) →
    ¬ (statement G sh lv a p).Holds (tableBits W) :=
  fun _ _ _ _ _ _ root bad h => bad (root_copy root h)

#assert_std_axioms no_anchors read_bit fixed copied map_zip root_length root_copy dg_words pins_of_holds tooth_forged_root
end PanZk.Zkvm.HiddenStatement

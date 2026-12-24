-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenHonestTable
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-! The hiding sponge as a finite compression oracle. The words used for the
circuit are read directly from the instance slot, including the round states.
Only the first eight and final four occur in a link record. -/

namespace PanZk.Zkvm.HiddenSponge

open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine
open HiddenLayoutWf HiddenPlacement HiddenBookSound HiddenHonestTable
open HiddenPointer (hostWord tgtWord)
open SolanaSquared.Book

set_option autoImplicit false

/-- The table alone suffices for a book that has no aligned hashes.
An aligned port would introduce another source of sponge records. -/
def lookupOnly : SOp → Bool
  | .hashAl .. => false
  | _ => true

theorem lookup_step (st : RSt) (op : SOp) (h : lookupOnly op = true) :
    (stepOp st op).effects.flatMap Effect.alignedPorts = st.effects.flatMap Effect.alignedPorts := by
  cases op
  case hashAl => cases h
  case extLin | extMul | extFromWords | extToWords => rfl
  case const | xor | not | and | or | shift | add | sub | ltu | isZero | neZero | bit0 | mux | trap | reserve => rw [stepOp_silent _ rfl]
  all_goals
    simp [stepOp, opRead, opAlloc, opHashRead, opHashAlloc,
      opHash, opCall, callState, opLook, opPeek, opTread, opMul, opBlock, opTwistRd, opTwistWr,
      pushVal, pushVals, Effect.alignedPorts, materialize_effects_eq, matList_effects_eq, enable_effects_eq,
      List.foldl]

theorem lookup_fold (sb : Nat) : ∀ (ops : List COp) (p : RSt × XSt), ops.all (COp.holds lookupOnly) = true →
    (ops.foldl (stepCOp sb) p).1.effects.flatMap Effect.alignedPorts = p.1.effects.flatMap Effect.alignedPorts
  | [], _, _ => rfl
  | .trapNz a :: ops, p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, lookup_fold sb ops _ h.2]
    rfl
  | .op op :: ops, p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, lookup_fold sb ops _ h.2]
    show (stepX sb p op).1.effects.flatMap Effect.alignedPorts = _
    cases op
    case extLin | extFromWords => rfl
    case extMul => rfl
    case extToWords => unfold stepX; split <;> rfl
    all_goals exact lookup_step _ _ h.1

theorem no_aligned (src : SemSrc) (h : src.ops.all lookupOnly = true) :
    (compile src).alignedPorts = [] := by
  have h0 : (runOps src).effects.flatMap Effect.alignedPorts = [] :=
    lookup_fold src.slotBase _ _ (tight_holds _ rfl src h)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
  have he' : e ∈ (sealStatus (runOps src)).2.effects := List.mem_reverse.mp he
  rw [sealStatus_effects_eq] at he'
  exact List.not_mem_nil (h0 ▸ (List.mem_flatMap.mpr ⟨e, he', hp⟩ :
    p ∈ (runOps src).effects.flatMap Effect.alignedPorts))

theorem step_lookup : solanaSquaredStepBook.srcs.all (fun s => s.ops.all lookupOnly) = true := by
  kernel_decide

/-- Word assignment for the whole slot of instance j in the logical table. -/
def slot (G : Geom) (sh : Shape) (W : Nat → Nat) (j w : Nat) : Word :=
  BitVec.ofNat 64 (W (hostWord G.nv (recHost G sh.spongeLg G.hash.sel) w j))

theorem record_slot (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat)
    (rounds : Nat) (hr : rounds ∈ [12, 24]) (hg : G.hash = zkHash rounds sh.spongeLg G.hash.sel) (j : Nat) :
    spongeRec (readTrace G b sh W) j = spongeRecOf rounds (slot G sh W j) := by
  obtain ⟨hc, hf, _, hl, ht⟩ := zkWords_ok rounds hr sh.spongeLg G.hash.sel
  rw [← hg] at hc hf ht
  have out : spongeRecOf rounds (slot G sh W j) = (zkWords rounds).map (slot G sh W j) := by
    simp [spongeRecOf, zkWords, List.map_map, Function.comp_def]
  rw [out]
  apply List.ext_getElem (by simp [spongeRec, hl])
  intro c h1 h2
  have h : c < (zkWords rounds).length := by simpa using h2
  have eq := tgtWord_slot G.nv sh.spongeLg G.hash.stride G.hash.sel [] G.hash.cols c j
    (zkWords rounds)[c] (by rw [hc]; simp [List.getD_eq_getElem?_getD, h])
    (hf _ (List.getElem_mem h)) _ ht
  simp only [spongeRec, List.getElem_map, List.getElem_range]
  exact congrArg (fun i => BitVec.ofNat 64 (W i)) eq

/-- TurboSHAKE12, domain 0x1f, applied to the eight words in their wire order. -/
def turbo : Comp := fun a b => dgAt (spongeOutOf 12 0x1f (a.words ++ b.words)) 0

theorem turbo_words (a b : Dg) : (turbo a b).words = spongeOutOf 12 0x1f (a.words ++ b.words) := by
  rfl

/-- The list includes padding instances. Repeated inputs need no deduplication. -/
def blocks (T : Trace) : List (Dg × Dg) :=
  (List.range (2 ^ T.spongeLg)).map fun j => (dgAt (spongeRec T j) 0, dgAt (spongeRec T j) 4)

def asked (T : Trace) : Asked := fun a b => (a,b) ∈ blocks T

theorem blocks_length (T : Trace) : (blocks T).length = 2 ^ T.spongeLg := by simp [blocks]

def SpongeSat (G : Geom) (sh : Shape) (W : Nat → Nat) : Prop :=
  ∀ j, j < 2 ^ sh.spongeLg → turboShake12Sponge64Circuit.Sat (slot G sh W j)

/-- The step book uses only lookups. Thus each reply comes from the very
segment whose slots satisfy the Keccak-p word rows. -/
theorem read_isComp (G : Geom) (sh : Shape) (W : Nat → Nat)
    (hg : G.hash = zkHash 12 sh.spongeLg G.hash.sel) (hs : SpongeSat G sh W) :
    let T := readTrace G solanaSquaredStepBook sh W
    IsComp turbo (asked T) T.spongeRel := by
  intro T a b r hr
  have no : ∀ t ∈ T.tabs, (compile t.1).alignedPorts = [] := by
    intro t ht
    obtain ⟨s, hm, lv, rfl⟩ := mem_readTabs (G := G) (W := W) (srcs := solanaSquaredStepBook.srcs)
      (lvs := sh.lvs) ht
    exact no_aligned s (List.all_eq_true.mp step_lookup s hm)
  obtain ⟨j, hj, e⟩ : ∃ j, j < 2 ^ T.spongeLg ∧ a.words ++ b.words ++ r.words = spongeRec T j := by
    rcases hr with h | ⟨t, ht, p, hp, _⟩ | ⟨t, ht, p, hp, _⟩
    · exact h
    all_goals rw [no t ht] at hp; cases hp
  constructor
  · have real := sponge_row_real 12 0x1f _ (hs j hj)
    have eq : a.words ++ b.words ++ r.words = spongeRecOf 12 (slot G sh W j) :=
      e.trans (record_slot G _ sh W 12 (by decide) hg j)
    rw [← eq] at real
    exact dg_of_words ((spongeReal_append rfl real).trans (turbo_words a b).symm)
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by rw [← e]; rfl⟩

#assert_std_axioms lookup_step lookup_fold no_aligned step_lookup record_slot turbo_words blocks_length read_isComp

end PanZk.Zkvm.HiddenSponge

import PanZk.ZkLean.ZkLeanEnv
import PanZk.ZkLean.ZkLeanRegionsBus
import PanZk.ZkLean.ZkLeanRegionsCite
import PanZk.ZkLean.ZkLeanRegionsReflect
import PanZk.ZkLean.ZkLeanCheckTableSound

/-!
# `PanZk.ZkLean.ZkLeanRun`: the region theorems, over a run of the book

The region theorems hold over any predicate on calls. Here the predicate is the book's own semantics:
`Ran` says that a record is derivable in `BookSem zkLeanSemBook`, so every call a region made is
again a record the region theorems speak about. The recursive regions are then closed by their own
measures: the climb by its depth, the bus chain by the ports left, a list comparison by its handle,
a table by the rows left.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

/-- The record is derivable in the book over the heap `mem` and the scoped sponge. -/
abbrev Ran (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) : SRec → Prop :=
  BookSem zkLeanSemBook mem (ScopedSemSponge H Q)

theorem zkLeanSemBook_ids : (zkLeanSemBook.srcs.map fun s => s.regionId) = List.range 25 := by decide +kernel

theorem zkLeanSemBook_ncarry : zkLeanSemBook.srcs.all (fun s => s.ncarry == 0) = true := by decide +kernel

/-- The source of a derivable record is the book's source at its region number. -/
theorem src_at {src : SemSrc} (hsrc : src ∈ zkLeanSemBook.srcs) {r : BitVec 64}
    (hr : BitVec.ofNat 64 src.regionId = r) : zkLeanSemBook.srcs[r.toNat]? = some src := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hsrc
  have hid : (zkLeanSemBook.srcs.map fun s => s.regionId)[i]? = some src.regionId := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, he]; rfl
  rw [zkLeanSemBook_ids] at hid
  have hlen : zkLeanSemBook.srcs.length = 25 := by
    have := congrArg List.length zkLeanSemBook_ids
    rwa [List.length_map, List.length_range] at this
  have hi25 : i < 25 := hlen ▸ hi
  rw [List.getElem?_range hi25] at hid
  have : i = src.regionId := Option.some.inj hid
  have hr' : r.toNat = i := by
    rw [← hr, BitVec.toNat_ofNat, ← this, Nat.mod_eq_of_lt (by omega)]
  rw [hr', List.getElem?_eq_getElem hi, he]

section Runs
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap}

/-- **A derivable record is an evaluation of its region whose calls are derivable.** -/
theorem ran_eval {r a0 a1 f ret f' : BitVec 64} {cs : List (BitVec 64)} (h : Ran H Q mem ⟨r, a0, a1, f, ret, f', 0#64, cs⟩) :
    ∃ src, zkLeanSemBook.srcs[r.toNat]? = some src ∧ ∃ rs, (evalSrc src a0 a1 f [] rs).ret = ret ∧
      (evalSrc src a0 a1 f [] rs).status = 0#64 ∧
      ∀ qr ∈ (evalSrc src a0 a1 f [] rs).log, EnvLogOk mem (ScopedSemSponge H Q) (Ran H Q mem) qr := by
  cases h with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, _, hst, hcalls, hrep⟩ := hruns
    have hnc : src.ncarry = 0 := by simpa using List.all_eq_true.mp zkLeanSemBook_ncarry src hsrc
    have hcs : cs = [] := List.eq_nil_of_length_eq_zero (hcl.trans hnc)
    subst hcs
    refine ⟨src, src_at hsrc hreg, rs, hret, hst, fun qr hqr => ⟨hrep qr hqr, fun c hc => ?_⟩⟩
    apply hsub
    rw [← hcalls]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

/-- `ran_eval` at a region named by its source. -/
theorem ran_region {k : Nat} {src : SemSrc} (hsrc : zkLeanSemBook.srcs[k]? = some src) (hk : k < 25)
    {Spec : BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    (hev : ∀ a0 a1 f rs, (evalSrc src a0 a1 f [] rs).status = 0#64 →
      (∀ qr ∈ (evalSrc src a0 a1 f [] rs).log, EnvLogOk mem (ScopedSemSponge H Q) (Ran H Q mem) qr) →
      Spec a0 a1 (evalSrc src a0 a1 f [] rs).ret)
    {a0 a1 ret : BitVec 64} (h : Called (Ran H Q mem) (BitVec.ofNat 64 k) a0 a1 ret) : Spec a0 a1 ret := by
  obtain ⟨f, f', h⟩ := h
  obtain ⟨src', hs, rs, hret, hst, hlog⟩ := ran_eval h
  have hkn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hkn, hsrc] at hs
  obtain rfl := Option.some.inj hs
  rw [← hret]
  exact hev a0 a1 f rs hst hlog

/-! ## The leaves of the call graph and the self-recursive regions -/

theorem ran_openEntry {a0 b ret : BitVec 64} (h : Called (Ran H Q mem) 12#64 a0 b ret) : OpenEntrySpec mem a0 b ret :=
  ran_region (k := 12) rfl (by decide) (zlOpenEntrySrc_eval_sound mem _ _) h

theorem ran_premise {spec a1 ret : BitVec 64} (h : Called (Ran H Q mem) 13#64 spec a1 ret) :
    PremiseSpec mem (Ran H Q mem) spec a1 ret :=
  ran_region (k := 13) rfl (by decide) (zlGetPremiseSrc_eval_sound mem _ _) h

theorem ran_lvl {item b ret : BitVec 64} (h : Called (Ran H Q mem) 5#64 item b ret) :
    LvlCert H Q (Ran H Q mem) mem item b ret :=
  ran_region (k := 5) rfl (by decide) (zlCheckLvlSrc_eval_sound H Q mem _) h

theorem ran_leaf {item b ret : BitVec 64} (h : Called (Ran H Q mem) 6#64 item b ret) :
    ExprCert H Q (Ran H Q mem) mem item b ret :=
  ran_region (k := 6) rfl (by decide) (zlCheckExprLeafSrc_eval_sound H Q mem _) h

theorem ran_node {item b ret : BitVec 64} (h : Called (Ran H Q mem) 7#64 item b ret) :
    ExprCert H Q (Ran H Q mem) mem item b ret :=
  ran_region (k := 7) rfl (by decide) (zlCheckExprNodeSrc_eval_sound H Q mem _) h

theorem ran_cite {adv b ret : BitVec 64} (h : Called (Ran H Q mem) 8#64 adv b ret) :
    readHash4 mem ret = rowFact mem adv ∧ CiteCtxRow H Q (Ran H Q mem) mem adv b :=
  ran_region (k := 8) rfl (by decide)
    (Spec := fun adv b ret => readHash4 mem ret = rowFact mem adv ∧ CiteCtxRow H Q (Ran H Q mem) mem adv b)
    (fun a0 a1 f rs => zlCheckCiteAndCtxSrc_eval_sound H Q mem _ a0 a1 f rs) h

theorem ran_reflect {ref a1 ret : BitVec 64} (h : Called (Ran H Q mem) 15#64 ref a1 ret) :
    ReflectSpec (Ran H Q mem) mem ref ret :=
  ran_region (k := 15) rfl (by decide) (Spec := fun ref _ ret => ReflectSpec (Ran H Q mem) mem ref ret)
    (zlReflectSrc_eval_sound mem _ _) h

/-- **Every climb of a run climbs.** By induction on the depth in the state word. -/
theorem ran_climb : ∀ (n : Nat) {cur st ret : BitVec 64}, ((mem st).1 &&& 0xFFFF#64).toNat = n →
    Called (Ran H Q mem) 1#64 cur st ret → ClimbSpec H Q mem cur st ret := by
  intro n
  induction n with
  | zero =>
    intro cur st ret hn h
    have hs := ran_region (k := 1) rfl (by decide) (zlMerkleClimbSrc_eval_sound H Q mem _) h
    have hd : (mem st).1 &&& 0xFFFF#64 = 0#64 := BitVec.eq_of_toNat_eq hn
    obtain ⟨hi, hr⟩ := hs.1 hd
    refine ⟨[], ?_, ?_, ?_, ?_⟩
    · rw [hn]; rfl
    · rw [hn, hi]; decide
    · intro x hx; simp [merkleClimbBlocks] at hx
    · rw [hr]; rfl
  | succ n ih =>
    intro cur st ret hn h
    have hs := ran_region (k := 1) rfl (by decide) (zlMerkleClimbSrc_eval_sound H Q mem _) h
    have hd : (mem st).1 &&& 0xFFFF#64 ≠ 0#64 := by intro h0; rw [h0] at hn; simp at hn
    refine climb_tail hs hd fun cur' st' ret' hc hst => ih ?_ hc
    rw [hst, hn]; rfl

theorem ran_open {leaf req ret : BitVec 64} (h : Called (Ran H Q mem) 2#64 leaf req ret) : OpenContract H Q mem leaf req :=
  openContract_of_climb
    (ran_region (k := 2) rfl (by decide) (Spec := fun l r _ => OpenSpec (Ran H Q mem) mem l r)
      (zlMerkleOpenSrc_eval_sound mem _ _) h)
    (fun _ _ _ hc => ran_climb _ rfl hc)

/-- **Every bus chain of a run folds its ports.** By induction on the ports left. -/
theorem ran_bus : ∀ (n : Nat) {a0 st ret : BitVec 64}, (hi32 a0).toNat - (lo32 a0).toNat = n →
    Called (Ran H Q mem) 3#64 a0 st ret → BusChainSpec H Q mem a0 st ret := by
  intro n
  induction n with
  | zero =>
    intro a0 st ret hn h
    have hs := ran_region (k := 3) rfl (by decide) (zlBusPortChainSrc_eval_sound H Q mem _) h
    exact busChain_done hs (by omega)
  | succ n ih =>
    intro a0 st ret hn h
    have hs := ran_region (k := 3) rfl (by decide) (zlBusPortChainSrc_eval_sound H Q mem _) h
    exact busChain_tail hs (by omega) fun a0' st' ret' hc ha => ih (by omega) hc

/-- **Every accepted list comparison of a run relates its two lists.** By induction on the left handle. -/
theorem ran_lvlList {b : BitVec 64} (hL : LvlTableOk H Q mem b) : ∀ (n : Nat) {a0 ret : BitVec 64}, (lo32 a0).toNat = n →
    Called (Ran H Q mem) 16#64 a0 b ret →
    ListsRelated (lvlsAt mem b (lo32 a0).toNat) (lvlsAt mem b (hi32 a0).toNat) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a0 ret hn h
    have hs := ran_region (k := 16) rfl (by decide) (Spec := fun a0 b _ => LvlListEqSpec mem (Ran H Q mem) a0 b)
      (zlCheckLvlListEqSrc_eval_sound mem _ _) h
    refine lvlListEq_step hL (fun _ _ hc => ran_openEntry hc) (fun a r hlt hc => ih _ ?_ rfl hc) hs
    rw [← hn]; exact hlt

/-- Every lane of `R_4` in a run certifies its row and called for the next. -/
theorem ran_table {a0 b ret : BitVec 64} (h : Called (Ran H Q mem) 4#64 a0 b ret) : CheckTableSpec mem a0 b (Ran H Q mem) :=
  ran_region (k := 4) rfl (by decide) (Spec := fun a0 b _ => CheckTableSpec mem a0 b (Ran H Q mem))
    (zlCheckTableSrc_eval_sound mem _ _) h

theorem ran_portTree {a0 b ret : BitVec 64} (h : Called (Ran H Q mem) 24#64 a0 b ret) :
    PortTreeSpec H Q (Ran H Q mem) mem a0 b ret :=
  ran_region (k := 24) rfl (by decide) (zlPortTreeSrc_eval_sound H Q mem _) h

end Runs

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.ran_eval
  PanZk.ZkLean.SemVmBookSound.ran_open
  PanZk.ZkLean.SemVmBookSound.ran_bus
  PanZk.ZkLean.SemVmBookSound.ran_lvlList
  PanZk.ZkLean.SemVmBookSound.ran_table
  PanZk.ZkLean.SemVmBookSound.ran_portTree

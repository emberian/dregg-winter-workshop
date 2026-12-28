-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFoldSound

/-!
# Single-child 1-hop compression wrapper for bound RV64IMC / Portfolio-KV legs

`rvCfgWrapBook` (`ssq_rvcfg_wrap_v1`, `StateAbi ⟨4, 17⟩`, 10 regions) verifies ONE transparent
child proof (`StateAbi ⟨4, 17⟩`, e.g., an emitted `PortfolioKvLeg`, `KvLeg`, or `RvCfgLeg` proof)
via `TransparentMachine.machineBook` and re-emits its exact `(pre_root, post_root, outs[0..17])`
statement under pinned registration terms:

`outer_terms = H (H ⟨0x5353515752415031, 0, 0, 0⟩ inner_shape) inner_args`

An unwrapped proof of a guest exceeds `ClosingBook::room()` (4,608 word checks of region 7, 3,145,728 arena words) and can
exceed `ProgramCall::MAX_BYTES`, so it cannot settle on L1 by itself. This book is meant to bring it under both.

Its size grows with the child's: it absorbs the child's shape and evaluates every wired copy in it. No proof of this book has
been made. For the guest `ssq_lending_swap` (4,435 steps) the child's wiring lists 196,624 word copies, 196,608 of them the
operands of the multiplier (8,192 slots, 8 products of 3 words). `--descriptor` did not finish on that shape in 52 minutes.
Such a child needs its multiplier operands wired by stride, with a closed form that the verifier evaluates, or far fewer steps.
-/

namespace PanZk.Zkvm.SolanaSquared.RvCfgWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 2000000

def wrapTag : Word := 0x5353515752415031#64  -- "SSQWRAP1"
def entryId : Nat := 9
def bookName : String := "ssq_rvcfg_wrap_v1"

/-- Outer registration terms pinning the inner descriptor digest `shape` and inner arguments `args`. -/
def wrapTerms (H : Comp) (shape args : Dg) : Dg :=
  H (H ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape) args

/-- Copy `k` output words starting at offset `i` from the child's out record `guest` into a cons spine. -/
def copyOutsM (guest zero : W .u64) (i : Nat) : Nat → SemM (W .u64)
  | 0 => pure zero
  | n + 1 => do
    let w ← wordM guest (nameWords + outsAt + i)
    let tail ← copyOutsM guest zero (i + 1) n
    let cell ← consAllocW w tail
    pure cell.fromConsPtr

/-- Entry region `9`: cell `0` holds `(base, _)` pointing to the inner child proof's main block.
Pins the inner descriptor digest (`shape`), inner arguments (`args`), fixed header fields
(`entry_region = 0`, `arg0 = 0`, `arg1 = 0`, `fuel_limit = 2^32`, `outcome = 0`), `pre_root`,
`settled_root`, and all 17 bound outputs. -/
def wrapEntry : SemM (W .u64) := do
  let zero ← constW 0#64
  let fuel ← constW 0x100000000#64
  let (base, _) ← consReadW zero.toConsPtr
  let guest ← childM base
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let args ← fourM (fun i => wordM guest (nameWords + i)) instAt
  let tag ← constW wrapTag
  let h0 ← hashD ⟨tag, zero, zero, zero⟩ shape
  let terms ← hashD h0 args
  sameD terms (dwAt 6)
  requireEqW (← wordM guest (nameWords + 0)) zero
  requireEqW (← wordM guest (nameWords + 1)) zero
  requireEqW (← wordM guest (nameWords + 2)) zero
  requireEqW (← wordM guest (nameWords + 3)) fuel
  requireEqW (← wordM guest (nameWords + 10)) zero
  let pre ← fourM (fun i => wordM guest (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let post ← fourM (fun i => wordM guest (nameWords + i)) settledAt
  let root ← allocD post
  let outs ← copyOutsM guest zero 0 17
  let ret ← consAllocW root.fromHashPtr outs
  pure ret.fromConsPtr

def rvCfgWrapBook : SemBook :=
  { name := bookName
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := machineBook.srcs ++ [SemM.regionC entryId "rvcfg_wrap" 1 8 wrapEntry] }

def emit (dest : String) : IO Unit :=
  IO.FS.writeBinFile dest (encodeStateBook rvCfgWrapBook ⟨4, 17⟩)

/-! ## Whole-book soundness of `rvCfgWrapBook` -/

section Soundness
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Verified child execution at heap `base`. -/
structure CheckedChild (C : SRec → Prop) (mem : Heap) (base : Word) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  run : ∃ f f', C ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩

/-- Output stream of the child verifier at `base`. -/
def stated (mem : Heap) (base : Word) : Nat → Word :=
  heapStream mem (base + (mem (base + 4#64)).2)

/-- Property proved by an accepted entry run of `rvCfgWrapBook`. -/
def Wrapped (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre terms : Dg) (ret : Word) : Prop :=
  let base := (mem 0#64).1
  let s := stated mem base
  let shape := dgS s 0
  let args := dgS s (nameWords + instAt)
  CheckedChild C mem base ∧
  terms = wrapTerms H shape args ∧
  Q ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape ∧
  Q (H ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape) args ∧
  s (nameWords + 0) = 0#64 ∧
  s (nameWords + 1) = 0#64 ∧
  s (nameWords + 2) = 0#64 ∧
  s (nameWords + 3) = 0x100000000#64 ∧
  s (nameWords + 10) = 0#64 ∧
  dgS s (nameWords + preAt) = pre ∧
  dgS s (nameWords + settledAt) = recAt mem (mem ret).1 ∧
  ∀ j < 17, spineWord mem (mem ret).2 j = s (nameWords + outsAt + j)

private theorem spine_succ (mem : Heap) (p : Word) (i : Nat) :
    spinePtr mem p (i + 1) = spinePtr mem (mem p).2 i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun q => (mem q).2) ih

theorem copyOutsM_bwp (k i : Nat) {guest z : W .u64} (hg : guest.id < n) (hz : z.id < n) :
    SemBWP mem sponge C V g true n es (copyOutsM guest z i k) (fun ret m _ =>
      n ≤ m ∧ ret.id < m ∧ ∀ j < k,
        spineWord mem (V ret.id) j = heapStream mem (V guest.id) (nameWords + outsAt + (i + j))) := by
  induction k generalizing i n es with
  | zero => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hz, by simp⟩
  | succ k ih =>
    unfold copyOutsM
    bfrag wordM_bwp hg _ with w hw
    bfrag ih _ (by omega) (by omega) with tail ht
    bstep cell hc
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j hj => ?_⟩
    cases j with
    | zero => simp only [W.fromConsPtr, spineWord, spinePtr, hc, Nat.add_zero]; exact hw
    | succ j =>
      simp only [W.fromConsPtr, spineWord, spine_succ, hc]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ht j (by omega)

theorem wrapEntry_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es wrapEntry (fun w _ _ =>
      Wrapped H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)) := by
  unfold wrapEntry
  bstep zero hz
  bstep fuel hfuel
  bstep base hb
  bfrag childM_bwp (by wlt) with guest hguest
  obtain ⟨ge, gl, gc, gv⟩ := hguest
  bfrag fourM_bwp (by omega) _ _ with shape hshape
  bfrag fourM_bwp (by omega) _ _ with args hargs
  bstep tag htag
  bfrag hashD_bwp hs (by dlt) (by dlt) with h0 hh0
  bfrag hashD_bwp hs (by dlt) (by dlt) with terms hterms
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, et⟩
  bfrag wordM_bwp (by omega) _ with wEnt hwEnt
  bstep okEnt hokEnt
  bfrag wordM_bwp (by omega) _ with wA0 hwA0
  bstep okA0 hokA0
  bfrag wordM_bwp (by omega) _ with wA1 hwA1
  bstep okA1 hokA1
  bfrag wordM_bwp (by omega) _ with wFuel hwFuel
  bstep okFuel hokFuel
  bfrag wordM_bwp (by omega) _ with status hst
  bstep ok hok
  bfrag fourM_bwp (by omega) _ _ with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  bfrag fourM_bwp (by omega) _ _ with post hpost
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag copyOutsM_bwp _ _ (by omega) (by omega) with outs hout
  bstep ret er
  refine .pure fun _ _ _ => ?_
  have hbase : V base.1.id = (mem 0#64).1 := by simpa only [W.toConsPtr, hz] using hb.1
  rw [hbase] at ge gl gc gv
  have htagD : DW.v V ⟨tag, zero, zero, zero⟩ = ⟨wrapTag, 0#64, 0#64, 0#64⟩ := Dg.ext htag hz hz hz
  obtain ⟨eh0, qh0⟩ := hh0
  obtain ⟨etm, qtm⟩ := hterms
  rw [htagD, hshape, gv] at eh0 qh0
  rw [eh0, hargs, gv] at etm qtm
  rw [gv] at hwEnt hwA0 hwA1 hwFuel hst hpre hpost
  simp only [gv, Nat.zero_add] at hout
  refine ⟨⟨ge, gl, gc⟩, ?_, qh0, qtm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (et rfl).symm.trans etm
  · exact hwEnt.symm.trans (hokEnt.trans hz)
  · exact hwA0.symm.trans (hokA0.trans hz)
  · exact hwA1.symm.trans (hokA1.trans hz)
  · exact hwFuel.symm.trans (hokFuel.trans hfuel)
  · exact hst.symm.trans (hok.trans hz)
  · exact hpre.symm.trans (epre rfl)
  · dsimp only [W.fromConsPtr, W.fromHashPtr] at er ⊢
    rw [er]
    exact hpost.symm.trans hroot.symm
  · dsimp only [W.fromConsPtr] at er ⊢
    rw [er]
    exact hout

theorem book_ids : rvCfgWrapBook.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots entryId "rvcfg_wrap" 1 8 wrapEntry
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem installed : IsMachine rvCfgWrapBook := by
  have h := has_of rvCfgWrapBook 10 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- **Whole-book soundness of `rvCfgWrapBook`**: an accepted entry run (`region = 9`, `status = 0`)
establishes `Wrapped`, binding the inner child verifier call, its pinned `(shape, args)` terms,
zero outcome, `pre_root`, `settled_root`, and all 17 output words. -/
theorem rvCfgWrap_sound (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem rvCfgWrapBook mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    Wrapped H Q (BookSem rvCfgWrapBook mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  have hentry := (has_of rvCfgWrapBook 10 (by decide) book_ids 9
    (SemM.regionC entryId "rvcfg_wrap" 1 8 wrapEntry) rfl).unique
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have he := hentry src hsrc (hid.trans region)
    subst he
    obtain ⟨hc, _, _, _⟩ := semRegionC_no_slots entryId "rvcfg_wrap" 1 8 wrapEntry
    have hnc : (SemM.regionC entryId "rvcfg_wrap" 1 8 wrapEntry).ncarry = 8 := by rw [hc]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entryId "rvcfg_wrap" 1 8 wrapEntry) s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem rvCfgWrapBook mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c h => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, h⟩
    have key := (SemM.evalSrcC_wp entryId "rvcfg_wrap" 1 8 wrapEntry s.arg0 s.arg1 s.fuelIn s.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem rvCfgWrapBook mem sponge) qr) →
        Wrapped H Q (BookSem rvCfgWrapBook mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) ret)
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hd : ∀ j (_ : j + 3 < 8), DW.v V (dwAt (2 + j)) = dgAt s.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        exact ((wrapEntry_bwp hs (V := V) (es := es₁) (C := BookSem rvCfgWrapBook mem sponge)).weaken
          (Q := fun w _ _ => Wrapped H Q (BookSem rvCfgWrapBook mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) (V w.id))
          (fun _ _ _ _ h => by
            have a : DW.v V (dwAt 2) = dgAt s.carry 0 := hd 0 (by decide)
            have b : DW.v V (dwAt 6) = dgAt s.carry 4 := hd 4 (by decide)
            rwa [a, b] at h)).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
      (hstatus.trans ok)).2 hlog
    rw [hret] at key
    exact key

/-- Extract a genuine inner `TransparentMachine.IsProof` for the pinned descriptor `D`,
or produce an explicit descriptor-name collision. -/
theorem CheckedChild.proof {dom : UInt8} {base : Word} {D : List Word}
    (h : CheckedChild (BookSem rvCfgWrapBook mem (realSponge 12 dom)) mem base)
    (name : dgS (stated mem base) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : Child) (hD : describes D c = true) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : TransparentRun.Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → stated mem base (nameWords + j) = S 0 w :=
  called_proof installed h.even h.low h.run name c hD

end Soundness

#assert_std_axioms copyOutsM_bwp wrapEntry_bwp installed rvCfgWrap_sound CheckedChild.proof

end PanZk.Zkvm.SolanaSquared.RvCfgWrap

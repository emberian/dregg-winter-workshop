-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBook
import PanZk.Zkvm.FpPcsLinkSound
import PanZk.Zkvm.SbpfChipletSound.OpTab
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (rOpTab rDecode opTable ctlOf opTabProg)
open PanZk.Zkvm.SbpfSparse (rOpen sparseEntrySrc sparseCallBook)
open PanZk.Zkvm.SbpfChipletSound (B64 wp_treadW4 opTable_norm opTable_row opTable_length)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false
set_option Elab.async false

/-! ## Symbolic metadata of outer regions (zero unfolding of `SemM` bodies!) -/

theorem entrySrc_meta : entrySrc.regionId = 24 ∧ entrySrc.cost = 1 ∧ entrySrc.ncarry = 8 := by
  have h := (semRegionC_no_slots 24 "evidence" 1 8 entry).1
  unfold entrySrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem runOneSrc_meta : runOneSrc.regionId = 25 ∧ runOneSrc.cost = 1 ∧ runOneSrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 25 "run" 1 4 runOne).1
  unfold runOneSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem touchesSrc_meta : touchesSrc.regionId = 26 ∧ touchesSrc.cost = 1 ∧ touchesSrc.ncarry = 7 := by
  have h := (semRegionC_no_slots 26 "touches" 1 7 touches).1
  unfold touchesSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem dataHeadSrc_meta : dataHeadSrc.regionId = 27 ∧ dataHeadSrc.cost = 1 ∧ dataHeadSrc.ncarry = 1 := by
  have h := (semRegionC_no_slots 27 "data_head" 1 1 dataHead).1
  unfold dataHeadSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem dataBlockSrc_meta : dataBlockSrc.regionId = 28 ∧ dataBlockSrc.cost = 1 ∧ dataBlockSrc.ncarry = 30 := by
  have h := (semRegionC_no_slots 28 "data_block" 1 30 dataBlock).1
  unfold dataBlockSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem opTabBothSrc_meta : opTabBothSrc.regionId = 29 ∧ opTabBothSrc.cost = 1 ∧ opTabBothSrc.ncarry = 1 := by
  have h := (semRegionC_no_slots 29 "op_table_pair" 1 1 opTabBoth).1
  unfold opTabBothSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem textSrc_meta : textSrc.regionId = 30 ∧ textSrc.cost = 1 ∧ textSrc.ncarry = 28 := by
  have h := (semRegionC_no_slots 30 "text" 1 28 text).1
  unfold textSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem accountSrc_meta : accountSrc.regionId = 31 ∧ accountSrc.cost = 1 ∧ accountSrc.ncarry = 12 := by
  have h := (semRegionC_no_slots 31 "account" 1 12 account).1
  unfold accountSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem positionSrc_meta : positionSrc.regionId = 32 ∧ positionSrc.cost = 1 ∧ positionSrc.ncarry = 2 := by
  have h := (semRegionC_no_slots 32 "position" 1 2 position).1
  unfold positionSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem distinctSrc_meta : distinctSrc.regionId = 33 ∧ distinctSrc.cost = 1 ∧ distinctSrc.ncarry = 6 := by
  have h := (semRegionC_no_slots 33 "distinct" 1 6 distinct).1
  unfold distinctSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem programSrc_meta : programSrc.regionId = 34 ∧ programSrc.cost = 1 ∧ programSrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 34 "program" 1 4 program).1
  unfold programSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem tailSrc_meta : tailSrc.regionId = 35 ∧ tailSrc.cost = 1 ∧ tailSrc.ncarry = 7 := by
  have h := (semRegionC_no_slots 35 "tail" 1 7 tail).1
  unfold tailSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem namesSrc_meta : namesSrc.regionId = 36 ∧ namesSrc.cost = 1 ∧ namesSrc.ncarry = 0 := by
  have h := (semRegionC_no_slots 36 "names" 1 0 names).1
  unfold namesSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem directorySrc_meta : directorySrc.regionId = 37 ∧ directorySrc.cost = 1 ∧ directorySrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 37 "directory" 1 4 directory).1
  unfold directorySrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem asksSrc_meta : asksSrc.regionId = 38 ∧ asksSrc.cost = 1 ∧ asksSrc.ncarry = 0 := by
  have h := (semRegionC_no_slots 38 "asks" 1 0 asks).1
  unfold asksSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem curveSrc_meta : curveSrc.regionId = 39 ∧ curveSrc.cost = 1 ∧ curveSrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 39 "curve" 1 4 curve).1
  unfold curveSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem reducesSrc_meta : reducesSrc.regionId = 40 ∧ reducesSrc.cost = 1 ∧ reducesSrc.ncarry = 8 := by
  have h := (semRegionC_no_slots 40 "reduces" 1 8 reduces).1
  unfold reducesSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem deployedSrc_meta : deployedSrc.regionId = 41 ∧ deployedSrc.cost = 1 ∧ deployedSrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 41 "deployed" 1 4 deployed).1
  unfold deployedSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem underSrc_meta : underSrc.regionId = 42 ∧ underSrc.cost = 1 ∧ underSrc.ncarry = 8 := by
  have h := (semRegionC_no_slots 42 "under" 1 8 under).1
  unfold underSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem climbSrc_meta : climbSrc.regionId = 43 ∧ climbSrc.cost = 1 ∧ climbSrc.ncarry = 6 := by
  have h := (semRegionC_no_slots 43 "climb" 1 6 climb).1
  unfold climbSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem assignSrc_meta : assignSrc.regionId = 44 ∧ assignSrc.cost = 1 ∧ assignSrc.ncarry = 4 := by
  have h := (semRegionC_no_slots 44 "assign" 1 4 assign).1
  unfold assignSrc; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- The regions of the book behind the machine's, in their order. -/
def outerSrcs : List SemSrc :=
  [entrySrc, runOneSrc, touchesSrc, dataHeadSrc, dataBlockSrc, opTabBothSrc, textSrc, accountSrc, positionSrc, distinctSrc, programSrc, tailSrc, namesSrc, directorySrc, asksSrc, curveSrc, reducesSrc, deployedSrc, underSrc, climbSrc, assignSrc]

theorem outerSrcs_meta : ∀ s ∈ outerSrcs,
    24 ≤ s.regionId ∧ s.regionId ≤ 44 ∧ s.cost = 1 ∧ s.ncarry ∈ [8, 4, 7, 1, 30, 28, 12, 2, 6, 0] := by
  intro s hs
  have go : ∀ {x : SemSrc} {r c nc : Nat}, s = x → x.regionId = r → x.cost = c → x.ncarry = nc →
      24 ≤ r → r ≤ 44 → c = 1 → nc ∈ [8, 4, 7, 1, 30, 28, 12, 2, 6, 0] →
      24 ≤ s.regionId ∧ s.regionId ≤ 44 ∧ s.cost = 1 ∧ s.ncarry ∈ [8, 4, 7, 1, 30, 28, 12, 2, 6, 0] := by
    intro x r c nc heq hr hc hnc h1 h2 h3 h4
    rw [heq, hr, hc, hnc]; exact ⟨h1, h2, h3, h4⟩
  simp only [outerSrcs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact go h entrySrc_meta.1 entrySrc_meta.2.1 entrySrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h runOneSrc_meta.1 runOneSrc_meta.2.1 runOneSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h touchesSrc_meta.1 touchesSrc_meta.2.1 touchesSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h dataHeadSrc_meta.1 dataHeadSrc_meta.2.1 dataHeadSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h dataBlockSrc_meta.1 dataBlockSrc_meta.2.1 dataBlockSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h opTabBothSrc_meta.1 opTabBothSrc_meta.2.1 opTabBothSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h textSrc_meta.1 textSrc_meta.2.1 textSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h accountSrc_meta.1 accountSrc_meta.2.1 accountSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h positionSrc_meta.1 positionSrc_meta.2.1 positionSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h distinctSrc_meta.1 distinctSrc_meta.2.1 distinctSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h programSrc_meta.1 programSrc_meta.2.1 programSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h tailSrc_meta.1 tailSrc_meta.2.1 tailSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h namesSrc_meta.1 namesSrc_meta.2.1 namesSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h directorySrc_meta.1 directorySrc_meta.2.1 directorySrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h asksSrc_meta.1 asksSrc_meta.2.1 asksSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h curveSrc_meta.1 curveSrc_meta.2.1 curveSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h reducesSrc_meta.1 reducesSrc_meta.2.1 reducesSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h deployedSrc_meta.1 deployedSrc_meta.2.1 deployedSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h underSrc_meta.1 underSrc_meta.2.1 underSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h climbSrc_meta.1 climbSrc_meta.2.1 climbSrc_meta.2.2 (by decide) (by decide) rfl (by decide)
  · exact go h assignSrc_meta.1 assignSrc_meta.2.1 assignSrc_meta.2.2 (by decide) (by decide) rfl (by decide)

/-- A region stands where its number says. -/
theorem outerSrcs_at {s : SemSrc} (hs : s ∈ outerSrcs) : outerSrcs[s.regionId - 24]? = some s := by
  simp only [outerSrcs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, entrySrc_meta.1]; rfl
  · rw [h, runOneSrc_meta.1]; rfl
  · rw [h, touchesSrc_meta.1]; rfl
  · rw [h, dataHeadSrc_meta.1]; rfl
  · rw [h, dataBlockSrc_meta.1]; rfl
  · rw [h, opTabBothSrc_meta.1]; rfl
  · rw [h, textSrc_meta.1]; rfl
  · rw [h, accountSrc_meta.1]; rfl
  · rw [h, positionSrc_meta.1]; rfl
  · rw [h, distinctSrc_meta.1]; rfl
  · rw [h, programSrc_meta.1]; rfl
  · rw [h, tailSrc_meta.1]; rfl
  · rw [h, namesSrc_meta.1]; rfl
  · rw [h, directorySrc_meta.1]; rfl
  · rw [h, asksSrc_meta.1]; rfl
  · rw [h, curveSrc_meta.1]; rfl
  · rw [h, reducesSrc_meta.1]; rfl
  · rw [h, deployedSrc_meta.1]; rfl
  · rw [h, underSrc_meta.1]; rfl
  · rw [h, climbSrc_meta.1]; rfl
  · rw [h, assignSrc_meta.1]; rfl

/-! ## Structural facts of `repeatedSparse` & `sbpfEvidenceBook` -/

theorem repeatedSparse_len : repeatedSparse.srcs.length = 24 := by
  simp [repeatedSparse, sparseCallBook, SbpfSyscalls.sysSrcs, SbpfCallRegions.recSrcs]

theorem repeatedSparse_len_lt : repeatedSparse.srcs.length < 2 ^ 64 := by
  rw [repeatedSparse_len]; decide

theorem repeatedSparse_ne_nil : repeatedSparse.srcs ≠ [] := by
  intro h; have := congrArg List.length h; rw [repeatedSparse_len] at this; cases this

theorem sp_regionC_regionId (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    (SP.regionC rid name cost ncarry p).regionId = rid := by
  unfold SP.regionC; dsimp only; split <;> rfl

theorem sp_regionC_cost (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    (SP.regionC rid name cost ncarry p).cost = cost := by
  unfold SP.regionC; dsimp only; split <;> rfl

theorem sp_regionC_ncarry (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    (SP.regionC rid name cost ncarry p).ncarry = ncarry := by
  unfold SP.regionC; dsimp only; split <;> rfl

theorem sp_regionC_ops (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    (SP.regionC rid name cost ncarry p).ops = (p.run { nvals := 2 + ncarry, nexts := 0, ops := [] }).2.ops.reverse := by
  unfold SP.regionC; dsimp only; split <;> rfl

theorem sp_regionC_ret (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    (SP.regionC rid name cost ncarry p).ret = (p.run { nvals := 2 + ncarry, nexts := 0, ops := [] }).1 := by
  unfold SP.regionC; dsimp only; split <;> rfl

theorem sparseEntrySrc_regionId : sparseEntrySrc.regionId = 0 := by
  unfold sparseEntrySrc SP.region; exact sp_regionC_regionId _ _ _ _ _

theorem sparseEntrySrc_cost : sparseEntrySrc.cost = 3 := by
  unfold sparseEntrySrc SP.region; exact sp_regionC_cost _ _ _ _ _

theorem sparseEntrySrc_ncarry : sparseEntrySrc.ncarry = 0 := by
  unfold sparseEntrySrc SP.region; exact sp_regionC_ncarry _ _ _ _ _

private theorem repeatedEntry_ops_congr {s t : SemSrc} (h : s.ops = t.ops) :
    (repeatedEntry s).ops = (repeatedEntry t).ops := by
  unfold repeatedEntry; rw [h]; rfl

def callsHaveCarry : SOp → Bool
  | .call _ _ _ _ cs _ => cs.length != 0
  | .callRow0 _ _ _ _ cs => cs.length != 0
  | _ => true

def oneRegionCheck (isHead : Bool) (s : SemSrc) : Bool :=
  let s' := if isHead then repeatedEntry s else s
  decide (s'.regionId < 24) &&
  (!(BitVec.ofNat 64 s'.regionId == 0#64) || s'.ncarry == 0) &&
  (isHead || BitVec.ofNat 64 s'.regionId != 0#64) &&
  (s'.ops.all callsHaveCarry) &&
  FpPcsLink.checksD [4, 8, 10, 16] 0 24 s' (FpPcsLink.regionRaw 0 s')

theorem oneRegionCheck_congr (isHead : Bool) {s t : SemSrc} (h : FpPcsLink.SameBody s t) :
    oneRegionCheck isHead s = oneRegionCheck isHead t := by
  have h' : FpPcsLink.SameBody (if isHead then repeatedEntry s else s) (if isHead then repeatedEntry t else t) := by
    cases isHead
    · exact h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, repeatedEntry_ops_congr h4, h5⟩
  have hchk := FpPcsLink.checksD_regionRaw_congr [4, 8, 10, 16] 0 24 h'
  obtain ⟨h1, _, h3, h4, _⟩ := h'
  unfold oneRegionCheck
  dsimp only
  rw [h1, h3, h4, hchk]

theorem oneRegionCheck_sp (isHead : Bool) (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat)
    (h : oneRegionCheck isHead (FpPcsLink.spRaw rid name cost ncarry p) = true) :
    oneRegionCheck isHead (SP.regionC rid name cost ncarry p) = true :=
  (oneRegionCheck_congr isHead (FpPcsLink.sp_regionC_sameBody rid name cost ncarry p)).trans h

def opTabProgOf (tbl : List (List B64)) : SemM (W .u64) := do
  let i ← arg0W
  let ver ← arg1W
  let tab ← carryInW 0
  let row ← treadW i tbl (.shift 0) 4
  let z ← constW 0#64
  let v0 ← SbpfChiplets.flagW ver 0
  let v1 ← SbpfChiplets.flagW ver 1
  let lo ← muxW v0 (row.getD 1 z) (row.getD 0 z)
  let hi ← muxW v0 (row.getD 3 z) (row.getD 2 z)
  let ctl ← muxW v1 hi lo
  let (have_, _) ← consReadW (← (tab +w i)).toConsPtr
  requireEqW have_ ctl
  let more ← (i <w (← constW 255#64))
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rOpTab)) (← addKW i 1#64) ver [tab]
  else constW 0#64

def opTabTail : List SOp :=
  [ .const 0#64
  , .shift 1 (.sll 63)
  , .shift 9 (.sar 63)
  , .shift 1 (.sll 62)
  , .shift 11 (.sar 63)
  , .mux 10 5 4
  , .mux 10 7 6
  , .mux 12 14 13
  , .add 2 0
  , .consRead 3 16
  , .xor 17 15
  , .isZero 19
  , .not 20
  , .and 3 21
  , .trap 22
  , .const 255#64
  , .ltu 0 23
  , .const (BitVec.ofNat 64 rOpTab)
  , .const 1#64
  , .add 0 26
  , .not 24
  , .and 3 24
  , .call 29 25 27 1 [2] true
  , .and 3 28
  , .const 0#64
  , .mux 24 30 32 ]

def opTabOps (tbl : List (List B64)) : List SOp :=
  .const (BitVec.allOnes 64) :: .tread 3 0 tbl (.shift 0) 4 :: opTabTail

def opTabSrcOf (tbl : List (List B64)) : SemSrc :=
  { regionId := rOpTab, name := "sbpf_op_table", cost := 1, ops := opTabOps tbl, ret := 33, slotBase := 0, ncarry := 1 }

theorem opTabProg_eq : opTabProg = opTabProgOf opTable := rfl

theorem opTabSrcOf_eq (tbl : List (List B64)) :
    SemM.regionC rOpTab "sbpf_op_table" 1 1 (opTabProgOf tbl) = opTabSrcOf tbl := by
  rw [(semRegionC_no_slots rOpTab "sbpf_op_table" 1 1 (opTabProgOf tbl)).1]
  rfl

private def SPAppend {α : Type} (p : SP α) : Prop :=
  ∀ nv nx pre,
    p.run { nvals := nv, nexts := nx, ops := pre } =
      let r := p.run { nvals := nv, nexts := nx, ops := [] }
      (r.1, { r.2 with ops := r.2.ops ++ pre })

private theorem spAppend_pure {α : Type} (x : α) : SPAppend (pure x) := fun _ _ _ => rfl
private theorem spAppend_emit (op : SOp) : SPAppend (SP.emit op) := fun _ _ _ => rfl
private theorem spAppend_emitE (op : SOp) : SPAppend (SP.emitE op) := fun _ _ _ => rfl

private theorem spAppend_bind {α β : Type} {p : SP α} {f : α → SP β}
    (hp : SPAppend p) (hf : ∀ x, SPAppend (f x)) : SPAppend (p >>= f) := by
  intro nv nx pre
  change (f (p.run { nvals := nv, nexts := nx, ops := pre }).1).run
      (p.run { nvals := nv, nexts := nx, ops := pre }).2 = _
  rw [hp nv nx pre]
  dsimp only
  let r := p.run { nvals := nv, nexts := nx, ops := [] }
  have h1 := hf r.1 r.2.nvals r.2.nexts (r.2.ops ++ pre)
  have h2 := hf r.1 r.2.nvals r.2.nexts r.2.ops
  change (f r.1).run { nvals := r.2.nvals, nexts := r.2.nexts, ops := r.2.ops ++ pre } = _
  rw [h1]
  change _ = (((f r.1).run { nvals := r.2.nvals, nexts := r.2.nexts, ops := r.2.ops }).1,
    { ((f r.1).run { nvals := r.2.nvals, nexts := r.2.nexts, ops := r.2.ops }).2 with
      ops := ((f r.1).run { nvals := r.2.nvals, nexts := r.2.nexts, ops := r.2.ops }).2.ops ++ pre })
  rw [h2]
  simp [List.append_assoc]

private theorem spAppend_remap (op : SOp) (ids : FpPcsLink.NatMap Nat) (offset base tw : Nat)
    (addr : FpPcsLink.NatMap Nat) : SPAppend (FpPcsLink.remap op ids offset base tw addr) := by
  cases op <;> simp only [FpPcsLink.remap, SP.const, SP.xor, SP.not, SP.and, SP.or, SP.shift,
    SP.add, SP.sub, SP.ltu, SP.isZero, SP.neZero, SP.bit0, SP.mux, SP.consAlloc, SP.hashAlloc,
    SP.callRow0, SP.hashAl, SP.extLinC, SP.extMul, SP.extFromWords, SP.addK]
  all_goals first
    | exact spAppend_emit _
    | exact spAppend_emitE _
    | exact spAppend_bind (spAppend_emit _) (fun _ => spAppend_bind (spAppend_emit _) (fun _ => spAppend_bind (spAppend_emit _) (fun _ => spAppend_emit _)))
    | exact spAppend_bind (spAppend_bind (spAppend_emit _) (fun _ => spAppend_emit _)) (fun _ => spAppend_emit _)

private theorem spAppend_regionOps (offset base tw : Nat) (moved : FpPcsLink.NatMap Unit) :
    ∀ (os : List SOp) (i : Nat) (ids addr : FpPcsLink.NatMap Nat),
      SPAppend (FpPcsLink.regionOps offset base tw moved os i ids addr)
  | [], _, _, _ => spAppend_pure _
  | op :: os, i, ids, addr => by
    unfold FpPcsLink.regionOps
    dsimp only
    have hcont : ∀ (addresses : FpPcsLink.NatMap Nat),
        SPAppend (match op with
          | .add a b => do
            let out ← SP.add (if (op.outs == 1 && moved.contains i) = true then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
            FpPcsLink.regionOps offset base tw moved os (i + op.outs) (FpPcsLink.pushOuts ids i out op.outs)
              (if (op.outs == 1 && moved.contains i) = true then addresses.insert i out else addresses)
          | .sub a b => do
            let out ← SP.sub (if (op.outs == 1 && moved.contains i) = true then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
            FpPcsLink.regionOps offset base tw moved os (i + op.outs) (FpPcsLink.pushOuts ids i out op.outs)
              (if (op.outs == 1 && moved.contains i) = true then addresses.insert i out else addresses)
          | _ => do
            let out ← FpPcsLink.remap op ids offset base tw addresses
            FpPcsLink.regionOps offset base tw moved os (i + op.outs) (FpPcsLink.pushOuts ids i out op.outs)
              (if (op.outs == 1 && moved.contains i) = true then addresses.insert i out else addresses)) := fun addresses => by
      cases op <;> exact spAppend_bind (by first | exact spAppend_emit _ | exact spAppend_remap _ _ _ _ _ _)
        (fun _ => spAppend_regionOps offset base tw moved os _ _ _)
    cases (FpPcsLink.uses op (op.outs == 1 && moved.contains i)).2 with
    | none => exact spAppend_bind (spAppend_pure _) hcont
    | some p =>
      cases hc : addr.contains p
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact spAppend_bind (spAppend_emit _) (fun _ => spAppend_bind (spAppend_pure _) hcont)
      · simp only [hc, ↓reduceIte]
        exact spAppend_bind (spAppend_pure _) hcont

private def opTabRelocTail : List SOp :=
  (FpPcsLink.regionRaw 0 (opTabSrcOf [])).ops.drop 2

private theorem opTab_addressOnly_eq (tbl : List (List B64)) :
    FpPcsLink.addressOnly (opTabSrcOf tbl) = FpPcsLink.addressOnly (opTabSrcOf []) := by
  unfold FpPcsLink.addressOnly opTabSrcOf opTabOps
  have hi0 : (.const (BitVec.allOnes 64) :: .tread 3 0 tbl (.shift 0) 4 :: opTabTail).foldl
      (fun n op => n + op.outs) (2 + 1) =
      (.const (BitVec.allOnes 64) :: .tread 3 0 [] (.shift 0) 4 :: opTabTail).foldl
      (fun n op => n + op.outs) (2 + 1) := by
    simp only [List.foldl_cons, SOp.outs]
  have hrev : ∀ (t : List (List B64)),
      (.const (BitVec.allOnes 64) :: .tread 3 0 t (.shift 0) 4 :: opTabTail).reverse =
      opTabTail.reverse ++ [.tread 3 0 t (.shift 0) 4, .const (BitVec.allOnes 64)] := by
    intro t; simp [List.reverse_cons, List.append_assoc]
  dsimp only
  rw [hi0, hrev tbl, hrev [], List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, SOp.outs, FpPcsLink.uses]

private theorem opTab_twistShift_eq (tbl : List (List B64)) :
    FpPcsLink.twistShift (opTabSrcOf tbl) = FpPcsLink.twistShift (opTabSrcOf []) := rfl

private theorem regionProg_run_fst (offset : Nat) (src : SemSrc) (s : PB) :
    ((FpPcsLink.regionProg offset src).run s).1 =
      (((FpPcsLink.regionOps offset (2 + src.ncarry) (FpPcsLink.twistShift src)
        (FpPcsLink.addressOnly src) src.ops (2 + src.ncarry) (FpPcsLink.initIds (2 + src.ncarry)) {}).run s).1.get src.ret).getD 0 := rfl

private theorem regionProg_run_snd (offset : Nat) (src : SemSrc) (s : PB) :
    ((FpPcsLink.regionProg offset src).run s).2 =
      ((FpPcsLink.regionOps offset (2 + src.ncarry) (FpPcsLink.twistShift src)
        (FpPcsLink.addressOnly src) src.ops (2 + src.ncarry) (FpPcsLink.initIds (2 + src.ncarry)) {}).run s).2 := rfl

private theorem regionOps_cons_step (offset base tw : Nat) (moved : FpPcsLink.NatMap Unit)
    (op : SOp) (ops : List SOp) (i : Nat) (ids addresses : FpPcsLink.NatMap Nat) :
    FpPcsLink.regionOps offset base tw moved (op :: ops) i ids addresses = (do
      let moveBase := op.outs == 1 && moved.contains i
      let addresses ← match (FpPcsLink.uses op moveBase).2 with
        | some p =>
          if addresses.contains p then pure addresses
          else do
            let absolute ← SP.add base ((ids.get p).getD 0)
            pure (addresses.insert p absolute)
        | none => pure addresses
      let out ← match op with
        | .add a b => SP.add (if moveBase then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
        | .sub a b => SP.sub (if moveBase then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
        | _ => FpPcsLink.remap op ids offset base tw addresses
      let addresses := if moveBase then addresses.insert i out else addresses
      let ids := FpPcsLink.pushOuts ids i out op.outs
      FpPcsLink.regionOps offset base tw moved ops (i + op.outs) ids addresses) := rfl

private theorem opTab_step1 (tw : Nat) (moved : FpPcsLink.NatMap Unit) (rest : List SOp) :
    (FpPcsLink.regionOps 0 3 tw moved (.const (BitVec.allOnes 64) :: rest) 3 (FpPcsLink.initIds 3) {}).run
        { nvals := 4, nexts := 0, ops := [] } =
      (FpPcsLink.regionOps 0 3 tw moved rest 4
          (FpPcsLink.pushOuts (FpPcsLink.initIds 3) 3 4 1)
          (if moved.contains 3 = true then ({} : FpPcsLink.NatMap Nat).insert 3 4 else {})).run
        { nvals := 5, nexts := 0, ops := [.const (BitVec.allOnes 64)] } := by
  rw [regionOps_cons_step]
  rfl

private theorem opTab_step2_tread (tw : Nat) (moved : FpPcsLink.NatMap Unit) (t : List (List B64))
    (addr : FpPcsLink.NatMap Nat) (rest : List SOp) :
    (FpPcsLink.regionOps 0 3 tw moved (.tread 3 0 t (.shift 0) 4 :: rest) 4
        (FpPcsLink.pushOuts (FpPcsLink.initIds 3) 3 4 1) addr).run
        { nvals := 5, nexts := 0, ops := [.const (BitVec.allOnes 64)] } =
      (FpPcsLink.regionOps 0 3 tw moved rest 8
          (FpPcsLink.pushOuts (FpPcsLink.pushOuts (FpPcsLink.initIds 3) 3 4 1) 4 5 4) addr).run
        { nvals := 9, nexts := 0, ops := [.tread 4 0 t (.shift 0) 4, .const (BitVec.allOnes 64)] } := by
  rw [regionOps_cons_step]
  rfl

private theorem opTab_step2 (tw : Nat) (moved : FpPcsLink.NatMap Unit) (t : List (List B64)) :
    let ids2 := FpPcsLink.pushOuts (FpPcsLink.pushOuts (FpPcsLink.initIds 3) 3 4 1) 4 5 4
    let addr1 : FpPcsLink.NatMap Nat := if moved.contains 3 = true then ({} : FpPcsLink.NatMap Nat).insert 3 4 else {}
    (FpPcsLink.regionOps 0 3 tw moved
        (.const (BitVec.allOnes 64) :: .tread 3 0 t (.shift 0) 4 :: opTabTail) 3 (FpPcsLink.initIds 3) {}).run
        { nvals := 4, nexts := 0, ops := [] } =
      (FpPcsLink.regionOps 0 3 tw moved opTabTail 8 ids2 addr1).run
        { nvals := 9, nexts := 0, ops := [.tread 4 0 t (.shift 0) 4, .const (BitVec.allOnes 64)] } := by
  intro ids2 addr1
  rw [opTab_step1, opTab_step2_tread]

private theorem opTab_regionRaw_eq (tbl : List (List B64)) :
    FpPcsLink.regionRaw 0 (opTabSrcOf tbl) =
      { FpPcsLink.regionRaw 0 (opTabSrcOf []) with
        ops := .const (BitVec.allOnes 64) :: .tread 4 0 tbl (.shift 0) 4 :: opTabRelocTail } := by
  unfold opTabRelocTail
  unfold FpPcsLink.regionRaw
  dsimp only
  simp only [regionProg_run_fst, regionProg_run_snd, opTab_addressOnly_eq tbl, opTab_twistShift_eq tbl]
  have h1 : (opTabSrcOf tbl).ncarry = 1 := rfl
  have h0 : (opTabSrcOf []).ncarry = 1 := rfl
  have hr1 : (opTabSrcOf tbl).ret = 33 := rfl
  have hr0 : (opTabSrcOf []).ret = 33 := rfl
  have ho1 : (opTabSrcOf tbl).ops = opTabOps tbl := rfl
  have ho0 : (opTabSrcOf []).ops = opTabOps [] := rfl
  have hid : (opTabSrcOf tbl).regionId = (opTabSrcOf []).regionId := rfl
  have hnm : (opTabSrcOf tbl).name = (opTabSrcOf []).name := rfl
  have hco : (opTabSrcOf tbl).cost = (opTabSrcOf []).cost := rfl
  have h21 : (2 : Nat) + 1 = 3 := rfl
  have h22 : (2 : Nat) + (1 + 1) = 4 := rfl
  rw [h1, h0, hr1, hr0, ho1, ho0, hid, hnm, hco, h21, h22]
  generalize FpPcsLink.addressOnly (opTabSrcOf []) = moved
  generalize FpPcsLink.twistShift (opTabSrcOf []) = tw
  dsimp only [opTabOps]
  rw [opTab_step2 tw moved tbl, opTab_step2 tw moved []]
  let ids2 := FpPcsLink.pushOuts (FpPcsLink.pushOuts (FpPcsLink.initIds 3) 3 4 1) 4 5 4
  let addr1 : FpPcsLink.NatMap Nat := if moved.contains 3 = true then ({} : FpPcsLink.NatMap Nat).insert 3 4 else {}
  rw [spAppend_regionOps 0 3 tw moved opTabTail 8 ids2 addr1 9 0 [.tread 4 0 tbl (.shift 0) 4, .const (BitVec.allOnes 64)]]
  rw [spAppend_regionOps 0 3 tw moved opTabTail 8 ids2 addr1 9 0 [.tread 4 0 [] (.shift 0) 4, .const (BitVec.allOnes 64)]]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero]

private theorem strip_cons_self {x : SOp} {xs l : List SOp} :
    FpPcsLink.strip (x :: xs) (x :: l) = FpPcsLink.strip xs l := by
  simp [FpPcsLink.strip]

private theorem matchOpsD_cons {dyn : List Nat} {offset len : Nat} {c : FpPcsLink.Ctx}
    {o : SOp} {os l : List SOp} :
    FpPcsLink.matchOpsD dyn offset len c (o :: os) l =
      match FpPcsLink.matchOpD dyn offset len c o l with
      | some x => FpPcsLink.matchOpsD dyn offset len x.1 os x.2
      | none => none := rfl

private theorem opTab_matchOps_eq (tbl : List (List B64)) :
    FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (FpPcsLink.start 1)
      (opTabOps tbl) (.const (BitVec.allOnes 64) :: .tread 4 0 tbl (.shift 0) 4 :: opTabRelocTail) =
    FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (FpPcsLink.start 1)
      (opTabOps []) (.const (BitVec.allOnes 64) :: .tread 4 0 [] (.shift 0) 4 :: opTabRelocTail) := by
  let c1 := ((FpPcsLink.start 1).bind 1).learn (FpPcsLink.start 1).n (some (BitVec.allOnes 64))
  have h0 : ∀ (t : List (List B64)),
      FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (FpPcsLink.start 1)
        (opTabOps t) (.const (BitVec.allOnes 64) :: .tread 4 0 t (.shift 0) 4 :: opTabRelocTail) =
      FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 c1
        (.tread 3 0 t (.shift 0) 4 :: opTabTail) (.tread 4 0 t (.shift 0) 4 :: opTabRelocTail) := fun _ => rfl
  have hm : ∀ (t : List (List B64)),
      FpPcsLink.matchOpD [4, 8, 10, 16] 0 24 c1
        (.tread 3 0 t (.shift 0) 4) (.tread 4 0 t (.shift 0) 4 :: opTabRelocTail) =
      some (c1.bind 4, opTabRelocTail) := by
    intro t
    have hplain : c1.plain 0 24 (.tread 3 0 t (.shift 0) 4) = some (.tread 4 0 t (.shift 0) 4) := rfl
    change (do
      let o' ← c1.plain 0 24 (.tread 3 0 t (.shift 0) 4)
      let r ← FpPcsLink.strip [o'] (.tread 4 0 t (.shift 0) 4 :: opTabRelocTail)
      some (c1.bind 4, r)) = _
    rw [hplain]
    change (do
      let r ← FpPcsLink.strip [.tread 4 0 t (.shift 0) 4] (.tread 4 0 t (.shift 0) 4 :: opTabRelocTail)
      some (c1.bind 4, r)) = _
    rw [strip_cons_self]
    rfl
  have step : ∀ (t : List (List B64)),
      FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (FpPcsLink.start 1)
        (opTabOps t) (.const (BitVec.allOnes 64) :: .tread 4 0 t (.shift 0) 4 :: opTabRelocTail) =
      FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (c1.bind 4) opTabTail opTabRelocTail := by
    intro t
    rw [h0 t, matchOpsD_cons, hm t]
  exact (step tbl).trans (step []).symm

theorem oneRegionCheck_false_eq (s t : SemSrc) (ht : FpPcsLink.regionRaw 0 s = t) :
    oneRegionCheck false s =
      (decide (s.regionId < 24) && (!(BitVec.ofNat 64 s.regionId == 0#64) || s.ncarry == 0) &&
       (false || BitVec.ofNat 64 s.regionId != 0#64) &&
       (s.ops.all callsHaveCarry) &&
       (t.regionId == 0 + s.regionId && t.cost == s.cost && t.ncarry == s.ncarry + 1 &&
        FpPcsLink.tame s.ops && FpPcsLink.tame t.ops &&
        match FpPcsLink.matchOpsD [4, 8, 10, 16] 0 24 (FpPcsLink.start s.ncarry) s.ops t.ops with
        | some c => c.ids[s.ret]? == some t.ret
        | none => false)) := by
  subst ht; rfl

/-- Symbolic `oneRegionCheck` for `rOpTab`: reduces to the empty table `[]` with zero `opTable` evaluation. -/
theorem opTab_oneRegionCheck (tbl : List (List B64)) :
    oneRegionCheck false (SemM.regionC rOpTab "sbpf_op_table" 1 1 (opTabProgOf tbl)) = true := by
  rw [opTabSrcOf_eq tbl]
  have heq : oneRegionCheck false (opTabSrcOf tbl) = oneRegionCheck false (opTabSrcOf []) := by
    rw [oneRegionCheck_false_eq _ _ (opTab_regionRaw_eq tbl),
        oneRegionCheck_false_eq _ _ (opTab_regionRaw_eq [])]
    generalize FpPcsLink.regionRaw 0 (opTabSrcOf []) = raw0
    dsimp only [opTabSrcOf]
    have ht1 : FpPcsLink.tame (opTabOps tbl) = FpPcsLink.tame (opTabOps []) := rfl
    have ht2 : FpPcsLink.tame (.const (BitVec.allOnes 64) :: .tread 4 0 tbl (.shift 0) 4 :: opTabRelocTail) =
        FpPcsLink.tame (.const (BitVec.allOnes 64) :: .tread 4 0 [] (.shift 0) 4 :: opTabRelocTail) := rfl
    have hall : (opTabOps tbl).all callsHaveCarry = (opTabOps []).all callsHaveCarry := rfl
    rw [hall, ht1, ht2, opTab_matchOps_eq tbl]
    generalize opTabRelocTail = rt
    rfl
  rw [heq]
  kernel_decide

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

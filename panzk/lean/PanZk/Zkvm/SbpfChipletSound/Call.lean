-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common
import PanZk.Zkvm.SbpfChipletDecode
import PanZk.Zkvm.SemBookWP

/-!
# `PanZk.Zkvm.SbpfChipletSound.Call`: `R_3` calls and returns

The call stack lives in arena records, so the contract is over a heap `mem` that answers the
lane's reads and allocations. `FramesAt` says when a frame word stands for a list of call frames,
`StAt` when a lane's inputs stand for a state of the word machine.

`call_lane`: what a lane of `sbpf_call` that does not trap has read, allocated and called.
`call_exec`: at a call or exit instruction, from inputs that stand for `s`, the lane performs
`SbpfWordSem.exec`: it steps to inputs that stand for the next state, or returns the final record.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-! ## Rules for branches -/

private theorem mask_not (b : Bool) : ~~~maskOf b = maskOf (!b) := by cases b <;> decide
private theorem mask_and2 (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide
private theorem mask_or2 (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by
  cases a <;> cases b <;> decide

/-- A `sem_if`: each branch runs under its own guard, then the results are joined. -/
theorem bwp_ifW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}
    {gVal : Bool} {n : Nat} {es : ESt} {R : Type} [SemBranchJoin R] {c : W .mask} {t f : SemM R} {b : Bool}
    {P Q : R → Nat → ESt → Prop} {Goal : R → Nat → ESt → Prop} (hc : c.id < n) (hv : V c.id = maskOf b)
    (ht : ∀ g' n0 es0, n < n0 → SemBWP mem sponge CallOk V g' (gVal && b) n0 es0 t P)
    (hf : ∀ g' n0 es0, n < n0 → SemBWP mem sponge CallOk V g' (gVal && !b) n0 es0 f Q)
    (hj : ∀ tv fv n1 es1 n2 es2, n < n1 → n1 ≤ n2 → P tv n1 es1 → Q fv n2 es2 →
      SemBWP mem sponge CallOk V g gVal n2 es2 (SemBranchJoin.join c tv fv) Goal) :
    SemBWP mem sponge CallOk V g gVal n es (ifW c t f) Goal := by
  unfold ifW
  refine (SemBWP.of_semWP (wp_notW hc)).step ?_
  intro nc n1 e1 _ ⟨a1, b1, _, v1⟩
  rw [hv, mask_not] at v1
  refine bwp_withGuard_bind (Nat.lt_trans hc a1) ?_
  intro g1 n2 e2 a2 _
  rw [hv, maskOf_getLsbD_zero]
  refine (ht g1 n2 e2 (by omega)).weaken ?_
  intro tv n3 e3 a3 hP
  refine bwp_withGuard_bind (by omega) ?_
  intro g2 n4 e4 a4 _
  rw [v1, maskOf_getLsbD_zero]
  refine (hf g2 n4 e4 (by omega)).weaken ?_
  intro fv n5 e5 a5 hQ
  exact hj tv fv n3 e3 n5 e5 (by omega) (by omega) hP hQ

/-- Four words under a bound. -/
def Below (n : Nat) (p : W .u64 × W .u64 × W .u64 × W .u64) : Prop :=
  p.1.id < n ∧ p.2.1.id < n ∧ p.2.2.1.id < n ∧ p.2.2.2.id < n

/-- The values of four words. -/
def vals4 (V : Nat → BitVec 64) (p : W .u64 × W .u64 × W .u64 × W .u64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 := (V p.1.id, V p.2.1.id, V p.2.2.1.id, V p.2.2.2.id)

/-- The four words of the hash record at `p`. -/
def rec4 (mem : Heap) (p : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  ((mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2)

private theorem wp_join4 {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {c : W .mask} {b : Bool}
    {t f : W .u64 × W .u64 × W .u64 × W .u64} (hc : c.id < n) (hv : V c.id = maskOf b) (ht : Below n t) (hf : Below n f) :
    SemWP V g gVal n es (SemBranchJoin.join c t f) (fun p n' _ =>
      n < n' ∧ Below n' p ∧ vals4 V p = if b then vals4 V t else vals4 V f) := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  obtain ⟨f0, f1, f2, f3⟩ := f
  obtain ⟨p0, p1, p2, p3⟩ := ht
  obtain ⟨q0, q1, q2, q3⟩ := hf
  dsimp only at p0 p1 p2 p3 q0 q1 q2 q3
  simp only [semBranchJoin_prod, semBranchJoin_wire, sem_bind_assoc, sem_pure_bind]
  refine (wp_muxW hc p0 q0).step ?_
  intro w0 n0 e0 _ ⟨a0, b0, _, v0⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro w1 n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro w2 n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro w3 n3 e3 _ ⟨a3, b3, _, v3⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b3⟩, ?_⟩
  rw [hv, maskOf_getLsbD_zero] at v0 v1 v2 v3
  unfold vals4
  dsimp only
  rw [v0, v1, v2, v3]
  cases b <;> rfl

private theorem bwp_read4 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}
    {n : Nat} {es : ESt} {c : W .mask} {b : Bool} {p : W .hashPtr} {f : SemM (W .u64 × W .u64 × W .u64 × W .u64)}
    {z : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64}
    (hc : c.id < n) (hv : V c.id = maskOf b) (hp : p.id < n)
    (hf : ∀ g' n0 es0, n < n0 → SemBWP mem sponge CallOk V g' (true && !b) n0 es0 f
      (fun q n' _ => Below n' q ∧ vals4 V q = z)) :
    SemBWP mem sponge CallOk V g true n es (ifW c (hashReadW p) f) (fun q n' _ =>
      n < n' ∧ Below n' q ∧ vals4 V q = if b then rec4 mem (V p.id) else z) := by
  refine bwp_ifW (P := fun q n' _ => Below n' q ∧ (b = true → vals4 V q = rec4 mem (V p.id))) hc hv ?_ hf ?_
  · intro g' n0 es0 h0
    refine (bwp_hashReadW (Nat.lt_trans hp h0)).weaken ?_
    intro q n1 _ _ ⟨_, c0, c1, c2, c3, hT, _⟩
    refine ⟨⟨c0, c1, c2, c3⟩, fun hb => ?_⟩
    obtain ⟨v0, v1, v2, v3⟩ := hT (by rw [hb]; rfl)
    unfold vals4 rec4
    rw [v0, v1, v2, v3]
  · intro tv fv n1 _ n2 es2 h1 h2 ⟨⟨p0, p1, p2, p3⟩, hP⟩ ⟨hB, hQ⟩
    refine (SemBWP.of_semWP (wp_join4 (by omega) hv ⟨by omega, by omega, by omega, by omega⟩ hB)).weaken ?_
    intro q n3 _ _ ⟨a3, b3, v3⟩
    refine ⟨by omega, b3, ?_⟩
    rw [v3]
    cases b
    · exact hQ
    · exact hP rfl

/-- `goW` under a guard that is off returns a word all the same. -/
private theorem wp_goW_id {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {next step frame opPtr cfg : W .u64} {regs : List (W .u64)}
    (hx : next.id < n) (hs : step.id < n) (hf : frame.id < n) (ho : opPtr.id < n) (hc : cfg.id < n)
    (hr : ∀ w ∈ regs, w.id < n) :
    SemWP V g gVal n es (goW next step regs frame opPtr cfg) (fun w n' _ => n < n' ∧ w.id < n') := by
  unfold goW
  refine (wp_consReadW hx).step ?_
  intro ⟨d, imm⟩ n1 e1 _ ⟨a1, b1, c1, _⟩
  dsimp only at b1 c1 ⊢
  refine (wp_extractFieldW b1 (by decide)).step ?_
  intro k n2 e2 _ ⟨a2, b2, _⟩
  refine (wp_callW b2 (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_trans (hr w h) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;> subst h <;> omega
  · intro w n3 e3 _ ⟨a3, b3, _⟩
    exact ⟨by omega, b3⟩

/-! ## The lane -/

/-- The words of the current frame record: `r10`, `return cell | depth << 32`, the previous frame
and the saved registers' record. Without a frame they are zero. -/
def frame4 (mem : Heap) (x : In) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  if x.frame ≠ 0#64 then rec4 mem x.frame else (0#64, 0#64, 0#64, 0#64)

/-- `regs` with `r6..r10` replaced. -/
def setHigh (regs : Nat → BitVec 64) (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (r10 : BitVec 64) :
    Nat → BitVec 64 := fun i =>
  if i = 6 then s.1 else if i = 7 then s.2.1 else if i = 8 then s.2.2.1 else if i = 9 then s.2.2.2
  else if i = 10 then r10 else regs i

/-- What a region of `callProgOf cellOf` knows of the cell `cellOf` finds for slot `pc`, when its lane is on `x` and a
CALLX: `Target t pc`. -/
def CellRule (mem : Heap) (sponge : SpongeRel) (x : In)
    (cellOf : SbpfChiplets.St → W .mask → W .u64 → W .u64 → SemM (W .u64)) (Target : BitVec 64 → BitVec 64 → Prop) : Prop :=
  ∀ (V : Nat → BitVec 64) (g : W .mask) (n : Nat) (es : ESt) (isReg : W .mask) (dec pc : W .u64) (b : Bool),
    Holds V x → 18 ≤ n → isReg.id < n → dec.id < n → pc.id < n → V isReg.id = maskOf b → V dec.id = (mem x.cfg).1 →
    SemBWP mem sponge (fun _ => True) V g true n es (cellOf st₀ isReg dec pc) (fun w n' _ =>
      n < n' ∧ w.id < n' ∧ (b = true → Target (V w.id) (V pc.id)))

/-- Over a whole table the cell is found by adding. -/
theorem wholeCell_rule (mem : Heap) (sponge : SpongeRel) (x : In) :
    CellRule mem sponge x (fun _ _ dec pc => (dec +w pc)) fun t pc => t = (mem x.cfg).1 + pc := by
  intro V g n es isReg dec pc b _ _ _ h1 h2 _ hd
  refine (SemBWP.of_semWP (wp_addW h1 h2)).weaken ?_
  intro w n' _ _ ⟨a, c, _, v⟩
  exact ⟨a, c, fun _ => by rw [v, hd]⟩

/-- What a lane of `R_3` does. An EXIT without a frame returns the final record. An EXIT with one
steps to the return cell with the saved registers. A call allocates a frame and steps to its
target. -/
def CallSpec (Target : BitVec 64 → BitVec 64 → Prop) (mem : Heap) (x : In) (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  let fr := frame4 mem x
  let v := x.opd 6
  let text := (mem (x.cfg + 1#64)).1
  let depth := fr.2.1 >>> 32 + 1#64
  if x.d.getLsbD 14 then
    if x.frame = 0#64 then rec4 mem ret = (x.regs 0, SbpfWordSem.zext32 (x.units + tick), x.opPtr, x.cfg)
    else StepsTo x (SbpfWordSem.zext32 fr.2.1) (x.units + tick) (setHigh x.regs (rec4 mem fr.2.2.2) fr.1)
      x.opPtr fr.2.2.1 ret log
  else
    (x.d.getLsbD 15 = true → text.toNat ≤ v.toNat ∧ ((v - text) >>> 3).toNat < (mem x.cfg).2.toNat) ∧
    depth.toNat < 64 ∧
    ∃ saved new target : BitVec 64,
      rec4 mem saved = (x.regs 6, x.regs 7, x.regs 8, x.regs 9) ∧
      rec4 mem new = (x.regs 10, depth <<< 32 ^^^ (x.cell + 1#64), x.frame, saved) ∧
      (if x.d.getLsbD 15 then Target target ((v - text) >>> 3) else target = x.d >>> 32) ∧
      StepsTo x target (x.units + tick)
        (setHigh x.regs (x.regs 6, x.regs 7, x.regs 8, x.regs 9) (x.regs 10 + (mem (x.cfg + 1#64)).2))
        x.opPtr new ret log

theorem call_wp {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {es : ESt} {x : In}
    {cellOf : SbpfChiplets.St → W .mask → W .u64 → W .u64 → SemM (W .u64)} {Target : BitVec 64 → BitVec 64 → Prop}
    (hcell : CellRule mem sponge x cellOf Target) (h : Holds V x) (h6 : x.idx 6 ≤ 11) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es (callProgOf cellOf) (fun w _ es' =>
      CallSpec Target mem x (V w.id) es'.log) := by
  unfold callProgOf
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hcfg : V st₀.cfg.id = x.cfg := h.cfg
  have hfrm : V st₀.frame.id = x.frame := h.frame
  have hopp : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hcel : V st₀.cell.id = x.cell := h.cell
  have hstp : V st₀.step.id = x.units := h.units
  have hreg : ∀ i < 11, V (st₀.regs.getD i st₀.imm).id = x.regs i := fun i hi => by
    rw [← h.regs i hi]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  have bd : st₀.d.id < 18 := by decide
  have bc : st₀.cfg.id < 18 := by decide
  have bf : st₀.frame.id < 18 := by decide
  have bo : st₀.opPtr.id < 18 := by decide
  have bl : st₀.cell.id < 18 := by decide
  have bs : st₀.step.id < 18 := by decide
  have br : ∀ i, (st₀.regs.getD i st₀.imm).id < 18 := fun i => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
    | _ + 11 => exact (show 17 < 18 by decide)
  have b0 := br 0; have b6 := br 6; have b7 := br 7; have b8 := br 8; have b9 := br 9; have b10 := br 10
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (by omega))).step ?_
  intro ai n1 e1 _ ⟨a1, _, c1, _, v1⟩
  rw [hdid] at v1
  refine (SemBWP.of_semWP (wp_operand h (by omega) h6 c1 v1)).step ?_
  intro v n2 e2 _ ⟨a2, c2, _, v2⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 14) (by decide) (by omega))).step ?_
  intro ex n3 e3 _ ⟨a3, c3, _, v3⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 15) (by decide) (by omega))).step ?_
  intro rg n4 e4 _ ⟨a4, c4, _, v4⟩
  rw [hdid] at v3 v4
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cl n5 e5 _ ⟨a5, c5, _, v5⟩
  rw [v3, mask_not] at v5
  dsimp only
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro s1 n6 e6 _ ⟨a6, c6, _, v6⟩
  rw [hstp] at v6
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro hf n7 e7 _ ⟨a7, c7, _, v7⟩
  rw [hfrm] at v7
  refine (bwp_read4 (z := (0#64, 0#64, 0#64, 0#64)) c7 v7 (p := st₀.frame.toHashPtr) (show st₀.frame.id < n7 by omega) ?_).step ?_
  · intro g' n0 es0 h0
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro z n1' _ _ ⟨_, cz, _, vz⟩
    refine SemBWP.pure fun _ _ _ => ⟨⟨cz, cz, cz, cz⟩, ?_⟩
    unfold vals4; dsimp only; rw [vz]
  intro ⟨f10, fRet, fPrev, fSaved⟩ n8 e8 _ ⟨a8, ⟨c80, c81, c82, c83⟩, v8⟩
  have v8 : vals4 V (f10, fRet, fPrev, fSaved) = frame4 mem x := by
    rw [v8, show V st₀.frame.toHashPtr.id = x.frame from hfrm]
    unfold frame4
    by_cases hz : x.frame = 0#64 <;> simp [hz]
  dsimp only at c80 c81 c82 c83 ⊢
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nf n9 e9 _ ⟨a9, c9, _, v9⟩
  rw [v7, mask_not] at v9
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro halt n10 e10 _ ⟨a10, c10, _, v10⟩
  rw [v3, v9, mask_and2] at v10
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro pop n11 e11 _ ⟨a11, c11, _, v11⟩
  rw [v3, v7, mask_and2] at v11
  refine (bwp_read4 (z := (x.regs 6, x.regs 7, x.regs 8, x.regs 9)) c11 v11 (p := fSaved.toHashPtr)
    (show fSaved.id < n11 by omega) ?_).step ?_
  · intro g' n0 es0 h0
    refine SemBWP.pure fun _ _ _ => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · unfold vals4; dsimp only
      rw [hreg 6 (by decide), hreg 7 (by decide), hreg 8 (by decide), hreg 9 (by decide)]
  intro ⟨s6, s7, s8, s9⟩ n12 e12 _ ⟨a12, ⟨c120, c121, c122, c123⟩, v12⟩
  dsimp only at c120 c121 c122 c123 ⊢
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro dt n13 e13 _ ⟨a13, c13, _, v13⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro dp n14 e14 _ ⟨a14, c14, _, v14⟩
  refine (bwp_consReadW (p := st₀.cfg.toConsPtr) (show st₀.cfg.id < n14 by omega)).step ?_
  intro ⟨dec, num⟩ n15 e15 _ ⟨a15, c15, c15', v15, _⟩
  obtain ⟨v15, v15'⟩ := v15 rfl
  rw [show V st₀.cfg.toConsPtr.id = x.cfg from hcfg] at v15 v15'
  dsimp only at c15 c15' v15 v15' ⊢
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro cf1 n16 e16 _ ⟨a16, c16, _, v16⟩
  rw [hcfg] at v16
  refine (bwp_consReadW (p := cf1.toConsPtr) (show cf1.id < n16 by omega)).step ?_
  intro ⟨text, bump⟩ n17 e17 _ ⟨a17, c17, c17', v17, _⟩
  obtain ⟨v17, v17'⟩ := v17 rfl
  rw [show V cf1.toConsPtr.id = x.cfg + 1#64 from v16] at v17 v17'
  dsimp only at c17 c17' v17 v17' ⊢
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro off n18 e18 _ ⟨a18, c18, _, v18⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro pc n19 e19 _ ⟨a19, c19, _, v19⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro k1 n20 e20 _ ⟨a20, c20, _, v20⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro k2 n21 e21 _ ⟨a21, c21, _, v21⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro k3 n22 e22 _ ⟨a22, c22, _, v22⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro k4 n23 e23 _ ⟨a23, c23, _, v23⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro badReg n24 e24 _ ⟨a24, c24, _, v24⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k64 n25 e25 _ ⟨a25, c25, _, v25⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro k5 n26 e26 _ ⟨a26, c26, _, v26⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro k6 n27 e27 _ ⟨a27, c27, _, v27⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro badDepth n28 e28 _ ⟨a28, c28, _, v28⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro k7 n29 e29 _ ⟨a29, c29, _, v29⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro ok n30 e30 _ ⟨a30, c30, _, v30⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n31 e31 _ ⟨a31, _, hreq⟩
  have hreq := hreq rfl
  rw [v30, v29, v28, v27, v26, v24, v23, v22, v21, v20, v5, v4, mask_not, mask_not, mask_or2, mask_and2, mask_and2,
    mask_or2, mask_not, maskOf_getLsbD_zero] at hreq
  -- The new frame.
  let NewF : W .u64 → Nat → ESt → Prop := fun w n' _ => w.id < n' ∧ (x.d.getLsbD 14 = false → ∃ saved : BitVec 64,
    rec4 mem saved = (x.regs 6, x.regs 7, x.regs 8, x.regs 9) ∧
    rec4 mem (V w.id) = (x.regs 10, V dp.id <<< 32 ^^^ (x.cell + 1#64), x.frame, saved))
  refine (bwp_ifW (P := NewF) (Q := fun w n' _ => w = fPrev ∧ n31 < n') (Goal := fun w n' _ => n31 < n' ∧ w.id < n' ∧
    (x.d.getLsbD 14 = true → V w.id = V fPrev.id) ∧ NewF w n' es) (by omega) v5 ?_ ?_ ?_).step ?_
  · intro g' n0 es0 h0
    refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
    intro sv m1 _ _ ⟨p1, q1, w1, _⟩
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro rt m2 _ _ ⟨p2, q2, _, w2⟩
    refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
    intro sh m3 _ _ ⟨p3, q3, _, w3⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro wd m4 _ _ ⟨p4, q4, _, w4⟩
    refine (bwp_hashAllocW (v3 := ⟨sv.id⟩) (by omega) (by omega) (by omega) (by dsimp only; omega)).step ?_
    intro nw m5 _ _ ⟨p5, q5, w5, _⟩
    refine SemBWP.pure fun _ _ _ => ⟨q5, fun hE => ?_⟩
    obtain ⟨w1, w1'⟩ := w1 (by rw [hE]; rfl)
    obtain ⟨w5, w5'⟩ := w5 (by rw [hE]; rfl)
    rw [hreg 6 (by decide), hreg 7 (by decide)] at w1
    rw [hreg 8 (by decide), hreg 9 (by decide)] at w1'
    rw [hreg 10 (by decide), w4, w3, w2, hcel] at w5
    rw [hfrm] at w5'
    refine ⟨V sv.id, ?_, ?_⟩
    · unfold rec4; rw [w1, w1']
    · unfold rec4; dsimp only; rw [w5, w5']; rfl
  · intro g' n0 es0 h0
    exact SemBWP.pure fun _ _ _ => ⟨rfl, h0⟩
  · intro tv fv m1 _ m2 _ p1 p2 ⟨q1, hN⟩ ⟨hq, p3⟩
    subst hq
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
    intro w m3 _ _ ⟨p4, q4, _, w4⟩
    rw [v5, maskOf_getLsbD_zero] at w4
    refine ⟨by omega, q4, fun hE => ?_, q4, fun hE => ?_⟩
    · rw [w4, hE]; rfl
    · rw [w4, hE]; exact hN hE
  intro nfr n32 e32 _ ⟨a32, c32, v32, _, w32⟩
  refine (hcell V _ _ _ rg dec pc (x.d.getLsbD 15) h (by omega) (by omega) (by omega) (by omega) v4 v15).step ?_
  intro tg n33 e33 _ ⟨a33, c33, v33⟩
  unfold succW
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro sc n34 e34 _ ⟨a34, c34, _, v34⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro target n35 e35 _ ⟨a35, c35, _, v35⟩
  unfold zext32W
  simp only [sem_bind_assoc]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m32 n36 e36 _ ⟨a36, c36, _, v36⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro zr n37 e37 _ ⟨a37, c37, _, v37⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro next n38 e38 _ ⟨a38, c38, _, v38⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro rb n39 e39 _ ⟨a39, c39, _, v39⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r10 n40 e40 _ ⟨a40, c40, _, v40⟩
  rw [hreg 10 (by decide)] at v39
  rw [v3, maskOf_getLsbD_zero] at v38 v40
  rw [v4, maskOf_getLsbD_zero, v34, hdid] at v35
  -- The words of the register file of the next slot.
  have hrb : ∀ w ∈ st₀.regs.take 6 ++ [s6, s7, s8, s9, r10], w.id < n40 := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · have : ∀ w ∈ st₀.regs.take 6, w.id < 18 := by decide
      exact Nat.lt_trans (this w hw) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e <;> subst e <;> omega
  have hrv : (st₀.regs.take 6 ++ [s6, s7, s8, s9, r10]).map (fun w => V w.id) =
      (List.range 11).map (setHigh x.regs (vals4 V (s6, s7, s8, s9)) (V r10.id)) := by
    show [V (2 + 0), V (2 + 1), V (2 + 2), V (2 + 3), V (2 + 4), V (2 + 5), V s6.id, V s7.id, V s8.id, V s9.id, V r10.id] = _
    rw [h.regs 0 (by decide), h.regs 1 (by decide), h.regs 2 (by decide), h.regs 3 (by decide), h.regs 4 (by decide),
      h.regs 5 (by decide)]
    rfl
  let Step : BitVec 64 → List (Query × Reply) → Prop := fun ret log =>
    StepsTo x (V next.id) (x.units + tick) (setHigh x.regs (vals4 V (s6, s7, s8, s9)) (V r10.id)) x.opPtr (V nfr.id) ret log
  refine (bwp_ifW
    (P := fun w n' _ => w.id < n' ∧ (x.d.getLsbD 14 = true → x.frame = 0#64 →
      rec4 mem (V w.id) = (x.regs 0, SbpfWordSem.zext32 (x.units + tick), x.opPtr, x.cfg)))
    (Q := fun w n' es' => w.id < n' ∧ (¬(x.d.getLsbD 14 = true ∧ x.frame = 0#64) → Step (V w.id) es'.log))
    (by omega) v10 ?_ ?_ ?_)
  · intro g' n0 es0 h0
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro km k1 _ _ ⟨i1, j1, _, y1⟩
    refine (SemBWP.of_semWP (wp_andW (a := s1) (b := km) (by omega) (by omega))).step ?_
    intro lo k2 _ _ ⟨i2, j2, _, y2⟩
    refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
    intro nw m2 _ _ ⟨p2, q2, w2, _⟩
    refine SemBWP.pure fun _ _ _ => ⟨q2, fun hE hF => ?_⟩
    obtain ⟨w2, w2'⟩ := w2 (by simp [hE, hF])
    rw [hreg 0 (by decide), y2, y1, v6] at w2
    rw [hopp, hcfg] at w2'
    unfold rec4; dsimp only; rw [w2, w2']; rfl
  · intro g' n0 es0 h0
    have hrb' := fun w hw => Nat.lt_trans (hrb w hw) h0
    by_cases hH : x.d.getLsbD 14 = true ∧ x.frame = 0#64
    · refine (SemBWP.of_semWP (wp_goW_id (by omega) (by omega) (by omega) (by omega) (by omega) hrb')).weaken ?_
      intro w m1 _ _ ⟨_, q1⟩
      exact ⟨q1, fun hn => absurd hH hn⟩
    · have hb : (true && !(x.d.getLsbD 14 && !decide (x.frame ≠ 0#64))) = true := by
        cases hE : x.d.getLsbD 14
        · rfl
        · have : x.frame ≠ 0#64 := fun hF => hH ⟨hE, hF⟩
          simp [this]
      rw [hb]
      refine (SemBWP.of_semWP (wp_goW (by omega) (by omega) (by omega) (by omega) (by omega) hrb')).weaken ?_
      intro w m1 e1 _ ⟨_, q1, cell, r, fuel, hl, hr⟩
      refine ⟨q1, fun _ => ⟨es0.log, cell, r, fuel, ?_, hr⟩⟩
      rw [hl, hrv, hopp, hcfg, v6]
  · intro tv fv m1 _ m2 e2 p1 p2 ⟨q1, hT⟩ ⟨q2, hS⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
    intro w m3 e3 _ ⟨_, _, hl, w3⟩
    rw [v10, maskOf_getLsbD_zero] at w3
    rw [hl]
    have hv8 : (V f10.id, V fRet.id, V fPrev.id, V fSaved.id) = frame4 mem x := v8
    unfold CallSpec
    dsimp only
    rw [← hv8]
    dsimp only
    rw [show V fSaved.toHashPtr.id = V fSaved.id from rfl] at v12
    rw [v14, v13] at hreq w32
    rw [v19, v18, v17, v15', v2, v25] at hreq
    rw [v19, v18, v17, v2] at v33
    rw [v17'] at v39
    have v35 : if x.d.getLsbD 15 = true then Target (V target.id) ((x.opd 6 - (mem (x.cfg + 1#64)).1) >>> 3)
        else V target.id = x.d >>> 32 := by
      cases hR : x.d.getLsbD 15 <;> rw [hR] at v35 v33
      · exact v35
      · rw [show V target.id = V tg.id from v35]; exact v33 rfl
    cases hE : x.d.getLsbD 14
    · rw [hE] at hreq w3 v11 v12 v38 v40 hS
      obtain ⟨saved, hs1, hs2⟩ := w32 hE
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, false_and, not_false_eq_true, forall_const] at w3 v12 v38 v40 hS ⊢
      refine ⟨?_, ?_, saved, V nfr.id, V target.id, hs1, hs2, v35, ?_⟩
      · intro hR
        rw [hR] at hreq
        simp only [Bool.and_true, Bool.not_or, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hreq
        exact ⟨by omega, hreq.1.2⟩
      · simp only [Bool.not_false, Bool.and_true, Bool.not_or, Bool.not_not, Bool.and_eq_true, decide_eq_true_eq] at hreq
        exact hreq.2
      · rw [w3, ← v39, ← v38, ← v40, ← v12]
        exact hS
    · by_cases hF : x.frame = 0#64
      · rw [w3, hE]
        simp only [hF, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact hT hE hF
      · have hfr := v32 hE
        rw [hE] at w3 v11 v12 v38 v40 hS
        simp only [hF, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_self, and_false, forall_const] at w3 v12 v38 v40 hS ⊢
        have hz : SbpfWordSem.zext32 (V fRet.id) = V next.id := by rw [v38, v37, v36]; rfl
        rw [w3, hz, ← v12, ← hfr, ← v40]
        exact hS

/-- What a lane of a family does, from its verification condition over a heap that answers it. -/
theorem lane_of_bwp {mem : Heap} {sponge : SpongeRel} {r : Nat} {name : String} {p : SemM (W .u64)} {x : In}
    {fuel : BitVec 64} {rs : List Reply} (Post : BitVec 64 → List (Query × Reply) → Prop)
    (hp : ∀ (V : Nat → BitVec 64) (es : ESt), Holds V x →
      SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es p (fun w _ es' => Post (V w.id) es'.log))
    (hok : (evalSrc (src r name p) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src r name p) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    Post (evalSrc (src r name p) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src r name p) x.cell x.units fuel x.carry rs).log :=
  (SemM.evalSrcC_wp r name 1 ncarry p x.cell x.units fuel x.carry rfl rs
    (fun ret log => (∀ q ∈ log, ReplyOk mem sponge q) → Post ret log)
    (fun V es h0 h1 hc _ => ⟨fun hlen hg hgv hAg hSt hL =>
      (hp V es (holds_of_carry h0 h1 hc)).hold hlen hg hgv hAg hSt fun q hq => ⟨hL q hq, fun _ _ => trivial⟩⟩)
    hok).2 hlog

/-- **`R_3`.** A lane that does not trap, whose reads and allocations the heap answers, does what
`CallSpec` says. -/
theorem call_lane {mem : Heap} {sponge : SpongeRel} {name : String}
    {cellOf : SbpfChiplets.St → W .mask → W .u64 → W .u64 → SemM (W .u64)} {Target : BitVec 64 → BitVec 64 → Prop} (x : In)
    (hcell : CellRule mem sponge x cellOf Target) (fuel : BitVec 64) (rs : List Reply) (h6 : x.idx 6 ≤ 11)
    (hok : (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    CallSpec Target mem x (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).log :=
  lane_of_bwp (CallSpec Target mem x) (fun _ _ h => call_wp hcell h h6) hok hlog

/-! ## The word machine's calls and returns -/

open PanZk.Zkvm.SbpfWordSem (Insn Frame Cfg Bytes Sys callBump zext32)
open PanZk.Zkvm.SbpfChipletDecode (ctlOfInsn)

/-- The frame word `w` stands for the call frames `frames`, innermost first: `0` for none, else a
record of the caller's `r10`, the return cell with the depth above it, the caller's own frame word
and the record of the saved registers. -/
def FramesAt (mem : Heap) (loc : Loc) (numSlots : BitVec 64) : BitVec 64 → List Frame → Prop
  | w, [] => w = 0#64
  | w, f :: rest => w ≠ 0#64 ∧ ∃ link prev saved : BitVec 64,
      rec4 mem w = (f.r10, link, prev, saved) ∧
      (link >>> 32).toNat = rest.length + 1 ∧ loc.At (zext32 link) f.retPc ∧ f.retPc < numSlots ∧
      rec4 mem saved = (f.r6, f.r7, f.r8, f.r9) ∧ FramesAt mem loc numSlots prev rest

/-- The inputs `x` of a lane stand for the state `s` of the word machine configured by `cfg`, but
for the decoded slot, the RAM and the return data. The low half of `x.units` counts compute units;
its high half counts instructions, which the word machine does not. The decoded table is below
`2^32`. -/
structure StAt (mem : Heap) (cfg : Cfg) (loc : Loc) (x : In) (s : SbpfWordSem.St) : Prop where
  regs : ∀ i < 11, x.regs i = s.regs i
  units : zext32 x.units = s.cu
  cell : loc.At x.cell s.pc
  pc : s.pc < cfg.numSlots
  frames : FramesAt mem loc cfg.numSlots x.frame s.frames
  slots : mem x.cfg = (loc.dec, cfg.numSlots)
  text : mem (x.cfg + 1#64) = (cfg.textVaddr, callBump cfg)
  bound : ∀ c p, loc.At c p → p < cfg.numSlots → c.toNat < 2 ^ 32

/-- What the decoded slot of a call or an exit holds: the instruction's flags, a call's target
cell or the register of its target, and that the slot a call returns to exists. -/
def CallAt (cfg : Cfg) (loc : Loc) (x : In) (s : SbpfWordSem.St) (i : Insn) : Prop :=
  x.d.getLsbD 14 = (BitVec.ofNat 64 (ctlOfInsn cfg.ver i)).getLsbD 14 ∧
  x.d.getLsbD 15 = (BitVec.ofNat 64 (ctlOfInsn cfg.ver i)).getLsbD 15 ∧
  match i with
  | .callImm t => loc.At (x.d >>> 32) t ∧ t < cfg.numSlots ∧ s.pc + 1#64 < cfg.numSlots
  | .callReg r => x.idx 6 = r ∧ r ≤ 10 ∧ s.pc + 1#64 < cfg.numSlots
  | .exit => True
  | _ => False

/-- One `tick` is one compute unit, while the low half does not carry. -/
theorem units_tick {u : BitVec 64} (h : (zext32 u).toNat + 1 < 2 ^ 32) : zext32 (u + tick) = zext32 u + 1#64 := by
  have hz : ∀ v : BitVec 64, (zext32 v).toNat = v.toNat % 2 ^ 32 := fun v => by
    unfold zext32
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 32
  rw [hz] at h
  apply BitVec.eq_of_toNat_eq
  rw [hz, BitVec.toNat_add, BitVec.toNat_add, hz]
  simp only [tick, BitVec.toNat_ofNat]
  omega

/-- The flags of the three instructions. -/
theorem call_flags (ver : SbpfWordSem.Version) :
    (∀ t, (BitVec.ofNat 64 (ctlOfInsn ver (.callImm t))).getLsbD 14 = false ∧
      (BitVec.ofNat 64 (ctlOfInsn ver (.callImm t))).getLsbD 15 = false) ∧
    (∀ r, (BitVec.ofNat 64 (ctlOfInsn ver (.callReg r))).getLsbD 14 = false ∧
      (BitVec.ofNat 64 (ctlOfInsn ver (.callReg r))).getLsbD 15 = true) ∧
    (BitVec.ofNat 64 (ctlOfInsn ver .exit)).getLsbD 14 = true := by
  refine ⟨fun t => ?_, fun r => ?_, ?_⟩
  · show (BitVec.ofNat 64 (reg rCall + jImm + srcOne + needNext +
        (if ver.staticSyscalls then 0 else srcSys))).getLsbD 14 = false ∧
      (BitVec.ofNat 64 (reg rCall + jImm + srcOne + needNext +
        (if ver.staticSyscalls then 0 else srcSys))).getLsbD 15 = false
    cases ver <;> decide
  · show (BitVec.ofNat 64 (reg rCall + caReg + aBelow10 + needNext +
        (if ver.callxUsesDst then 0 else if ver.callxUsesSrc then aSrc else aImmReg))).getLsbD 14 = false ∧
      (BitVec.ofNat 64 (reg rCall + caReg + aBelow10 + needNext +
        (if ver.callxUsesDst then 0 else if ver.callxUsesSrc then aSrc else aImmReg))).getLsbD 15 = true
    cases ver <;> decide
  · show (BitVec.ofNat 64 (reg rCall + caExit)).getLsbD 14 = true
    decide

/-- The two halves of a frame's second word. -/
theorem link_halves {d r : BitVec 64} (hd : d.toNat < 2 ^ 32) (hr : r.toNat < 2 ^ 32) :
    (d <<< 32 ^^^ r) >>> 32 = d ∧ zext32 (d <<< 32 ^^^ r) = r := by
  have hi : ∀ (v : BitVec 64), v.toNat < 2 ^ 32 → ∀ i, 32 ≤ i → v.getLsbD i = false := fun v hv i h => by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h))
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi r hr (32 + i) (by omega)]
    by_cases h : i < 32
    · simp [show 32 + i < 64 by omega]
    · simp [show ¬ 32 + i < 64 by omega, hi d hd i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    have hm : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
      rw [show (0xFFFFFFFF#64) = bitMask64 32 from by decide, bitMask64_getLsbD 32 i (by decide) hi64]
    unfold zext32
    rw [BitVec.getLsbD_and, hm, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases h : i < 32
    · simp [h]
    · simp [h, hi r hr i (by omega)]

/-- The depth above the return cell is the number of frames. -/
theorem framesAt_depth {mem : Heap} {loc : Loc} {numSlots : BitVec 64} {x : In} {frames : List Frame}
    (h : FramesAt mem loc numSlots x.frame frames) : ((frame4 mem x).2.1 >>> 32).toNat = frames.length := by
  unfold frame4
  cases frames with
  | nil =>
    have h : x.frame = 0#64 := h
    simp [h]
  | cons f rest =>
    obtain ⟨hne, link, prev, saved, hr, hd, _⟩ := h
    rw [ite_eq_left hne, hr]
    exact hd

/-- Pushing a frame. The record is not at cell `0`: a frame's second word is at least `2 ^ 32`, and
cell `0`'s is a version. -/
theorem framesAt_push {mem : Heap} {loc : Loc} {numSlots w prev saved depth ret : BitVec 64} {f : Frame} {rest : List Frame}
    (h0 : (mem 0#64).2.toNat < 2 ^ 32) (hw : rec4 mem w = (f.r10, depth <<< 32 ^^^ ret, prev, saved))
    (hs : rec4 mem saved = (f.r6, f.r7, f.r8, f.r9)) (hd : depth.toNat = rest.length + 1) (hd64 : depth.toNat < 64)
    (hr : loc.At ret f.retPc) (hr32 : ret.toNat < 2 ^ 32) (hp : f.retPc < numSlots)
    (hrest : FramesAt mem loc numSlots prev rest) : FramesAt mem loc numSlots w (f :: rest) := by
  obtain ⟨h1, h2⟩ := link_halves (d := depth) (r := ret) (by omega) hr32
  refine ⟨fun hz => ?_, _, prev, saved, hw, by rw [h1]; exact hd, by rw [h2]; exact hr, hp, hs, hrest⟩
  subst hz
  have h3 : (mem 0#64).2 = depth <<< 32 ^^^ ret := congrArg (fun p => p.2.1) hw
  rw [← h3] at h1
  have h4 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h0] at h4
  omega

/-- A call links the new record to the running stack. The high half of
the old link supplies the depth, and the low half of the new link is
the address of the slot after this instruction. -/
theorem call_frames {mem : Heap} {cfg : Cfg} {loc : Loc} {x : In} {s : SbpfWordSem.St}
    (hs : StAt mem cfg loc x s) {new saved : BitVec 64}
    (h0 : (mem 0#64).2.toNat < 2 ^ 32)
    (hw : rec4 mem new = (x.regs 10, ((frame4 mem x).2.1 >>> 32 + 1#64) <<< 32 ^^^ (x.cell + 1#64), x.frame, saved))
    (sv : rec4 mem saved = (x.regs 6, x.regs 7, x.regs 8, x.regs 9))
    (limit : ((frame4 mem x).2.1 >>> 32 + 1#64).toNat < 64)
    (next : loc.At (x.cell + 1#64) (s.pc + 1#64)) (hp : s.pc + 1#64 < cfg.numSlots) :
    s.frames.length + 1 < SbpfWordSem.maxCallDepth ∧
    FramesAt mem loc cfg.numSlots new
      (⟨s.regs 6, s.regs 7, s.regs 8, s.regs 9, s.regs 10, s.pc + 1#64⟩ :: s.frames) := by
  have hdep := framesAt_depth hs.frames
  have hlt : ((frame4 mem x).2.1 >>> 32).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (frame4 mem x).2.1.isLt
    omega
  have hd : ((frame4 mem x).2.1 >>> 32 + 1#64).toNat = s.frames.length + 1 := by
    rw [BitVec.toNat_add, ← hdep]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨by unfold SbpfWordSem.maxCallDepth; omega,
    framesAt_push (depth := (frame4 mem x).2.1 >>> 32 + 1#64) (ret := x.cell + 1#64)
      (prev := x.frame) (saved := saved) h0 ?_ ?_ hd limit next (hs.bound _ _ next hp) hp hs.frames⟩
  · rw [hw, hs.regs 10 (by decide)]
  · rw [sv, hs.regs 6 (by decide), hs.regs 7 (by decide), hs.regs 8 (by decide), hs.regs 9 (by decide)]

/-- **`R_3` runs the word machine's calls and returns.** From inputs that stand for `s`, at a slot
that holds a call or an exit, a lane that does not trap takes `SbpfWordSem.exec`'s step: either it
steps to inputs that stand for the next state, with the RAM cursor and the configuration cell
unchanged, or `exec` ends the run and the lane returns the record of the final `r0`, the units
consumed and the RAM cursor. `h0` is what `R_0` checks of the version in cell `0`; `hcu` says the
unit count has room for this instruction's. `hnext` is of the cell after the slot's own, `htarget` of the
cell a CALLX finds. -/
theorem call_exec {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {loc : Loc} {s : SbpfWordSem.St} {i : Insn}
    {name : String} {cellOf : SbpfChiplets.St → W .mask → W .u64 → W .u64 → SemM (W .u64)}
    {Target : BitVec 64 → BitVec 64 → Prop} (ro : Bytes) (sys : Sys) (x : In) (hcell : CellRule mem sponge x cellOf Target)
    (htarget : ∀ t p, Target t p → p < cfg.numSlots → loc.At t p)
    (hnext : s.pc + 1#64 < cfg.numSlots → loc.At (x.cell + 1#64) (s.pc + 1#64)) (fuel : BitVec 64) (rs : List Reply)
    (h0 : (mem 0#64).2.toNat < 2 ^ 32) (hs : StAt mem cfg loc x s) (hcu : s.cu.toNat + 1 < 2 ^ 32)
    (hi : CallAt cfg loc x s i) (h6 : x.idx 6 ≤ 11)
    (hok : (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    let out := evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs
    (∃ (s' : SbpfWordSem.St) (x' : In), SbpfWordSem.exec cfg ro sys i s = some (.cont s') ∧ StAt mem cfg loc x' s' ∧
      x'.cfg = x.cfg ∧ x'.opPtr = x.opPtr ∧ x'.units = x.units + tick ∧
      StepsTo x x'.cell x'.units x'.regs x'.opPtr x'.frame out.ret out.log) ∨
    (∃ s' : SbpfWordSem.St, SbpfWordSem.exec cfg ro sys i s = some (.exit s') ∧
      rec4 mem out.ret = (s'.regs 0, s'.cu, x.opPtr, x.cfg)) := by
  have hc := call_lane x hcell fuel rs h6 hok hlog
  dsimp only
  generalize (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).ret = ret at hc ⊢
  generalize (evalSrc (src rCall name (callProgOf cellOf)) x.cell x.units fuel x.carry rs).log = log at hc ⊢
  have hb := hs.bound
  have hu : zext32 (x.units + tick) = s.cu + 1#64 := by rw [units_tick (by rw [hs.units]; exact hcu), hs.units]
  have hpc : s.pc.toNat < cfg.numSlots.toNat := hs.pc
  -- A call: the lane's target stands for `t`.
  have push : ∀ t : BitVec 64, x.d.getLsbD 14 = false → s.pc + 1#64 < cfg.numSlots → t < cfg.numSlots →
      (∀ c, (if x.d.getLsbD 15 then Target c ((x.opd 6 - (mem (x.cfg + 1#64)).1) >>> 3) else c = x.d >>> 32) → loc.At c t) →
      s.frames.length + 1 < SbpfWordSem.maxCallDepth ∧ ∃ x' : In,
        StAt mem cfg loc x' (SbpfWordSem.pushFrame cfg { s with cu := s.cu + 1#64 } (s.pc + 1#64) t) ∧
        x'.cfg = x.cfg ∧ x'.opPtr = x.opPtr ∧ x'.units = x.units + tick ∧
        StepsTo x x'.cell x'.units x'.regs x'.opPtr x'.frame ret log := by
    intro t hE hp1 ht htg
    unfold CallSpec at hc
    dsimp only at hc
    rw [hE] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨_, hd64, saved, new, target, hsv, hnw, htc, hst⟩ := hc
    replace htc := htg _ htc
    obtain ⟨room, frames⟩ := call_frames hs h0 hnw hsv hd64 (hnext hp1) hp1
    refine ⟨room,
      { x with cell := target, units := x.units + tick, frame := new,
               regs := setHigh x.regs (x.regs 6, x.regs 7, x.regs 8, x.regs 9) (x.regs 10 + (mem (x.cfg + 1#64)).2) },
      ?_, rfl, rfl, rfl, hst⟩
    refine { regs := ?_, units := ?_, cell := htc, pc := ht, frames := ?_, slots := hs.slots, text := hs.text, bound := hb }
    · intro j hj
      show setHigh _ _ _ j = if j = 10 then s.regs 10 + callBump cfg else s.regs j
      rw [hs.text, ← hs.regs 10 (by decide), ← hs.regs j hj]
      unfold setHigh
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
    · exact hu
    · exact frames
  obtain ⟨hf14, hf15, hi⟩ := hi
  cases i with
  | callImm t =>
    obtain ⟨htc, ht, hp1⟩ := hi
    have hE : x.d.getLsbD 14 = false := hf14.trans ((call_flags cfg.ver).1 t).1
    have hR : x.d.getLsbD 15 = false := hf15.trans ((call_flags cfg.ver).1 t).2
    obtain ⟨hl, x', hx⟩ := push t hE hp1 ht (fun c hc => by rw [hR] at hc; rw [show c = _ from hc]; exact htc)
    refine Or.inl ⟨_, x', ?_, hx⟩
    show (if t < cfg.numSlots ∧ s.frames.length + 1 < SbpfWordSem.maxCallDepth then _ else _) = _
    rw [ite_eq_left ⟨ht, hl⟩]
  | callReg r =>
    obtain ⟨hr, hr10, hp1⟩ := hi
    have hE : x.d.getLsbD 14 = false := hf14.trans ((call_flags cfg.ver).2.1 r).1
    have hR : x.d.getLsbD 15 = true := hf15.trans ((call_flags cfg.ver).2.1 r).2
    have hv : x.opd 6 = s.regs r := by
      unfold In.opd
      rw [hr, ite_eq_right (by omega), hs.regs r (by omega)]
    have hreg := hc
    unfold CallSpec at hreg
    dsimp only at hreg
    rw [hE] at hreg
    simp only [Bool.false_eq_true, ↓reduceIte] at hreg
    obtain ⟨hle, hlt⟩ := hreg.1 hR
    rw [hs.text, hv] at hle hlt
    rw [hs.slots] at hlt
    obtain ⟨hl, x', hx⟩ := push ((s.regs r - cfg.textVaddr) >>> 3) hE hp1 hlt (fun c hc => by
      rw [hR, hs.text, hv] at hc; exact htarget _ _ hc hlt)
    refine Or.inl ⟨_, x', ?_, hx⟩
    show (if s.frames.length + 1 < SbpfWordSem.maxCallDepth ∧ cfg.textVaddr ≤ s.regs r ∧
      (s.regs r - cfg.textVaddr) >>> 3 < cfg.numSlots then _ else _) = _
    rw [ite_eq_left ⟨hl, hle, hlt⟩]
  | exit =>
    have hE : x.d.getLsbD 14 = true := hf14.trans (call_flags cfg.ver).2.2
    unfold CallSpec at hc
    dsimp only at hc
    rw [hE] at hc
    simp only [↓reduceIte] at hc
    obtain ⟨regs, pc, cu, frames, m, rd, rp⟩ := s
    have hfr := hs.frames
    dsimp only at hfr hpc
    cases frames with
    | nil =>
      have hz : x.frame = 0#64 := hfr
      rw [ite_eq_left hz] at hc
      refine Or.inr ⟨_, rfl, ?_⟩
      rw [hc, hs.regs 0 (by decide), hu]
    | cons f rest =>
      obtain ⟨hne, link, prev, saved, hrec, hdp, hlk, hrp, hsv, hrest⟩ := hfr
      rw [ite_eq_right hne] at hc
      have h4 : frame4 mem x = (f.r10, link, prev, saved) := by
        unfold frame4; rw [ite_eq_left hne, hrec]
      rw [h4] at hc
      dsimp only at hc
      rw [hsv] at hc
      refine Or.inl ⟨_, { x with cell := zext32 link, units := x.units + tick, frame := prev,
                                    regs := setHigh x.regs (f.r6, f.r7, f.r8, f.r9) f.r10 }, rfl, ?_, rfl, rfl, rfl, hc⟩
      refine { regs := ?_, units := ?_, cell := hlk, pc := hrp, frames := hrest, slots := hs.slots, text := hs.text, bound := hb }
      · intro j hj
        have hj' := hs.regs j hj
        dsimp only at hj'
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact hj'
        | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
      · exact hu
  | _ => exact absurd hi id

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.bwp_ifW
  PanZk.Zkvm.SbpfChipletSound.wholeCell_rule
  PanZk.Zkvm.SbpfChipletSound.call_wp
  PanZk.Zkvm.SbpfChipletSound.call_lane
  PanZk.Zkvm.SbpfChipletSound.units_tick
  PanZk.Zkvm.SbpfChipletSound.link_halves
  PanZk.Zkvm.SbpfChipletSound.framesAt_push
  PanZk.Zkvm.SbpfChipletSound.call_exec

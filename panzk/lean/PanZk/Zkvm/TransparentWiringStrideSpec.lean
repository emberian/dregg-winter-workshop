-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentWiring
import PanZk.Zkvm.TransparentHidingWireSpec

/-! # Recorded carries give the original sum of bit weights

`copyWeights_spec` follows the registers of the actual VM computation. The
result at each original descriptor index is the sum over both endpoints,
all instances strictly below the count and all bits of the word. The carry
evaluator's final comparison excludes padding even in a partial last block.
-/

namespace PanZk.Zkvm.TransparentWiring

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open Dsig.BinField Dsig.Verifier Dsig.Compiler
open TransparentLinks (ceilLog2)

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

namespace Stride

/-- Only coordinate leaves are used by the carry evaluator. -/
def point (xs : List F.E) : Trace.Interp F.E :=
  ⟨fun i => xs.getD i.toNat 0, fun _ _ _ => 0, fun _ => 0, fun _ _ _ => 0⟩

theorem squares_spec {s : St F} (hs : Inv S s) {v : V} {x : F.E}
    (hv : Holds S s v x) (j : Nat) :
    Spec S s (squares v j) True (Val S s (sqIter x j)) := by
  induction j generalizing s v x with
  | zero => exact Spec.pure hs v ⟨hv, rfl, rfl⟩
  | succ j ih =>
    rw [squares, sqIter]
    refine Spec.bindT (mul_spec hs hv hv) ?_
    rintro w s' hE ⟨hw, hc, he⟩
    refine (ih hE.inv hw).conseq Iff.rfl ?_
    rintro v t _ ⟨h, c, e⟩
    exact ⟨h, c.trans hc, e.trans he⟩

private theorem get_reg {s : St F} {vs : Array V} {xs : Array F.E} {z : V}
    (h : HoldsL S s vs.toList xs.toList) (hz : Holds S s z 0) (i : Nat) :
    Holds S s (vs.getD i z) (xs.getD i 0) := by
  have hl := All₂.length h
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    ← Array.getElem?_toList, ← Array.getElem?_toList]
  by_cases hi : i < vs.toList.length
  · simpa only [List.getD_eq_getElem?_getD] using All₂.getD h z 0 i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact hz

private theorem lowerStep_spec {s : St F} (hs : Inv S s) {z : V} (hz : Holds S s z 0)
    {coords : Array V} {xs : List F.E} (hc : HoldsL S s coords.toList xs)
    {regs : Array V} {ys : Array F.E} (hr : HoldsL S s regs.toList ys.toList) (op : Trace.Step) :
    Spec S s (lowerStep z coords regs op) True (Val S s (op.eval (point xs) ys)) := by
  cases op with
  | leaf l =>
    cases l with
    | one => exact const_spec hs 1
    | coord i =>
      have hx : HoldsL S s coords.toList xs.toArray.toList := by simpa using hc
      have hi := get_reg hx hz i.toNat
      rw [Array.getD_eq_getD_getElem? (xs := xs.toArray), List.getElem?_toArray] at hi
      exact Spec.pure hs _ ⟨hi, rfl, rfl⟩
    | _ => exact Spec.pure hs z ⟨hz, rfl, rfl⟩
  | op a i j =>
    cases a with
    | mul => exact mul_spec hs (get_reg hr hz i) (get_reg hr hz j)
    | add => exact add_spec hs (get_reg hr hz i) (get_reg hr hz j)
    | sub =>
      simp only [Trace.Step.eval, Trace.Op.eval, Dsig.Piop.LawfulCommRing.sub_eq_add_neg, F.neg_eq]
      exact add_spec hs (get_reg hr hz i) (get_reg hr hz j)
  | frob j i => exact squares_spec hs (get_reg hr hz i) j

private theorem lower_spec {s : St F} (hs : Inv S s) {z : V} (hz : Holds S s z 0)
    {coords : Array V} {xs : List F.E} (hc : HoldsL S s coords.toList xs) (p : Array Trace.Step) :
    Spec S s (lower z coords p) True fun regs t =>
      HoldsL S t regs.toList (Trace.replay (point xs) p).toList ∧ Same s t := by
  generalize h : p.size = n
  induction n generalizing p with
  | zero =>
    rw [Array.size_eq_zero_iff.mp h]
    exact Spec.pure hs #[] ⟨.nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨q, op, rfl⟩ := Array.exists_push_of_size_eq_add_one h
    have hq := ih q (by simpa using h)
    rw [lower, Array.foldlM_push, Trace.replay_push]
    refine Spec.bindT hq ?_
    rintro regs s1 h1 ⟨hr, c1, e1⟩
    refine Spec.bindT (lowerStep_spec h1.inv (hz.mono h1) (HoldsL.mono h1 hc) hr op) ?_
    rintro v s2 h2 ⟨hv, c2, e2⟩
    refine Spec.pure h2.inv _ ⟨?_, c2.trans c1, e2.trans e1⟩
    rw [Array.toList_push, Array.toList_push]
    exact HoldsL.snoc (HoldsL.mono h2 hr) hv

/-- Every output in order, from a single shared program. In particular no
default register is read for the last descriptor. -/
theorem compile_spec {s : St F} (hs : Inv S s) {coords : List V} {xs : List F.E}
    (hc : HoldsL S s coords xs) (roots : List Trace.Tree) :
    Spec S s (compile coords roots) True fun out t =>
      (∀ i (hi : i < roots.length), Holds S t (out.getD i 0) (roots[i].eval (point xs))) ∧ Same s t := by
  unfold compile
  refine Spec.bindT (const_spec hs 0) ?_
  rintro z s1 h1 ⟨hz, c1, e1⟩
  have hco : HoldsL S s1 coords.toArray.toList xs := by simpa using HoldsL.mono h1 hc
  refine Spec.bindT (lower_spec h1.inv hz hco (Trace.linearizeAll roots).1) ?_
  rintro regs s2 h2 ⟨hr, c2, e2⟩
  refine Spec.pure h2.inv _ ⟨?_, c2.trans c1, e2.trans e1⟩
  intro i hi
  have lt : i < (Trace.linearizeAll roots).2.length := by rwa [Trace.linearizeAll_length]
  have hg := get_reg hr (hz.mono h2) ((Trace.linearizeAll roots).2.getD i 0)
  rw [← Trace.linearizeAll_eval (point xs) roots i hi]
  rw [show (Dsig.Piop.CommRingOps.zero : F.E) = 0 from rfl]
  simp only [Trace.linearizeAll] at lt hg ⊢
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
    Option.map_some, Option.getD_some] using hg

open WiringCSound (vec u_add u_ofNat vec_getElem vec_length)

/-- A coordinate slice that fits in the given point reads exactly that slice. -/
private theorem slice (xs : List F.E) (b n : UInt64)
    (h : b.toNat + n.toNat ≤ xs.length) (hl : xs.length < 2 ^ 64) :
    vec xs b n = (xs.drop b.toNat).take n.toNat := by
  apply List.ext_getElem
  · rw [vec_length, List.length_take, List.length_drop]; omega
  intro i hi _
  have hni := hi
  rw [vec_length] at hni
  have hu : (UInt64.ofNat i).toNat = i := u_ofNat (by omega)
  rw [vec_getElem, u_add (by omega), hu, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
  rfl

/-- Both endpoint computations in `StridedCopy.tree` use these same slices.
The bound on the count is a representation bound, not a power-of-two assumption. -/
theorem side_eval (r rho : List F.E) (k start stride count : Nat)
    (hk : k + 6 ≤ r.length) (hm : r.length ≤ 64) (hn : rho.length ≤ 64)
    (ha : start < 2 ^ 64) (hd : stride < 2 ^ 64) (hc : count < 2 ^ 64) :
    (side r.length k rho.length start stride count).eval (point (r ++ rho)) =
      WiringSums.stridedSide ((r.drop 6).take k) (r.take 6) rho start stride count 64 := by
  let x := r ++ rho
  let w := fun (_ : UInt64) => (0 : UInt64)
  have he : WiringCRecord.AtPoint (point x) x := fun _ => rfl
  have hH := WiringCRecord.evalHom he w
  have uk : k.toUInt64.toNat = k := u_ofNat (by omega)
  have um : r.length.toUInt64.toNat = r.length := u_ofNat (by omega)
  have un : rho.length.toUInt64.toNat = rho.length := u_ofNat (by omega)
  have ua : start.toUInt64.toNat = start := u_ofNat ha
  have ud : stride.toUInt64.toNat = stride := u_ofNat hd
  have uc : count.toUInt64.toNat = count := u_ofNat hc
  have lx : x.length = r.length + rho.length := List.length_append
  have h6 : (6 : UInt64).toNat = 6 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have xl : x.length < 2 ^ 64 := by omega
  have vb : vec x 0 6 = r.take 6 := by
    rw [slice _ _ _ (by omega) xl, h0, h6, List.drop_zero, List.take_append_of_le_length (by omega)]
  have vk : vec x 6 k.toUInt64 = (r.drop 6).take k := by
    rw [slice _ _ _ (by omega) xl, h6, uk]
    unfold x
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have vr : vec x r.length.toUInt64 rho.length.toUInt64 = rho := by
    rw [slice _ _ _ (by omega) xl, um, un]
    simp [x]
  obtain ⟨tail, e1, -, e3⟩ := WiringCSound.stridedSide_eq (WiringCRecord.envAt x w) []
    6 k.toUInt64 0 6 r.length.toUInt64 rho.length.toUInt64 start.toUInt64 stride.toUInt64
    count.toUInt64 64 (by simp) (by omega)
  have e2 := WiringCRecord.stridedSide_hom hH #[] 6 k.toUInt64 0 6 r.length.toUInt64
    rho.length.toUInt64 start.toUInt64 stride.toUInt64 count.toUInt64 64
  simp only [List.map_nil] at e2
  unfold side
  refine (WiringCRecord.top_hom hH _).trans ?_
  rw [e2, e1, e3]
  change WiringSums.stridedSide (vec x 6 k.toUInt64) (vec x 0 6)
    (vec x r.length.toUInt64 rho.length.toUInt64) _ _ _ 64 = _
  rw [vk, vb, vr, ua, ud, uc]

end Stride

/-- The explicit sum in `side`, once for the source and once for the destination. -/
def StridedCopy.weight (r rho : List F.E) (s : StridedCopy) : F.E :=
  let rk := (r.drop 6).take (ceilLog2 s.count)
  WiringSums.stridedSide rk (r.take 6) rho s.src s.srcStride s.count s.width +
    WiringSums.stridedSide rk (r.take 6) rho s.dst s.dstStride s.count s.width

theorem StridedCopy.tree_eval (r rho : List F.E) (s : StridedCopy)
    (hr : s.regular r.length) (hn : rho.length ≤ 64) :
    (s.tree r.length rho.length).eval (Stride.point (r ++ rho)) = s.weight r rho := by
  simp only [regular, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, -⟩, hk⟩, hm⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hd⟩, ht⟩, hu⟩ := hr
  have hc : s.count < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (WiringSpec.le_pow_ceilLog2 _) (Nat.pow_lt_pow_right (by decide)
      (show ceilLog2 s.count < 64 by omega))
  rw [tree, Trace.mkAdd_eval, Stride.side_eval r rho _ _ _ _ hk hm hn ha ht hc,
    Stride.side_eval r rho _ _ _ _ hk hm hn hd hu hc, weight, hw]
  rfl

/-- The registers consumed by `weightAt` for all regular copies. The coordinates
can be arbitrary field values, including the selector bits of any cover block. -/
theorem copyWeights_spec {s : St F} (hs : Inv S s) {r rho : List V} {R P : List F.E}
    (hr : HoldsL S s r R) (hp : HoldsL S s rho P) (hn : P.length ≤ 64)
    (ss : List StridedCopy) (hf : ss.all (StridedCopy.regular r.length)) :
    Spec S s (copyWeights r rho ss) True fun out t =>
      (∀ i (hi : i < ss.length), Holds S t (out.getD i 0) (ss[i].weight R P)) ∧ Same s t := by
  unfold copyWeights
  rw [All₂.length hr, All₂.length hp]
  rw [All₂.length hr] at hf
  refine (Stride.compile_spec hs (All₂.append hr hp) _).conseq Iff.rfl ?_
  rintro out t _ ⟨ho, same⟩
  refine ⟨fun i hi => ?_, same⟩
  have h := ho i (by simpa using hi)
  rw [List.getElem_map, StridedCopy.tree_eval R P _ (List.all_eq_true.mp hf _ (List.getElem_mem hi)) hn] at h
  exact h

/-- Bind the two endpoints to the existing expanded wiring specification.
Other lists do not enter its strided-copy arm. -/
def asWiring (n : Nat) (ss : List StridedCopy) : WiringSpec.Wiring :=
  { bitVars := n, stridedCopies := ss.map fun s =>
      ⟨s.src, s.srcStride, s.dst, s.dstStride, s.count, s.width⟩ }

theorem copyWeights_contrib {s : St F} (hs : Inv S s) {r rho : List V} {R P : List F.E}
    (hr : HoldsL S s r R) (hp : HoldsL S s rho P) (hn : P.length ≤ 64)
    (ss : List StridedCopy) (hf : ss.all (StridedCopy.regular r.length)) :
    Spec S s (copyWeights r rho ss) True fun out t =>
      (∀ i (hi : i < ss.length), Holds S t (out.getD i 0)
        ((asWiring P.length ss).contrib (.stridedCopy i)
          ((R.drop 6).take (ceilLog2 ss[i].count)) (R.take 6) P)) ∧ Same s t := by
  refine (copyWeights_spec hs hr hp hn ss hf).conseq Iff.rfl ?_
  rintro out t _ ⟨ho, same⟩
  refine ⟨fun i hi => ?_, same⟩
  simp only [WiringSpec.Wiring.contrib, asWiring, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some]
  exact ho i hi

/-- Sorting and placing the blocks preserves the original descriptor index and
its two variable counts. In particular the index is never the default of getD. -/
theorem placed_copy (W : Wiring) (b : Placed) (hb : b ∈ W.place.1) (i : Nat)
    (hi : b.kind = .stridedCopy i) :
    ∃ h : i < W.stridedCopies.length, b.bVars = ceilLog2 W.stridedCopies[i].width ∧
      b.vars = b.bVars + ceilLog2 W.stridedCopies[i].count := by
  unfold Wiring.place at hb
  have h := (TransparentHidingSpec.placed_mem _ _ b hb).resolve_left List.not_mem_nil
  rw [List.mem_mergeSort, hi] at h
  simp only [List.mem_append, List.mem_ite_nil_left, List.mem_singleton, Prod.mk.injEq,
    reduceCtorEq, false_and, and_false, false_or] at h
  rcases h with (h | h) | h
  · obtain ⟨⟨s, j⟩, hm, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq, Kind.stridedCopy.injEq] at h
      obtain ⟨rfl, hw, hc⟩ := h
      obtain ⟨hj, hs⟩ := List.mem_zipIdx' hm
      refine ⟨hj, ?_, ?_⟩
      · rw [← hs]; exact hw.symm
      · rw [← hs, ← hw]; exact hc.symm
    · contradiction
  · obtain ⟨⟨s, j⟩, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h <;> simp at h
  · obtain ⟨⟨s, j⟩, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h <;> simp at h

/-- At the lookup used by `weightAt`, the VM register holds the explicit sum
over the placed block's copy runs. High scaling by the block base is unchanged. -/
theorem placed_copyWeights {s : St F} (hs : Inv S s) {r rho : List V} {R P : List F.E}
    (hr : HoldsL S s r R) (hp : HoldsL S s rho P) (hn : P.length ≤ 64)
    (W : Wiring) (hf : W.stridedCopies.all (StridedCopy.regular r.length)) :
    Spec S s (copyWeights r rho W.stridedCopies) True fun out t =>
      (∀ b ∈ W.place.1, ∀ i, b.kind = .stridedCopy i →
        let rk := (R.drop b.bVars).take (b.vars - b.bVars)
        Holds S t (out.getD i 0)
          (WiringSpec.sumIdx ((asWiring P.length W.stridedCopies).runs (.stridedCopy i))
            fun k u => Dsig.Compiler.UniformRowBlockSound.eqVec rk k * WiringSpec.runVal (R.take b.bVars) P u))
      ∧ Same s t := by
  refine (copyWeights_contrib hs hr hp hn _ hf).conseq Iff.rfl ?_
  rintro out t _ ⟨ho, same⟩
  refine ⟨?_, same⟩
  intro b hb i hi
  obtain ⟨lt, hw, hk⟩ := placed_copy W b hb i hi
  have h := List.all_eq_true.mp hf _ (List.getElem_mem lt)
  have width : W.stridedCopies[i].width = 64 := by
    simp only [StridedCopy.regular, Bool.and_eq_true, beq_iff_eq] at h
    exact (by grind)
  have h6 : b.bVars = 6 := by rw [hw, width]; rfl
  have he := ho i lt
  rw [WiringSpec.contrib_runs _ _ _ _ _ (by intro h; contradiction)] at he
  dsimp only
  rw [hk, Nat.add_sub_cancel_left, h6]
  exact he

-- First and last word of the lending guest's six four-word products.
private def endpoints (n : Nat) : Wiring :=
  { bitVars := 33, segs := [(0, 32), (6945767424, 24)]
    stridedCopies := [⟨93568, 524288, 6945767424, 1536, n, 64⟩,
                      ⟨4479 * 64, 524288, 6945767424 + 23 * 64, 1536, n, 64⟩] }

-- Check that the actual weights builder skips both tables, including a
-- non-power-of-two count. A shifted endpoint must use the direct evaluator.
private def compact (n : Nat) : Bool :=
  let W := endpoints n
  let c := (build (F := bin192) {} (weights W)).1
  W.ok && c.blocks.length == 2 && c.blocks.all (·.2.2.isEmpty) &&
    W.stridedCopies.all (StridedCopy.regular c.r.length)

#guard compact 8192 && compact 4435
#guard !(StridedCopy.regular 24 ⟨93569, 524288, 6945767424, 1536, 8192, 64⟩)
#guard !(StridedCopy.regular 24 ⟨93568, 524288, 6945767424, 1536, 8192, 63⟩)
#guard !({ bitVars := 12, segs := [], stridedCopies := [⟨0, 64, 3968, 64, 3, 64⟩] : Wiring }.ok)

-- Exercise the entire weight, including its high factors and a nonempty
-- suffix. The two five-instance blocks occupy [0,512) and [512,1024).
-- The fixed word follows at 1024. The challenge stream selects one bit.
private def checkWeight (index pos expected : Nat) : Bool :=
  let W : Wiring :=
    { bitVars := 14, segs := [], fixedWords := [(115, 1)]
      stridedCopies := [⟨0, 1024, 8192, 1536, 5, 64⟩, ⟨64, 1024, 8256, 1536, 5, 64⟩] }
  let header := W.compactBytes.length :: leWords W.compactBytes
  let (out, st) := build (F := bin192) {} do
    let ch ← weights W
    weightAt W ch (← TransparentLinks.bitsPoint pos W.bitVars)
  let regs := TransparentRun.run st.prog fun stream off =>
    if stream == 0 then BitVec.ofNat 64 (header.getD off 0)
    else if stream == 1 && off % 3 == 0 && index.testBit (off / 3) then 1#64 else 0#64
  W.ok && regs.ok && out < regs.regs.length && decide (regs.x out = bin192.base expected)

#guard checkWeight (512 + 4 * 64 + 63) (8256 + 4 * 1536 + 63) 1
#guard checkWeight (512 + 4 * 64 + 63) (64 + 4 * 1024 + 63) 1
#guard checkWeight (4 * 64 + 63) (8256 + 4 * 1536 + 63) 0
#guard checkWeight (512 + 5 * 64 + 63) (8256 + 5 * 1536 + 63) 0
#guard checkWeight (1024 + 63) (115 * 64 + 63) 1

#assert_std_axioms Stride.compile_spec Stride.side_eval StridedCopy.tree_eval copyWeights_spec
  copyWeights_contrib placed_copy placed_copyWeights

end PanZk.Zkvm.TransparentWiring

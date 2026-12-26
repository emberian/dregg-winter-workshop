-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Cap
import SolanaLift.LastProof.Sections

/-!
# Executions with the circuit commitment computed by the program emitter

The image uses `Cap.capBytes p C H`. Its node array and the name used in
the accepted transcript are identified with the specification of the fixed
words of this circuit. The plan depths discharge the arithmetic checks in `planOf`.
The separate opening and known-read obligations remain explicit.
-/

namespace SolanaLift.LastProof.CircuitRuns

open Trjitt Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.LastProofSteps (Circuit Hashing colsOf pubOf)

set_option autoImplicit false

/-- One of the 32-byte nodes committed by the emitter, at the level specified
by the plan's fixed-word cap. -/
def fixedNode (p : Plan) (C : Circuit) (H : Hashing) : Nat → List UInt8 :=
  Cap.node (Cap.fixedLeaf C H (p.rounds[0]!).D) ((p.rounds[0]!).D - p.fixed.cap)

private theorem fixed_length (p : Plan) (C : Circuit) (H : Hashing) (i : Nat) :
    (fixedNode p C H i).length = 32 :=
  Cap.node_length _ (fun _ => Refine.sha256_length _) _ i

private theorem array_length (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 32) (n : Nat) :
    ((List.range n).flatMap f).length = 32 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.mul_succ]

private theorem read_nodes {M : Bytes} {f : Nat → List UInt8} {n : Nat}
    (hf : ∀ i, (f i).length = 32)
    (read : bytesAt M (adr 224) (32 * n) = (List.range n).flatMap f) :
    chunks M 224 n = (List.range n).map f := by
  unfold chunks
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have len : 32 * n = 32 * j + (32 + (32 * n - 32 * (j + 1))) := by omega
  rw [← Cap.slice_flatMap f 32 hf n j hj, ← read, len, bytesAt_add,
    List.drop_left' (bytesAt_length _ _ _), bytesAt_add, List.take_left' (bytesAt_length _ _ _), adr_add]

variable {p : Plan} {C : Circuit} {H : Hashing} {I : Bytes} {T : Nat → Ext}

/-- The first code of each supported plan meets the arithmetic conditions
used by the emitter. The column selection cannot change the code depth. -/
theorem cap_depth (size : p.k = C.k) (plan : p ∈ [plan6, plan7, plan8] ∨ MultiPlan p) :
    1 ≤ (p.rounds[0]!).D ∧ (p.rounds[0]!).D ≤ 27 ∧
    5 + C.k ≤ (p.rounds[0]!).D ∧ p.fixed.cap ≤ (p.rounds[0]!).D := by
  rw [← size]
  rcases plan with hp | ⟨q, hq, eq⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  · rw [eq]
    change 1 ≤ (q.rounds[0]!).D ∧ (q.rounds[0]!).D ≤ 27 ∧
      5 + q.k ≤ (q.rounds[0]!).D ∧ q.fixed.cap ≤ (q.rounds[0]!).D
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The fixed cap that the query code reads at the end of the root table has
exactly the specified number of nodes, and the node at each index is the
one computed from the fixed words. -/
theorem loaded_nodes (image : Installed (Cap.capBytes p C H) I)
    (depth : 1 ≤ (p.rounds[0]!).D ∧ (p.rounds[0]!).D ≤ 27 ∧
      5 + C.k ≤ (p.rounds[0]!).D ∧ p.fixed.cap ≤ (p.rounds[0]!).D) :
    (Cap.capBytes p C H).size = 32 * 2 ^ p.fixed.cap ∧
    chunks I 224 (2 ^ p.fixed.cap) = (List.range (2 ^ p.fixed.cap)).map (fixedNode p C H) := by
  obtain ⟨lo, hi, k, c⟩ := depth
  have bytes : (Cap.capBytes p C H).data.toList =
      (List.range (2 ^ p.fixed.cap)).flatMap (fixedNode p C H) := Cap.capBytes_eq p C H lo hi k c
  have size := congrArg List.length bytes
  rw [Array.length_toList, array_length _ (fixed_length p C H)] at size
  change (Cap.capBytes p C H).size = _ at size
  refine ⟨size, read_nodes (fixed_length p C H) ?_⟩
  have eq := congrArg (fun b : ByteArray => b.data.toList) (image.commitment p).1
  change (bytesAt I (adr 224) (Cap.capBytes p C H).size).toArray.toList =
    (Cap.capBytes p C H).data.toList at eq
  rwa [List.toList_toArray, size, bytes] at eq

/-- The verdict names the mathematical commitment and uses the circuit's own
size and column layout. It also identifies the roots and the actual nodes. -/
def Accepted (p : Plan) (C : Circuit) (H : Hashing) (I : Bytes) (T : Nat → Ext) : Prop :=
  let name := circuitName p ⟨(Cap.circuitCap p C H).toArray⟩
  LoadedRoots I ∧
  chunks I 224 (2 ^ p.fixed.cap) = (List.range (2 ^ p.fixed.cap)).map (fixedNode p C H) ∧
  Dsig.LastProof.AcceptsH C.k p.nch (pubOf (stmtOf I)) (colsOf C) T
    (Front.coins p name I) (Front.sent p name I)

private theorem accepted (size : p.k = C.k) (cols : p.cols = colsOf C)
    (depth : 1 ≤ (p.rounds[0]!).D ∧ (p.rounds[0]!).D ≤ 27 ∧
      5 + C.k ≤ (p.rounds[0]!).D ∧ p.fixed.cap ≤ (p.rounds[0]!).D)
    (image : Installed (Cap.capBytes p C H) I)
    (verdict : Dsig.LastProof.AcceptsH p.k p.nch (pubOf (stmtOf I)) p.cols T
      (Front.coins p (circuitName p (Cap.capBytes p C H)) I)
      (Front.sent p (circuitName p (Cap.capBytes p C H)) I)) :
    Accepted p C H I T := by
  refine ⟨image.roots, (loaded_nodes image depth).2, ?_⟩
  obtain ⟨lo, hi, k, c⟩ := depth
  have cap : Cap.capBytes p C H = ⟨(Cap.circuitCap p C H).toArray⟩ := by
    apply ByteArray.ext
    change (Cap.capBytes p C H).data = (Cap.circuitCap p C H).toArray
    rw [← Cap.capBytes_eq p C H lo hi k c]
  rw [size, cols, cap] at verdict
  exact verdict

attribute [local irreducible] runV mainSteps

/-- The image run in one call uses this circuit's committed fixed words. -/
theorem one_call_accepts (hp : p ∈ [plan6, plan7, plan8])
    (size : p.k = C.k) (cols : p.cols = colsOf C)
    {out : Assembled} (ha : assemble (verifier p (Cap.capBytes p C H)).functions
      (verifier p (Cap.capBytes p C H)).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata)
    (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (run : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (opening : Front.Opened p (circuitName p (Cap.capBytes p C H)) s.mem.byte T)
    (ok : (runV (envOf p (Cap.capBytes p C H) false) s.mem.byte (mainSteps p (Cap.capBytes p C H) false)
      (initV s.mem.byte)).ok) : Accepted p C H s.mem.byte T := by
  obtain ⟨image, verdict⟩ := Sections.one_call_accepts p hp _ ha R hro hpc hfr hfp1 hfp2 run T opening ok
  exact accepted size cols (cap_depth size (.inl hp)) image verdict

/-- The same circuit commitment is used in every continuation. The final
status and exact statement words come from the last state account. -/
theorem recorded_accepts (size : p.k = C.k) (cols : p.cols = colsOf C)
    {a : MachineCalls.Image p (Cap.capBytes p C H)} {calls : List (MachineCalls.Call a.out)}
    {state : Bytes} {base : UInt64} (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (opening : Front.Opened p (circuitName p (Cap.capBytes p C H)) I T)
    (ok : (runV (envOf p (Cap.capBytes p C H) false) I (mainSteps p (Cap.capBytes p C H) false)
      (initV I)).ok) :
    Accepted p C H I T ∧
    (∀ x ∈ calls, chunks x.entry.mem.byte 224 (2 ^ p.fixed.cap) =
      (List.range (2 ^ p.fixed.cap)).map (fixedNode p C H)) ∧
    calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
    ∀ j, j < statementWords → get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j)) := by
  obtain ⟨image, all, count, status, words, verdict⟩ := Sections.recorded_accepts runs load T opening ok
  have depth := cap_depth size (.inr a.plan)
  exact ⟨accepted size cols depth image verdict, fun x hx => (loaded_nodes (all x hx) depth).2, count, status, words⟩

/-- Changing even one byte of the fixed-word cap at a committed index rules
out this verdict. This argument does not require injectivity of a hash. -/
#tooth changed_fixed_byte : ∀ j, j < 2 ^ p.fixed.cap → ∀ k, k < 32 →
    I (adr (224 + 32*j + k)) ≠ (fixedNode p C H j)[k]! → ¬ Accepted p C H I T := by
  intro j hj k hk diff h
  have nodes := h.2.1
  unfold chunks at nodes
  have e := List.map_inj_left.mp nodes j (List.mem_range.mpr hj)
  apply diff
  rw [← e, getElem!_pos _ _ (by rw [bytesAt_length]; exact hk)]
  simp only [bytesAt, List.getElem_map, List.getElem_range, adr_add]

#assert_std_axioms cap_depth loaded_nodes one_call_accepts recorded_accepts changed_fixed_byte

end SolanaLift.LastProof.CircuitRuns

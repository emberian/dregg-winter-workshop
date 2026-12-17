-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitRegular
import Dreggference.Evm.P3RoundShiftsRun

/-!
# The ExitP round evaluator's round loop

`P3ExitRegular.blockRounds wide` walks the 24 rounds of one block with three pointers (`0xc00`
into the gate point's round weights at `0x2c00`, `0xc20` into the table point's at `0x3000`,
`0xc40` into the per-round weights at `0x3400`) and two sums (`0xc60`, `0xc80`). `loop_spec`:
from memory holding round weights `U` and `V` (and, in the three-port block, old per-round weights
`W` and the active-port weight `A` at `0x3820`), the loop leaves

* `Σ_{r < 24} U_r V_r` at `0xc60` and `Σ_{r < 24} U_r V_{r+1}` at `0xc80`;
* at `0x3400 + 32 r` the weight `U_r` (the path block) or `W_r + U_r A` (the three-port block);

and keeps every byte from 96 on outside the slots `0xc00 ..< 0xca0` and the 24 weights. Partial
correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3ExitRoundsLoop
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length scratch scratch_frame times_tail)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add product_rep)
open Dreggference.Evm.P3OrdinaryNibble (incS incS_run bump up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dsig.Piop CommRingOps
open Dreggference.Evm.P3OrdinaryTape (total)
set_option autoImplicit false

/-! ## The loop's statements -/

/-- The loop body of `blockRounds wide`. -/
def body (wide : Bool) : EvmStmt :=
  let tE := fun i => EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * i))
  let uRow := EvmDsl.eMload (tE 0)
  EvmDsl.seqList [
    EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 3)) (EvmDsl.eXor (tE 3) (P3Wide.times uRow (EvmDsl.eMload (tE 1)))),
    EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 4))
      (EvmDsl.eXor (tE 4) (P3Wide.times uRow (EvmDsl.eMload (EvmDsl.eAdd (tE 1) (EvmDsl.pushNat 32))))),
    EvmDsl.mstore (tE 2) (if wide then uRow else
      EvmDsl.eXor (EvmDsl.eMload (tE 2)) (P3Wide.times uRow (EvmDsl.eMload (EvmDsl.pushNat 0x3820)))),
    incS 0xc00 32, incS 0xc20 32, incS 0xc40 32]

/-- `blockRounds wide`, spelled out. -/
theorem blockRounds_eq (wide : Bool) : P3ExitRegular.blockRounds wide = EvmDsl.seqList [
    (P3ExitRegular.portWeights wide).stmt,
    P3EqTable.eqs (0x400 + 32 * (if wide then 15 else 13)) 0x2c00 5,
    P3EqTable.eqs (0x400 + 32 * 20 + 32 * (if wide then 15 else 13)) 0x3000 5,
    EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 0)) (EvmDsl.pushNat 0x2c00),
    EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 1)) (EvmDsl.pushNat 0x3000),
    EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 2)) (EvmDsl.pushNat 0x3400),
    (P3WideLine.Ln.put (0xc00 + 32 * 3) .zero).stmt, (P3WideLine.Ln.put (0xc00 + 32 * 4) .zero).stmt,
    EvmDsl.whileDo (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * 0))) (EvmDsl.pushNat (0x2c00 + 32 * 24)))
      (body wide),
    (P3ExitRegular.blockClose wide).stmt] := by
  cases wide <;> rfl

theorem ld_ind (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) (st : List Nat) :
    prun cd (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat a))) (G, st) = some (G, val G (val G a) :: st) := by
  simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    Nat.mod_eq_of_lt ha]

theorem ld_ind32 (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) (st : List Nat) :
    prun cd (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat a)) (EvmDsl.pushNat 32))) (G, st) =
      some (G, val G ((val G a + 32) % 2 ^ 256) :: st) := by
  simp only [EvmDsl.eMload, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.unOp, prun, prun_pushNat,
    Option.bind_some, P3OrdinaryProg.pstep_mload, P3RoundShifts.pstep_add', Nat.mod_eq_of_lt ha]

theorem ld_c (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) (st : List Nat) :
    prun cd (EvmDsl.eMload (EvmDsl.pushNat a)) (G, st) = some (G, val G a :: st) := by
  simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    Nat.mod_eq_of_lt ha]

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hoare_and'' {P : Prop} {Pre Q : Frame.State → Prop} {X : EvmStmt}
    (h : P → EvmHoare fns ctx rank hidden Pre Q R X) :
    EvmHoare fns ctx rank hidden (fun t => Pre t ∧ P) Q R X := fun s ⟨hs, e⟩ => h e s hs

/-- **An accumulation**: `mstore A (L ⊕ X·Y)`, with `L` loading `z`, and `A` the address `a`. -/
theorem acc_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {G : Nat → UInt8} {X Y L A : EvmStmt} {x y z : F} {a : Nat}
    (hX : ∀ st, prun ctx.calldata X (G, st) = some (G, rep x :: st))
    (hY : ∀ st, prun ctx.calldata Y (G, st) = some (G, rep y :: st))
    (hL : ∀ p, prun ctx.calldata L (scratch G (rep x) (rep y), [p]) =
      some (scratch G (rep x) (rep y), [rep z, p]))
    (hA : ∀ v, prun ctx.calldata A (scratch G (rep x) (rep y), [v]) = some (scratch G (rep x) (rep y), [a, v])) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (Line w (upd (scratch G (rep x) (rep y)) a (word (rep (add z (mul x y))))) []) R
      (EvmDsl.mstore A (EvmDsl.eXor L (P3Wide.times X Y))) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq (.seq X (.seq Y (EvmDsl.seqList [EvmDsl.pushNat 32, .prim (.coreOp 0x52),
      EvmDsl.pushNat 0, .prim (.coreOp 0x52), .callFn 0, EvmDsl.eMload (EvmDsl.pushNat 64)])))
    (.seq L (.prim (.coreOp 0x18)))) (.seq A (.prim (.coreOp 0x52))))
  have eL : prun ctx.calldata (.seq L (.prim (.coreOp 0x18))) (scratch G (rep x) (rep y), [P3WideField.productNat (rep x) (rep y)]) =
      some (scratch G (rep x) (rep y), [rep (add z (mul x y))]) := by
    simp only [prun, hL, Option.bind_some, P3OrdinaryNibble.pstep_xor, product_rep, rep_add]
  have eA : prun ctx.calldata (.seq A (.prim (.coreOp 0x52))) (scratch G (rep x) (rep y), [rep (add z (mul x y))]) =
      some (upd (scratch G (rep x) (rep y)) a (word (rep (add z (mul x y)))), []) := by
    simp only [prun, hA, Option.bind_some, P3OrdinaryProg.pstep_mstore]
  exact hoare_seq (hoare_seq (hp hR (hX []) (hp hR (hY [rep x]) (times_tail hR hfn hrank (rep_lt x) (rep_lt y) [])))
    (prun_sound hR _ eL)) (prun_sound hR _ eA)

/-! ## The invariant -/

variable (wide : Bool) (U V W : Nat → F) (A : F) (M : Nat → UInt8)

/-- What the loop reads from memory `M`. -/
structure LFit : Prop where
  hu : ∀ r, r < 32 → val M (0x2c00 + 32 * r) = rep (U r)
  hv : ∀ r, r < 32 → val M (0x3000 + 32 * r) = rep (V r)
  hw : wide = false → ∀ r, r < 24 → val M (0x3400 + 32 * r) = rep (W r)
  ha : wide = false → val M 0x3820 = rep A

/-- The weight the loop leaves for round `r`. -/
def newW (r : Nat) : F := if wide then U r else add (W r) (mul (U r) A)

/-- After `i` passes. -/
structure LIn (G : Nat → UInt8) (i : Nat) : Prop where
  le : i ≤ 24
  c0 : val G 0xc00 = 0x2c00 + 32 * i
  c1 : val G 0xc20 = 0x3000 + 32 * i
  c2 : val G 0xc40 = 0x3400 + 32 * i
  s3 : val G 0xc60 = rep (total ((List.range i).map fun r => mul (U r) (V r)))
  s4 : val G 0xc80 = rep (total ((List.range i).map fun r => mul (U r) (V (r + 1))))
  done : ∀ r, r < i → val G (0x3400 + 32 * r) = rep (newW wide U W A r)
  kept : ∀ q, 96 ≤ q → (q < 0xc00 ∨ 0xca0 ≤ q) → (q < 0x3400 ∨ 0x3400 + 32 * i ≤ q) → G q = M q

variable {wide U V W A M}

theorem total_succ (f : Nat → F) (i : Nat) :
    total ((List.range (i + 1)).map f) = add (total ((List.range i).map f)) (f i) := by
  rw [List.range_succ, List.map_append, P3OrdinaryTape.total_append]
  show add _ (add (f i) zero) = _
  rw [LawfulCommRing.add_zero]

/-- **One pass** of the loop. -/
theorem pass_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hf : LFit wide U V W A M) {G : Nat → UInt8} {i : Nat} (h : LIn wide U V W A M G i) (hi : i < 24) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ LIn wide U V W A M G' (i + 1)) R (body wide) := by
  -- the words the pass reads
  have vU : val G (0x2c00 + 32 * i) = rep (U i) := by
    rw [val_congr fun q q1 q2 => h.kept q (by omega) (by omega) (by omega)]; exact hf.hu i (by omega)
  have vV : val G (0x3000 + 32 * i) = rep (V i) := by
    rw [val_congr fun q q1 q2 => h.kept q (by omega) (by omega) (by omega)]; exact hf.hv i (by omega)
  have vV1 : val G (0x3000 + 32 * i + 32) = rep (V (i + 1)) := by
    rw [show 0x3000 + 32 * i + 32 = 0x3000 + 32 * (i + 1) by omega,
      val_congr fun q q1 q2 => h.kept q (by omega) (by omega) (by omega)]
    exact hf.hv (i + 1) (by omega)
  have eU : ∀ (H : Nat → UInt8), (∀ q, 96 ≤ q → (q < 0xc60 ∨ 0xca0 ≤ q) → H q = G q) → ∀ st,
      prun ctx.calldata (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc00))) (H, st) =
        some (H, rep (U i) :: st) := fun H hH st => by
    rw [ld_ind _ _ 0xc00 (by decide), val_congr (q := 0xc00) (F := G) (fun q q1 q2 => hH q (by omega) (by omega)),
      h.c0, val_congr (q := 0x2c00 + 32 * i) (F := G) (fun q q1 q2 => hH q (by omega) (by omega)), vU]
  -- the same-round sum
  have st1 := acc_spec (w := w) (hidden := hidden) hR hfn hrank (G := G) (a := 0xc00 + 32 * 3)
    (L := EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * 3))) (A := EvmDsl.pushNat (0xc00 + 32 * 3))
    (z := total ((List.range i).map fun r => mul (U r) (V r))) (eU G fun _ _ _ => rfl)
    (fun st => by
      show prun _ (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc20))) _ = _
      rw [ld_ind _ _ 0xc20 (by decide), h.c1, vV]) (fun p => by
      show prun _ (EvmDsl.eMload (EvmDsl.pushNat 0xc60)) _ = _
      rw [ld_c _ _ 0xc60 (by decide), val_congr (q := 0xc60) (F := G) fun q q1 q2 => scratch_frame _ _ _ _ (by omega),
        h.s3])
    (fun v => by rw [prun_pushNat])
  let G1 := upd (scratch G (rep (U i)) (rep (V i))) (0xc00 + 32 * 3)
    (word (rep (add (total ((List.range i).map fun r => mul (U r) (V r))) (mul (U i) (V i)))))
  have k1 : ∀ q, 96 ≤ q → (q < 0xc60 ∨ 0xc80 ≤ q) → G1 q = G q := fun q h1 h2 => by
    show upd _ _ _ q = _
    rw [up_apart _ _ _ _ (by omega), scratch_frame _ _ _ _ h1]
  -- the successor sum
  have st2 := acc_spec (w := w) (hidden := hidden) hR hfn hrank (G := G1) (a := 0xc00 + 32 * 4)
    (L := EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * 4))) (A := EvmDsl.pushNat (0xc00 + 32 * 4))
    (z := total ((List.range i).map fun r => mul (U r) (V (r + 1))))
    (eU G1 fun q hq h' => k1 q hq (by omega))
    (fun st => by
      show prun _ (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.pushNat 32))) _ = _
      rw [ld_ind32 _ _ 0xc20 (by decide), val_congr (q := 0xc20) (F := G) (fun q q1 q2 => k1 q (by omega) (by omega)),
        h.c1, Nat.mod_eq_of_lt (show 0x3000 + 32 * i + 32 < 2 ^ 256 by omega),
        val_congr (q := 0x3000 + 32 * i + 32) (F := G) (fun q q1 q2 => k1 q (by omega) (by omega)), vV1])
    (fun p => by
      show prun _ (EvmDsl.eMload (EvmDsl.pushNat 0xc80)) _ = _
      rw [ld_c _ _ 0xc80 (by decide), val_congr (q := 0xc80) (F := G1) (fun q q1 q2 => scratch_frame _ _ _ _ (by omega)),
        val_congr (q := 0xc80) (F := G) (fun q q1 q2 => k1 q (by omega) (by omega)), h.s4])
    (fun v => by rw [prun_pushNat])
  let G2 := upd (scratch G1 (rep (U i)) (rep (V (i + 1)))) (0xc00 + 32 * 4)
    (word (rep (add (total ((List.range i).map fun r => mul (U r) (V (r + 1)))) (mul (U i) (V (i + 1))))))
  have k2 : ∀ q, 96 ≤ q → (q < 0xc80 ∨ 0xca0 ≤ q) → G2 q = G1 q := fun q h1 h2 => by
    show upd _ _ _ q = _
    rw [up_apart _ _ _ _ (by omega), scratch_frame _ _ _ _ h1]
  have k12 : ∀ q, 96 ≤ q → (q < 0xc60 ∨ 0xca0 ≤ q) → G2 q = G q := fun q h1 h2 =>
    (k2 q h1 (by omega)).trans (k1 q h1 (by omega))
  have v2c40 : val G2 0xc40 = 0x3400 + 32 * i := by
    rw [val_congr fun q q1 q2 => k12 q (by omega) (by omega)]; exact h.c2
  -- the round's weight
  have st3 : EvmHoare fns ctx rank hidden (Line w G2 [])
      (fun s => ∃ H, Line w (upd H (0x3400 + 32 * i) (word (rep (newW wide U W A i)))) [] s ∧
        ∀ q, 96 ≤ q → H q = G2 q) R
      (EvmDsl.mstore (EvmDsl.eMload (EvmDsl.pushNat 0xc40)) (if wide then
        EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) else
        EvmDsl.eXor (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc40)))
          (P3Wide.times (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc00)))
            (EvmDsl.eMload (EvmDsl.pushNat 0x3820))))) := by
    cases wide with
    | true =>
      refine hq hR (F' := upd G2 (0x3400 + 32 * i) (word (rep (U i)))) (st' := []) ?_
        fun t ht => ⟨G2, ht, fun _ _ => rfl⟩
      simp only [EvmDsl.mstore, EvmDsl.seqList, if_true, prun, eU G2 k12, Option.bind_some,
        ld_c _ _ 0xc40 (by decide), v2c40, P3OrdinaryProg.pstep_mstore]
    | false =>
      have hA : val G2 0x3820 = rep A := by
        rw [val_congr fun q q1 q2 => (k12 q (by omega) (by omega)).trans (h.kept q (by omega) (by omega) (by omega))]
        exact hf.ha rfl
      have hW : val G2 (0x3400 + 32 * i) = rep (W i) := by
        rw [val_congr fun q q1 q2 => (k12 q (by omega) (by omega)).trans (h.kept q (by omega) (by omega) (by omega))]
        exact hf.hw rfl i hi
      refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, fun q hq => scratch_frame _ _ _ _ hq⟩) (fun _ h => h)
        (acc_spec hR hfn hrank (G := G2) (x := U i) (y := A) (z := W i) (a := 0x3400 + 32 * i)
          (eU G2 k12) (fun st => by rw [ld_c _ _ 0x3820 (by decide), hA]) (fun p => by
            rw [ld_ind _ _ 0xc40 (by decide),
              val_congr (q := 0xc40) (F := G2) (fun q q1 q2 => scratch_frame _ _ _ _ (by omega)), v2c40,
              val_congr (q := 0x3400 + 32 * i) (F := G2) (fun q q1 q2 => scratch_frame _ _ _ _ (by omega)), hW])
          (fun v => by
            rw [ld_c _ _ 0xc40 (by decide), val_congr (q := 0xc40) (F := G2)
              (fun q q1 q2 => scratch_frame _ _ _ _ (by omega)), v2c40]))
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ _)))))
  refine hoare_seq st1 (hoare_seq st2 (hoare_seq st3 (P3OrdinaryRun.hoare_ex fun H => ?_)))
  refine hoare_and'' fun hH => ?_
  let G3 := upd H (0x3400 + 32 * i) (word (rep (newW wide U W A i)))
  have k3 : ∀ q, 96 ≤ q → (q < 0xc60 ∨ 0xca0 ≤ q) → (q < 0x3400 + 32 * i ∨ 0x3400 + 32 * i + 32 ≤ q) →
      G3 q = G q := fun q h1 h2 h3 => by
    show upd _ _ _ q = _
    rw [up_apart _ _ _ _ (by omega), hH q h1, k12 q h1 h2]
  refine hp hR (incS_run _ _ 0xc00 32 (by decide) []) (hp hR (incS_run _ _ 0xc20 32 (by decide) [])
    (hq hR (incS_run _ _ 0xc40 32 (by decide) []) fun t ht => ⟨_, ht, ?_⟩))
  have fin : ∀ q, 96 ≤ q → (q + 32 ≤ 0xc00 ∨ 0xc60 ≤ q) →
      val (bump (bump (bump G3 0xc00 32) 0xc20 32) 0xc40 32) q = val G3 q := fun q h1 h2 => by
    unfold bump
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]
  have slot : ∀ a, (a = 0xc00 ∨ a = 0xc20 ∨ a = 0xc40) → val G3 a = val G a := fun a ha => by
    rw [val_congr fun q q1 q2 => k3 q (by omega) (by omega) (by omega)]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun q h1 h2 h3 => ?_⟩
  · unfold bump
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), val_word _ _ (Nat.mod_lt _ (by decide)),
      slot _ (.inl rfl), h.c0, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bump
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (Nat.mod_lt _ (by decide)), ap32 _ _ _ _ (by omega),
      slot _ (.inr (.inl rfl)), h.c1, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bump
    rw [val_word _ _ (Nat.mod_lt _ (by decide)), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega),
      slot _ (.inr (.inr rfl)), h.c2, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [fin _ (by omega) (by omega), ap32 _ _ _ _ (by omega), val_congr fun q q1 q2 => (hH q (by omega)).trans
      (k2 q (by omega) (by omega)), total_succ]
    exact val_word _ _ (rep_lt _)
  · rw [fin _ (by omega) (by omega), ap32 _ _ _ _ (by omega), val_congr fun q q1 q2 => hH q (by omega), total_succ]
    exact val_word _ _ (rep_lt _)
  · rw [fin _ (by omega) (by omega)]
    by_cases e : r = i
    · subst e
      exact val_word _ _ (rep_lt _)
    · rw [val_congr fun q q1 q2 => k3 q (by omega) (by omega) (by omega)]
      exact h.done r (by omega)
  · unfold bump
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
    exact (k3 q h1 (by omega) (by omega)).trans (h.kept q h1 h2 (by omega))

/-- **The loop**: from its start (`LIn … 0`), the 24 passes. -/
theorem loop_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : LFit wide U V W A M) {G : Nat → UInt8} (h0 : LIn wide U V W A M G 0) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ LIn wide U V W A M G' 24) R
      (EvmDsl.whileDo (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * 0)))
        (EvmDsl.pushNat (0x2c00 + 32 * 24))) (body wide)) := by
  refine hoare_weaken (P := fun s => ∃ G i, Line w G [] s ∧ LIn wide U V W A M G i)
    (fun t ht => ⟨G, 0, ht, h0⟩) (fun _ h => h) (fun _ h => h) ?_
  refine hoare_while hR hE (Ib := fun s => ∃ G i, Line w G [] s ∧ LIn wide U V W A M G i ∧ i < 24)
    (fun s t ⟨G, i, hs, ha⟩ k e => ⟨G, i, line_stable w G [] s t hs k e, ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun i => ?_
    intro s ⟨hs, hd⟩
    have := hd.le
    refine P3OrdinaryNibble.cond_branch hR
      (P3OrdinaryNibble.ltN_run ctx.calldata G (0xc00 + 32 * 0) (0x2c00 + 32 * 24) (by decide) (by decide))
      (fun hc t ht => ⟨G, i, ht, hd, ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) s hs
    · rw [hd.c0] at hc
      exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
    · rw [hd.c0] at hc
      have : i = 24 := Classical.byContradiction fun hn => by
        rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
      subst this; exact hd
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun i => ?_
    intro s ⟨hs, hd, hi⟩
    exact hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hg⟩ => ⟨G', i + 1, ht, hg⟩) (fun _ h => h)
      (pass_spec hR hfn hrank hf hd hi) s hs

#assert_std_axioms acc_spec pass_spec loop_spec

end Dreggference.Evm.P3ExitRoundsLoop

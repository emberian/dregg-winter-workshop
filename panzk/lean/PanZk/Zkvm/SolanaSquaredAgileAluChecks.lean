-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgile
import PanZk.ZkLean.AgileVerifierChain
import PanZk.Zkvm.ProofFission.Lane
import Dsig.Tactics.StdAxioms

/-!
# Agile arithmetic controls

Run the source interpreter with one unit of fuel for each product region.
Check the words of the allocation itself as well as its return pointer.
On overflow, expect the trap status and no allocation.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier (op64)

set_option autoImplicit false

private def checkProduct (x y : Nat) : Bool :=
  let z := dgOf (x * y)
  let out := evalSrc mul256Src 0#64 0#64 1#64 ((dgOf x).words ++ (dgOf y).words) [[42#64]]
  decide (x < 2^256 ∧ y < 2^256) &&
    if x * y < 2^256 then
      decide (out = ⟨42#64, 0#64, 0#64, [(.alloc [(z.a, z.b), (z.c, z.d)], [42#64])]⟩)
    else decide (out = ⟨0#64, 0#64, 2#64, []⟩)

-- c1c carries from the two high halves. In the second case they sum
-- to 2^64 - 1, and the carry from limb 1 makes c1d carry instead.
#guard checkProduct (2^128 - 1) (2^128 - 1)
#guard checkProduct (2^128 - 1) (2^128 - 2^64 + 2)
#guard checkProduct (2^256 - 1) 1
#guard checkProduct 0 (2^256 - 1)

-- Overflow in k2, in the final limb addition, in a high half,
-- and in a product whose low word already has weight 2^256.
#guard checkProduct (2^128 - 1) (2^129 - 1)
#guard checkProduct (2^256 - 1) 2
#guard checkProduct (2^255) 2
#guard checkProduct (2^128) (2^128)

private def checkHalves (a b : Word) : Bool :=
  let m := a.toNat * b.toNat
  decide (evalSrc mul64Src a b 1#64 [] [[42#64]] =
    ⟨42#64, 0#64, 0#64, [(.alloc [(BitVec.ofNat 64 m, BitVec.ofNat 64 (m / 2^64))], [42#64])]⟩)

#guard checkHalves (BitVec.allOnes 64) (BitVec.allOnes 64)
#guard checkHalves 0#64 1#64

-- Supply the ALU with two inputs and the opcode. Multiplication alone
-- must call region 21 and read back its result.
private def checkOp (a b : Word) (o : Nat) : Bool :=
  let src := SemM.regionC 0 "agile_alu_control" 1 0 (do
    let zero ← constW 0#64
    let one ← constW 1#64
    let k ← constW (BitVec.ofNat 64 o)
    let v ← alu64M zero one k (← arg0W) (← arg1W)
    pure v.a)
  let m := a.toNat * b.toNat
  let pair := [BitVec.ofNat 64 m, BitVec.ofNat 64 (m / 2^64)]
  let reply := [42#64, 0#64, 0#64]
  let out := evalSrc src a b 2#64 [] [reply, pair]
  if o = 2 ∨ o = 3 then
    decide (out = ⟨op64 o a b, 0#64, 0#64, [(.call 21#64 a b 1#64 [], reply), (.read 42#64, pair)]⟩)
  else if 8 ≤ o ∧ o ≤ 12 then decide (out = ⟨0#64, 1#64, 2#64, []⟩)
  else decide (out = ⟨op64 o a b, 1#64, 0#64, []⟩)

#guard (List.range 14 ++ [255]).all (checkOp (BitVec.allOnes 64) 3#64)
#guard (List.range 14 ++ [255]).all (checkOp 2#64 (BitVec.allOnes 64))

open PanZk.Zkvm.ProofFission.Book (low high)
open PanZk.Zkvm.SemBookWP

/-- Region 21 admits every pair of inputs, including products with a
nonzero high word. Its only reply is a pointer to that pair. -/
theorem mul64_realized (a b ptr : Word) (rel : SpongeRel) :
    BookSem agileBook (fun _ => (low a b, high a b)) rel
      ⟨21#64, a, b, 1#64, ptr, 0#64, 0#64, []⟩ := by
  have mem := List.mem_of_getElem? (show agileBook.srcs[21]? = some mul64Src from rfl)
  have run : evalSrc mul64Src a b 1#64 [] [[ptr]] =
      ⟨ptr, 0#64, 0#64, [(.alloc [(low a b, high a b)], [ptr])]⟩ := by
    have ops : mul64Src.ops = [.const (BitVec.allOnes 64), .mul 0 1, .consAlloc 2 3 4] := rfl
    have cost : mul64Src.cost = 1 := rfl
    have ret : mul64Src.ret = 5 := rfl
    simp [evalSrc, ops, cost, ret, einit, estepX, estep, ESt.push, ESt.pushAll,
      ESt.runs, ESt.v, ESt.ask, ESt.reply, allocOp, low, high]
  refine ExecLookup.Derives.mk _ [] ⟨mul64Src, mem, rfl, rfl, [[ptr]], ?_⟩
    (fun _ h => absurd h List.not_mem_nil)
  dsimp only
  rw [run]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro qr h
  have e := List.mem_singleton.mp h
  subst qr
  refine ⟨ptr, rfl, fun i c h => ?_⟩
  cases i with
  | zero => exact Option.some.inj h
  | succ i => simp at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- The carry across the two high halves is reachable in the book.
The square of 2^128 - 1 has limbs 1, 0, 2^64 - 2, 2^64 - 1. -/
theorem mul256_carry_realized (rel : SpongeRel) :
    ∃ heap, BookSem agileBook heap rel
      ⟨20#64, 0#64, 0#64, 1#64, 42#64, 0#64, 0#64,
        (dgOf (2^128 - 1)).words ++ (dgOf (2^128 - 1)).words⟩ := by
  let cs := (dgOf (2^128 - 1)).words ++ (dgOf (2^128 - 1)).words
  let lo := (1#64, 0#64)
  let hi := (0xfffffffffffffffe#64, 0xffffffffffffffff#64)
  have run : evalSrc mul256Src 0#64 0#64 1#64 cs [[42#64]] =
      ⟨42#64, 0#64, 0#64, [(.alloc [lo, hi], [42#64])]⟩ := by
    unfold cs lo hi
    decide +kernel
  have mem := List.mem_of_getElem? (show agileBook.srcs[20]? = some mul256Src from rfl)
  refine ⟨fun p => if p = 42#64 then lo else hi,
    ExecLookup.Derives.mk _ [] ⟨mul256Src, mem, rfl, rfl, [[42#64]], ?_⟩
      (fun _ h => absurd h List.not_mem_nil)⟩
  dsimp only
  rw [run]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro qr h
  have e := List.mem_singleton.mp h
  subst qr
  refine ⟨42#64, rfl, fun i c h => ?_⟩
  match i with
  | 0 => exact Option.some.inj h
  | 1 => exact Option.some.inj h
  | _ + 2 => simp at h

#assert_std_axioms mul64_realized mul256_carry_realized

end PanZk.Zkvm.SolanaSquared.Agile

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Dsl

/-!
Specialize a runtime at a zero-value, 36-byte ABI call. Keep the argument
and the entire persistent store symbolic. The result is a function of
those two inputs. No interpreter belongs to the residual query.

This first frontend is a partial evaluator, not a verified EVM semantics.
It recognizes a read-only fragment, assumes sufficient gas, and refuses
unresolved branches, writes, external calls and unsupported memory access.
The proofs below concern the transformation of the recovered expressions.
-/
namespace Dreggference.Evm.Lift

set_option autoImplicit false

inductive Expr where
  | lit (w : Word)
  | key
  | head (selector : UInt32)
  | hash (left right : Expr)
  | load (slot : Expr)
  | eq (x y : Expr)
  | isZero (x : Expr)
  deriving Repr, DecidableEq

def keccakPair (x y : Word) : Word := keccak256Word (wordToBytesBE x ++ wordToBytesBE y)

def Expr.eval (store : Word → Word) (key : Word) : Expr → Word
  | .lit w => w
  | .key => key
  | .head s => (BitVec.ofNat 256 s.toNat <<< 224) ||| (key >>> 32)
  | .hash a b => keccakPair (a.eval store key) (b.eval store key)
  | .load a => store (a.eval store key)
  | .eq x y => if x.eval store key = y.eval store key then 1 else 0
  | .isZero x => if x.eval store key = 0 then 1 else 0

-- Reading the first 32 bytes also reads the leading 28 bytes of the
-- argument. Only the exact right shift eliminates that dependency.
theorem selector_shift (s : BitVec 32) (key : Word) :
    (((s.zeroExtend 256 <<< 224) ||| (key >>> 32)) >>> 224) = s.zeroExtend 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have high : key.getLsbD (32 + (224 + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  by_cases h : i < 32
  · simp [high, hi, show 224 + i < 256 by omega]
  · have low : s.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [high, low, hi]

private def eq (a b : Expr) : Expr := match a, b with
  | .lit x, .lit y => .lit (if x = y then 1 else 0)
  | _, _ => .eq a b

private def iz (a : Expr) : Expr := match a with
  | .lit x => .lit (if x = 0 then 1 else 0)
  | _ => .isZero a

private def width (op : UInt8) : Nat :=
  if 0x60 ≤ op && op ≤ 0x7f then op.toNat - 0x5f else 0

-- Jumps may only target opcode boundaries. A 0x5b in PUSH data is data.
private def destinations (code : ByteArray) : Except String (Array Bool) := do
  let mut valid := Array.replicate code.size false
  let mut pc := 0
  for _ in [:code.size] do
    if pc == code.size then break
    let op := code[pc]!
    if op == 0x5b then valid := valid.set! pc true
    pc := pc + 1 + width op
    if code.size < pc then throw "truncated push"
  return valid

structure Result where
  value : Expr
  steps : Nat
  returnPc : Nat
  deriving Repr

/-- Bytecode in, residual storage expression out. No dispatch offsets,
    storage constants, ABI names or source tree are supplied. -/
def lift (code : ByteArray) (selector : UInt32) : Except String Result := do
  if code.size > maxCodeSize then throw "oversized runtime"
  let valid ← destinations code
  let mut pc := 0
  let mut stack : List Expr := []
  -- Aligned 32-byte memory only, up to 64 KiB.
  let mut mem := Array.replicate 2048 (Expr.lit 0)
  for step in [:code.size] do
    let atPc := pc
    let some op := code[pc]? | throw "no return"
    let fail := s!"unsupported instruction or operand at {pc} (opcode {op.toNat})"
    pc := pc + 1
    if 0x5f ≤ op && op ≤ 0x7f then
      let stop := pc + width op
      stack := .lit (bytesToWordBE (code.extract pc stop).data.toList) :: stack
      pc := stop
    else
      match op, stack with
      | 0x5b, _ => pure ()
      | 0x34, s => stack := .lit 0 :: s
      | 0x36, s => stack := .lit 36 :: s
      | 0x35, .lit off :: s =>
        match off.toNat with
        | 0 => stack := .head selector :: s
        | 4 => stack := .key :: s
        | _ => throw fail
      | 0x1c, .lit n :: .head sel :: s =>
        if n.toNat != 224 then throw fail
        stack := .lit (BitVec.ofNat 256 sel.toNat) :: s
      | 0x10, .lit a :: .lit b :: s => stack := .lit (if a < b then 1 else 0) :: s
      | 0x14, a :: b :: s => stack := eq a b :: s
      | 0x15, a :: s => stack := iz a :: s
      | 0x56, .lit p :: s =>
        if !(valid[p.toNat]?.getD false) then throw fail
        pc := p.toNat
        stack := s
      | 0x57, .lit p :: .lit c :: s =>
        if c != 0 then
          if !(valid[p.toNat]?.getD false) then throw fail
          pc := p.toNat
        stack := s
      | 0x51, .lit off :: s =>
        if off.toNat % 32 != 0 then throw fail
        let some v := mem[off.toNat / 32]? | throw fail
        stack := v :: s
      | 0x52, .lit off :: v :: s =>
        if off.toNat % 32 != 0 || off.toNat / 32 >= mem.size then throw fail
        mem := mem.set! (off.toNat / 32) v
        stack := s
      | 0x20, .lit off :: .lit size :: s =>
        if off.toNat % 32 != 0 || size != 64 then throw fail
        let some a := mem[off.toNat / 32]? | throw fail
        let some b := mem[off.toNat / 32 + 1]? | throw fail
        stack := .hash a b :: s
      | 0x54, k :: s => stack := .load k :: s
      | 0xf3, .lit off :: .lit size :: _ =>
        if off.toNat % 32 != 0 || size != 32 then throw fail
        let some value := mem[off.toNat / 32]? | throw fail
        return ⟨value, step+1, atPc⟩
      | _, _ => throw fail
    if stack.length > 1024 then throw "stack overflow"
  throw "walk exceeded byte budget"

/-- Both views must be about exactly the same key in one store. -/
def readAt (base : Word) : Expr := .load (.hash .key (.lit base))

def presentAt (base : Word) : Expr := .isZero (.eq (readAt base) (.lit 0))

private def indexOfRead : Expr → Word
  | .load (.hash .key (.lit b)) => b
  | _ => 0

def fuse (present stamp : Expr) : Option Word :=
  if present = presentAt (indexOfRead stamp) ∧ stamp = readAt (indexOfRead stamp)
  then some (indexOfRead stamp) else none

/-- An example *consumer* policy, using natural, saturating age arithmetic.
    A zero timestamp always means unknown, including at genesis. -/
def fresh (present stamp : Expr) (store : Word → Word) (key : Word) (now age : Nat) : Prop :=
  present.eval store key = 1 ∧ (stamp.eval store key).toNat ≤ now ∧
  now ≤ (stamp.eval store key).toNat + age

def interval (now age stamp : Nat) : Prop :=
  max 1 (now - age) ≤ stamp ∧ stamp ≤ now

/-- Erase the membership return and collapse both reads into a single
    interval test. The same store and key are essential hypotheses. -/
theorem fuse_iff {present stamp : Expr} {base : Word}
    (accepted : fuse present stamp = some base)
    (store : Word → Word) (key : Word) (now age : Nat) :
    fresh present stamp store key now age ↔
      interval now age (store (keccakPair key base)).toNat := by
  unfold fuse at accepted
  split at accepted
  · rename_i guards
    have h : present = presentAt base ∧ stamp = readAt base := by
      rw [← Option.some.inj accepted]
      exact guards
    rw [h.1, h.2]
    unfold fresh interval presentAt readAt
    let v := store (keccakPair key base)
    change ((if (if v = 0 then (1 : Word) else 0) = 0 then (1 : Word) else 0) = 1 ∧
      v.toNat ≤ now ∧ now ≤ v.toNat + age) ↔ max 1 (now - age) ≤ v.toNat ∧ v.toNat ≤ now
    by_cases empty : v = 0
    · simp [empty]
    · have nz : v.toNat ≠ 0 := by
        intro hz
        apply empty
        exact BitVec.eq_of_toNat_eq hz
      have e0 : (if v = 0 then (1 : Word) else 0) = 0 := ite_eq_right empty
      rw [e0, ite_eq_left (show (0 : Word) = 0 from rfl)]
      constructor
      · rintro ⟨_, upper, recent⟩
        exact ⟨Nat.max_le.mpr ⟨Nat.pos_of_ne_zero nz, Nat.sub_le_iff_le_add.mpr recent⟩, upper⟩
      · rintro ⟨lower, upper⟩
        exact ⟨rfl, upper, Nat.sub_le_iff_le_add.mp (Nat.max_le.mp lower).2⟩
  · contradiction

/-- The host supplies a *checked* opening for exactly this slot. The
    qualification justifies moving address derivation to the receiver. -/
theorem opened_iff {present stamp : Expr} {base : Word}
    (accepted : fuse present stamp = some base)
    (store : Word → Word) (key location value : Word) (now age : Nat)
    (address : location = keccakPair key base)
    (opening : store location = value) :
    fresh present stamp store key now age ↔ interval now age value.toNat := by
  rw [fuse_iff accepted, ← address, opening]

def specialize (code : ByteArray) (flag time : UInt32) : Option Word := do
  let a ← (lift code flag).toOption
  let b ← (lift code time).toOption
  fuse a.value b.value

/-- Pin both the bytes and the selectors at the transformation boundary.
    A separate refinement obligation connects the extracted meanings to
    full Jaune call semantics, including gas. -/
theorem specialize_iff {code : ByteArray} {flag time : UInt32} {base : Word}
    (ok : specialize code flag time = some base)
    (store : Word → Word) (key : Word) (now age : Nat) :
    ∃ a b, lift code flag = .ok a ∧ lift code time = .ok b ∧
      (fresh a.value b.value store key now age ↔
       interval now age (store (keccakPair key base)).toNat) := by
  cases ha : lift code flag with
  | error => simp [specialize, ha, Except.toOption] at ok
  | ok a =>
    cases hb : lift code time with
    | error => simp [specialize, ha, hb, Except.toOption] at ok
    | ok b =>
      refine ⟨a, b, rfl, rfl, fuse_iff ?_ store key now age⟩
      simpa [specialize, ha, hb, Except.toOption] using ok

end Dreggference.Evm.Lift

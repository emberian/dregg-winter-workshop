-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Lift

/-!
A local refinement theorem for the bytecode recognized by `Lift.checkedRead`.
Use `read_checked` for a single expression and `fuse_checked` for a query over
two frame results. The remaining path obligations are in `ReadInput` and
`Jaune.Frame.Run.Prefix`.
-/
namespace Dreggference.Evm.Lift
open Jaune
set_option autoImplicit false

/-- Storage as seen by the current frame. A delegate call can execute another
    account's code. SLOAD still reads the recipient's storage. -/
def recipientStore (ctx : CallContext) (s : Frame.State) (slot : Word) : Word :=
  u256ToWord ((State.get s.world.state ctx.recipient).storage.get (wordToU256 slot))

/-- Jaune's fork-dependent price and optional warming of the slot. -/
def slotQuote (ctx : CallContext) (s : Frame.State) (slot : Word) :=
  (ReadPrice.slot (fun _ => Gas.warmStorageReadCost) (fun _ => Gas.coldSloadCost)
    (fun _ g => g.sload)).quote ctx.block.rules ctx s.readView (wordToU256 slot)

def afterLoad (ctx : CallContext) (s : Frame.State) (slot : Word) (tail : List U256) :=
  let q := slotQuote ctx s slot
  let m := { s.machine with
    stack := wordToU256 (recipientStore ctx s slot) :: tail
    gasLeft := s.machine.gasLeft - q.1 }
  (s.withMachine m).applyReadTouch ctx.block.rules
    ⟨q.2, some (.slot ctx.recipient (wordToU256 slot))⟩

private theorem plain_byte {code : ByteArray} {pc : Nat} {b : UInt8}
    (atPc : code[pc]? = some b) (cls : Jaune.UInt8.toOpClass b = .plain)
    (small : b.toNat < 0xe6) :
    Jaune.ByteArray.getOp code pc = Jaune.UInt8.toPlainOp b <&> (.next ∘ .plain) := by
  obtain ⟨h, e⟩ := getElem?_eq_some_iff.mp atPc
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left h]
  dsimp only
  split <;> rename_i c <;> rw [e, cls] at c
  · split
    · rename_i k _; rw [e] at k; rw [k] at small; contradiction
    · rename_i k _; rw [e] at k; rw [k] at small; contradiction
    · rename_i k _; rw [e] at k; rw [k] at small; contradiction
    · simp only [e]
  · cases c
  · cases c
  · cases c
  · cases c

theorem load_step (ctx : CallContext) (s : Frame.State) (pc : Nat)
    (slot : Word) (tail : List U256)
    (code : ctx.code[pc]? = some 0x54)
    (stack : s.machine.stack = wordToU256 slot :: tail)
    (room : tail.length < 1024)
    (gas : (slotQuote ctx s slot).1 ≤ s.machine.gasLeft) :
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1) (afterLoad ctx s slot tail)) := by
  have op : Jaune.ByteArray.getOp ctx.code pc = some (.next (.plain .sload)) := by
    exact plain_byte code rfl (by decide)
  simp only [Jaune.step, Frame.Running.getOp, op, NextOp.step, PlainOp.step, PlainOp.stepCore,
    PlainOp.family, Family.step, Frame.State.liftRead, ReadRow.step, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ReadTarget.pop, Machine.pop, stack, ReadResult.finish,
    Machine.chargeGas, safeSub, Machine.push]
  unfold slotQuote at gas
  rw [ite_eq_left gas]
  simp only [↓reduceIte, room, Step.ofHalt, afterLoad, recipientStore,
    wordToU256, u256ToWord, WordRepresentation.decode_encode]
  rfl

def hashCost (s : Frame.State) (off : U256) :=
  Gas.keccak256 + Gas.keccak256Word * ceilDiv 64 32 +
    s.machine.memoryExpansionCost [(off.toNat, 64)]

def afterHash (s : Frame.State) (off : U256) (tail : List U256) :=
  let bytes := s.machine.memory.read off.toNat 64
  s.withMachine { s.machine with
    stack := bytes.1.keccak :: tail
    memory := bytes.2
    gasLeft := s.machine.gasLeft - hashCost s off }

theorem hash_step (ctx : CallContext) (s : Frame.State) (pc : Nat)
    (off : U256) (tail : List U256)
    (code : ctx.code[pc]? = some 0x20)
    (stack : s.machine.stack = off :: 64 :: tail)
    (room : tail.length < 1024)
    (gas : hashCost s off ≤ s.machine.gasLeft) :
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1) (afterHash s off tail)) := by
  have op : Jaune.ByteArray.getOp ctx.code pc = some (.next (.plain .keccak256)) :=
    plain_byte code rfl (by decide)
  simp only [Jaune.step, Frame.Running.getOp, op, NextOp.step, PlainOp.step,
    PlainOp.stepCore_keccak256_eq_reference, Frame.State.liftMachine, bind, Except.bind,
    Machine.popToNat, Machine.pop, stack, Machine.chargeGas, safeSub,
    show (64 : U256).toNat = 64 from rfl]
  change Gas.keccak256 + Gas.keccak256Word * ceilDiv 64 32 +
    ({ s.machine with stack := tail } : Machine).memoryExpansionCost [(off.toNat, 64)] ≤
      s.machine.gasLeft at gas
  rw [ite_eq_left gas]
  simp only [Machine.readMemory, Machine.push, room, ↓reduceIte]
  rfl

/-- Execute the actual bytes 20 54. The input is a frame at KECCAK256,
    after the key and mapping number have been written to scratch memory.
    The continuation retains Jaune's memory expansion and read bookkeeping. -/
theorem read_jaune (ctx : CallContext) (s : Frame.State) (pc : Nat)
    (off : U256) (tail : List U256) (key base : Word)
    (hashByte : ctx.code[pc]? = some 0x20)
    (loadByte : ctx.code[pc+1]? = some 0x54)
    (stack : s.machine.stack = off :: 64 :: tail)
    (room : tail.length < 1024)
    (preimage : (s.machine.memory.read off.toNat 64).1 = wordToBytesBE key ++ wordToBytesBE base)
    (gas : hashCost s off + (slotQuote ctx s (keccakPair key base)).1 ≤ s.machine.gasLeft) :
    let out := afterLoad ctx (afterHash s off tail) (keccakPair key base) tail
    Frame.run ⟨pc, ctx, s⟩ = Frame.run ⟨pc+2, ctx, out⟩ ∧
    out.world = s.world ∧
    out.machine.memory = (s.machine.memory.read off.toNat 64).2 ∧
    out.machine.stack = wordToU256 ((readAt base).eval (recipientStore ctx s) key) :: tail ∧
    out.machine.gasLeft =
      s.machine.gasLeft - hashCost s off - (slotQuote ctx s (keccakPair key base)).1 := by
  let t := afterHash s off tail
  let slot := keccakPair key base
  have h₁ := hash_step ctx s pc off tail hashByte stack room (Nat.le_of_add_right_le gas)
  have k : t.machine.stack = wordToU256 slot :: tail := by
    change (s.machine.memory.read off.toNat 64).1.keccak :: tail =
      WordRepresentation.decode (WordRepresentation.encode
        (Jaune.Bytes.keccak (wordToBytesBE key ++ wordToBytesBE base))) :: tail
    rw [preimage, WordRepresentation.decode_encode]
  have pay : (slotQuote ctx t slot).1 ≤ t.machine.gasLeft :=
    Nat.le_sub_of_add_le' gas
  have h₂ := load_step ctx t (pc+1) slot tail loadByte k room pay
  have keep := Frame.State.applyReadTouch_keeps ctx.block.rules
    ⟨(slotQuote ctx t slot).2, some (.slot ctx.recipient (wordToU256 slot))⟩
    (t.withMachine { t.machine with
      stack := wordToU256 (recipientStore ctx t slot) :: tail
      gasLeft := t.machine.gasLeft - (slotQuote ctx t slot).1 })
  refine ⟨Frame.Run.run_eq_of_prefix (.next h₁ (.next h₂ (.stop _))), keep.2.1, ?_, ?_, ?_⟩
  · exact congrArg Machine.memory keep.1
  · exact congrArg Machine.stack keep.1
  · exact congrArg Machine.gasLeft keep.1

/-! Memory writes may install a new backing array, even when the logical
    memory has already expanded. Prove the slice actually read by RETURN. -/

private theorem before_write (xs : Array UInt8) (bytes : Bytes) (i j : Nat) (lt : i < j) :
    (Jaune.Array.writeIfInBounds xs j bytes).getD i 0 = xs.getD i 0 := by
  induction bytes generalizing xs j with
  | nil => rfl
  | cons y ys ih =>
    rw [Jaune.Array.writeIfInBounds]
    split
    · rename_i bound
      rw [ih _ _ (by omega)]
      have rhs : i < xs.size := by omega
      simp [Array.getD, rhs, Nat.ne_of_gt lt]
    · rfl

private theorem slice_cons (xs : Array UInt8) (i n : Nat) (acc : Bytes) :
    Jaune.Array.sliceD.go xs acc i (n+1) 0 =
      xs.getD i 0 :: Jaune.Array.sliceD.go xs acc (i+1) n 0 := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Jaune.Array.sliceD.go, ih]
    conv => rhs; arg 2; rw [Jaune.Array.sliceD.go]
    rw [show i + (n+1) = i + 1 + n by omega]

private theorem slice_write (xs : Array UInt8) (i : Nat) (bytes : Bytes)
    (fits : i + bytes.length ≤ xs.size) :
    Jaune.Array.sliceD (Jaune.Array.writeIfInBounds xs i bytes) i bytes.length 0 = bytes := by
  induction bytes generalizing xs i with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons] at fits ⊢
    have bound : i < xs.size := by omega
    rw [Jaune.Array.writeIfInBounds, dite_eq_left bound]
    unfold Jaune.Array.sliceD
    rw [slice_cons, before_write _ _ _ _ (Nat.lt_succ_self _)]
    have head : (xs.set i y bound).getD i 0 = y := by simp [Array.getD, bound]
    rw [head]
    exact congrArg (List.cons y) (ih _ _ (by simp; omega))

theorem read_written_word (mem : Memory) (x : U256) :
    ((mem.write 0xc00 x.toBytes).read 0xc00 32).1 = x.toBytes := by
  generalize h : x.toBytes = bytes
  have len : bytes.length = 32 := h ▸ U256.length_toBytes x
  rw [← len]
  cases bytes with
  | nil => contradiction
  | cons y ys =>
    simp only [Memory.read, Memory.write]
    split
    · split
      · apply slice_write; assumption
      · apply slice_write
        rw [Jaune.Array.size_copyIfInBounds, Array.size_replicate]
    · apply slice_write
      rw [Jaune.Array.size_copyIfInBounds, Array.size_replicate, len]
      decide

/-- The mapping scratch space at 0xf00 lies above the return buffer.
    KECCAK256 expands at least to its end. -/
def covered (mem : Memory) : Prop :=
  ∃ n, mem.size = 32 * n ∧ 97 ≤ n

private theorem after_hash_covered (s : Frame.State) (tail : List U256) :
    covered (afterHash s 0xf00 tail).machine.memory := by
  exact ⟨max (ceilDiv s.machine.memory.size 32) 122, rfl,
    Nat.le_trans (by decide : 97 ≤ 122) (Nat.le_max_right _ _)⟩

private theorem no_expansion (m : Machine) (h : covered m.memory) :
    m.memoryExpansionCost [(0xc00, 32)] = 0 := by
  obtain ⟨n, sz, lo⟩ := h
  have div : ceilDiv (32*n) 32 = n := by simp [ceilDiv]
  simp only [Machine.memoryExpansionCost, memorySizeAfterAccesses,
    memorySizeAfterAccess, sz, div, show ceilDiv (0xc00+32) 32 = 97 from rfl,
    Nat.max_eq_left lo, ite_self, Nat.sub_self]

private theorem write_covered (mem : Memory) (h : covered mem) (x : U256) :
    covered (mem.write 0xc00 x.toBytes) := by
  obtain ⟨n, sz, lo⟩ := h
  generalize e : x.toBytes = bytes
  have len : bytes.length = 32 := e ▸ U256.length_toBytes x
  have fits : 0xc00 + bytes.length ≤ mem.size := by omega
  cases bytes with
  | nil => contradiction
  | cons y ys =>
    rw [Memory.write, dite_eq_left fits]
    split <;> exact ⟨n, sz, lo⟩

private def writeState (s : Frame.State) (x : U256) (tail : List U256) : Frame.State :=
  s.withMachine { s.machine with
    memory := s.machine.memory.write 0xc00 x.toBytes
    stack := tail
    gasLeft := s.machine.gasLeft - 3 }

private theorem store_step (ctx : CallContext) (s : Frame.State) (pc : Nat) (x : U256)
    (tail : List U256) (code : PlainOp.At ctx.code pc .mstore)
    (stack : s.machine.stack = 0xc00 :: x :: tail)
    (mem : covered s.machine.memory) (gas : 3 ≤ s.machine.gasLeft) :
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.next (pc+1) (writeState s x tail)) := by
  rw [step_of_next (r := ⟨pc, ctx, s⟩) (n := .plain .mstore) code]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    Frame.State.liftMachine, MemoryRow.step, bind, Except.bind, pure, Except.pure,
    Machine.popWords, Machine.pop, stack, ↓reduceIte, MemoryEffect.ranges,
    Machine.chargeGas, show (0xc00 : U256).toNat = 0xc00 from rfl]
  rw [no_expansion { s.machine with stack := tail } mem, Nat.add_zero]
  simp only [safeSub, Gas.veryLow, gas, ↓reduceIte]
  rfl

private def returnState (s : Frame.State) (tail : List U256) : Frame.State :=
  s.withMachine { s.machine with
    stack := tail
    memory := (s.machine.memory.read 0xc00 32).2 }

private theorem return_step (ctx : CallContext) (s : Frame.State) (pc : Nat)
    (tail : List U256) (code : HaltOp.At ctx.code pc .return_)
    (stack : s.machine.stack = 0xc00 :: 32 :: tail)
    (mem : covered s.machine.memory) :
    Frame.run ⟨pc, ctx, s⟩ =
      .ok (.finished (s.machine.memory.read 0xc00 32).1 (returnState s tail)) := by
  apply (Frame.run_iff _ _).mp
  refine ⟨.halt ?_⟩
  rw [step_of_halt (r := ⟨pc, ctx, s⟩) (l := .return_) code]
  simp only [Jaune.HaltOp.step, bind, Except.bind, pure, Except.pure,
    Frame.State.popToNat, Frame.State.liftMachineValue, Frame.State.withMachine,
    Machine.popToNat, Machine.pop, stack, Frame.State.chargeGas, Frame.State.liftMachine,
    Frame.State.memoryExpansionCost, Machine.chargeGas, show (0xc00 : U256).toNat = 0xc00 from rfl,
    show (32 : U256).toNat = 32 from rfl]
  rw [no_expansion { s.machine with stack := tail } mem]
  simp only [safeSub, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rfl

/-- Decoded suffix 61 0c 00 52 60 20 61 0c 00 f3. All five premises
    inspect the code via Jaune's decoder at the indicated positions. -/
def ReturnCode (code : ByteArray) (pc : Nat) : Prop :=
  NextOp.At code pc (.push [0x0c, 0] (by decide)) ∧
  PlainOp.At code (pc+3) .mstore ∧
  NextOp.At code (pc+4) (.push [0x20] (by decide)) ∧
  NextOp.At code (pc+6) (.push [0x0c, 0] (by decide)) ∧
  Jaune.HaltOp.At code (pc+9) .return_

theorem return_suffix (ctx : CallContext) (s : Frame.State) (pc : Nat)
    (x : U256) (tail : List U256) (code : ReturnCode ctx.code pc)
    (stack : s.machine.stack = x :: tail) (room : tail.length + 1 < 1024)
    (mem : covered s.machine.memory) (gas : 12 ≤ s.machine.gasLeft) :
    ∃ out, Frame.run ⟨pc, ctx, s⟩ = .ok (.finished x.toBytes out) ∧
      out.world = s.world ∧ out.machine.gasLeft = s.machine.gasLeft - 12 := by
  obtain ⟨dest, store, size, source, ret⟩ := code
  let a := SymbolicPush.post [0x0c, 0] s
  let b := writeState a x tail
  let c := SymbolicPush.post [0x20] b
  let d := SymbolicPush.post [0x0c, 0] c
  have ha : a.machine.stack = 0xc00 :: x :: tail := by
    change (0xc00 : U256) :: s.machine.stack = _
    rw [stack]
  have hb := store_step ctx a (pc+3) x tail store ha mem
    (by change 3 ≤ s.machine.gasLeft - 3; omega)
  have hd := return_step ctx d (pc+9) tail ret rfl (write_covered _ mem x)
  have output : (d.machine.memory.read 0xc00 32).1 = x.toBytes :=
    read_written_word s.machine.memory x
  rw [output] at hd
  refine ⟨returnState d tail, ?_, rfl, ?_⟩
  · have first : Frame.run ⟨pc, ctx, s⟩ = Frame.run ⟨pc+9, ctx, d⟩ := by
      apply Frame.Run.run_eq_of_prefix
      refine SymbolicPush.prepend _ _ dest (by change 3 ≤ s.machine.gasLeft; omega)
        (by rw [stack]; exact room) (.inl (by decide)) (.next hb ?_)
      refine SymbolicPush.prepend _ _ size ?_ ?_ (.inl (by decide)) ?_
      · change 3 ≤ s.machine.gasLeft - 3 - 3; omega
      · change tail.length < 1024; omega
      refine SymbolicPush.prepend _ _ source ?_ room (.inl (by decide)) (.stop _)
      change 3 ≤ s.machine.gasLeft - 3 - 3 - 3; omega
    exact first.trans hd
  · change s.machine.gasLeft - 3 - 3 - 3 - 3 = _
    omega

private def flagState (s : Frame.State) (x : U256) (tail : List U256) :=
  s.withMachine { s.machine with
    stack := x :: tail
    gasLeft := s.machine.gasLeft - 3 }

private theorem eq_step (ctx : CallContext) (s : Frame.State) (pc : Nat) (x : U256)
    (tail : List U256) (code : PlainOp.At ctx.code pc .eq)
    (stack : s.machine.stack = x :: 0 :: tail)
    (room : tail.length < 1024) (gas : 3 ≤ s.machine.gasLeft) :
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.next (pc+1) (flagState s (x.eqCheck 0) tail)) := by
  rw [step_of_next (r := ⟨pc, ctx, s⟩) (n := .plain .eq) code]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    Frame.State.liftMachine, WordRow.step, WordRow.binary, bind, Except.bind, pure, Except.pure,
    Machine.popWords, Machine.pop, stack, Machine.chargeGas, safeSub, Gas.veryLow, gas,
    ↓reduceIte, Machine.push, room]
  rfl

private theorem zero_step (ctx : CallContext) (s : Frame.State) (pc : Nat) (x : U256)
    (tail : List U256) (code : PlainOp.At ctx.code pc .iszero)
    (stack : s.machine.stack = x :: tail)
    (room : tail.length < 1024) (gas : 3 ≤ s.machine.gasLeft) :
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.next (pc+1) (flagState s (x.eqCheck 0) tail)) := by
  rw [step_of_next (r := ⟨pc, ctx, s⟩) (n := .plain .iszero) code]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    Frame.State.liftMachine, WordRow.step, WordRow.unary, bind, Except.bind,
    Machine.popWords, Machine.pop, stack, Machine.chargeGas, safeSub, Gas.veryLow, gas,
    ↓reduceIte, Machine.push, room]
  rfl

private theorem flag_value (store : Word → Word) (key base : Word) :
    (((wordToU256 ((readAt base).eval store key)).eqCheck 0).eqCheck 0) =
       wordToU256 ((presentAt base).eval store key) := by
  let v := (readAt base).eval store key
  change ((wordToU256 v).eqCheck 0).eqCheck 0 =
    wordToU256 (if (if v = 0 then (1 : Word) else 0) = 0 then 1 else 0)
  by_cases hv : v = 0
  · rw [hv]; rfl
  · have nz : wordToU256 v ≠ 0 := by
      intro z
      apply hv
      rw [← WordRepresentation.encode_decode v]
      exact congrArg u256ToWord z
    rw [U256.eqCheck, U256.eqCheck, ite_eq_right nz, ite_eq_right hv]
    rfl

/-- Dynamic hypotheses at KECCAK256. The membership view has a zero
    under the operands for the subsequent EQ. -/
structure ReadInput (ctx : CallContext) (s : Frame.State) (key base : Word)
    (tail : List U256) (membership : Bool) : Prop where
  stack : s.machine.stack = 0xf00 :: 64 :: (if membership then 0 :: tail else tail)
  room : tail.length + 1 < 1024
  preimage : (s.machine.memory.read 0xf00 64).1 = wordToBytesBE key ++ wordToBytesBE base
  gas : hashCost s 0xf00 + (slotQuote ctx s (keccakPair key base)).1 +
    (if membership then 18 else 12) ≤ s.machine.gasLeft

/-- Code at the cutpoint and through the return. -/
def ReadCode (code : ByteArray) (pc : Nat) (membership : Bool) : Prop :=
  code[pc]? = some 0x20 ∧ code[pc+1]? = some 0x54 ∧
  (membership = true → PlainOp.At code (pc+2) .eq ∧ PlainOp.At code (pc+3) .iszero) ∧
  ReturnCode code (pc + (if membership then 4 else 2))

structure ReadEntry (ctx : CallContext) (s : Frame.State) (pc : Nat) (key base : Word)
    (tail : List U256) (membership : Bool) : Prop where
  code : ReadCode ctx.code pc membership
  input : ReadInput ctx s key base tail membership

/-- Jaune executes the view from the hash through RETURN. Both forms
    preserve the whole world, including persistent and transient storage. -/
theorem read_return {ctx : CallContext} {s : Frame.State} {pc : Nat} {key base : Word}
    {tail : List U256} {membership : Bool} (e : ReadEntry ctx s pc key base tail membership) :
    let result := if membership then presentAt base else readAt base
    let cost := hashCost s 0xf00 + (slotQuote ctx s (keccakPair key base)).1 +
      (if membership then 18 else 12)
    ∃ out, Frame.run ⟨pc, ctx, s⟩ =
      .ok (.finished (wordToU256 (result.eval (recipientStore ctx s) key)).toBytes out) ∧
      out.world = s.world ∧ out.machine.gasLeft = s.machine.gasLeft - cost := by
  let rest := if membership then (0 : U256) :: tail else tail
  let t := afterLoad ctx (afterHash s 0xf00 rest) (keccakPair key base) rest
  obtain ⟨hashByte, loadByte, flag, ret⟩ := e.code
  have room := e.input.room
  have free : rest.length < 1024 := by
    unfold rest
    split
    · exact room
    · omega
  have gas := e.input.gas
  obtain ⟨run, world, mem, stack, paid⟩ := read_jaune ctx s pc 0xf00 rest key base
    hashByte loadByte e.input.stack free e.input.preimage (Nat.le_of_add_right_le gas)
  have coveredT : covered t.machine.memory := by
    rw [show t.machine.memory = _ from mem]
    exact after_hash_covered s rest
  rw [run]
  cases membership with
  | false =>
    obtain ⟨out, done, fixed, spent⟩ := return_suffix ctx t (pc+2) _ tail ret stack room
      coveredT (by rw [paid]; change _ + 12 ≤ _ at gas; omega)
    refine ⟨out, done, fixed.trans world, ?_⟩
    rw [spent, paid, Nat.sub_sub, Nat.sub_sub]
    rfl
  | true =>
    let x := wordToU256 ((readAt base).eval (recipientStore ctx s) key)
    let a := flagState t (x.eqCheck 0) tail
    let b := flagState a ((x.eqCheck 0).eqCheck 0) tail
    obtain ⟨eq, iz⟩ := flag rfl
    have funding : 18 ≤ t.machine.gasLeft := by
      rw [paid]; change _ + 18 ≤ _ at gas; omega
    have eqRun := eq_step ctx t (pc+2) x tail eq stack (by omega) (by omega)
    have izRun := zero_step ctx a (pc+3) (x.eqCheck 0) tail iz rfl (by omega)
      (by change 3 ≤ t.machine.gasLeft - 3; omega)
    have flags : Frame.run ⟨pc+2, ctx, t⟩ = Frame.run ⟨pc+4, ctx, b⟩ :=
      Frame.Run.run_eq_of_prefix (.next eqRun (.next izRun (.stop _)))
    have value : b.machine.stack =
        wordToU256 ((presentAt base).eval (recipientStore ctx s) key) :: tail :=
      congrArg (· :: tail) (flag_value _ _ _)
    obtain ⟨out, done, fixed, spent⟩ := return_suffix ctx b (pc+4) _ tail ret value room
      coveredT (by change 12 ≤ t.machine.gasLeft - 3 - 3; omega)
    refine ⟨out, flags.trans done, fixed.trans world, ?_⟩
    rw [spent]
    change t.machine.gasLeft - 3 - 3 - 12 =
      s.machine.gasLeft - (hashCost s 0xf00 + (slotQuote ctx s (keccakPair key base)).1 + 18)
    rw [paid]; omega

/-- A successful raw frame result with exactly these 32 output bytes. -/
def returnsWord (r : Frame.Running) (w : Word) : Prop :=
  ∃ out, Frame.run r = .ok (.finished (wordToU256 w).toBytes out)

theorem read_return_iff {ctx : CallContext} {s : Frame.State} {pc : Nat} {key base : Word}
    {tail : List U256} {membership : Bool} (e : ReadEntry ctx s pc key base tail membership)
    (w : Word) :
    returnsWord ⟨pc, ctx, s⟩ w ↔
      w = (if membership then presentAt base else readAt base).eval (recipientStore ctx s) key := by
  obtain ⟨out, run, _⟩ := read_return e
  constructor
  · rintro ⟨_, h⟩
    have bytes := (Frame.Exit.finished.inj (Except.ok.inj (h.symm.trans run))).1
    have words := congrArg (fun bs : Bytes => u256ToWord bs.toU256) bytes
    simpa only [U256.toU256_toBytes, wordToU256, u256ToWord, WordRepresentation.encode_decode]
      using words
  · rintro rfl
    exact ⟨out, run⟩

/-- Replace the two successful frame observations by one interval test.
    The contexts (including calldata and gas) may differ. The only shared
    state required here is agreement at the one derived persistent slot. -/
theorem fuse_jaune {flagCtx timeCtx : CallContext} {flagState timeState : Frame.State}
    {flagPc timePc : Nat} {key base : Word} {flagTail timeTail : List U256}
    (flag : ReadEntry flagCtx flagState flagPc key base flagTail true)
    (stamp : ReadEntry timeCtx timeState timePc key base timeTail false)
    (same : recipientStore flagCtx flagState (keccakPair key base) =
            recipientStore timeCtx timeState (keccakPair key base))
    (now age : Nat) :
    (returnsWord ⟨flagPc, flagCtx, flagState⟩ 1 ∧
      ∃ w, returnsWord ⟨timePc, timeCtx, timeState⟩ w ∧
        w.toNat ≤ now ∧ now ≤ w.toNat + age) ↔
    interval now age (recipientStore timeCtx timeState (keccakPair key base)).toNat := by
  have accept : fuse (presentAt base) (readAt base) = some base := by
    unfold fuse
    exact ite_eq_left ⟨rfl, rfl⟩
  rw [← fuse_iff accept]
  simp only [read_return_iff flag, read_return_iff stamp, ↓reduceIte, Bool.false_eq_true,
    exists_eq_left, fresh, presentAt, readAt, Expr.eval, same]
  exact and_congr eq_comm Iff.rfl

/-! Executable check for code recovered by the frontend. This only
    discharges static hypotheses. It does not establish reachability. -/

local instance : DecidableEq Jaune.Op := by
  intro a b
  cases a <;> cases b <;>
    simp only [reduceCtorEq, Jaune.Op.next.injEq, Jaune.Op.jump.injEq, Jaune.Op.halt.injEq] <;>
    infer_instance

private instance (code : ByteArray) (pc : Nat) (membership : Bool) :
    Decidable (ReadCode code pc membership) := by
  unfold ReadCode ReturnCode NextOp.At PlainOp.At Jaune.HaltOp.At
  infer_instance

/-- Return the KECCAK256 program counter only if the recovered expression,
    the RETURN position and Jaune's decoded suffix all agree. -/
def checkedRead (code : ByteArray) (selector : UInt32) (base : Word) (membership : Bool) :
    Option Nat := do
  let r ← (lift code selector).toOption
  let delta := if membership then 13 else 11
  let pc := r.returnPc - delta
  if r.value = (if membership then presentAt base else readAt base) ∧
     r.returnPc = pc + delta ∧ ReadCode code pc membership
  then some pc else none

theorem checkedRead_sound {code : ByteArray} {selector : UInt32} {base : Word}
    {membership : Bool} {pc : Nat} (ok : checkedRead code selector base membership = some pc) :
    ReadCode code pc membership ∧
    ∃ r, lift code selector = .ok r ∧
      r.value = (if membership then presentAt base else readAt base) ∧
      r.returnPc = pc + (if membership then 13 else 11) := by
  unfold checkedRead at ok
  cases h : lift code selector with
  | error _ => simp [h, Except.toOption] at ok
  | ok r =>
    simp only [h, Except.toOption, bind, Option.bind] at ok
    have unpack {p : Prop} [Decidable p] {k : Nat} :
        (if p then some k else none) = some pc → p ∧ k = pc := by
      split
      · exact fun e => ⟨by assumption, Option.some.inj e⟩
      · intro e; contradiction
    obtain ⟨test, rfl⟩ := unpack ok
    exact ⟨test.2.2, r, rfl, test.1, test.2.1⟩

/-- Combine a concrete check with the remaining dynamic premises. -/
theorem read_checked {ctx : CallContext} {s : Frame.State} {pc : Nat} {key base : Word}
    {selector : UInt32} {tail : List U256} {membership : Bool}
    (ok : checkedRead ctx.code selector base membership = some pc)
    (input : ReadInput ctx s key base tail membership) :
    ∃ r out, lift ctx.code selector = .ok r ∧
      Frame.run ⟨pc, ctx, s⟩ =
        .ok (.finished (wordToU256 (r.value.eval (recipientStore ctx s) key)).toBytes out) ∧
      out.world = s.world := by
  obtain ⟨code, r, extracted, expr, _⟩ := checkedRead_sound ok
  obtain ⟨out, run, world, _⟩ := read_return (ReadEntry.mk code input)
  exact ⟨r, out, extracted, by rw [expr]; exact run, world⟩

/-- Once the two paths from frame entry reach the checked suffixes,
    one storage opening at the derived slot suffices for both observations.
    The paths and their dynamic entry conditions are explicit premises. -/
theorem fuse_checked {flagCtx timeCtx : CallContext} {flagInit timeInit flagState timeState : Frame.State}
    {flagPc timePc : Nat} {flagSel timeSel : UInt32} {key base value : Word}
    {flagTail timeTail : List U256}
    (flagCode : checkedRead flagCtx.code flagSel base true = some flagPc)
    (timeCode : checkedRead timeCtx.code timeSel base false = some timePc)
    (flagPath : Frame.Run.Prefix ⟨0, flagCtx, flagInit⟩ ⟨flagPc, flagCtx, flagState⟩)
    (timePath : Frame.Run.Prefix ⟨0, timeCtx, timeInit⟩ ⟨timePc, timeCtx, timeState⟩)
    (flag : ReadInput flagCtx flagState key base flagTail true)
    (stamp : ReadInput timeCtx timeState key base timeTail false)
    (flagSlot : recipientStore flagCtx flagState (keccakPair key base) = value)
    (timeSlot : recipientStore timeCtx timeState (keccakPair key base) = value)
    (now age : Nat) :
    (returnsWord ⟨0, flagCtx, flagInit⟩ 1 ∧
      ∃ w, returnsWord ⟨0, timeCtx, timeInit⟩ w ∧
        w.toNat ≤ now ∧ now ≤ w.toNat + age) ↔ interval now age value.toNat := by
  have fuse := fuse_jaune ⟨(checkedRead_sound flagCode).1, flag⟩
    ⟨(checkedRead_sound timeCode).1, stamp⟩ (flagSlot.trans timeSlot.symm) now age
  rw [timeSlot] at fuse
  unfold returnsWord at fuse ⊢
  simpa only [Frame.Run.run_eq_of_prefix flagPath, Frame.Run.run_eq_of_prefix timePath] using fuse

end Dreggference.Evm.Lift

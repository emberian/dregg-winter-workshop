-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Transaction
import Dsig.Tooth

/-!
# A program that the two layouts do not run the same

What goes through today goes through in the older layout. The converse is false (`the_layouts_differ`). `peek` reads the first byte past its only account's data and returns it. Over the one buffer that is a zero of the room to grow, so the program ends
well; over regions it is outside, and the instruction fails. A program that reads there, or the padding between two accounts, or goes from one account to the next by its pointer alone, ran until the layout changed and does not since.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false

/-- A program of these instructions. -/
def loadedOf (code : List UInt64) : Elf.Loaded :=
  { version := .v3, image := ⟨(code.flatMap fun w => (List.range 8).map fun i => (w >>> (8 * i).toUInt64).toUInt8).toArray⟩, rodataSz := 0, textAt := 0, textOff := 0, textCnt := code.length, textSz := 8 * code.length, entryPc := 0, calldests := [] }

/-- `r0 = the byte at r1 + 99; exit`: the input begins with eight bytes, the account's header has 88, and it has three. -/
def peek : Elf.Loaded := loadedOf [0x0000000000631071, 0x95]

def keyOf (b : UInt8) : Pubkey := ⟨⟨Array.replicate 32 b⟩, by simp [ByteArray.size]⟩

/-- An account of the program with three bytes, and the program. -/
def two : TxnCtx := { keys := #[keyOf 1, keyOf 2], accounts := #[⟨5, ⟨#[7, 8, 9]⟩, keyOf 2, false⟩, ⟨1, .empty, keyOf 3, true⟩] }
def one : InstrInfo := { programIdx := 1, accounts := #[⟨0, 0, true, false⟩], data := .empty }

def layoutsOf (regions : Bool) : FeatureSet := { active := fun x => regions && (x == .virtual_address_space_adjustments || x == .account_data_direct_mapping) }
def envOf (regions : Bool) : ExecEnv := { features := layoutsOf regions, sysvars := {}, epochStakes := .unavailable, slot := 0 }

/-- Nobody is invoked. -/
def nobody : Invoker := fun t _ cu => ⟨t, cu, .ok ()⟩

def outcome (regions : Bool) : InstrOutcome := bpfExecute nobody (envOf regions) two one 100 ⟨peek, peek.toProgram (layoutsOf regions)⟩ false

theorem layouts : Layouts (layoutsOf false) (layoutsOf true) := ⟨rfl, rfl, rfl, fun x h h' => by
  have a : (x == Feature.virtual_address_space_adjustments) = false := by simpa using h
  have b : (x == Feature.account_data_direct_mapping) = false := by simpa using h'
  simp only [layoutsOf, a, b, Bool.or_self, Bool.and_false]⟩

/-- A successful serialization followed by the last valid byte and the
specific fault the VM reported for `peek`'s first instruction. -/
def peekBoundary : Option (U64 × U64 × Nat × Bool) := do
  let sr ← (serializeParameters (.ofFeatures (layoutsOf true)) two one false).toOption
  let p := peek.toProgram (layoutsOf true)
  let t := startVm (envOf true) two one 100 ⟨peek, p⟩ sr
  let last ← t.mem.translate p.memCfg (t.getReg 1 + 98) 1 false
  match step p t with
  | .fault (.accessViolation va len store) _ => some (t.mem.load last 1, va, len, store)
  | _ => none

#tooth tooth_peek_boundary : peekBoundary = some (9, 0x400000063, 1, false) := by decide +kernel

/-- Today the instruction fails. -/
theorem today_fails : (outcome true).result = .fail .invalidRealloc := by decide +kernel

theorem fresh0 : Fresh one 0 := rfl
theorem res0 : Resolves two one := fun i hi _ => by
  obtain rfl : i = 0 := by have : i < 1 := hi; omega
  exact ⟨rfl, rfl⟩

/-- **In the older layout the same program ends well**, with zero. -/
theorem older_runs : ∃ sr v c, serializeParameters (.ofFeatures (layoutsOf false)) two one false = .ok sr ∧
    run (peek.toProgram (layoutsOf false)) (syscallHandler (layoutsOf false) (peek.toProgram (layoutsOf false)).memCfg nobody) (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr) (startCtx (envOf false) two one sr) = ⟨.ok (), v, c⟩ ∧
    v.getReg 0 = 0 ∧ v.mem.input = #[wholeInput sr.buffer] ∧ v.mem.resizeDelta = two.resizeDelta ∧ c.txn = two := by
  obtain ⟨sr, ok, inp, regs, buf, addr, -, -⟩ := serialize_legacy (.ofFeatures (layoutsOf false)) rfl two one (keyOf 2) (by decide) rfl res0
  -- What the buffer has at the place that is read.
  have n0 : near two one 0 = 8 := by unfold near; rw [legacyPre_size]; rfl
  have zero : sr.buffer.get! 99 = 0 := by
    have := buf_zero (t := two) (instr := one) (.ofFeatures (layoutsOf false)) (keyOf 2) res0 (j := 0) (by decide) fresh0 (k := 3) (by decide) (by decide)
    rw [n0] at this
    rw [buf]; exact this
  have long : 99 < sr.buffer.size := by
    obtain ⟨x, hx⟩ := buf_prefix (t := two) (instr := one) (.ofFeatures (layoutsOf false)) (keyOf 2) (i := 1) (Nat.le_refl _)
    have h : near two one 1 = _ := near_next (t := two) (by decide) fresh0 res0
    have e : sr.buffer = legacyBuf (.ofFeatures (layoutsOf false)) two one (keyOf 2) := buf
    unfold near at h n0
    rw [e, hx, ByteArray.size_append, h, n0]; omega
  -- Its two steps.
  have r1 : (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr).getReg 1 = 0x400000000 := rfl
  have mem : (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr).mem.input = #[wholeInput sr.buffer] := inp
  generalize hs : startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr = s at r1 mem
  have pc : s.pc = 0 := by rw [← hs]; rfl
  have cu : s.cu = 100 := by rw [← hs]; rfl
  have fr : s.frames = [] := by rw [← hs]; rfl
  have w0 : (peek.toProgram (layoutsOf false)).text[0]? = some 0x0000000000631071 := by decide +kernel
  have w1 : (peek.toProgram (layoutsOf false)).text[1]? = some 0x95 := by decide +kernel
  have d0 : decode (peek.toProgram (layoutsOf false)).version (RawInstr.ofWord 0x0000000000631071) = some (.load .b 0 1 99) := by decide +kernel
  have d1 : decode (peek.toProgram (layoutsOf false)).version (RawInstr.ofWord 0x95) = some .exit := by decide +kernel
  have tr : s.mem.translate (peek.toProgram (layoutsOf false)).memCfg (s.getReg 1 + sx16 99) 1 false = some ⟨.input 0, 99⟩ := by
    rw [r1]
    have ix : s.mem.inputIdx 99 = 0 := by unfold Memory.inputIdx; rw [mem]; simp [List.findIdx?_cons, wholeInput, long]
    unfold Memory.translate
    dsimp only
    rw [show ((0x400000000 + sx16 99 : U64) >>> 32).toNat = 4 by decide, show ((0x400000000 + sx16 99 : U64) &&& 0xffffffff).toNat = 99 by decide]
    simp only [ix, mem]
    have : ¬ 1 > sr.buffer.size - (99 - 0) := by omega
    simp [wholeInput, this]
  have byte : s.mem.load ⟨.input 0, 99⟩ 1 = 0 := by
    unfold Memory.load loadLE64
    rw [bytes_input (r := wholeInput sr.buffer) (by rw [mem]; rfl)]
    show UInt64.ofNat (loadLE sr.buffer 99 1) = 0
    simp only [loadLE, zero]; rfl
  obtain ⟨s1, e1, p1, f1, c1, g1, m1⟩ : ∃ s1, step (peek.toProgram (layoutsOf false)) s = .next s1 ∧ s1.pc = 1 ∧ s1.frames = [] ∧ s1.cu = 99 ∧ s1.getReg 0 = 0 ∧ s1.mem = s.mem := by
    unfold step
    rw [cu]
    dsimp only
    rw [pc, w0]
    dsimp only
    rw [d0]
    dsimp only
    have : exec (peek.toProgram (layoutsOf false)) s.toMachine (.load .b 0 1 99) = .next ((s.toMachine.setReg 0 (s.mem.load ⟨.input 0, 99⟩ 1)).setPc (s.pc + 1)) := by
      simp only [exec]
      rw [show s.mem.translate (peek.toProgram (layoutsOf false)).memCfg (s.toMachine.getReg 1 + sx16 99) MemSz.b.bytes false = some ⟨.input 0, 99⟩ from tr]
      rfl
    rw [this, byte]
    refine ⟨_, rfl, ?_, fr, rfl, ?_, rfl⟩
    · show s.pc + 1 = 1; rw [pc]
    · show (s.reg.set 0 0)[0] = 0; simp
  obtain ⟨s2, e2, g2, m2⟩ : ∃ s2, step (peek.toProgram (layoutsOf false)) s1 = .exit s2 ∧ s2.getReg 0 = 0 ∧ s2.mem = s1.mem := by
    unfold step
    rw [c1]
    dsimp only
    rw [p1, w1]
    dsimp only
    rw [d1]
    dsimp only
    have : exec (peek.toProgram (layoutsOf false)) s1.toMachine .exit = .exit s1.toMachine := by simp only [exec, f1]
    rw [this]
    exact ⟨_, rfl, g1, rfl⟩
  refine ⟨sr, s2, startCtx (envOf false) two one sr, ok, ?_, g2, by rw [m2, m1, mem], by rw [m2, m1, ← hs]; rfl, rfl⟩
  rw [hs]
  unfold run
  rw [cu]
  unfold runFuel
  rw [e1]
  dsimp only
  unfold runFuel
  rw [e2]

/-- The loader also accepts the account writeback after the two instructions. -/
theorem older_succeeds : (outcome false).result = .ok () := by
  obtain ⟨sr, v, c, hs, run_, zero, inp, delta, ctx⟩ := older_runs
  obtain ⟨sr', hs', -, regions, buf, -, -, lens⟩ :=
    serialize_legacy (.ofFeatures (layoutsOf false)) rfl two one (keyOf 2) (by decide) rfl res0
  rw [hs] at hs'
  cases hs'
  have pull : pullAccounts sr.regions one c.txn v.mem = two := by
    unfold pullAccounts
    rw [regions, inp, ctx, delta, ← Array.foldl_toList,
      show (#[wholeRegion sr.buffer.size].zip #[wholeInput sr.buffer]).toList =
        [(wholeRegion sr.buffer.size, wholeInput sr.buffer)] by simp]
    rfl
  have after : sr.bufferAfter v.mem.input = sr.buffer := by
    rw [inp]
    exact after_whole regions rfl _ rfl
  let a : Nat → Account := fun _ => ⟨5, ⟨#[7, 8, 9]⟩, keyOf 2, false⟩
  have only : ∀ i, i < one.accounts.size → i = 0 := fun i hi => by
    have : i < 1 := hi
    omega
  have fresh : ∀ i, i < one.accounts.size → Fresh one i := fun i hi => by rw [only i hi]; exact fresh0
  have acct : ∀ i, i < one.accounts.size → two.accounts[idxOf one i]? = some (a i) :=
    fun i hi => by rw [only i hi]; rfl
  have keys : ∀ i, i < one.accounts.size → two.keys[idxOf one i]? = some (keyOf 1) :=
    fun i hi => by rw [only i hi]; rfl
  have seg : Seg sr.buffer 0 (Bytes.u64le one.accounts.size ++ legacyRecords two one one.accounts.size) := by
    have h := Seg.refl sr.buffer
    rw [buf] at h ⊢
    exact h.inl.inl.inl.inl
  have back := deserialize_frame (.ofFeatures (envOf false).features) rfl two one sr.preLens sr.buffer sr.buffer a
    (pk := keyOf 2) rfl (by decide) fresh acct
    (fun i hi => by rw [lens i hi, only i hi]; rfl)
    (fun i hi => ⟨_, _, records_at (k := fun _ => keyOf 1) fresh acct keys seg i hi⟩)
    (fun _ _ => by change 5 < 2^64; decide) (fun _ _ => by change 3 ≤ maxPermittedDataLength; decide) rfl (fun _ _ => rfl)
    (fun i hi => Or.inl (by rw [only i hi]; exact ⟨rfl, rfl⟩))
  unfold outcome
  rw [execute_eq nobody (envOf false) two one 100 _ hs]
  have cost : heapCost (envOf false).heapSize = 0 := by decide
  have fits : ¬ (envOf false).heapSize > heapMax := by decide
  rw [cost, Nat.sub_zero, ite_eq_right (show ¬ (0 : Nat) > 100 by decide), ite_eq_right fits]
  change (concluded (envOf false) two one sr (run (peek.toProgram (layoutsOf false)) (syscallHandler (layoutsOf false) (peek.toProgram (layoutsOf false)).memCfg nobody) (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr) (startCtx (envOf false) two one sr))).result = .ok ()
  rw [run_]
  simp only [concluded, bpfReturn, Id.run, zero, pull, after, back]
  rfl

/-- The same instruction succeeds with one buffer and fails with direct mapping. -/
#tooth the_layouts_differ : Layouts (envOf false).features (envOf true).features ∧
    (outcome false).result = .ok () ∧ (outcome true).result = .fail .invalidRealloc ∧
    ∃ sr v c, serializeParameters (.ofFeatures (layoutsOf false)) two one false = .ok sr ∧
      run (peek.toProgram (layoutsOf false)) (syscallHandler (layoutsOf false) (peek.toProgram (layoutsOf false)).memCfg nobody) (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr) (startCtx (envOf false) two one sr) = ⟨.ok (), v, c⟩ ∧ v.getReg 0 = 0 :=
  by
    obtain ⟨sr, v, c, ok, ran, zero, -⟩ := older_runs
    exact ⟨layouts, older_succeeds, today_fails, sr, v, c, ok, ran, zero⟩

#assert_std_axioms tooth_peek_boundary older_succeeds the_layouts_differ
end SolanaLift.Layout

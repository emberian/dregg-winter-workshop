-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Transaction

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

/-- Today the instruction fails. -/
theorem today_fails : (outcome true).result = .fail .invalidRealloc := by decide +kernel

theorem fresh0 : Fresh one 0 := rfl
theorem res0 : Resolves two one := fun i hi _ => by
  obtain rfl : i = 0 := by have : i < 1 := hi; omega
  exact ⟨rfl, rfl⟩

/-- **In the older layout the same program ends well**, with zero. -/
theorem older_runs : ∃ sr v c, serializeParameters (.ofFeatures (layoutsOf false)) two one false = .ok sr ∧
    run (peek.toProgram (layoutsOf false)) (syscallHandler (layoutsOf false) (peek.toProgram (layoutsOf false)).memCfg nobody) (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr) (startCtx (envOf false) two one sr) = ⟨.ok (), v, c⟩ ∧ v.getReg 0 = 0 := by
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
  obtain ⟨s1, e1, p1, f1, c1, g1⟩ : ∃ s1, step (peek.toProgram (layoutsOf false)) s = .next s1 ∧ s1.pc = 1 ∧ s1.frames = [] ∧ s1.cu = 99 ∧ s1.getReg 0 = 0 := by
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
    refine ⟨_, rfl, ?_, fr, rfl, ?_⟩
    · show s.pc + 1 = 1; rw [pc]
    · show (s.reg.set 0 0)[0] = 0; simp
  obtain ⟨s2, e2, g2⟩ : ∃ s2, step (peek.toProgram (layoutsOf false)) s1 = .exit s2 ∧ s2.getReg 0 = 0 := by
    unfold step
    rw [c1]
    dsimp only
    rw [p1, w1]
    dsimp only
    rw [d1]
    dsimp only
    have : exec (peek.toProgram (layoutsOf false)) s1.toMachine .exit = .exit s1.toMachine := by simp only [exec, f1]
    rw [this]
    exact ⟨_, rfl, g1⟩
  refine ⟨sr, s2, startCtx (envOf false) two one sr, ok, ?_, g2⟩
  rw [hs]
  unfold run
  rw [cu]
  unfold runFuel
  rw [e1]
  dsimp only
  unfold runFuel
  rw [e2]

/-- **The converse is false**: a run that ends well over the one buffer, of an instruction that fails today. -/
theorem the_layouts_differ : Layouts (envOf false).features (envOf true).features ∧ (outcome true).result = .fail .invalidRealloc ∧
    ∃ sr v c, serializeParameters (.ofFeatures (layoutsOf false)) two one false = .ok sr ∧
      run (peek.toProgram (layoutsOf false)) (syscallHandler (layoutsOf false) (peek.toProgram (layoutsOf false)).memCfg nobody) (startVm (envOf false) two one 100 ⟨peek, peek.toProgram (layoutsOf false)⟩ sr) (startCtx (envOf false) two one sr) = ⟨.ok (), v, c⟩ ∧ v.getReg 0 = 0 :=
  ⟨layouts, today_fails, older_runs⟩

#assert_std_axioms the_layouts_differ
end SolanaLift.Layout

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.BuiltinRows
import SolanaLift.Path.ClosePath

/-!
# A satisfied conservation step answers for an invoked SPL Token CloseAccount

A `partialConservationStep` of kind 2 states a close in its own port words: the account's state, its authority, that it
is empty unless it is wrapped SOL, and that its lamports go to the destination. `ClosePorts` says which of them are the
instruction's and its accounts'. `closeStep_bytes`: with the step's rules the instruction's input is one the deployed
bytecode closes the account on (`Path.CloseBytes`), and `closeStep_discharged` is the callee a caller's join needs:
nothing run, the closing account emptied and given to the System program, the destination paid what it held, wrapped SOL
included.

What the path asks beyond the step's rules is in `ClosePorts` too: the account's owner is neither the incinerator nor
the zero address (`ordinary`), which the bytecode tests on their first words.
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine SolanaLift.PartialConservation SolanaLift.Path

set_option autoImplicit false

local notation "read64" => Trjitt.Sbpf.readU64LE

/-- The kind of close a step's flags say. -/
def closeKind (w : Nat → BitVec 64) : CloseKind := ⟨decide (w nativeW = 1#64), decide (w useAltW = 1#64)⟩

/-- The port words of an SPL Token CloseAccount are the instruction's and its accounts': the closing account 0, the
destination 1 and the authority 2. -/
structure ClosePorts (t : TxnCtx) (instr : InstrInfo) (acc : Nat → Account) (key : Nat → Pubkey) (w : Nat → BitVec 64) : Prop where
  kind : w kindW = 2#64
  legacy : w token2022W = 0#64
  count : instr.accounts.size = 3
  fresh : ∀ i, i < instr.accounts.size →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i)
  hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i)
  w₀ : (instr.accounts.getD 0 default).isWritable = true
  w₁ : (instr.accounts.getD 1 default).isWritable = true
  ixLen : 1 ≤ instr.data.size
  tag : instr.data.get! 0 = 9
  size : (acc 0).data.size = 165
  owner : ∀ i, i < 4 → read64 (acc 0).owner.bytes (8 * i) = U (w (srcProgW + i))
  lam₀ : (acc 0).lamports = (w srcLampPreW).toNat
  lam₁ : (acc 1).lamports = (w dstLampPreW).toNat
  /-- An account the bank holds. -/
  live : (acc 0).lamports ≠ 0
  /-- The state byte, the native tag and amount, and the close authority's tag. -/
  state : ((acc 0).data.get! 108).toUInt64 = U (w srcStateW)
  native : (acc 0).data.get! 109 = 1 ↔ w nativeW = 1#64
  balance : read64 (acc 0).data 64 = U (w srcBalPreW)
  altTag : ((acc 0).data.get! 129).toUInt64 = U (w altTagW)
  tokenOwner : ∀ i, i < 4 → read64 (acc 0).data (32 + 8 * i) = U (w (srcOwnerW + i))
  alt : ∀ i, i < 4 → read64 (acc 0).data (133 + 8 * i) = U (w (altW + i))
  /-- The authority account's address is the step's signer. -/
  auth : ∀ i, i < 4 → read64 (key 2).bytes (8 * i) = U (w (authW + i))
  ordinary : read64 (acc 0).data 32 ≠ incinerator ∧ read64 (acc 0).data 32 ≠ 0

variable {t : TxnCtx} {instr : InstrInfo} {acc : Nat → Account} {key : Nat → Pubkey} {w : Nat → BitVec 64}

/-- What a satisfied close step does to the lamports. -/
theorem closeStep_lamports (kind : w kindW = 2#64) (sat : partialConservationStep.Sat w) :
    (w srcLampPostW).toNat = 0 ∧ (w dstLampPostW).toNat = (w dstLampPreW).toNat + (w srcLampPreW).toNat := by
  have S := partialConservationRows_sound sat
  have a := S.srcLamports
  have b := S.dstLamports
  simp [lampOut, lampIn, kind] at a b
  omega

theorem closeStep_program (p : ClosePorts t instr acc key w) (sat : partialConservationStep.Sat w) :
    (acc 0).owner = Pubkey.tokenProgram := by
  have S := partialConservationRows_sound sat
  have prog := S.program.1 (.inr p.kind)
  rw [ite_eq_right (show ¬ w token2022W = 1#64 by rw [p.legacy]; decide)] at prog
  apply pubkey_of_words
  intro i hi
  apply UInt64.eq_of_toBitVec_eq
  rw [p.owner i hi, ← programWord_token i hi]
  exact is4_at prog i hi

/-- **The step's rules are the bytecode's**: the input of an instruction with the ports of a satisfied close step takes the
path. -/
theorem closeStep_bytes (p : ClosePorts t instr acc key w) (sat : partialConservationStep.Sat w) (cfg : SerializeCfg)
    (pk : Pubkey) : CloseBytes (closeKind w) (legacyBuf cfg t instr pk) (recOff acc 2) (Shape.of cfg t instr).ixOff := by
  have S := partialConservationRows_sound sat
  have count := p.count
  have whole := Seg.refl (legacyBuf cfg t instr pk)
  have R : ∀ i, i < instr.accounts.size → RecordAt (legacyBuf cfg t instr pk) (recOff acc i)
      (instr.accounts.getD i default).isSigner (key i) (acc i) := fun i hi =>
    records_at p.fresh p.hacc p.hkey whole.inl.inl.inl.inl i hi
  have R0 := R 0 (by omega)
  have R2 := R 2 (by omega)
  rw [show recOff acc 0 = 8 from rfl] at R0
  have ixSeg : Seg (legacyBuf cfg t instr pk) (Shape.of cfg t instr).ixOff instr.data := by
    refine whole.inl.inl.inr.at ?_
    rw [Shape.ixOff, show (Shape.of cfg t instr).accounts = posList t instr instr.accounts.size from rfl, ← legacyRecords_size']
    simp only [ByteArray.size_append, u64le_size]
    omega
  generalize legacyBuf cfg t instr pk = L at R0 R2 ixSeg
  have byte : ∀ x, x < 165 → L.get! (96 + x) = (acc 0).data.get! x := fun x hx =>
    R0.dataSeg.get x (by rw [p.size]; exact hx)
  have word : ∀ x, x + 8 ≤ 165 → read64 L (96 + x) = read64 (acc 0).data x := fun x hx =>
    R0.dataSeg.read64 x (by rw [p.size]; exact hx)
  have small : ∀ {x y : UInt8}, x.toUInt64 = y.toUInt64 → x = y := fun {x y} h => by
    have := congrArg UInt64.toUInt8 h; simpa using this
  have tagAlt : (acc 0).data.get! 129 = 1 ↔ w useAltW = 1#64 := by
    have e := p.altTag
    rw [S.closeAuthority p.kind] at e
    constructor
    · intro h; rw [h] at e; exact (U_inj (e.symm.trans rfl : U (w useAltW) = U 1#64))
    · intro h; rw [h] at e; exact small e
  have hnat : (closeKind w).native = true ↔ w nativeW = 1#64 := decide_eq_true_iff
  have halt : (closeKind w).alt = true ↔ w useAltW = 1#64 := decide_eq_true_iff
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, ⟨?_, ?_⟩, fun i hi => ?_⟩
  · have := ixSeg.get 0 (by have := p.ixLen; omega)
    rw [Nat.add_zero] at this
    rw [this, p.tag]
  · rw [show 204 = 96 + 108 from rfl, byte 108 (by omega)]
    apply small
    rw [p.state, S.states.1 (.inr p.kind)]; rfl
  · rw [show 205 = 96 + 109 from rfl, byte 109 (by omega), p.native, hnat]
  · rw [show 225 = 96 + 129 from rfl, byte 129 (by omega), tagAlt, halt]
  · have n0 : w nativeW = 0#64 := S.bits.2.2.2.1.resolve_right fun e => by rw [hnat.2 e] at h; cases h
    rw [show 160 = 96 + 64 from rfl, word 64 (by omega), p.balance, (S.closeEmpty p.kind).2 n0]; rfl
  · rw [show 128 = 96 + 32 from rfl, word 32 (by omega)]; exact p.ordinary.1
  · rw [show 128 = 96 + 32 from rfl, word 32 (by omega)]; exact p.ordinary.2
  · rw [R2.key (8 * i) (by omega), p.auth i hi]
    by_cases a : w useAltW = 1#64
    · rw [ite_eq_left (halt.2 a), show 229 + 8 * i = 96 + (133 + 8 * i) by omega, word _ (by omega), p.alt i hi,
        is4_at (S.authority.2.2 a).2 i hi]
    · have a0 : w useAltW = 0#64 := S.bits.2.2.1.resolve_right a
      rw [ite_eq_right (fun h => a (halt.1 h)), show 128 + 8 * i = 96 + (32 + 8 * i) by omega, word _ (by omega),
        p.tokenOwner i hi, is4_at (S.authority.2.1 (.inr p.kind) a0) i hi]

/-- The lamports of a three-account instruction. -/
theorem instrLamports_three (t : TxnCtx) (instr : InstrInfo) (count : instr.accounts.size = 3)
    (n01 : idxOf instr 0 ≠ idxOf instr 1) (n02 : idxOf instr 0 ≠ idxOf instr 2) (n12 : idxOf instr 1 ≠ idxOf instr 2) :
    t.instrLamports instr = ((t.accounts[idxOf instr 0]?.map fun x : Account => x.lamports).getD 0) +
      ((t.accounts[idxOf instr 1]?.map fun x : Account => x.lamports).getD 0) +
        ((t.accounts[idxOf instr 2]?.map fun x : Account => x.lamports).getD 0) := by
  have e : instr.accounts = #[instr.accounts.getD 0 default, instr.accounts.getD 1 default, instr.accounts.getD 2 default] := by
    apply Array.ext
    · simp [count]
    · intro i h₁ h₂
      simp at h₂
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [Array.getD_eq_getD_getElem?, count]
  unfold TxnCtx.instrLamports
  rw [e]
  dsimp only
  rw [← Array.forIn_toList]
  have a := Ne.symm n01
  have b := Ne.symm n02
  have c := Ne.symm n12
  simp only [idxOf, Array.getD_eq_getD_getElem?] at a b c ⊢
  simp [a, b, c, Id.run]
  rfl

/-- What a close asks of the bank, the program and the budget, beside its ports. -/
structure CloseRules (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (acc : Nat → Account) (elf : ByteArray)
    (rc : RuntimeCertificate env.features elf) (k : CloseKind) (units cu : Nat) : Prop where
  prog : t.programKey? instr = some Pubkey.tokenProgram
  dep : Deployed env t instr elf
  mapped : Mapped env.features
  /-- The program's certificate for the shape of this instruction's input: `Path.closeCheck` on its bytes. -/
  cert : ClosePath rc.image rc.prog (CutRun.leafShape (Shape.of (.ofFeatures env.features) t instr) (canChange t instr)
      (r2Of env.features (Shape.of (.ofFeatures env.features) t instr))) (Shape.of (.ofFeatures env.features) t instr).known k
    (Shape.of (.ofFeatures env.features) t instr).size (recOff acc 1) (recOff acc 2) (Shape.of (.ofFeatures env.features) t instr).ixOff units
  growth : t.resizeDelta ≤ maxAccountDataAllocsPerTxn
  authLamports : (acc 2).lamports < 2 ^ 64
  big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ maxPermittedDataLength
  cu_lt : cu < 2 ^ 63
  heap : 32768 ≤ env.heapSize
  heapMax : env.heapSize ≤ Svm.heapMax
  budget : heapCost env.heapSize + units ≤ cu

/-- **A callee proved by the conservation circuit**: an invoked CloseAccount of the deployed SPL Token bytecode, of wrapped
SOL or not, by the owner or the close authority, with nothing run. -/
theorem closeStep_discharged (p : ClosePorts t instr acc key w) (sat : partialConservationStep.Sat w) {env : ExecEnv}
    {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {units cu : Nat}
    (rules : CloseRules env t instr acc elf rc (closeKind w) units cu) (free : Nat) {t₁ : TxnCtx} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    Discharged env free ⟨t, instr, cu,
      ⟨{ closedTable { t₁ with returnData := {} } instr (acc 0) (acc 1) with stack := t.stack },
        cu - heapCost env.heapSize - units, .ok ()⟩⟩ := by
  have e := push_spec push noSysvar
  have ha : ({ t₁ with returnData := {} } : TxnCtx).accounts = t.accounts := by rw [e]
  have hk : ({ t₁ with returnData := {} } : TxnCtx).keys = t.keys := by rw [e]
  have hz : ({ t₁ with returnData := {} } : TxnCtx).resizeDelta = t.resizeDelta := by rw [e]
  have p' : ClosePorts { t₁ with returnData := {} } instr acc key w :=
    { p with hacc := fun i hi => by rw [ha]; exact p.hacc i hi, hkey := fun i hi => by rw [hk]; exact p.hkey i hi }
  have prog₁ : ({ t₁ with returnData := {} } : TxnCtx).programKey? instr = some Pubkey.tokenProgram := by
    unfold TxnCtx.programKey?; rw [hk]; exact rules.prog
  -- The shape reads the transaction through its accounts and keys alone.
  have shape : Shape.of (.ofFeatures env.features) { t₁ with returnData := {} } instr = Shape.of (.ofFeatures env.features) t instr := by
    rw [e]; rfl
  have change : canChange { t₁ with returnData := {} } instr = canChange t instr := by rw [e]; rfl
  have count := p.count
  have distinct := fresh_distinct p.fresh
  have n01 := distinct 0 1 (by omega) (by omega)
  have n02 := distinct 0 2 (by omega) (by omega)
  have n12 := distinct 1 2 (by omega) (by omega)
  have lam := closeStep_lamports p.kind sat
  have post := (w dstLampPostW).isLt
  have run := close_run (executeInstrN free env) env rc rules.mapped p'.count prog₁ p'.fresh p'.hacc p'.hkey (k := closeKind w)
    (by rw [shape, change]; exact rules.cert) (closeStep_bytes p' sat _ _) p.size (closeStep_program p sat) (by decide) p.w₀ p.w₁
    p.live (by rw [p.lam₀, p.lam₁]; omega) (by rw [hz]; exact rules.growth) rules.authLamports rules.big cu rules.cu_lt rules.heap
    rules.heapMax rules.budget
  have at_ := closedTable_get (p'.hacc 0 (by omega)) (p'.hacc 1 (by omega)) n01
  have h2 : t₁.accounts[idxOf instr 2]? = some (acc 2) := p'.hacc 2 (by omega)
  refine .bytecode rc push noSysvar prog₁ (by decide) (rules.dep.congr (by rw [e]) (by rw [e])) run rfl rfl ?_
  rw [instrLamports_three _ instr count n01 n02 n12, instrLamports_three t instr count n01 n02 n12]
  simp only [at_, ite_true, ite_eq_right (Ne.symm n01), ite_eq_right n12, ite_eq_right n02, Option.map_some, Option.getD_some, h2,
    p.hacc 0 (by omega), p.hacc 1 (by omega), p.hacc 2 (by omega), emptied]
  omega

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.closeStep_bytes SolanaLift.Cpi.closeStep_discharged

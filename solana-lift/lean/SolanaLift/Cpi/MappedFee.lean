-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Token2022Rows
import SolanaLift.Path.Mapped
import Svm.Proof.Memory
import Dsig.Tooth

/-!
# Direct-mapped Token-2022 TransferChecked receipts

A receipt is produced by running the runtime-certified ELF with the actual
feature set, pushed accounts, clock and instruction. The independent expected
write-back has three stores, with values computed from the input only.
The decoder supports fee-only mints, a signing owner and any destination
whose TransferFeeAmount is found by the bounded TLV scan.
-/
namespace SolanaLift.Cpi.MappedFee
open Svm SolanaLift.Refine SolanaLift.PartialConservation Trjitt.Decompile
set_option autoImplicit false
local notation "read64" => Trjitt.Sbpf.readU64LE

def program : Pubkey := ⟨⟨token2022Id.toArray⟩, by decide⟩

def acc (t : TxnCtx) (ix : InstrInfo) (i : Nat) : Account :=
  t.accounts.getD (idxOf ix i) default

structure Terms where
  rate : Token2022.Schedule
  amount : UInt64
  held : Nat

/-- The extension begins at byte 166. Its four-byte TLV header and two
    32-byte authorities plus withheld total precede two 18-byte schedules. -/
def mintRate (mint : ByteArray) (epoch : Nat) : Option Token2022.Schedule := do
  guard (mint.size = 278)
  guard (mint.get! 165 = 1 ∧ loadLE mint 166 2 = 1 ∧ loadLE mint 168 2 = 108)
  let off := if epoch < loadLE mint 260 8 then 242 else 260
  let rate := loadLE mint (off + 16) 2
  guard (rate ≤ 10000)
  return ⟨read64 mint (off + 8), rate⟩

def shape (t : TxnCtx) (ix : InstrInfo) : Bool :=
  decide (t.programKey? ix = some program ∧ ix.accounts.size = 4 ∧
    ∀ i : Fin 4, Serialize.duplicateOf ix.accounts i (ix.accounts.getD i default) = none ∧
      idxOf ix i < t.accounts.size ∧ idxOf ix i < t.keys.size)

private def readTerms (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) : Option Terms := do
  guard (env.features.active .virtual_address_space_adjustments &&
         env.features.active .account_data_direct_mapping)
  guard (ix.data.size = 10)
  guard (ix.data.get! 0 = 12)
  guard ((ix.accounts.getD 0 default).isWritable && (ix.accounts.getD 2 default).isWritable &&
    (ix.accounts.getD 3 default).isSigner)
  let src := acc t ix 0
  let mint := acc t ix 1
  let dst := acc t ix 2
  let key ← t.keys[idxOf ix 1]?
  let owner ← t.keys[idxOf ix 3]?
  guard (src.owner = program ∧ mint.owner = program ∧ dst.owner = program ∧
    src.data.size ≥ 165 ∧ dst.data.size ≥ 178)
  let clock ← env.sysvars.clockEntry
  guard (clock.data = clock.value.encode ∧ clock.value.epoch < 2^64)
  let rate ← mintRate mint.data clock.value.epoch
  guard (src.data.get! 108 = 1 ∧ dst.data.get! 108 = 1 ∧ mint.data.get! 45 = 1 ∧
    dst.data.get! 165 = 2 ∧ ix.data.get! 9 = mint.data.get! 44 ∧
    src.data.extract 0 32 = key.bytes ∧ dst.data.extract 0 32 = key.bytes ∧
    src.data.extract 32 64 = owner.bytes)
  let held ← Token2022.findWithheld dst.data dst.data.size (dst.data.size / 4) 166
  return ⟨rate, read64 ix.data 1, held⟩

/-- The transfer's amount, active schedule and account-relative extension offset.
    A copied, unaligned or repeated-account call cannot supply this evidence. -/
def decode (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) : Option Terms :=
  if shape t ix then readTerms env t ix else none

def Terms.fee (q : Terms) := q.rate.charge q.amount

/-- The split multiplication used by Vault.Clean.predictWithheld gives the
same charge as the selected Token-2022 schedule. Only the remainder term
needs rounding, even when the unsplit product would overflow one word. -/
theorem reserve_charge (q : Terms) :
    q.fee = min q.rate.maximum.toNat
      (q.amount.toNat / 10000 * q.rate.basisPoints +
       (q.amount.toNat % 10000 * q.rate.basisPoints + 9999) / 10000) := by
  have h := congrArg (fun n : Nat => n * q.rate.basisPoints) (Nat.mod_add_div q.amount.toNat 10000)
  rw [Nat.add_mul, Nat.mul_assoc] at h
  unfold Terms.fee Token2022.Schedule.charge
  rw [← h, Nat.add_right_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 10000), Nat.add_comm]

def Terms.src (q : Terms) (a : Nat → Account) := loadLE (a 0).data 64 8 - q.amount.toNat
def Terms.dst (q : Terms) (a : Nat → Account) := loadLE (a 2).data 64 8 + (q.amount.toNat - q.fee)
def Terms.withheld (q : Terms) (a : Nat → Account) := loadLE (a 2).data q.held 8 + q.fee

def dataOff (a : Nat → Account) (i : Nat) := recOff a i + AlignedRecord.dataOff

/-- The complete predicted write-back, before looking at any execution result. -/
def stores (q : Terms) (a : Nat → Account) (b : ByteArray) : ByteArray :=
  let b := storeLE b (dataOff a 0 + 64) (q.src a) 8
  let b := storeLE b (dataOff a 2 + 64) (q.dst a) 8
  storeLE b (dataOff a 2 + q.held) (q.withheld a) 8

def fits (q : Terms) (a : Nat → Account) (b : ByteArray) : Bool :=
  decide (72 ≤ (a 0).data.size ∧ 72 ≤ q.held ∧ q.held + 8 ≤ (a 2).data.size ∧
    dataOff a 0 + (a 0).data.size ≤ dataOff a 2 ∧ dataOff a 2 + (a 2).data.size ≤ b.size ∧
    q.amount.toNat ≤ loadLE (a 0).data 64 8 ∧ q.fee ≤ q.amount.toNat ∧
    q.dst a < 2^64 ∧ q.withheld a < 2^64)

private theorem recordWord (a : Nat → Account) (b : ByteArray) (i off : Nat)
    (h : off + 8 ≤ (a i).data.size) (e : dataOff a i + (a i).data.size ≤ b.size) :
    (read64 (recordData b (recOff a i) (a i).data.size) off).toNat =
      loadLE b (dataOff a i + off) 8 := by
  rw [← loadLE8, recordData, loadLE_extract]
  · rfl
  · unfold dataOff at e
    rw [ByteArray.size_extract]; omega

/-- The unbounded conservation equations follow from the three disjoint
    in-bounds stores. No post-state field is an input to this computation. -/
theorem stores_effect {q : Terms} {a : Nat → Account} {b : ByteArray} (ok : fits q a b = true) :
    (read64 (recordData (stores q a b) (recOff a 0) (a 0).data.size) 64).toNat + q.amount.toNat =
      (read64 (a 0).data 64).toNat ∧
    (read64 (recordData (stores q a b) (recOff a 2) (a 2).data.size) 64).toNat + q.rate.charge q.amount =
      (read64 (a 2).data 64).toNat + q.amount.toNat ∧
    (read64 (recordData (stores q a b) (recOff a 2) (a 2).data.size) q.held).toNat =
      (read64 (a 2).data q.held).toNat + q.rate.charge q.amount := by
  simp only [fits, decide_eq_true_eq] at ok
  obtain ⟨s,h,d,apart,bound,amount,fee,dest,held⟩ := ok
  have src : q.src a < 256^8 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (loadLE_lt (a 0).data 64 8)
  have sz : (stores q a b).size = b.size := by simp only [stores, storeLE_size]
  rw [recordWord _ _ 0 _ s (by rw [sz]; omega), recordWord _ _ 2 64 (by omega) (by rw [sz]; omega),
    recordWord _ _ 2 _ d (by rw [sz]; omega), ← loadLE8, ← loadLE8, ← loadLE8]
  unfold stores
  refine ⟨?_, ?_, ?_⟩
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega), loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega),
      loadLE_storeLE_self _ _ _ _ (by omega) src]
    exact Nat.sub_add_cancel amount
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega),
      loadLE_storeLE_self _ _ _ _ (by rw [storeLE_size]; omega) dest]
    change loadLE (a 2).data 64 8 + (q.amount.toNat - q.fee) + q.fee = _
    rw [Nat.add_assoc, Nat.sub_add_cancel fee]
  · rw [loadLE_storeLE_self _ _ _ _ (by simp only [storeLE_size]; omega) held]
    rfl

def input (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) :=
  Path.legacyBuf (.ofFeatures env.features) t ix program

def buffer (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) (q : Terms) :=
  stores q (acc t ix) (input env t ix)

def execute (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (ix : InstrInfo) (cu : Nat) :=
  bpfExecute (executeInstrN free env) env t ix cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false

/-- Replay under direct mapping and compare the *whole* returned transaction.
    The caller supplies neither a meter value nor a post-state. -/
def certify (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : Except String (Terms × Nat) :=
  match decode env t ix with
  | none => .error "invalid mapped fee input"
  | some q =>
    if fits q (acc t ix) (input env t ix) then
      let out := execute env free rc t ix cu
      if out.result = .ok () then
        if out.cu ≤ cu - heapCost env.heapSize then
          if out.txn = writeBack t ix (buffer env t ix q) (acc t ix) ix.accounts.size then
            .ok (q, cu - heapCost env.heapSize - out.cu)
          else .error "Token-2022 write-back mismatch"
        else .error "invalid meter"
      else .error s!"Token-2022 failed: {repr out.result}"
    else .error "transfer does not fit"

/-- A successful certificate supplies the execution, source debit, net
    destination credit and the withheld quantity of this instruction. -/
theorem certify_sound {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf}
    {t : TxnCtx} {ix : InstrInfo} {cu units : Nat} {q : Terms}
    (ok : certify env free rc t ix cu = .ok (q, units)) :
    decode env t ix = some q ∧
    FeeRun env free rc t ix cu units (acc t ix) 2 q.held q.rate q.amount (buffer env t ix q) := by
  unfold certify at ok
  split at ok
  · cases ok
  · rename_i v decoded
    split at ok
    · rename_i hfit
      dsimp only at ok
      split at ok
      · rename_i good
        split at ok
        · rename_i meter
          split at ok
          · rename_i tx
            cases ok
            obtain ⟨hs,hd,hh⟩ := stores_effect hfit
            refine ⟨decoded, ?_, hs, hd, hh⟩
            change execute env free rc t ix cu = _
            rw [← tx, Nat.sub_sub_self meter, ← good]
          · cases ok
        · cases ok
      · cases ok
    · cases ok

/-- Run the checker and retain its proof for this ELF and transaction. -/
def receipt (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (ix : InstrInfo) (cu : Nat) :
    Except String { p : Terms × Nat //
      decode env t ix = some p.1 ∧ FeeRun env free rc t ix cu p.2 (acc t ix) 2
        p.1.held p.1.rate p.1.amount (buffer env t ix p.1) } :=
  match h : certify env free rc t ix cu with
  | .error e => .error e
  | .ok (q, units) => .ok ⟨(q, units), certify_sound h⟩

private def keyMatches (w : Nat → BitVec 64) (t : TxnCtx) (ix : InstrInfo) (i base : Nat) : Bool :=
  match t.keys[idxOf ix i]? with
  | none => false
  | some k => (List.range 4).all fun j => read64 k.bytes (8*j) == U (w (base+j))

/-- Only the public inputs are compared. In particular this check never
    reads the three output words that the circuit must determine. -/
def matchesStep (w : Nat → BitVec 64) (t : TxnCtx) (ix : InstrInfo) (q : Terms) : Bool :=
  let src := acc t ix 0
  let dst := acc t ix 2
  decide (ix.data.size = 10 ∧ 72 ≤ src.data.size ∧ 72 ≤ dst.data.size ∧ q.held + 8 ≤ dst.data.size) &&
  decide (w kindW = 1#64 ∧ w token2022W = 1#64 ∧ w selfW = 0#64 ∧
    read64 src.data 64 = U (w srcBalPreW) ∧ read64 dst.data 64 = U (w dstBalPreW) ∧
    read64 dst.data q.held = U (w dstWithheldPreW) ∧
    (w bpsW).toNat = q.rate.basisPoints ∧ (w maxFeeW).toNat = q.rate.maximum.toNat ∧
    q.amount = U (w amountW) ∧
    w checkedW = 1#64 ∧ w useAltW = 0#64 ∧ (w ixDecW).toNat = (ix.data.get! 9).toNat ∧
    src.lamports = (w srcLampPreW).toNat ∧ dst.lamports = (w dstLampPreW).toNat ∧
    keyMatches w t ix 0 srcKeyW ∧ keyMatches w t ix 1 mintKeyW ∧
    keyMatches w t ix 2 dstKeyW ∧ keyMatches w t ix 3 authW)

/-- Discharge this checked invocation without assuming a successful run or
    receiving any post-state words from the caller. -/
theorem step_discharged {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf}
    {t t₁ : TxnCtx} {ix : InstrInfo} {cu units : Nat} {q : Terms}
    (push : t.push ix = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (dep : Deployed env t ix elf)
    (binds : matchesStep w t ix q = true)
    (ok : certify env free rc { t₁ with returnData := {} } ix cu = .ok (q, units)) :
    let b := buffer env {t₁ with returnData := {}} ix q
    Discharged env free ⟨t, ix, cu,
        ⟨{ writeBack { t₁ with returnData := {} } ix b (acc t ix) ix.accounts.size with stack := t.stack },
          cu - heapCost env.heapSize - units, .ok ()⟩⟩ ∧
      let out := executeInstrN (free + 1) env t ix cu
      out.result = .ok () ∧ ∃ src dst,
        out.txn.accounts[idxOf ix 0]? = some src ∧ out.txn.accounts[idxOf ix 2]? = some dst ∧
        read64 src.data 64 = U (w srcBalPostW) ∧ read64 dst.data 64 = U (w dstBalPostW) ∧
        read64 dst.data q.held = U (w dstWithheldPostW) := by
  simp only [matchesStep, Bool.and_eq_true, decide_eq_true_eq] at binds
  obtain ⟨_, kind, token, other, src, dst, held, bps, cap, amount, _⟩ := binds
  have ports : FeePorts2022 w (acc t ix 0) (acc t ix 2) q.held :=
    ⟨kind, token, other, src, dst, held⟩
  have rate : MintRate w q.rate := ⟨bps, cap⟩
  have e := push_spec push noSysvar
  have ea : acc { t₁ with returnData := {} } ix = acc t ix := by rw [e]; rfl
  obtain ⟨decoded, run⟩ := certify_sound ok
  have hs : shape t ix = true := by
    unfold decode at decoded
    split at decoded
    · rename_i h
      rw [e] at h
      exact h
    · cases decoded
  simp only [shape, decide_eq_true_eq] at hs
  obtain ⟨prog, n, refs⟩ := hs
  have fresh : ∀ i, i < ix.accounts.size →
      Serialize.duplicateOf ix.accounts i (ix.accounts.getD i default) = none :=
    fun i hi => (refs ⟨i, by omega⟩).1
  have present : ∀ i, i < ix.accounts.size → t.accounts[idxOf ix i]? = some (acc t ix i) :=
    fun i hi => getD_get? _ _ (refs ⟨i, by omega⟩).2.1
  rw [ea, amount] at run
  obtain ⟨call, words⟩ :=
    feeStep_discharged sat ports rate push noSysvar prog (by decide +kernel) dep fresh present run
  refine ⟨call, ?_⟩
  have executed := call.runs
  dsimp only at executed ⊢
  rw [executed]
  have pushed : ∀ i, i < ix.accounts.size →
      ({t₁ with returnData := {}} : TxnCtx).accounts[idxOf ix i]? = some (acc t ix i) :=
    fun i hi => by rw [e]; exact present i hi
  have written := writeBack_written (buf := buffer env {t₁ with returnData := {}} ix q)
    pushed (fresh_distinct fresh) _ (Nat.le_refl _)
  exact ⟨rfl, _, _, written 0 (by omega), written 2 (by omega), words⟩

namespace Example

private def key (w : Nat) : Pubkey :=
  let b := Bytes.u64le w
  ⟨b ++ b ++ b ++ b, by simp [b, Bytes.le, Bytes.zeros, Bytes.size_mk]⟩

private def token (owner balance held : Nat) (immutable : Bool) : Account :=
  let base := (key 9).bytes ++ (key owner).bytes ++ Bytes.u64le balance ++ Bytes.zeros 93
  let extra := if immutable then ByteArray.mk #[7,0,0,0] else .empty
  let data := ((base.set! 108 1).push 2) ++ extra ++ ByteArray.mk #[2,0,8,0] ++ Bytes.u64le held
  ⟨2039280, data, program, false⟩

private def schedule (epoch cap rate : Nat) :=
  Bytes.u64le epoch ++ Bytes.u64le cap ++ Bytes.le 2 rate

def mint : Account :=
  let base := Bytes.le 4 1 ++ (key 7).bytes ++ Bytes.u64le 100000000000 ++
    ByteArray.mk #[6,1] ++ Bytes.zeros 119
  ⟨4000000, base ++ ByteArray.mk #[1,1,0,108,0] ++ Bytes.zeros 72 ++
    schedule 0 7 50 ++ schedule 42 1000000000 100, program, false⟩

def tx (elf : ByteArray) (held : Nat) (immutable : Bool) : TxnCtx :=
  { keys := #[key 1, key 9, key 2, key 7, program]
    accounts := #[token 7 4892238600 0 false, mint, token 8 30579640408 held immutable,
      ⟨1000000000, .empty, .systemProgram, false⟩, ⟨1, elf, .bpfLoader, true⟩] }

def ix : InstrInfo :=
  ⟨4, #[⟨0,0,true,false⟩, ⟨1,1,false,false⟩, ⟨2,2,true,false⟩, ⟨3,3,false,true⟩],
    ByteArray.mk #[12] ++ Bytes.u64le 536489440 ++ ByteArray.mk #[6]⟩

def env (epoch : Nat) : ExecEnv :=
  let clock : ClockSysvar := ⟨1, 0, epoch, epoch, 0⟩
  { features := {active := fun _ => true}
    sysvars := {clockEntry := some ⟨clock, clock.encode⟩}
    epochStakes := .unavailable, slot := 1 }

set_option maxHeartbeats 1000000 in
/-- At the epoch boundary the charge changes from the cap of seven
    to the rounded rate. A malformed extension length is rejected. -/
#tooth schedule_boundary :
    (mintRate mint.data 41).map (·.charge 536489440) = some 7 ∧
    (mintRate mint.data 42).map (·.charge 536489440) = some 5364895 ∧
    (mintRate (mint.data.set! 168 107) 42).isNone = true := by decide +kernel

/-- A destination alias would turn its full data record into a duplicate marker. -/
#tooth repeated_reference :
    shape (tx .empty 0 false) ix = true ∧
    shape (tx .empty 0 false) {ix with accounts := ix.accounts.set! 2 ⟨0,0,true,false⟩} = false :=
  by decide +kernel

/-- The existing conservation example has a real witness for these public inputs. -/
theorem fee_sat : partialConservationStep.Sat (solveTrace feeTransfer) :=
  partialConservationRows_complete (by constructor <;> decide)

/-- Run the Token-2022 ELF on both sides of the activation epoch, also
    moving TransferFeeAmount behind an ImmutableOwner extension. -/
def replay (elf : ByteArray) (epoch held : Nat) (immutable : Bool) : Except String String := do
  let e := env epoch
  let rc ← certifyRuntime e.features elf
  let initial := (tx elf held immutable).beginTopLevel ix 0
  let .ok t := initial.push ix | throw "SVM push"
  let ⟨(q, units), _⟩ ← receipt e 4 rc t ix 200000
  let out := executeInstrN 5 e initial ix 200000
  unless out.result = .ok () ∧ out.cu = 200000 - heapCost e.heapSize - units do
    throw "full instruction dispatch disagrees"
  let some src := out.txn.instrAccount? ix 0 | throw "source"
  let some dst := out.txn.instrAccount? ix 2 | throw "destination"
  let owed := if epoch < 42 then 7 else 5364895
  let source := loadLE src.data 64 8
  let dest := loadLE dst.data 64 8
  let retained := loadLE dst.data q.held 8
  unless q.held = (if immutable then 174 else 170) ∧ q.fee = owed ∧ source = 4355749160 ∧
    dest = 30579640408 + 536489440 - owed ∧ retained = held + owed do
    throw "wrong fee or post-state"
  if epoch == 42 && held == 0 then
    unless matchesStep (solveTrace feeTransfer) t ix q do throw "conservation inputs disagree"
    unless source = (feeTransfer srcBalPostW).toNat ∧ dest = (feeTransfer dstBalPostW).toNat ∧
      retained = (feeTransfer dstWithheldPostW).toNat do throw "conservation ports disagree"
  return s!"epoch {epoch}, fee {owed}, offset {q.held}, source {source}, destination {dest}, withheld {retained}, CU {units}"

end Example
#assert_std_axioms stores_effect certify_sound receipt step_discharged
#assert_std_axioms Example.schedule_boundary Example.repeated_reference Example.fee_sat
end SolanaLift.Cpi.MappedFee

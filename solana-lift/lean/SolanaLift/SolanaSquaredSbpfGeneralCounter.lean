-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralWitness
import SolanaLift.SolanaSquaredSbpfGeneralReading

/-! # A nonempty account walk

The counter record changes bytes 32 through 39 of its data. The payer
record is writable but owned by the system program and does not change.
The order of the two records is the reverse of their transaction indices.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Examples

open Svm SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi
open PanZk.Zkvm PanZk.Zkvm.SbpfSparseSound.CounterRun
open PanZk.Zkvm.SolanaSquared.Book (Dg Word)
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg pubkeyOfDg_zero byteOfWord
  byteArray_ext_get! loadLE_eight_word)
open SolanaLift.SolanaSquared.SbpfEvidence.Witness
open SolanaLift.SolanaSquared.SbpfEvidence.CounterRuns

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {elf : ByteArray} {rc : RuntimeCertificate env0.features elf}

def update : Patch :=
  ⟨⟨1, 0, true, false⟩, counterAcc0 3#64, 5000000,
    (counterAcc0 10#64).data, pubkeyOfDg counterProg0⟩

def payer : Patch :=
  ⟨⟨0, 1, true, true⟩, payerAcc0 4995000, 4995000, .empty, Pubkey.zero⟩

theorem may_update : update.Permitted tCharged instr0 0 :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
    fun _ => ⟨rfl, rfl, by decide +kernel⟩, fun ne => absurd rfl ne⟩

theorem may_pay : payer.Permitted (update.applyTo tCharged) instr0 1 :=
  ⟨rfl, rfl, fun _ => rfl, fun lt => absurd lt (by decide), by decide, by decide,
    fun ne => absurd rfl ne, fun ne => absurd rfl ne⟩

theorem counter_bytes (h : SbpfFiles.IsCounter rc) :
    let buf := increment.output ((counter h).buffer tCharged instr0)
    update.AtBytes buf 8 ∧ payer.AtBytes buf 10384 := by
  obtain ⟨sr, ok, input, regions, size, _, bytes⟩ := serialized
  obtain ⟨sr', ser⟩ := (counter_entry h).serialized
  have same : sr' = sr := Except.ok.inj (ser.ok.symm.trans ok)
  subst sr'
  obtain ⟨s, _, ends⟩ := proved_invoking_refines (statesRun h ok input regions size bytes) counterRun_proves
  have e : Ends ((counter h).statement increment)
      (entryBytes env0 rc sr ((counter h).statement increment) 200000#64) s := by
    rw [counter_statement h]; exact ends
  have out := readback (counter_entry h) ser e
  rw [counter_statement h] at out
  dsimp only
  rw [← out]
  let buf := inputOf (counterRun.cfg 200000#64) s
  have hb : ∀ i < 20761, buf.get! i = byteOfWord (outWord (i / 8)) (i % 8) := after_bytes bytes ends
  have sz : buf.size = 20761 := by
    show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = 20761
    simp [SbpfWordSem.readBytes, counterRun, SbpfChipletSound.Stmt.cfg]
  have word (q : Nat) (hq : q < 2595) : loadLE buf (8 * q) 8 = (outWord q).toNat :=
    loadLE_eight_word buf (8 * q) (outWord q) fun k hk => by
      rw [hb _ (by omega), show (8 * q + k) / 8 = q by omega, show (8 * q + k) % 8 = k by omega]
  refine ⟨⟨word 10 (by decide), word 11 (by decide), ?_, ?_, ?_⟩,
    ⟨word 1307 (by decide), word 1308 (by decide), ?_, ?_, ?_⟩⟩
  · change 136 ≤ buf.size; rw [sz]; decide
  · exact extract_words (lo := 96) (n := 40) sz (by decide) rfl hb (payer0.words ++ [10#64]) (by decide)
  · exact extract_words (lo := 48) (n := 32) sz (by decide) rfl hb counterProg0.words (by decide)
  · change 10472 ≤ buf.size; rw [sz]; decide
  · change buf.extract 10472 10472 = .empty
    apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [sz])
    intro k hk; rw [ByteArray.size_extract] at hk; simp [sz] at hk
  · change buf.extract 10424 10456 = Pubkey.zero.bytes
    rw [← pubkeyOfDg_zero]
    exact extract_words (lo := 10424) (n := 32) sz (by decide) rfl hb Dg.zero.words (by decide)

def counter_walk (h : SbpfFiles.IsCounter rc) :
    Walk tCharged instr0 (increment.output ((counter h).buffer tCharged instr0)) where
  cursor
    | 0 => (8, #[])
    | 1 => (10384, #[1])
    | _ => (20720, #[1,0])
  table
    | 0 => tCharged
    | 1 => update.applyTo tCharged
    | _ => payer.applyTo (update.applyTo tCharged)
  start := rfl
  initial := rfl
  records := by
    intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact .first may_update (counter_bytes h).1 (by simp) rfl
    | 1 => exact .first may_pay (counter_bytes h).2 (by change #[1].contains (0 : Nat) = false; simp) rfl
    | k + 2 => omega

theorem counter_walk_result (h : SbpfFiles.IsCounter rc) :
    (counter_walk h).result.accounts[0]? = some (payerAcc0 4995000) ∧
    (counter_walk h).result.accounts[1]? = some (counterAcc0 10#64) := ⟨rfl, rfl⟩

theorem repeated_record (buf : ByteArray) :
    let twice := { instr0 with accounts := #[update.ia, update.ia] }
    let t := update.applyTo tCharged
    Record tCharged twice buf 1 (10384, #[1]) t (10392, #[1]) t :=
  .again (by change #[1].contains (1 : Nat) = true; simp)

#assert_std_axioms counter_walk counter_walk_result repeated_record

end SolanaLift.SolanaSquared.SbpfGeneral.Examples

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Decider.Sound
import SolanaLift.LastProof.Stage

/-!
# Soundness and receipt separation for `SSQBDEC1` direct proof staging

`SolanaLift.Decider.mainCode` uses the exact same staging header (`stageMagic = 0x5354414745425546`)
and opcodes (`250`, `251`, `252`) as `SolanaLift.LastProof.inCalls`. Here we verify that the
emitted `decider.so` staging code is identical to `LastProof`'s proved staging blocks and inherits
the exact header-preservation, magic-gating, and non-receipt guarantees.
-/

namespace SolanaLift.Decider.Stage
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Decider

set_option autoImplicit false

theorem decider_stageMagic_eq : SolanaLift.Decider.stageMagic = SolanaLift.LastProof.stageMagic := rfl

theorem decider_stageOpen_eq : SolanaLift.Decider.stageOpenCode = SolanaLift.LastProof.stageOpenCode := rfl

theorem decider_stageWrite_eq : SolanaLift.Decider.stageWriteCode = SolanaLift.LastProof.stageWriteCode := rfl

theorem decider_stageClose_eq (acct2Off : Int16) :
    SolanaLift.Decider.stageCloseCode acct2Off = SolanaLift.LastProof.stageCloseCode acct2Off := rfl

theorem decider_stageDispatch_eq (acct0Off acct2Off : Int16) :
    SolanaLift.Decider.stageDispatch acct0Off acct2Off = SolanaLift.LastProof.stageDispatch acct0Off acct2Off := rfl

/-- `SSQBDEC1` `STAGE_OPEN` requires `word0 == 0` and writes `stageMagic ≠ 2`. -/
theorem decider_stageOpen_sets_magic {fs : List Code} {d n : Nat} {s t : St}
    (x : Exec fs d SolanaLift.Decider.stageOpenCode s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8) :
    s.reg r6 = 2 ∧ s.reg r3 = 1 ∧
    64 < (get64 s.mem.byte (s.reg r9 + off (-8))).toNat ∧
    get64 s.mem.byte (s.reg r9) = 0 ∧
    get64 t.mem.byte (s.reg r9) = SolanaLift.Decider.stageMagic ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 := by
  have h := SolanaLift.LastProof.Stage.stageOpen_sets_magic (by rwa [← decider_stageOpen_eq]) hrej
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `SSQBDEC1` `STAGE_WRITE` requires `word0 == stageMagic` (refusing every receipt account)
and writes strictly past `[0..64)`, preserving `word0 = stageMagic ≠ 2`. -/
theorem decider_stageWrite_preserves_header {fs : List Code} {d n : Nat} {s t : St}
    (x : Exec fs d SolanaLift.Decider.stageWriteCode s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8)
    (hix : (s.reg r3).toNat < 65536)
    (hfit : (s.reg r9).toNat + (get64 s.mem.byte (s.reg r9 + off (-8))).toNat ≤ 2^64) :
    s.reg r6 = 2 ∧ 5 < (s.reg r3).toNat ∧
    get64 s.mem.byte (s.reg r9) = SolanaLift.Decider.stageMagic ∧
    (∀ k : Nat, k < 64 → t.mem.byte (s.reg r9 + UInt64.ofNat k) = s.mem.byte (s.reg r9 + UInt64.ofNat k)) ∧
    get64 t.mem.byte (s.reg r9) = SolanaLift.Decider.stageMagic ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 := by
  have h := SolanaLift.LastProof.Stage.stageWrite_preserves_header (by rwa [← decider_stageWrite_eq]) hrej hix hfit
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `SSQBDEC1` `STAGE_CLOSE` requires `word0 == stageMagic` and zeroes word 0 to `0 ≠ 2`. -/
theorem decider_stageClose_zeros_word0 {fs : List Code} {d n : Nat} {acct2Off : Int16} {s t : St}
    (x : Exec fs d (SolanaLift.Decider.stageCloseCode acct2Off) s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8)
    (hlen : 64 ≤ (get64 s.mem.byte (s.reg r9 + off (-8))).toNat)
    (hrec_far : ∀ k : Nat, k < 8 →
      ¬ (s.reg r9 + off (-8) + UInt64.ofNat k - (get64 s.mem.byte (s.reg fp + off acct2Off) + 72) < 8))
    (hrec_far2 : ∀ k : Nat, k < 8 →
      ¬ (s.reg r9 + off (-8) + UInt64.ofNat k - (s.reg r9 + off (-16)) < 8)) :
    s.reg r6 = 3 ∧ s.reg r3 = 1 ∧
    get64 s.mem.byte (s.reg r9) = SolanaLift.Decider.stageMagic ∧
    get64 t.mem.byte (s.reg r9) = 0 ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 := by
  have h := SolanaLift.LastProof.Stage.stageClose_zeros_word0 (by rwa [← decider_stageClose_eq]) hrej hlen hrec_far hrec_far2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- A `ValidDecidedStateAccount` has `word0 = 2`, so no `stageMagic`-tagged staging buffer
can satisfy `ValidDecidedStateAccount`. -/
#tooth tooth_decider_staging_not_valid_receipt :
    ∀ (stateBytes proofPubkey openerPubkey payload : List UInt8),
      leWordAt stateBytes 0 = SolanaLift.Decider.stageMagic →
      ¬ ValidDecidedStateAccount stateBytes proofPubkey openerPubkey payload := by
  intro st proof opener payload hmagic hvalid
  have h2 := hvalid.statusTwo
  rw [hmagic] at h2
  exact absurd h2 (by decide)

#assert_std_axioms decider_stageMagic_eq decider_stageOpen_eq decider_stageWrite_eq
  decider_stageClose_eq decider_stageDispatch_eq decider_stageOpen_sets_magic
  decider_stageWrite_preserves_header decider_stageClose_zeros_word0
  tooth_decider_staging_not_valid_receipt

end SolanaLift.Decider.Stage

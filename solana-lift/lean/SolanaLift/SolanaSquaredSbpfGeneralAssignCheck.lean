-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAssignBank

/-! A concrete, admitted two-key transaction and controls on the
native instruction. The synthetic bank contains the payer, System
and the lifetime in its recent hash queue. No outer book witness or
signature is fabricated. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Assign.Example

open Svm SolanaLift.Refine
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def addr (n : Nat) : Pubkey := ⟨Bytes.le 32 n, Bytes.le_size ..⟩
def payment : Request := ⟨addr 1, addr 2, addr 3, 500000⟩
def system : Account := ⟨1, .empty, Pubkey.nativeLoader, true⟩
def rent : RentSysvar := ⟨2575, 0x3ff0000000000000, 50⟩

def bank : Bank where
  features := { active := fun _ => false }
  slot := 7
  sysvars := { rentEntry := some ⟨rent, rent.encode⟩ }
  epochStakes := .unavailable
  blockhashQueue := #[(payment.lifetime.bytes, 5000)]
  account k :=
    if k = payment.payer then some (wallet 505000)
    else if k = Pubkey.systemProgram then some system else none

def admission : Admitted where
  rent := rent
  keys := payment.message.staticKeys
  writable := #[true, false]
  before := #[wallet 505000, system]
  budget := { unitLimit := 3000 }
  nonce := none

theorem loaded : payment.Loaded bank admission system :=
  ⟨by rfl', rfl, rfl, rfl, rfl, Nat.le_refl _, by rfl'⟩

theorem assigned :
    executeTxn bank payment.message =
      .ok (executedOk bank payment.message admission 500000 (payment.finished system) 2850) ∧
    (payment.finished system).accounts =
      #[⟨500000, .empty, addr 2, false⟩, system] ∧ payment.message.signatureFee = 5000 :=
  ⟨(payment.bank_run loaded (by decide +kernel) (by decide +kernel) (by decide)).1, rfl, payment.fee⟩

def attempt (env : System.Env) (writable signer : Bool) :=
  let i : InstrInfo := ⟨1, #[⟨0, 0, writable, signer⟩], data payment.owner⟩
  (System.execute env (data payment.owner)).run.run (payment.charged system, i)

/-- Same bytes, same accounts. Independently remove each privilege. -/
theorem missing_signature (env : System.Env) :
    (attempt env true false).1 = .error .missingRequiredSignature := by
  simp only [attempt, System.execute, decode]
  rfl'

theorem readonly (env : System.Env) :
    (attempt env false true).1 = .error .modifiedProgramId := by
  simp only [attempt, System.execute, decode]
  rfl'

theorem reserved :
    ({payment with payer := Pubkey.sysvarClock} : Request).locks = #[false, false] := by rfl'

#assert_std_axioms loaded assigned missing_signature readonly reserved

end SolanaLift.SolanaSquared.SbpfGeneral.Assign.Example

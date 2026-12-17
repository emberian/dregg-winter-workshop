import PanZk.Zkvm.SemVmRegionsEmit

/-!
Generate the test fixture from the panzk/lean directory with

    lake exe payment-book-emit

A single fixed recipient in a single vault. Every successful transfer pays a
unit fee. The fee counter doubles as a private sequence number. The initial
checkpoint commits to that counter, a private owner secret and both balances. No transaction
may change the owner or credit another destination.
-/

open PanZk.Zkvm.SemVmRegionsEmit

/-- Guard every arithmetic step before committing the new state. -/
def transfer (amount payer recipient nonce : Nat) : SP (Nat × Nat × Nat) := do
    SP.trapIf (← SP.isZero amount)
    let debit ← SP.addK amount 1#64
    SP.trapIf (← SP.isZero debit)
    SP.trapIf (← SP.ltu payer debit)
    let remaining ← SP.sub payer debit
    let credited ← SP.add recipient amount
    SP.trapIf (← SP.ltu credited recipient)
    let fees ← SP.addK nonce 1#64
    SP.trapIf (← SP.isZero fees)
    return (remaining, credited, fees)

/-- Region 0 takes one u64 amount and a zero. Region 1 takes two u64 amounts.
Both are checked separately, with no intermediate state
commitment needed when one prover owns both witnesses. -/
def paymentRegion (pair : Bool) : SemSrc :=
  SP.region (if pair then 1 else 0) (if pair then "pay_twice" else "pay_once") 2 do
    let first ← SP.arg0
    let second ← SP.arg1
    if !pair then SP.trapIf (← SP.neZero second)
    let enabled ← SP.const 1#64
    let accountPtr ← SP.const 0#64
    let counterPtr ← SP.const 1#64
    -- One test domain identifying policy, chain, vault, and the two accounts.
    let domain ← SP.const 0x4452475041590001#64
    let (payer, recipient) ← SP.consRead enabled accountPtr
    let (nonce, reserved) ← SP.consRead enabled counterPtr
    SP.trapIf (← SP.neZero reserved)
    let two ← SP.const 2#64
    let (k0, k1, k2, k3) ← SP.hashRead enabled two
    let (payer1, recipient1, fees1) ← transfer first payer recipient nonce
    let (remaining, credited, fees) ← if pair then
        transfer second payer1 recipient1 fees1
      else pure (payer1, recipient1, fees1)
    let (a, b, c, d) ← SP.hash64 enabled [domain, payer, recipient, nonce, k0, k1, k2, k3]
    let (e, f, g, h) ← SP.hash64 enabled [domain, remaining, credited, fees, k0, k1, k2, k3]
    -- A single SemVM result binds both roots. The verifier independently
    -- hashes its accepted checkpoint and the claimed successor in this order.
    let (r0, r1, r2, r3) ← SP.hash64 enabled [a, b, c, d, e, f, g, h]
    SP.hashAlloc enabled r0 r1 r2 r3

def paymentBook : SemBook :=
  { name := "payment_pair_v1"
    rootMode := .arenaHashPtr
    hashKind := .keccak256
    srcs := [paymentRegion false, paymentRegion true] }

/-- `payment-book-emit OUT` writes the encoding of `paymentBook` to `OUT`
(`panzk-zkvm/tests/sem_payment/payment.sembook`). -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output path")
  IO.FS.writeBinFile path (encodeSemBook paymentBook)

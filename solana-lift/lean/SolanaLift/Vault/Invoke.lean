-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# Call-exit layout constants (`SolanaLift.Vault.Trampoline` owns external call execution)

Self-CPI (`calls pid ...`) has been eliminated from `vault_node.so`. External `kCall` exits are executed exclusively by the
standalone stateless `SolanaLift.Vault.Trampoline` program (`trampoline.so`), which verifies the `solana-squared.call/v1`
preimage against `cWhat`, invokes `vault_node.so`'s `CLAIM` (`Life.opClaim = 35` / `Life.claimCall`) signed by `[SSQTRAMP, vault]`
to debit and mark the `kCall` exit claimed once, and then invokes the external target program signed by `[SSQCALLR, vault, from]`.
-/

namespace SolanaLift.Vault.Invoke
open SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opTrampoline := 81

/-- After the claim: who asked, and the call: the program, whether it is told whose call it is, how many accounts, those with a byte each that says whether it is written, and its data. -/
def iFrom := claimLen
def iProgram := iFrom + 32
def iTold := iProgram + 32
def iCount := iTold + 1
def iAccounts := iCount + 1
def maxCallAccounts := 16
def maxCallData := 512

/-- The accounts before the call's own: a claim's four, the `[SSQTRAMP, vault]` PDA, `vault_node.so`, and the target external program. -/
def before := 7

/-- The 5-account `kCall` claim branch inside `vault_node.so` (`Life.claimCall`), with zero self-CPI. -/
abbrev paid : Stm := Life.claimCall

end SolanaLift.Vault.Invoke

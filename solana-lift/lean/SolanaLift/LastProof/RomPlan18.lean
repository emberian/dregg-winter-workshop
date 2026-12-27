-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Opening
import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics.StdAxioms

/-!
# Cost of the standalone WHIR hash chain at plan 18

This evaluates the right sides of `lastproof_whir_rom_bound` and its in-log
variant. The strict lower bounds concern the budgets only. Applying either
budget to an acceptance event still requires the corresponding ROM theorem's
hypotheses, including the one-digest query bound and a fixed false claim.
-/

namespace SolanaLift.LastProof.RomFiatShamir

open Dsig.ConcreteSecurity (Frac)

/-- At most `n` draws at cost `2⁻¹²⁷` each, plus the digest collision term. -/
def whirRomBudget (n : Nat) : Frac :=
  (⟨n, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg 127 +
    ⟨n * (n + 1), 2 ^ 257, Nat.two_pow_pos 257⟩

/-- Charge the verifier's phases in addition to the adversary's queries. -/
theorem plan18_rom_2pow64_bound :
    (Opening.phases plan18).length = 42 ∧
    let b := whirRomBudget (2 ^ 64 + (Opening.phases plan18).length)
    Frac.twoNeg 63 < b ∧ b ≤ Frac.twoNeg 62 := by
  decide +kernel

/-- When every verifier hash must be in the log, the total already includes
those hashes. The collision term alone still puts the sum above `2⁻⁶³`. -/
theorem inLog_rom_2pow64_bound :
    Frac.twoNeg 63 < whirRomBudget (2 ^ 64) ∧ whirRomBudget (2 ^ 64) ≤ Frac.twoNeg 62 := by
  decide +kernel

#assert_std_axioms plan18_rom_2pow64_bound inLog_rom_2pow64_bound

end SolanaLift.LastProof.RomFiatShamir

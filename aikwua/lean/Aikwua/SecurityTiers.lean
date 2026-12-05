import Dsig.ConcreteSecurity.SecurityTier

/-! # `Aikwua.SecurityTiers`: Deployed `Everyday80` (Default) & `Standard128` (Reference) Bounds

Wires `Dsig.ConcreteSecurity.SecurityTier.everyday80` and `standard128` directly into Aikwua's
soundness theorems (`aikwua_everyday80_sound`, `aikwua_standard128_sound`) so deployed WHIR
parameter structs flow directly into the formalized QROM and ROM reduction theorems.

Kept in its own module so the descriptor emitter (`aikwua-emit`) does not link `WhirShipped`'s
rational-arithmetic table initializers at runtime.
-/

namespace Aikwua.SecurityTiers

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.Whir
open Dsig.ConcreteSecurity.SecurityTier

set_option autoImplicit false

/-- Default shipping security tier for Aikwua telemetry proofs (`>= 80`-bit QROM at `2^40` quantum
queries, `>= 104`-bit classical ROM at `2^64` queries). -/
def defaultTier : TierConfig := everyday80

/-- High-assurance reference security tier (`>= 128`-bit QROM at `2^64` quantum queries,
`>= 200`-bit classical ROM at `2^64` queries). -/
def referenceTier : TierConfig := standard128

/-- Deployed `Everyday80` soundness theorem for Aikwua's hiding WHIR commitments (`n = 8..20`). -/
theorem aikwua_everyday80_sound (U : Unmodelled)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U)
    (hR : RomEnvelope_AsStated U)
    (hJL : DKT26_Thm5_12_JohnsonLinear_Preprint U) :
    ∀ s ∈ everyday80ZkRows,
      U.qrom s defaultTier.logQuantumQueries ≤ Frac.twoNeg defaultTier.targetQromBits ∧
      U.rom s logQueryBudget ≤ Frac.twoNeg defaultTier.targetRomBits :=
  everyday80_shipped_sound U hW hG hQ hR hJL

/-- Deployed `Standard128` reference soundness theorem for Aikwua's hiding WHIR commitments (`n = 8..20`). -/
theorem aikwua_standard128_sound (U : Unmodelled)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U)
    (hR : RomEnvelope_AsStated U)
    (hJL : DKT26_Thm5_12_JohnsonLinear_Preprint U) :
    ∀ s ∈ standard128ZkRows,
      U.qrom s referenceTier.logQuantumQueries ≤ Frac.twoNeg referenceTier.targetQromBits ∧
      U.rom s logQueryBudget ≤ Frac.twoNeg referenceTier.targetRomBits :=
  standard128_shipped_sound U hW hG hQ hR hJL

/-- The two deployed tiers are strictly separated by kernel verification. -/
theorem aikwua_tiers_distinct :
    everyday80ZkRows.all (fun s => !checkForTier referenceTier s) = true :=
  everyday80_is_distinct_from_standard128

end Aikwua.SecurityTiers

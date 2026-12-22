import Dsig.Tactics.FieldAlg
import Dsig.Tactics.SoundnessBound
import Dsig.Tactics.AxiomAudit
import Dsig.Tactics.KernelDecide

/-!
# `Dsig.Tactics` — AFP-Grade Tactics & IACR Compile-Time Audit Suite

Umbrella import exporting:
* `Dsig.Tactics.FieldAlg`: kernel-checked reflective ring normalizer (`field_alg`) and
  domain/field cancellation (`field_cancel`) over `LawfulCommRing` / `LawfulIntegralDomain` /
  `LawfulField` (`Fp61`, `Ext5`, `BinExt320`, `GF2_64`, `K m`, `Int`).
* `Dsig.Tactics.SoundnessBound`: compositional `Frac` union-bound, RBR, and QROM envelope
  tactics (`rbr_bound`, `qrom_bound`, `sz_frac_le`).
* `Dsig.Tactics.AxiomAudit`: compile-time `#audit_iacr_theorem` / `#audit_iacr_theorems`
  commands checking zero `sorryAx`, zero `Lean.ofReduceBool`, standard axioms only, and
  non-vacuity (`P → P` rejection).
* `Dsig.Tactics.KernelDecide`: `kernel_decide`, the kernel proof of `decide +kernel` with a
  failure that reduces nothing in the elaborator.
-/

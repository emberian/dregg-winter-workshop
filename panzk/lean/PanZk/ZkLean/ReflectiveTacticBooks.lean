import PanZk.ZkLean.ReflectiveTacticSpecs
import PanZk.ZkLean.ReflectiveTacticRegions
import PanZk.ZkLean.ReflectiveTacticLratFarkas
import PanZk.ZkLean.ReflectiveTacticPacCc
import PanZk.ZkLean.ReflectiveTacticLratU64
import PanZk.ZkLean.ReflectiveTacticReceipt
import PanZk.ZkLean.ReflectiveTacticReceiptExamples

/-!
# `PanZk.ZkLean.ReflectiveTacticBooks` — Umbrella Module for Pre-Verified Reflective `SemDsl` Regions

Re-exports the modular `< 2,100`-line sub-libraries:
* `PanZk.ZkLean.ReflectiveTacticSpecs`: `SemWPLog` engine & pure mathematical specifications
  (`CNF.Unsat`, `LinSystem.Unsat`, `ℤ[x₀..x₃]` 4-prime odd CRT, Union-Find `EquivRel` / `DefEq`).
* `PanZk.ZkLean.ReflectiveTacticRegions`: 16-region `reflectiveTacticsSemBook`, `emitReflectiveTacticsSemBook`,
  and `sem_vcgen_log` verifier engine.
* `PanZk.ZkLean.ReflectiveTacticLratFarkas`: `lratRupBook_sound` & `farkasLiaBook_sound` + negative teeth.
* `PanZk.ZkLean.ReflectiveTacticPacCc`: `pacMergeBook_sound`, `pacCrt4Book_sound`, `ccBook_sound`,
  `ccBook_defEq_sound`, and `reflective_zolean_bus_bridge_sound_on`.
* `PanZk.ZkLean.ReflectiveTacticLratU64`: `u64RoundtripNegCnf_unsat_implies_forall_u64` &
  `lratRupBook_u64_roundtrip_forall_sound` (`∀ x : UInt64`, zero `native_decide`).
* `PanZk.ZkLean.ReflectiveTacticReceipt`: what the public words of an accepted run say about the
  receiver's own problem (`reflectiveReceipt_sound`, `reflectiveExport_sound`).
* `PanZk.ZkLean.ReflectiveTacticReceiptExamples`: evaluated runs and the digests Rust compares.
-/

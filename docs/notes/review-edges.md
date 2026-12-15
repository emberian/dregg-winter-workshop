# Which checked behavior reaches this executable?

15 December 2026 · Standalone-library review

**Preserve the link between an executable, its active implementations, and the tests and proofs actually exercised.** That link should be available at the point where a participant relies on a benchmark. A proof about the reference function, a source file in the build, and a test of the selected path establish three different facts.

## Cheap checks with the current checkout

Run `python3 -B docs/notes/review-edges.py` from the workshop root. The [pilot](review-edges.py) reads local manifests, optionally the existing Cargo depfile and the pure Python schedule. It starts no service and builds nothing.

* The [QSAG inventory](../../qsag/aeneas/qsag-verified/extraction-coverage.json) lists 133 functions with production references. After adding [public release-gate tests](../../qsag/aeneas/qsag-verified/tests/cred_and_hd_guards.rs), 15 lack a linked verified-crate integration test, down from 18. Eleven of those have a caller **file** among the local inputs of the existing funded inference example. This is a candidate list for deeper inspection. Cargo depfiles include modules that never run and the inventory includes lexical matches. Neither count establishes a missing test or an invocation. For example, the in-place release test checks output clearing on failure. Establishing which signing paths reach that API still needs evidence at the threshold signing boundary.
* At review time, the local `funded_inference.d` listed 1,235 checkout-local paths. The [demo freshness check](../../scripts/check-funded-inference.py#L173) listed 19 of them. Sixty-three other paths were newer than the executable. This does not show that the gate accepted this particular binary or that rebuilding every file is necessary. The probe reconstructs the original allowlist and accepts an alternative `--dep` file. The counts are checkout-specific.
* The [construction lock](../../scripts/lean_spec_locks.json) originally marked the zero-custodian module pending. Its [crate root](../../hfhss/crates/dark-pouw/src/lib.rs) already declares it. The [lock checker](../../scripts/check_lean_spec_lock.py#L272) would excuse its future disappearance. Require every pending exception to retire when the declaration lands.
* Substitute tagged terms for ring values in the [packing schedule](../../scripts/check_packing_bsgs.py#L70). Every input should appear exactly once with its original shift. Serial, direct and blocked agree on lengths 1 through 65. Binary originally preserved all seven powers of two and lost terms on the other 58 lengths. The published controls use powers of two.

## Repairs exercised

The binary reduction now carries the unmatched lane. All four schedules pass every width from 1 through 65. The pending exception has been removed. Both funded drivers use [one dependency check](../../scripts/funded_build.py) that reads Cargo's captured local inputs and rejects a changed timestamp or missing dependency. The pilot checks a path with spaces, a newer file and a removed file. A standalone executable without a depfile prints a warning and falls back to a short local list. Neither check establishes content identity.

## One automated gate to build

Generate a record per tested operation. Start with the exact funded example and a QSAG production caller.

1. Capture the build target, profile, features, toolchain, actual artifact digest and the content digests of discovered inputs. A changed module graph needs a fresh dependency resolution. Keep these records local so public observers cannot infer private operations.
2. Extend [extraction coverage](../../qsag/scripts/gen_extraction_coverage.py) with a typed link from the implementation selected for that build to its spec and any named refinement theorem. Where the backend differs, dispatch the same vectors to both via the [differential harness](../../qsag/scripts/spec_differential_fuzz.py). Label sampled parity separately from a proof. The [portable seventh power](../../qsag/docs/AENEAS_VERIFICATION.md#L92) is a concrete case.
3. Require one positive use and one ordinary refusal on the chosen path. For a schedule, cost only the widths that preserve the tagged terms. For a release, exercise acceptance, repeated invocation and cancellation. Emit totals separately per participant, step and session.
4. Invalidate only the affected results. Change one dependency without rebuilding, switch the backend while keeping the same inputs, and remove one production call. Require the gate to invalidate the relevant provenance, parity or exercised-path claim respectively. Unrelated operations must retain their cached checks.

A useful counterexample comes from [Aikwua](../../aikwua/crates/aikwua-telemetry/src/defense.rs#L259). The in-memory ledger's `verify_and_advance` lacks disk sync. The archive already splits validation, evidence publication, sync and `record_verified`. Adding a second journal to the primitive would duplicate work and obscure who owns recovery. The missing control is reopening a directory with a gap before a surviving later epoch.

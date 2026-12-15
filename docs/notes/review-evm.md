# What did the benchmark establish?

15 December 2026. A workshop review of 38 EVM leads. The [offline pilot](review-evm.py) uses the harness functions with synthetic receipts and recorded samples. It does not execute an EVM proof or measure gas.

## Before the repairs

| Probe | Observation |
| --- | --- |
| [Receipt status](../../dreggference/scripts/row_effects.py) under normal Python | Both matching receipts accepted. Both mismatches refused. |
| The same function with Python optimization enabled | Both mismatches accepted because the interpreter removed an assertion. |
| [Saved Plonky3 measurement](../../dreggference/scripts/price_p3.py) | The writer retained all recorded cases and samples but omitted the revision needed to replay the file. |

Run `python3 -B docs/notes/review-evm.py --gate` to check the current checkout. The initial gate exited 1. The sample substitution tests the reporting path only. An operator must independently establish which executable produced a new measurement.

Both normal and optimized Python now pass the gate. Receipt validation survives optimization. Saving requires a declared revision and the resulting file can be replayed. The declaration alone cannot identify the executable.

## One shared evidence format

Emit a typed record per measured operation. A receiving tool should reconstruct the claim from the request and evidence rather than trust a free-form success label.

1. **Request.** Pin the operation, target fork, program digest, proof profile, fixture identity and required outcome. Declare whether the run covers arithmetic, an opening, a verifier, a host effect, or an independent exit.
2. **Recorded inputs.** Preserve the producer revision, artifact digests, exact case parameters and the list of required components. A missing component makes its aggregate unavailable. Keep optional values explicit. A missing robust fee quote and a valid zero fee both become zero in the current [Lean vectors](../../dreggference/lean/RowServiceVectors.lean) and [Rust reader](../../scripts/solana-service-vectors.rs).
3. **Observations.** Record each transaction under a stable action name with status, requested and observed effect, runtime code identity, calldata totals and measured gas. A refusal should retain the specific reason and demonstrate a known-good continuation from the same prestate.
4. **Independent replay.** Recompute all reported totals from named observations. Charge one-time setup, per-operation work, abandoned attempts and independent exits separately. Report per-call feasibility under the intended fork even when an [oversized benchmark profile](../../dreggference/evm/foundry.toml) is permitted.
5. **Automation.** Feed the writer's recorded output directly through its reader. Change one expected outcome, omit one mandatory stage and swap one profile label. Run under normal and optimized Python. No malformed or incomplete run may produce a complete success record.

These checks complement stronger Lean work. For example, [PikkuFold's acceptance structure](../../dreggference/lean/Dreggference/Evm/PikkuFoldVerifier.lean) assumes fields such as `sumcheckMatches`. A proof that a successful decoded execution supplies those fields would close a distinct obligation. The [compiler](../../dreggference/lean/Dreggference/Evm/Dsl.lean) already checks the runtime size limit. Another size assertion cannot prove the arithmetic performed by the emitted bytecode.

## Two review controls

The [transcript test](../../dreggference/lean/Dreggference/Evm/KeccakSlabKernels.lean) computes the start of its dynamic bytes as 36 plus the ABI offset. That is exactly the four-byte selector plus the offset and a 32-byte length word. Adding another 32 would skip the digest.

The [payout runner](../../dreggference/scripts/row_judge.py) appends its driver to [Lean source](../../dreggference/lean/Dreggference/Evm/RowDispute.lean) that explicitly prints axiom dependencies. A reviewer reading just the Python command missed this. An explicit theorem allowlist would still give better coverage than searching the output for a forbidden string.

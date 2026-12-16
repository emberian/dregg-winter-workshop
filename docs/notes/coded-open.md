# Open weights and provider-visible inference

Sample **requests** after the provider binds its response and execution trace.
[The full 27B experiment](sparse-bonsai.md) also samples whole layers and
rechecks an auditor's verdict independently. A per-request proof needs to
bind and check all the transitions. None of these audits yields prompt privacy.

## What the buyer accepts

Bind the authenticated model, exact execution rules (including rounding and
quantization), request ID, prompt tokens, initial state, sampling commitments,
ordered output and terminal condition. The verifier reconstructs the state chain
from the prompt, checks nonlinear and residual transitions and checks the token
draw. Otherwise a provider can prove every matrix multiplication in a different
program. The existing
[`stapled_replay_checks_swiglu_at_down_input`](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
test exercises this failure. A new verifier needs a separate negotiated profile.

For sampled service, pin a unique signed response before an agreed future
randomness round and require an independently reproducible record. On selection,
recompute the entire request on independently authenticated weights. Count
missing responses to audit challenges as failures. Reuse the
[archive and ordered pins](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit.rs)
where available. That archive already carries proofs, so a cheap replay-only
service needs a smaller record. Restrict access to authorized auditors.
At 1% independent selection, a single false response escapes with probability
99%. Detection reaches 99% after 459 false responses. Sampling 64 distinct
[execution rows](epoch27-proof.md) out of 2,309 misses a single bad row 97.23%
of the time.

## A coding baseline for every projection

The current [RAA verifier](../../hfhss/crates/dark-pouw/src/request_ceremony.rs)
assumes distance at least 1/4. The [Lean development](../../hfhss/lean/Hfhss/RaaMvmdSound.lean)
leaves that hypothesis open for the chosen permutations.

As a control, view each length-N row of W and y as polynomial coefficients over
Q_STREAM. Cache evaluations of W at 4N distinct points, authenticated against the
public model by independent preprocessing. Bind all ordered x,y rows before
sampling 64 independent uniform points per matrix. Check each identity
`y(t) = sum_i x[i] W[i](t)` separately, sharing points across rows. A fixed
nonzero residual vanishes at most N−1 times, so accepting even one designated
bad row in all 64 checks has probability below 2⁻¹²⁸. This interactive bound
excludes commitment failures and challenge grinding. Integer semantics also
require range checks to rule out wraparound.

Run `python3 -B scripts/epoch27/coded_open.py` for an exhaustive toy example and
64-layer shape accounting including the head. The 257 matrices require
762.89 GiB of u64 evaluations and 1,058.5 MiB of selected columns per batch,
before authentication or trace costs. These are storage and read estimates.
Benchmark against [local replay and OpenWeight](market-node.md#comparing-local-weights-with-registered-openings)
before pursuing a mobile verifier. On the existing 2B test local replay already
beat projection verification.

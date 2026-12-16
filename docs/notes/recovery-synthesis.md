# Compile a recovery decision in Lean

The [native executable](../../consensus/compiler/Main.lean) calls the
same RecoveryRights.compile covered by its exactness theorem. The
[Exit wrapper](../../consensus/compiler/Exit.lean) proves that its minimum
including the funding transaction is necessary and sufficient for a
single-purse plan, under the supplied action and time model.
The previously separate Python planner remains an independent oracle.

On hbox, use the matching Lean toolchain and the private resource limits.

```sh
SWARM_MEM_MAX=4G swarm-build taskset -c 4,5 bash consensus/compiler/build.sh
consensus/compiler/build/recovery pay 1 10 85 36 2 2078120
consensus/compiler/build/recovery pay 1 11 85 36 2 2078120
consensus/compiler/build/recovery guarantee 0 10 85 36 2 5000000
consensus/compiler/build/recovery ideas
python3 -B consensus/compiler/check.py consensus/compiler/build/recovery
```

Arguments are mode, observed completeness (0/1), current slot, deadline,
remaining transaction bound, latency bound and available allowance.
Modes pay, sweep, reserve, guarantee and best respectively demand
payment, cleanup, recovery across complete/incomplete uploads, payment
across both outcomes, or a feasible selected outcome. Before reserving,
the caller must decide which outcomes the contract actually guarantees.
The CLI is bounded to the tested one-operator profile. Broader
programs use the Lean types and compiler directly.

There are 256 comparisons with the Python quote across completeness,
time, deadline, turn and latency combinations. Every accepted case also
checks one lamport below the returned bound. At slot 10 and deadline 85,
payment needs 2,078,120. At slot 11 the explanation names turn 37,
finishing at 85 when it must finish before 85. The same model refuses
a request promising payment after an incomplete upload even with
5,000,000 available. Cleanup cannot satisfy its missing paid capability.

## Other products of the swarm

* [Explain](../../consensus/compiler/Explain.lean) returns a failure
  tree and independently checks that tree against the original plan.
  It proves a checked explanation implies failure and absence of an
  explanation is equivalent to execution feasibility. A failed
  controller choice needs both branches, while a possible adversarial
  failure needs only one. Its tests reject invented balances, a pruned
  branch and an explanation reused after changing the context.
* [Disclosure](../../consensus/compiler/Disclosure.lean) enumerates
  sublists of a fixed priced observation catalog and selects a cheapest
  sufficient one. Histories in one observation cell must have a common
  safe action. A retained exact retry eliminates the need for another
  observation in its lost-ACK example. Three histories with safe actions
  {A,B}, {B,C}, {A,C} are pairwise compatible but cannot share a single
  action. A one-bit field suffices in the example. Exhaustive search
  and the finite catalog delimit the optimality claim.
* [Coordination](../../consensus/compiler/Coordination.lean) checks
  read, write and response footprints and proves an adjacent-swap law
  under locality hypotheses. The replies stay attached to their
  original calls. Equal final stores can still hide different refusals.
  An intervening observer can distinguish otherwise safe swaps.
* [Portfolio](../../consensus/compiler/Portfolio.lean) computes the
  maximum simultaneous cost across allowed scenarios while checking
  distinct jobs and consumed rights. Two original recovery paths
  cost 2,979,000 from the backup purse. If both may require payment,
  the reserve is 4,156,240. Assuming at most one full payment must
  come from the protocol, not from observing a convenient past run.

The [axiom audit](../../consensus/compiler/Audit.lean) lists only
propext, Classical.choice and Quot.sound for the principal results.
The executable and its hypotheses do not authenticate a real clock,
balance, grant or inclusion bound. The finite models do not establish
cryptographic soundness or physical erasure. Kernel checking does not
prove the native compiler or FFI correct.

## Ideas for the next implementation

The researchers found that practical forgetting need not have a unique
coarsest representation. Pairwise safe erasures can produce a class
with no common usable opening. Combine ActionCut's observable behavior
with DurableEffect's per-class witness condition. An erasure request
should identify an impossible merged class, not merely count remaining
archive shards. Temporary files and cached keys also count as paths.

A successor needs carefully limited powers. Giving it the ability to
test arbitrary singleton provider menus may reveal the owner's private
preferences through refusals. A fixed menu, explicit probe budget and
an exact pending-form digest are different rights from shopping freely.
The live Res prototype can edit an unanswered conversation, but an
ordinal cannot identify the obligation. Preserve the complete host
form digest, including fields absent from the abstract Lean model.

Financial solvency alone cannot reserve inclusion. Two independent
plans may each need 30 packets within a window that admits only 40.
Price dispatch capacity and deadlines alongside capital. The existing
last-signer bounty also leaves earlier verification work exposed to
another closer taking the terminal reward. A contract buying recovery
must say whether it buys readiness, completed service or bounded work.

These are proposed directions. The source-backed examples and proved
finite laws above are the current implementation.

## Signed integration and review

With RECOVERY_LEAN set to the new native binary, the existing
[departure driver](../../dreggference/scripts/agave_departure.py) takes
its reservation and funding amount from Lean. Python retains a separate
display/comparison path and the validator/browser orchestration.
The fresh hbox Agave 4.5.0 run funded two jobs, lost both sponsors and
writers, refused simultaneous worst-case coverage and recovered after
a lost funding acknowledgment. Cleanup retired 900,880 and payment
retired 2,078,120 lamports from the backup allowance. Both browser
wallets reopened. The original conditional ledger and custody boundaries
in [the recovery compiler](recovery-compiler.md) still apply.

```sh
export RECOVERY_LEAN="$PWD/consensus/compiler/build/recovery"
# Use the same row_stage, row-verifier SBF, browser WASM and loopback
# dependencies as recovery-compiler.md. No public services.
SWARM_MEM_MAX=10G swarm-build python3 -u -B dreggference/scripts/agave_departure.py
```

GLM and Kimi independently reviewed the executable wrapper. Their
funding-fee diagnostic and CLI boundary concerns led to explicit
sub-fee refusal, nonzero refusal exit status and overflow checks.
The typed quote rejects zero turns and latency too. The impossible
guarantee mode deliberately tests a demand that cleanup cannot fulfill.
It remains as an explicit negative decision, rather than relabeling
a successful cleanup as payment.

The underwriting deputy stopped before producing checked output.
The integrating agent repaired the unfinished proof and ran its
theorem and axiom checks alongside the other modules. The economy
researcher also stopped early. Its earlier contention suggestion was
checked against the existing queue and last-signer documents. No
deployment, inclusion guarantee or new insurance service is claimed.

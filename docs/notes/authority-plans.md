# Can two Lairs use one upgrade proof?

East and West both consider the same change to class 5 at sequence 1.
They can share a [preservation theorem](proof-body.md) about the two
designs. Each has a separate bounty note. Suppose an outside sponsor also
requires one coupon per submission. Coupon 1 works in either Lair, coupon
2 only in West. **Either upgrade can proceed on coupon 1 alone. Together
they need two coupons**, even if both submissions import the same proof
of entitlement.

The [offline example](../../panzk/crates/panzk-zkvm/examples/authority_plans.rs)
extends the [evidence planner](evidence-plans.md) with two checks on each
candidate. The first counts demands for single-use resources. The second
asks whether independently proved private claims have a common witness.
All byte prices and resource identities are synthetic. The sponsor is a
model policy, separate from the Lair implementation.

| Request and available evidence | Byte minimum before both checks | Cheapest surviving candidate |
|---|---:|---:|
| Preservation theorem twice | 100 | 100 |
| East collection twice | 113 | Reuses the same class head |
| Both upgrades, one coupon | 121 | No allocation |
| Both, independent private projections only | 121 | No common-witness guarantee |
| Both, bound private receipts | 121 | 136 |
| East can prove jointly, West has bound receipts | 121 | 134 |
| Both can prove jointly | 121 | 132 |

The 121-byte plan shares one theorem (100) and one redemption (5),
includes two collection requests (5 each), and uses three independent
private projections per job (1 each). Replacing the shared redemption
adds 5. A safe policy costs either 6 for one joint proof or 8 for two
bound receipts per job. Totals price evidence at one coordinator.
Delivering to two independent hosts, proving and settlement cost extra.

## Counting demands on the DAG

The original search enumerates one producer per exact goal and prices
each rank once. The [additional checker](../../panzk/crates/panzk-zkvm/examples/authority_plans/check.rs)
replays the schedule against the receiver's catalog, request and available
capabilities. It then seeds one use per requested root occurrence.
In reverse topological order, add a rank's use count to every import
position, including duplicates. Each path contributes one demand. Capping
counts at two is exact for deciding whether any use exceeds one. The
pass visits each rank and import once, even when the DAG has exponentially
many paths.

A rule's declared spends must each be available, demanded once and
absent from the other spend positions. This catches a shared redemption,
two distinct producers spending the same right and a duplicated slot
inside one rule. Spend identities follow the authority that serializes
them. A note nullifier belongs to its ledger, a class head to its Lair,
class and sequence, and a coupon to its issuer and serial. Adding a
destination Lair to the coupon identity would let East and West count
the same right twice.

An import of a pending action requests that action at every use.
To refer to a completed action repeatedly, introduce a separate pure
goal for its authenticated receipt. A spend cannot disappear behind
a shared intermediate lemma. Give distinct intended actions distinct
goal keys if each may select a different producer. The search remains
exponential in the catalog choices.

## Checking all projections together

Apply the [private API policy](stapled-api.md) to each job. Sending
sensitive material to an external prover on delegated funds is forbidden.
Of the eight possible triples, seven are legal. Every pair of flags
admits every combination. Independent proofs can therefore supply three
true flags with no legal common history.

For each shared key, enumerate the legal histories and project each onto
the ordered tuple of views proved separately. The set of distinct tuples
is contained in the product of its individual column sets. A common
witness exists for **every** possible combination exactly when the tuple
count equals the product of the column counts. This checks all views at
once without constructing the product. An empty policy or overflowing
product fails. Reusing one receipt gives one view. Two independent proofs
of the same field still need a link.

A constant key gives seven tuples against eight possible combinations.
With the route proof carrying `needsOwn = sensitive && external`, the
false key gives three routes times two budgets, the true key one route
times one budget. Both match exactly. A joint proof can instead keep
all three flags together. Witness access is specific to the upgrade job.

This finite check assumes each local proof establishes membership in
the corresponding projection of the legal relation and binds the same
authenticated job and key. The checker analyzes the relation, reads no
private trace and verifies no commitments. It establishes existence of
a compatible history under those assumptions. Identifying a particular
historical event needs its own authenticated binding.

## Execution remains with the authorities

The result is a predicted set of spends. Running the planner twice on
the same snapshot returns the same prediction. It reserves nothing.
The receiver must authenticate the catalog, check the actual proofs,
verify the current class, sequence, table, layout, measure and policy,
and authorize each payout against current state.
[The Lair ratchet](../../panzk/crates/panzk-zkvm/src/lair.rs) stages a
local bounty and checks the installed measure before signing. A sponsor
shared by sovereign hosts would need its own exclusive redemption
mechanism. This example supplies neither that service nor atomic commit
across hosts.

## Run from the workshop root

```sh
export DSIG_THREADS=2
work=$(mktemp -d)
src=panzk/crates/panzk-zkvm/examples/authority_plans.rs
rustc --edition=2024 -Ccodegen-units=2 -Dwarnings "$src" -o "$work/plans"
"$work/plans"
rustc --edition=2024 -Ccodegen-units=2 -Dwarnings --test "$src" -o "$work/tests"
"$work/tests" --test-threads=2
```

The [tests](../../panzk/crates/panzk-zkvm/examples/authority_plans/tests.rs)
include a chain with 2^100 import paths, a changed class head, a dropped
premise, reversed request order and comparison against exhaustive witness
search for every nonempty three-bit policy and every bit-mask key.

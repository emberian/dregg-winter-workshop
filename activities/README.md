# Restarting a delegated inference lease

The [ETH worker](../dreggference/web/ops/bonsai_eth.py) runs the generated
[tables](../dreggference/web/ops/lease_program.py) for voucher delivery,
collection, expiry and cold relay. A worker chooses when to close the lease
and which cumulative voucher to use. A relay can carry out that one signed
choice after the worker disappears. A relay cannot select a new transaction.

## Check or inspect

Use Lean 4.37.0-rc2 via elan, Python 3.11+ with the [operator dependencies](../dreggference/web/ops/bonsai-eth-requirements.txt),
Foundry and cached solc 0.8.30. From the project root on a private build host run

```sh
swarm-build taskset -c 4,5 scripts/check-activities
activities/build/activity report
activities/build/activity inspect worker -finished -early +earned
activities/build/activity paths
```

The inspection above stops at `pin`. Signs indicate returned Booleans.
If an RPC fails, the operation has no returned Boolean. A restart begins
at entry and rereads durable evidence. A recorded program counter cannot
authorize sending a transaction. Use `activities/build.sh --write` after
editing the Lean program to regenerate the table. The ordinary check
compares the shipped file byte for byte and [reifies its literals](reflect.py)
for a Lean kernel equality check against the compiler.

## What the proofs say

* [Core](Core.lean) compiles finite, Boolean-branching requests with shared
  tails. It preserves traces, host state and verdict, including prefixes and
  interruption after a host effect. Each invocation is finite. A supervisor
  may restart it arbitrarily often.
* [Delivery](Delivery.lean) orders durable earned credit before ACK.
  [Lease](Lease.lean) defines worker and relay admission separately.
  [Projection](Projection.lean) reconstructs the visible schedule under a
  specified observation policy. Hiding the legacy wire probe works.
  Also hiding whether the transaction is known leaves indistinguishable
  histories requiring different next operations. This result quantifies
  over Boolean schedules and says nothing about payload secrecy or latency.
* [Safety](Safety.lean) checks the actual compiled guards. [Recovery](Recovery.lean)
  proves that retries preserve one published selection given a serialized,
  stable journal and the stated host semantics. [Handoff](Handoff.lean)
  compares the two entries when admission succeeds and subsequent replies
  agree. It also exhibits a cold jump that would send uninitialized data.
* [Resources](Resources.lean) bounds fresh gas authorization by 2 × 10¹⁵ wei
  on selection and zero on reconciliation. A retry can still incur the
  original fee. A terminal success can mean an empty lease or expiry.
  Require a confirmed receipt and the safe paid tick to assert payment.

The Python interpreter, RPC, keys, filesystem, artifact reader and
cryptography are trusted boundaries. No proof covers rollback of the
operator's whole disk, competing signers, network progress or correctness
of the inference. The application still has hand-written effects, payload
codecs and a separate native buyer.

## Private handoff

Use `export_claim(directory, destination)` with a fresh private destination
named for the same channel. Transfer its returned transaction hash over a
separately authenticated route. Give the relay the exported `earned` and
`claim.json`, the expected hash and independent deployment pins.
`await relay_claim(bank, destination, expected_hash)` checks the voucher,
signer and transaction fields before reconciling. See the
[operator instructions](../docs/notes/eth-operator.md) for custody and
the indefinite nonce hold after an uncertain export.

On persvati the check audited 51 theorem dependencies, compared 335
terminal traces and 331 interruption cuts, and passed 42 Python tests.
The [two real buyer cuts](../docs/notes/conditional-inference.md) show
what this handoff can and cannot achieve before the final voucher exists.

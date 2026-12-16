# Can the original operators leave?

**Yes for the two tested jobs, with an independently capitalized backup.**
The writer of a complete upload can leave and another signer can finish.
Losing the writer of a partial upload leaves cleanup and wallet recovery.
A completed cleanup says nothing about payment.

## Ask before acting

From the workshop root, use Python 3.11 or newer. This local quote needs
no validator, secret, compiler build or network. The amounts are lamports.

```sh
python3 -B -m consensus.recovery.leave example --slot 10 --deadline 85 \
    --available 2078120 --stage complete --fund --operator
```

At slot 10 the last allowed spend lands by slot 84. Advance the input
to 11 and the same plan is blocked by the spend deadline. The cleanup
path can wait until 85. Change the stage to partial and payment is
blocked regardless of the balance. Omit --fund or --operator to see
which participant must survive. The available amount excludes the
backup's rent floor and other obligations. This query does not reserve
money. Its inputs need independent confirmation.

The [planner](../../consensus/recovery/plan.py) computes balances backwards
from debit-before-credit turns and checks requirements and time forwards.
For alternatives the operator can select, keep the available strategies.
For outcomes that can occur after a decision, cover every branch with
the maximum per purse. A new decision after an observed cut can depend
on its outcome. A hidden outcome cannot be treated as observed.
The caller must identify balances that alias and label single-use rights
as required and lost. The planner bounds its path enumeration.

[RecoveryRights.lean](RecoveryRights.lean) proves exactness for finite
binary plans, the [single-role rule](ExitLiquidity.lean), and conservation
of free, reserved and retired funds over a serialized history. It also
shows why an observable cut and a hidden one differ, and why separately
cloned authorities can overpromise. Authentication, the mapping from
Python to the model, durable storage and the slot bounds remain premises.

## Two signed jobs on one private validator

The [driver](../../dreggference/scripts/agave_departure.py) opens two fresh
local Osaka escrows, deposits both orders into one private Agave 4.5.0 pool,
and keeps two browser wallets. The second order appends after the first.
Each has a distinct sponsor process and upload signer. The test uses
Everyday80, a simulated passkey and RPC trust as in the
[original wallet](solana-agave-wallet.md). All money is local test value.

The [rescue purse](../../dreggference/scripts/agave_rescue.py) has its own
ephemeral signer and genesis balance. It signs ordinary system transfers.
Its key never goes to the sponsor or to the operator spending the float.
One [reservation book](../../consensus/recovery/reserve.py) controls this
purse. No separate fee book may allocate the same money.

| Decision | Free rescue allowance |
|---|---:|
| Genesis balance 3,869,880 less protected floor 890,880 | 2,979,000 |
| Hold the first job's maximum before upload | 900,880 |
| Refuse a second simultaneous maximum of 2,078,120 | 900,880 |
| Atomically replace the first maximum with 900,880 for cleanup and 2,078,120 for payment | 0 |
| Retire each hold against its own confirmed effects | 0 |

The refusal is a real refusal of backup coverage. The second sponsor
deliberately proceeds with its own upload in this controlled run. Until
the pair is bound, the second job has no guarantee of rescue. In a service
requiring guaranteed coverage, bind the hold before accepting the job.
The current run approves the rescue request before the first upload
packet, after the corresponding escrow and deposit have already landed.

Both writers were killed before acknowledging their last confirmed packet.
Both sponsors exited before replacement funding. The recovery operator
uses the public stage, quote, program and lease, checks the generation,
and obtains a fresh key. Both operators check their stages before the
rescue signer commits both wires. The driver drops a funding response
and kills the signer. A separate process reconciles the same signed wire.
The [paired handoff](consensus-wave.md) exercises both loss positions.

* After initialization and two writes, the first stage has an incomplete
  proof. A keeper sweeps at or after expiry and recalls the reserve to the
  departed sponsor's address. Pool debit is zero and the original wallet
  can reopen the unspent note.
* A fresh signer finishes the other proof from the public stage. The pool
  debits 13,700,000. The wallet receives 11,000,000, spends 1,000,000
  onward and confirms a second withdrawal is unavailable. The closer
  waits for permissionless recall to the original sponsor. That is 30
  settlement packets plus one recall. The allowance prices up to 36
  settlement packets and one funding transfer. The final payment covers
  recall, which cannot run until the lease expires.

This checks one serialized sequence of real effects. Separate process
tests race last-lamport reservations and crash immediately before and
after commits. Book replay confirms a previous decision without granting
new spend authority. Releases bind the job and commitment to funding and
terminal signatures. A hold has no silent timeout. Every lamport sent to
a service key is retired from the dedicated purse, including earnings
and balances the original signer might never retrieve.

## Independent evidence choices

The [historical evidence reader](../../consensus/recovery/evidence.py)
uses the separate Run10 bank capture. It cannot authorize the two fresh
jobs. It ranks available verified routes by transfer bytes under the
receiver's policy. Native replay, public fragment replay and Qrom128
fragment proofs reconstruct the same three 197-byte records.

| Run10 route | Bytes transferred for three outcomes |
|---|---:|
| SlotHashes with an independently held 2,382,344-byte ELF | 16,471 |
| Public fragments including registration | 20,364 |
| Qrom128 omitted bodies including registration | 718,013 |
| Standalone native SlotHashes | 1,036,183 |

An unavailable packet can change the plan. Corrupted chosen evidence
fails closed. The tests cover mixed modes, losing the ELF, one bank
unavailable and repeated requests. A verified fact alone cannot satisfy
a request requiring a distinct spend right. Omitted bodies imply no
privacy guarantee.

## What still has to survive

The enrolled signer through precommit, the trusted controller, confirmed RPC reads, stage
and wallet data, the replacement's authority, a shared rollback-protected
SQLite file and bounded fees and inclusion time. The book can reopen.
Pending wires survive signer death on private disk. The controller must
independently retain the snapshot digest and reconcile before blockhash
expiry or confirm the original signature from history. The coordinator already knows
the route and the first assignment of a role is trusted. The exercise
does not establish atomicity across SQLite, Solana and an EVM. A final
credit to an absent key does not restore custody of that key.

## Reproduction and review

Use the [Agave wallet setup](solana-agave-wallet.md#reproduce) with
Agave 4.5.0, browser row WASM, the built row_stage binary and SBF, and
Python with [the Agave dependencies](../../consensus/agave/requirements.txt).
Use a private Linux directory. No external validator or keys are needed.
From the repository root, with the same two-thread limits as the wallet:

```sh
export SWARM_MEM_MAX=10G CARGO_BUILD_JOBS=2 DSIG_THREADS=2
export SOLANA_RAYON_THREADS=2 RAYON_NUM_THREADS=2 TOKIO_WORKER_THREADS=2
swarm-build python3 -u -B dreggference/scripts/agave_departure.py
swarm-build python3 -B -m unittest discover -s dreggference/scripts -p test_agave_rescue.py
swarm-build python3 -B -m unittest discover -s consensus/recovery -v
```

The historical tests require the [frozen-cert binary](frozen-bank.md).
For all routes, build the bank reader and use the evidence directory
from [check-public-agent](../../scripts/check-public-agent) as
PUBLIC_AGENT_FIXTURES. Otherwise optional tests skip. With those inputs
hbox passed 22 recovery tests and 3 signer tests. The planner comparisons
include 102,400 forward cash checks. SQLite controls include multiple
OS processes, conflicting claims, release races and process death on both
sides of the commit. Independent copies both allocated the same capacity.

```sh
cd docs/notes
scratch=$(mktemp -d)
SWARM_MEM_MAX=3G swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 -o "$scratch/ExitLiquidity.olean" ExitLiquidity.lean
LEAN_PATH="$scratch" SWARM_MEM_MAX=3G swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 RecoveryRights.lean
```

Kimi and GLM raised the cut-observation assumption, unknown submitted
transactions, last feasible slot and shared-book races. We exercised a
real lost funding reply, kept the pending signature, bound release to
the terminal operations and added the deadline equality and mixed-goal
tests. The suggested alternative of subtracting fees from the payer
floor conflicts with Agave's pre-execution fee check. The [one-lamport
controls](recovery-capital.md) distinguish the two models. The budget
estimate is conditional on the observation arriving in time. The actor
rechecks stage, timing and funding before use.

A useful next interface is a read of the same recovery plan from a
[returning personal machine](../../dreggference/crates/dreggference-sdk/src/personal/view.rs).
Carry the original request commitment and stage generation. Recheck the
live head and grant at admission. A completion mandate authorizes one
outcome, independent of the key and allowance used to pay for it.

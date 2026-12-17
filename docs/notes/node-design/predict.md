# Does a rejected retry mean I lost?

Give the calendar author, the wallet author and a fresh operator three
minutes apart. Give each the questions below first. Each
person writes down what they expect to see, the smallest record that would
change their answer and which participant actually has it. Include
“unknown” among the possible outcomes. Save the answers before comparing.

> Two subscribers A and B compete for one public calendar slot. The
> proposal records its winner in the slot and in reply 7. A loses contact
> before learning who won. The calendar later clears the slot. The same
> worker completed 24 verified projections on an independent lease, has one
> durable voucher, disconnected, and saw no settlement reply.
>
> 1. Can A infer who won from an immediate exact retry? After clearing?
> 2. Can the live revision, digest and bytes distinguish the winners?
> 3. Which additional record lets A answer? What must A trust?
> 4. If A won, can the worker infer whether another debit is required?

## Why two correct implementations can confuse a user

Imagine a shared observatory. A and B both request tonight's telescope
slot. A misses the reply. The reservation expires and the calendar returns
to “free”. Independently a worker has already processed one paid group of
projections preparing the sky map. A asks the dashboard whether anything
happened and whether to pay again.

The [publication store](../../../panzk/research/public_agent/publication.py)
remembers the immediate predecessor. An immediate exact retry by A
distinguishes `retry` from `conflict`. Add **one intervening clear**.
Both histories now produce `conflict`, revision two, identical bytes and
the original digest. The reply archived atomically at ID 7 still identifies
the winner. A reader trusts the local store and the calendar writer here.
A digest of “free” alone cannot authenticate either answer. The workshop
[watcher](../../../panzk/research/public_agent/watch.py) has its own
record validation rules.

Cross those histories with two authenticated settlement observations.
The [lease model](../../../scripts/compute-recovery-model) says settle
two quote units at zero spent ticks and recover at one. Both decisions
occur with either winner. The exercise runs actual local SQLite operations
on illustrative calendar bytes and feeds observations to the existing
policy model. It performs no network settlement. Without a fresh settlement
observation the operator must preserve uncertainty. Missing evidence does
not set the spent counter to zero.

## A test for the next swarm

Ask a fourth developer to implement “cancel my observation” against both
running services. Drop both replies, clear the slot, and take the original
controller offline. Require a cold client to report separately who held
the slot, whether it is free now and whether the worker can collect. Hide
the archive, then restore it and hide the settlement head. Only the
dependent answer should become unknown each time. Reconcile actual
debits after recovery. For every prediction disagreement keep the shortest
history that changed someone's mind and the interface change it motivated.

# Does a rejected retry mean I lost?

Give the calendar author, the wallet author and a fresh operator three
minutes apart. Run [predict.py](predict.py) without arguments first. Each
person writes down what they expect to see, the smallest record that would
change their answer and which participant actually has it. Include
“unknown” among the possible outcomes. Save the answers before comparing.

```sh
python3 -B docs/notes/node-design/predict.py
python3 -B docs/notes/node-design/predict.py reveal
```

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

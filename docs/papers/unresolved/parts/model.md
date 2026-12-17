## The interface

A principal controls a funded position, a policy, or both. An environment supplies requests such as entry, cancellation, trade, withdrawal and recovery. At a given step a relation admits a successor state, an externally recognized effect and a report for each observer. A stochastic rule also specifies a joint law. A dealer’s freedom to choose any legal plan and a duty to sample a particular plan are different contracts.

A continuation can issue its next request in response to earlier answers. An observer’s view includes its own inputs, reports and any shared public data. Timing, failed requests, addresses and the activity of other parties are included only where stated. In particular, the timing measurements below do not establish that a deployment would hide timing.

**A test for erasure.** Fix the operations, observers and horizon. Whenever two states are replaced by the same summary, every permitted continuation must still have the promised outcomes. If a lottery is specified, compare the joint laws of the authorized transcripts. If an offline holder needs a witness to resume, specify where it can obtain that witness and who must still be online. Existence of a plan alone gives no recovery algorithm. A proof of the balances remaining in a vault, for instance, does not supply an absent owner with the opening needed to collect one of them.

The distinction matters even with a fair random bit. Let r be uniform and b private. The reports r and r XOR b are each uniform, yet their pair determines b. In the finite shared-coin model, equality of complete transcript laws for every fixed request sequence is sufficient for bounded adaptive clients. For a proposed answer sequence, follow the client down that path, including its stop decision or next request. Replaying the resulting fixed requests gives precisely that transcript on the same seeds. This argument compares entire sequences, including their lengths. It gives no approximate security bound.

## What counts as evidence

We use three kinds of evidence. Lean proves implications between explicit predicates. Exhaustive finite controls compare implementations with independent enumerators on small inputs. Measurements run particular schedules with a stated view of the secrets. In each case a witness to failure can be much smaller than a successful workload.

The distinction between **authority and evidence** is fundamental. Consider two mutually supporting transfers. Their arithmetic may establish that both can occur together. They may execute only if the owners have authorized the common transaction, including their release conditions. A correct calculation cannot supply another principal’s consent.

## Security boundary

The privacy bounds in this paper concern specified outputs of an ideal clearing rule. The observation model changes in the implementation studies. In the simulations a single process knows the inputs. In the collaborative proving experiments a single role sees two of three replicated components, any two roles can pool all three, and important proving steps assume honest products. These experiments do not establish composable privacy, guaranteed delivery or resistance to adaptive corruption. We identify that gap explicitly because it determines which deployment conclusions readers may draw.

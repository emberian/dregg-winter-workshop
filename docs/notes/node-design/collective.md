# Let a cooperative buy privacy in its operating budget

Imagine a community press that archives an encrypted issue every week.
Its members vote privately to retain the previous archive provider or
switch to the other one. The providers can compare invoices. Can members
keep the *result* of each vote private from them?

Give the editor a slider before opening the ballot. For four issues,
with one block per issue and equally priced providers, show the following
best achievable tradeoff for the **joint invoice history**.

| Funded storage slots | Possible vote sequences per observed bill | Bits learned for independent fair votes |
| ---: | ---: | ---: |
| 4 | 1 | 3 |
| 5 | 2 | 2 |
| 6 | 4 | 1 |
| 7 | 8 | 0 |

With one invoice per issue, comparing adjacent providers gives away
every decision. Randomizing the first provider makes every week's
individual assignment fair and leaves the whole leak intact.
This is the [common-plan problem](../common-plan.md) across time.

## Why seven suffices

For n issues and k extra slots (0 ≤ k < n), at most k issues can pay both hosts.
Every joint bill is therefore consistent with at most 2^k placements of
the press blocks. Each placement determines all n−1 votes. This limits
posterior uncertainty even under randomized dispatch.

Pay a randomly chosen provider for issue one. Follow the votes and pay
only the selected provider through issue n−k. Thereafter pay both each
week. Give the spare provider an equally sized encrypted block from the
cooperative's authorized maintenance queue. The first n−k−1 decisions
are visible. All remaining decisions yield identical bills. At seven
slots the invoices hide every decision even for biased votes.

[Run the finite oracle](collective.py) with `python3 collective.py`.
It checks all possible bills for two through six issues, then compares
the proposed dispatch against that bound. Let the providers distinguish
the press block during retrieval and the protection vanishes.

## What to build

Freeze a funded schedule and disclosure policy before voting. Carry the
previous placement privately into each [joint dispatch](../open-markets.md).
Give the reader a private retrieval capability. Validate a fresh
[receipt](../receipt-retention.md) after the original editor leaves.
The cooperative buys both providers' availability in advance for
protected weeks. An empty maintenance queue must trigger an agreed
fallback such as paid padding.

Test whether two providers pooling delivery sizes, proofs, retries,
payment records and retrieval requests can identify the chosen block.
The clear oracle models invoices alone. Indistinguishable uploads,
private retrieval, binding ballots, atomic reservation and handling a
provider's refusal all remain engineering work.

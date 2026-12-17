# What repeated receipts reveal

A verifier can choose the next query after seeing the last receipt. To compare
two releases, fix common public inputs and the verifier's random tape. Include
all visible fields in the history. Count an observable fallback, failure or
retry even if the successful answer is unique.

[RepeatedView.sameView_iff](../../../hfhss/lean/Hfhss/RepeatedView.lean)
gives an exact criterion for this experiment. Two services give every finite
history the same probability **if and only if**, whenever the verifier asks
another question on a history reachable under the first service,

* their deterministic authorized answers agree, and
* the conditional distributions of the rest of the reply agree.

A verifier may stop at any history. Each conditional distribution is a
nonempty finite list of equally likely tickets, with duplicates allowed.
The number of tickets can vary. Each extension multiplies the probability of
its history by the fraction of tickets yielding the observation. Conversely,
on a reachable history that probability can be divided out. This explains why
the criterion needs no assumptions about impossible transcripts.

## A two-query test

In `Fallback` the authorized answer is always the same. The first fallback bit
is fair. The verifier uses it to choose the second query. One release repeats
the bit, the other flips it. Each bit considered separately is fair in both
worlds. Seeing two fallbacks has probability 1/2 in the first and zero in the
second. Comparing the bits identifies the release every time.

## Applying the criterion

`of_simulator` suffices when answers agree and a common simulator reproduces
the extra observations exactly from the public history, query and answer.
Each service only has to justify simulation on its own reachable histories.
For the [direct opening](weight-openings.md), the conditional counting
argument concerns the isolated endpoint. A [folded opening](log-opening.md)
and its consumer must account for their **joint** observations, including
any shared commitments or masks.

The theorem conditions on registration. A comparison of the entire service
must also handle public pins and other registration artifacts. Randomized
authorized outputs would require a joint reply law or an appropriate public
conditioning argument. This result supplies no efficient simulator or
cryptographic guarantee for the scripts. It also leaves information in the
[authorized outputs](assurance.md) untouched.

Run `cd hfhss/lean && lean Hfhss/RepeatedView.lean`.

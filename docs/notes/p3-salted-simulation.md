# S03 privacy with replay-selected challenges

A conditional **witness indistinguishability** result is available for one
screened S03 release. The public input, program and observation policy
must be the same in both executions. The result compares the distribution
of the *entire* released packet and one undifferentiated abort. It permits
a classical observer to query the commitment oracle adaptively.

The [Lean proof](../../dreggference/lean/Dreggference/Evm/P3Hiding.lean) lifts the existing
[fixed-tape theorem](p3-privacy.md) to a deterministic replay filter.
It also proves equality until an adaptive observer queries a hidden
input. The probabilistic reductions below are on paper. Their assumptions
include ideal randomness, a classical random oracle for leaves and a
pointwise implementation link. An efficient zero-knowledge simulator,
a quantum analysis and verification of that link remain open.

## 1. Replace hidden leaf hashes by labels

Fix the statement, the program key and all randomness external to the
prover. Consider one proof with no communication during generation.
In the first hybrid give each distinct committed position a fresh
independent uniform 512-bit salt and each algebraic mask its specified
independent uniform coins. The same position reuses its salt on reopening.
A position identifies both its tree and its row.

[The wallet](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_native.rs) derives mask
and salt seeds with tags 6 and 7 from one 32-byte entropy input. The
[coset path](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_cosets.rs) additionally
derives per-coset streams with tag 9 from a fresh matrix seed and the
little-endian coset number. The earlier lazy implementation hashes each
row counter under tag 8. Moving any of these seeded implementations to
the independent-coin hybrid requires a joint computational argument
including hidden-seed oracle guesses, generator replacement and fresh
entropy over attempts. The 512-bit ideal salt size does **not** establish
512 bits of security for a 256-bit entropy source.

Assume a random function for leaf inputs, separate from all other
domains used in this experiment. The S03 leaf input is the eight bytes
`DWWP3S03`, byte zero, the actual serialized row and its 64-byte salt.
Row lengths are 128 and 384 bytes. A parent hashes byte one after the
same prefix followed by two 32-byte digests. There is no explicit row
or tree number in the leaf preimage. Count accidental equal salts even
across different trees to sidestep any assumption about row distinctness.
Other domains include the public transcript, program hash, blinding,
ring advice and the surrounding application. Any other access to the
leaf domain must be counted as an oracle query.

Generate one independent uniform 256-bit **label** per position. Build
all internal nodes normally from the labels, using exactly the same
parent function everywhere. This computes complete roots before the
corresponding queries. Build the real pruned frontier from those trees.
Give the observer the released packet and access to a background leaf
oracle overwritten only at the disclosed row/salt inputs with their
labels. For repeated positions use one overwrite. If two different
positions hit the same address, fix any deterministic tie rule for the
hybrid. This exceptional event will be charged separately.

To compare with honest leaf hashing, couple the two executions by
assigning the sampled label at each fresh honest leaf input in order.
Stop if an input was previously assigned. Up to that event this is lazy
sampling, even when a later matrix depends on earlier roots. Honest
reopening of a position just reads the same assignment. After release,
a full oracle programmed at every leaf and the partial oracle differ
only on undisclosed inputs. A generic abort discloses no positions.

A conservative one-run distance for at most Q classical queries, including
prior queries, is

    δ = [N(N−1)/2 + N Q] / 2^512.

The first term bounds salt coincidences. For prior queries compare every
query suffix with each future independent salt. For later queries consider
only the partially programmed game. The undisclosed salts have never
been used there. The schedule and publication decision depend on labels
and algebra, independently of those salts. Condition on everything the
observer uses in that game, including public salts and the query strategy's
coins. Each hidden salt still matches any specified 64-byte suffix with
probability 2^−512. Union bound over positions and queries. Apply this
argument *without conditioning on no salt collisions*. Collisions are
already charged. The same proof works for an adaptive split of the
query budget by looking at queries in the ideal game before any hit.
Lean's `untilHit` gives the deterministic post-release step.

| Rate | Three heights in bits | Total positions N | Queries released before deduplication |
|---:|---|---:|---:|
| 5 | 18, 16, 15 | 360,448 | 43 + 31 + 22 |
| 8 | 21, 19, 18 | 2,883,584 | 27 + 22 + 17 |

These are the heights and counts in
[the replay code](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_native_hiding.rs).
The bound needs no conditional entropy from the *row contents* of an
unopened position. It holds even if all those rows are known. The
`BadRoot` and `RepeatedScale` checks on the extra high-coordinate
direction are therefore unnecessary **for this particular ideal
Merkle hiding step**. Retain them in the actual wallet pending a complete
argument for the profile and the other uses of that direction.

## 2. Lift algebraic privacy through the real order of replay

In the label game fix the labels, salts, parent function, background
oracle and public challenge function. Preassign arrays for all three
trees even when the prover stops early. Roots and authentication paths
are now functions of the labels and indices. They do not need the
unobserved witness rows. This allows the following deterministic argument.

Let T list each admissible **complete** tape exactly once. Include gate
points, all outer challenges, bit and WHIR challenges, query positions
and any additional state needed to replay the protocol. Only include
tapes with the fixed-tape algebraic hypotheses. In particular this
requires the full right inverses and gate bijection described in
[P3Privacy](../../dreggference/lean/Dreggference/Evm/P3Privacy.lean).
For a candidate tape t, compute the fixed-tape measured view. The shared
function `release t` must be able to do all of the following from that
view and the fixed external data.

1. Derive the exact transmitted gate and wiring messages, final pair,
   reading, tensor, WHIR messages and opened rows. This is the algebraic
   coverage obligation in [the measurement argument](p3-native-hiding.md).
2. Rebuild all three roots and pruned paths from the fixed labels, insert
   the disclosed salts, and derive the folded ring advice from public data.
3. Recompute the transcript and reject any mismatch with t. Apply every
   remaining publication check. Return the packet and the observer's
   partial-oracle interface on success, otherwise return no entry.

The implementation obligation `Implements` is pointwise in prover coins.
For a given coin vector the list of surviving entries across T must be
the singleton actual hybrid output, or empty exactly on refusal. It is
enough to prove chronological replay, that each passing packet satisfies
the map hypotheses, and that the view determines every step above.
A deterministic forward transcript gives uniqueness by induction at the
first different challenge. This does not require an assumption that
random-oracle *outputs* are collision free.

For each tape the old permutation theorem applies before filtering. A
common filter preserves multiplicities. Concatenate these filtered lists
over tapes, then regroup by coins. The Lean theorem `released` equates
the successful output multiset of one linked source with that of a
sampler reading the public fibers only. `screened` follows for any two
sources satisfying the pointwise links. The difference from the common
coin count gives exactly equal *total* abort mass. This proof never
declares a hash-selected tape independent of the view. It compares the
mass of its consistency event together with the data in that event.

Consequently, for two witnesses on the same public input the classical
distinguishing gap is bounded by **2δ plus the two seed-replacement
costs**, conditional on the links. Add the two probabilities of any
published tapes outside the hypotheses if the screen fails to imply
them. A rate-5 wallet built without the rank screen needs such an
argument. The bound is unconditional over successes and the generic
abort. Conditioning on successful release can amplify error when success
is rare. Revealing timing, retry counts across dependent attempts,
distinct failure diagnostics or witness-dependent oracle access patterns
requires further modeling. In particular the current browser distinguishes
rank refusal from generic generation failure. A local error visible to
the observer needs separate accounting.

## 3. Bounded fresh attempts

The additional Lean theorem `retries` takes the one-attempt result and
forms the ordered product of k independent draws. It compares the
multiplicities of any deterministic observation of that ordered list,
including the first successful packet and its attempt number. Pre-sampling
all k draws supplies the right multiplicity for an early success even
when the wallet never asks for the remaining randomness. The theorem
permutes the population of whole histories, preserving order inside each
history. It covers a common fixed public input and the same one-attempt
law conditional on any fixed shared public context. An implementation
must establish this product law, or account for dependence separately.

The local batch harness permits up to three draws per spend, stopping
immediately on success or a non-rank error. The model covers observable
retry counts when all refusals in the experiment have the same meaning.
Timing, a distinction between fatal and retryable errors, joint seed
expansion, and conditioning on shared oracles remain obligations for the
actual wallet. A per-attempt computational error must also be charged
across attempts.

## 4. What the result buys

The permutation argument compares witnesses directly. Enumerating all
consistent tapes would be prohibitively expensive. In particular the
last-pair reconstruction
uses the last wiring challenge, which itself depends on that pair.
The proof above avoids this circularity for distribution comparisons.
An efficient witness-free generator still needs a chronological sampler
or a justified programmable-oracle construction. This also leaves open
the connection between each concrete hashed packet and the abstract
view, any guarantees about network metadata, and multi-session reuse.

## Check the Lean result

The theorems are part of the dreggference library. Run from
`dreggference/lean` with warm dependencies. `released`, `screened` and
`retries` use propext, Classical.choice and Quot.sound. `untilHit` uses
no axioms.

```sh
lake env lean -M 12000 Dreggference/Evm/P3Hiding.lean
```

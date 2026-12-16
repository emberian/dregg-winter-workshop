# Which exact rows do we reveal?

[Executable control](../../scripts/epoch27/private_winner.py) · [Byte-wide readout](cox-decision.md) · [Group energies](head-certificate.md)

The most useful mutation here is to remove the winning threshold from the *request* entirely. A verifier that knows authenticated upper bounds can select a fixed number of candidates in parallel, then either certify an exact answer or abstain. An additional masked retrieval control hides candidate indices from a separate row store.

## Leakage in the published fixtures

Consider an observer who knows the three possible prompts and has a dictionary of deterministic refinement counts. Every [portable trajectory](epoch27-teacher-exact.json) starts with token ID 271. The first-draw [group counts](epoch27-head-certificate.json) at group size 32 are 3,633 for coffee, 2,639 for garden and 6,561 for ice. That single length identifies the prompt in this dictionary. At group size 16 the counts are 238, 169, 716. Even the [direct eight-bit bound](epoch27-refine.json) has second-draw counts 3, 2 and 1. Coffee and garden share both initial token IDs. On 61 of the 72 direct draws the candidate set is a singleton, so returning that row by ID identifies the exact winner outright.

These counts are an access-pattern diagnostic computed with known winner thresholds. The experiments use local weights. No actual network observation, representative prompt frequencies or general identification rate is claimed.

A sharper synthetic example fixes even the coarse input. Use unit scales, inputs (511,0) and (511,1) and rows (1,90) and (1,2). Both give h=(127,0), identical coarse logits, the same group energies and the same exact winner at ID 0. Its scores are 511 and 601. Row 1 has upper bound 517 in both cases. Requesting it only when that bound could win exposes the low bit through counts 2 and 1. Padding the length but identifying a known dummy row would still expose the branch.

## One-round exact certificate

Write each score as an ordered pair (value, −ID), including the upper bounds. Assume authenticated inputs, scales, weights, upper bounds and the same monotone finite score conversion as [the original proof](cox-decision.md). Use a fixed public K.

1. Sort by decreasing upper bound. Request exactly the first K rows without seeing any exact score. A top-(K+1) selection would suffice.
2. Evaluate their exact scores and select the best. Return it only when no omitted upper bound beats it. Otherwise report unresolved internally.

If the test succeeds, the candidate beats every omitted row. Let w be the actual winner and let J consist of w plus every other row whose upper pair beats w's exact pair. Every member of J precedes every nonmember in upper order, including w because its own upper bound is at least its score. Consequently the test succeeds **iff |J| ≤ K**. The earlier count with the true winning threshold therefore predicts coverage without granting this algorithm access to that threshold.

For the direct eight-bit bound, the published counts give |J| ≤ 3 on all 72 decisions. K=3 uses 216 exact dots in place of the adaptive 84. This is derived coverage from those trajectories. The three-dot rule has no general guarantee of resolving all inputs. The control includes an example where all top three bounds are loose and the true winner is fourth. Returning the best of three without the omission check fails. In 256 small randomized cases the exact test certified 129 and left 127 unresolved, agreeing with the criterion in every case.

**If the provider already knows h, weights, and all data needed for the upper order**, it can compute those K IDs itself. The refinement request is then determined by that transcript and reveals no further information about the omitted low bits. Three ordinary open row responses cost 17,100 bytes assuming 5,120 signed coefficients, a four-byte scale and 18 SHA-256 siblings per row. This excludes coarse responses and all setup. The original coarse input may itself reveal most of the hidden row.

## When the row store should not see the IDs

The script also tests a private open-weight retrieval variant. Group M successive rows, append their common Merkle authentication path and call the resulting fixed-width records D. Assume a pinned root, layout, real vocabulary size and canonical padding. For each slot independently choose a uniform selector bit vector R with one bit per bucket. In trusted local preprocessing, store R and the XOR of all records selected by R. To read bucket j, send R XOR eⱼ to one untrusted store. It XORs the selected records. Removing the saved correction recovers Dⱼ. Verify the path with the bucket ID before using any rows.

Every selector is uniformly distributed for every requested bucket. Independent pads hide repeated indices as well. These claims concern the request bytes conditional on the prior transcript. Masks must be fresh, independent of the requests and unknown to the store. The program tests the full selector distribution on a small database, rejects reuse and detects a modified answer. Reusing a pad lets an observer recover the XOR of the two indices' indicator vectors. The arithmetic is a one-use, preprocessed private linear read with an expensive local setup.

For N = 248,320, K = 3, M = 3 there are 82,774 buckets. Each selector takes 10,347 bytes. A record takes 15,916 bytes, including 17 digests. Total **31,041 bytes sent, 47,748 bytes received** per refinement round, on top of any dense coarse transcript. Packed one-time stock costs another 78,789 bytes a round. M=3 minimizes this byte model among M=1…16. A full pass over the bucket records is 1,317,430,984 bytes even if all three XORs are fused. Computing the corrections locally requires the public weights or trusted equivalent work in advance. This is a trade of preparation and bandwidth for index privacy. It supplies no closed-weight privacy. A client learns the entire fetched bucket.

Neither scheme hides a visible retry, early stop or changed future traffic. The full K requests must go out irrespective of earlier replies. Invalid replies require rejection. To hide whether the budget was exhausted, spend a fixed external schedule and resolve any overflow locally or retain a private unresolved result. Observable aborts from malformed answers can themselves reveal information. The experiment does not enforce constant-time behavior or implement a transport.

## Energies are observations too

The weighted integrity checks of the group method do not conceal their inputs. In a synthetic group containing w and −w, with the global mean zero, the energy is 2(w·h)². Given chosen hidden rows, hold x₀=511 and h₀=127 fixed. The energy at the anchor determines |127w₀|. For a nonzero anchor, queries hᵢ=±1 differ by 8(127w₀)wᵢ. The test recovers a seven-coordinate hidden row up to sign from thirteen such observations. In the other direction, with paired known groups ±(e₀+eᵢ) and ±(e₀−eᵢ), subtracting their energies and dividing by 8h₀ recovers the high coordinate hᵢ. Padding groups with zeros preserves these examples. These constructed weights and chosen hidden inputs establish a leakage mechanism. They do not demonstrate extraction of the released model from natural prompts.

Run `python3 -B scripts/epoch27/private_winner.py`. The program uses standard Python, public summary JSON and synthetic rows only.

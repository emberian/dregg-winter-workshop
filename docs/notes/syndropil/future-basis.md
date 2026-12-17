# Can the buyer ask for tomorrow’s projection today?

**Yes, if the directions are known today.** The coefficients that mix them can depend on earlier private nonlinear results. In one exact 64-layer control the buyer sends 191 masked rows in one batch, then reconstructs all 4,096 projected rows. In the recorded 64-position Bonsai trajectory, even picking the best input basis *after* seeing the entire trajectory saves at most **0.08621%** of dense worker multiply-adds. At 255 of the 256 matrices each next input lies outside the span of every previous input in that window.

[Reproduce with Python and NumPy](../../../scripts/epoch27/syndropil/future_basis.py) · [Semisymbolic solver](semisymbolic.md) · [Measured integer ranks](../trajectory-precision.md)

## The object to ask for

Let W be a public k × n projection over a field. At request time the buyer knows a set of possible future rows x. A single batch supplies BW for privately chosen directions B. When x becomes known, the buyer writes x = cB and uses c(BW). This preserves exact field products even when c is a discontinuous function of every previous reply. The buyer can defer normalization, sampling and recurrent updates **if** it can generate the needed directions before learning their results.

Here are two different dimensions.

* **A single future with several possible values.** Let U span the union of allowed input rows. If the buyer already holds products for a row space V, it needs exactly dim(U+V) − dim V additional direction products. Extend a basis of V to cover U. Conversely each requested row increases dimension by at most one. Several alternatives for one position can require many rows, although exactly one alternative occurs.
* **An observed block.** Stack the actual inputs in X. Its row rank is a lower bound on the dimension of any advance cover of that block. It is achievable in hindsight by taking pivot rows. A rank calculation does not tell the buyer which directions to choose early.

This counts exact **input** factorizations with linear reconstruction, one public matrix at a time. A sufficient basis for reconstructing outputs only can be smaller by working modulo the left kernel of W, if the buyer can exploit it. The measured ranks below concern inputs. These arguments do not bound arbitrary encrypted protocols, nonlinear response codes, local recomputation or winner-only tests.

The [earlier compiler](../cox-ports.md) compresses dependencies **across depth** among arbitrary gate writes. Here the question is whether **positions or alternatives at one matrix** share directions. The [finite closure experiment](nonlinear-closure.md) asks whether special functions collapse to a few powers on the whole field. This test needs closure only on the allowed future set. A one-dimensional unknown state can still have a large linear span of future activations.

## A one-round exact control

Use 64 independent positions, width 64, 64 public dense ternary matrices and the field of order 65,521. The buyer knows private vectors aᵢ,bᵢ before the request. For each position start with a private scalar z and project b₀ + z a₀. After a projection, center its 64 residues, sum the positive entries modulo the prime and use that as the next z. Every subsequent projection takes the coordinatewise square

    xᵢ = (bᵢ + z aᵢ)² = bᵢ² + z (2aᵢ bᵢ) + z² aᵢ².

Thus the provider can evaluate two directions for the first matrix and three for each remaining matrix immediately. The client computes the 64 dependent steps on the returned rows in order. Last-layer decisions are first argmax on canonical residues. This is a finite-field arithmetic control, with no language model or training claim.

For each direction matrix B the buyer prepares a fresh uniform pad A and its product AW locally. It sends B+A. Before subtracting AW it checks the returned R against nine independent private uniform probe columns H via RH = (B+A)(WH), including canonical shapes and field ranges. This uses public weights with no dealer. Pin each W, orientation, field, row count and matrix index when preparing. Bind a fixed single-use request and response schedule. The worker and its operator see the public weights, fixed sizes and uniform uploads. The buyer learns all products and keeps the nonlinear decisions local. There is no acceptance feedback before binding all replies. In the ideal field model a fixed wrong reply independent of the probes passes with probability at most 65,521⁻⁹ < 2⁻¹²⁸. Fresh pads and protected probes matter. The [lifetime caveats](probe-lifetime.md) apply. The script tests seeded arithmetic in one process. It supplies no transport or durable slot management.

Every one of 262,144 intermediate output coordinates matched direct execution. Three unit edits and three noncanonical edits were rejected. Dropping the quadratic direction locally at layer 32 after verification changed 62 of 64 terminal IDs. The check authenticates the returned products to a trusted buyer. It cannot check the buyer's own decoder or supply a public proof.

| Path | Dense projection multiply-adds | Buyer reconstruction multiply-adds | Online body |
|---|---:|---:|---:|
| Direct 64 rows per layer, local | 16,777,216 | 0 | 0 |
| Same factorization, local | 782,336 | 782,336 | 0 |
| Masked basis, one provider | 782,336 at worker | 782,336 | 48,896 B |

The split also costs **782,336 buyer multiply-adds** to prepare one-use pad products, 2,359,296 to prepare probe images and 220,032 to check the replies. Each preparation and online application needs one traversal of its weight matrices if batched, with both setup products potentially fused. Keeping pads and products costs 48,896 packed bytes, probes and images 147,456 bytes and each full request or response body 24,448 bytes. A single 64 × 64 reconstructed layer takes 8,192 bytes at two bytes per field value. The test retains complete traces in wider arrays for comparisons. No continuation state is required for these isolated outputs. No transferable proof bytes or timing measurements are included. The same algebra speeds local evaluation and avoids every mask, so the one-round split alone gives no reason to outsource if local weights and cycles are available.

### One scalar, sixty-four directions

Keep the same first inputs and matrices, but feed the full coordinatewise squared result to the next matrix. As functions of the initial z, layer i inputs have degree at most 2ⁱ, numbering from zero. Evaluations lie in the span of at most 1 + 2ⁱ coefficient rows. Across 64 distinct scalar choices the measured input ranks were **2, 3, 5, 9, 17, 33, 64** and then 64 to the end. Even choosing the directions in hindsight takes 3,781 rows. For one final position with a menu of 1, 4, 16 or 64 possible initial scalars, the measured minimum cover takes exactly that many rows. The other wiring's three final directions leave 1, 4, 16 or 61 additional directions to obtain. A small number of unknown scalar values is an unreliable pricing unit.

## What the actual 27B trajectory rules out

The [recorded experiment](../../../scripts/epoch27/trajectory_precision.rs) measured E = X(W−W′) in M31 before floating rescaling, with X the **original** signed ten-bit rows and W′ a scale-bit perturbation. Since rank E ≤ rank X, the [CSV](../trajectory-precision.csv) certifies 64 independent input rows at 255 matrices under those measurements. Matrix zero had rank at least 48 and at most 48 because there were 48 distinct input IDs with identical first inputs on repeats. This uses the last prompt position and 63 feedback positions from the [pinned replay](../trajectory-replay.json). It excludes the first six prefill positions and the head. No model rerun or access to raw activations was required.

For any subset of the window, independent rows remain independent. Even after caching the first 63 products per matrix, the last position requires a new direction at every matrix except the first, where its ID repeats. This is conditional on the specified cache. Additional material from elsewhere can change the bound.

### Give the buyer a free predictor

Let F have one row per position with h independent features, and allow the buyer a free prediction FC and its projected value FCW. For *any* C,

    rank(X − FC) ≥ rank([F X]) − rank(F).

Project columns onto the quotient by the columns of F. The prediction vanishes there. Equality is achievable in hindsight by projecting X onto a complement and giving C the remaining part. At a full-row-rank matrix the right side is exactly 64−h. Even arbitrary vectors assigned **per token ID** leave at least 16 residual directions at each of 255 matrices. Within each ID class, subtract one representative from all the others. These 16 differences are independent since the original 64 rows are independent. Giving each ID its representative achieves the bound for this trace, but generally requires knowing the future. In the synthetic control with 48 classes a zero predictor left rank 64 and hindsight representatives left rank 16.

| Masked products needed on the observed 64 rows | Direction rows | Dense worker multiply-adds | Upload + return body |
|---|---:|---:|---:|
| Direct | 16,384 | 1,556,925,644,800 | 1,551,892,480 B |
| Best input basis in hindsight | 16,368 | 1,555,583,467,520 | 1,550,516,224 B |
| With one free constant row per matrix, lower bound | 16,112 | 1,531,256,504,320 | 1,526,267,904 B |
| With eight free features, lower bound | 14,320 | 1,360,967,761,920 | 1,356,529,664 B |
| With a free per-ID prediction, lower bound | 4,080 | 387,889,233,920 | 386,596,864 B |

The [shape accounting](public-placement.md) charges rkn dense multiply-adds and 4r(k+n) bytes per matrix for r masked rows, excluding headers, setup, unmasking and local reconstruction. Preparing fresh product masks locally adds the same dense count again. One literal per-ID cache of 32-bit predicted projection outputs for all 248,320 IDs at all matrices takes 3,873,188,085,760 bytes. A compressed predictor would need an independent cost and residual-rank measurement. A hit-dependent message count can reveal private repetition, so pad to a public bound. The hindsight workloads do not imply that these ranks, rows or ID classes can safely be selected in advance.

**The next distinguishing measurement** is the rank of actual X−FC for a fixed, independently priced predictor, followed by the rank added to its proposed advance basis by the residual rows. The latter is zero exactly when the proposed directions suffice. For this trace any eight-feature predictor already leaves at least 56 directions per full-rank matrix. To save substantially more products one needs a different source of cheaply available directions, an output quotient, or a more restricted future set.

Run from the repository root.

    python3 -B scripts/epoch27/syndropil/future_basis.py

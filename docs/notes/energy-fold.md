# Checking grouped energies without a private Gram matrix

[Source](../../scripts/epoch27/energy_sumcheck.rs) · [Run record](epoch27-energy-fold.json) · [Readout method](head-certificate.md)

For fixed signed high inputs hᵢ and an authenticated head W, let pᵢⱼ = hᵢ · wⱼ. The verifier can compute the integer center mᵢ = floor(meanⱼ pᵢⱼ) using a single precomputed weight sum. Sort the vocabulary by public column scale and then ID, and partition that order into blocks of 32. The provider reports one energy per input i and group g.

    Eᵢg = Σ_{j in g} (pᵢⱼ − mᵢ)²

There are 7,760 groups of 32, covering all 248,320 entries without a remainder. The verifier rejects noncanonical energies, uses the integer square root to upper bound every p in the group, and recomputes the exact candidate and all possible challengers. The score conversion, tie rule and preconditions are those of the [exact signed head](cox-decision.md). The decision step assumes authenticated weights and access to exact contender rows. Energies, the winner, the shape, input ordering and group order must be fixed before the challenges. There is no claim of hiding.

## Quadratic folding

Use p = 2⁶¹ − 1. The integer energy is at most 32 × (2 × 83,230,720)² < p. Zero-fill a 128 × 262,144 rectangle, padding *after* subtracting the mean on real columns. No negative copies of the mean appear in the padding.

Choose independent field elements for each of seven position bits and thirteen group bits. Let aᵢ and b_g be the products of coins corresponding to their set bits. After receiving all E, reveal the 20 coins. Set the initial scalar to Σ aᵢ² b_g² Eᵢg. The prover forms a vector v with entries aᵢ b_g (pᵢⱼ − mᵢ). The scalar should equal its squared norm in the field.

At each of 25 rounds split v into even and odd entries u and w. Before the verifier reveals r, send just two field elements c = ⟨u,w⟩ and d = ⟨w,w⟩. No division is needed. Replace the claimed scalar S and vector by

    S′ = S + 2rc + (r²−1)d
    v′ = u + rw.

Three lanes run in parallel. The verifier waits for *all six* words before sending any of that round's three challenges. A separate child uses ordinary ordered pipes. Process separation exercises the message order. It does not harden the host against a malicious local process.

## Where preprocessing went

Let Rⱼ and Tᵢ be tensor products of the eighteen column and seven row folding coins. Before the request, a trusted verifier can compute

    vW = Σⱼ Rⱼ b_group(j) wⱼ
    v1 = Σⱼ Rⱼ b_group(j).

The final comparison is with the square of Σᵢ aᵢTᵢ (hᵢ · vW − mᵢ v1). Only the 5,120-word image, one sum and 45 coins are needed per lane after preparation. The verifier must keep the image, sum and all unreleased coins secret. In particular the time to prepare one projection of W is paid **per batch**. Reusing disclosed points for a later proof invalidates the argument. A retained authenticated matrix or an equivalent trustworthy preprocessing service is still necessary. Checking the readout also requires row scales, correction bounds, the sum used for the center, plus the exact rows.

## Conditional soundness

For a false fixed E, compression gives a nonzero polynomial in the twenty initial coins. The squared monomials for different positions and groups are distinct. Total degree at most 40 bounds the initial collision probability by 40/p. A false scalar claim before a round can become true only if a nonzero quadratic vanishes at the fresh r. Indeed the two adjustable terms are 2r and r²−1, whose span contains no nonzero constant. This bounds the probability by 2/p even for adaptively chosen coefficients fixed before r. The union bound gives 90/p for one lane.

For three independent lanes in lockstep one must justify multiplication even when the prover couples its messages. Condition on the entire history up to the next simultaneous challenge vector. For each still-false lane its possible repair set depends only on its own fresh coin once the messages are fixed. For fixed choices of each lane's **first** repair round, bound the probability by multiplying the corresponding factors in chronological order, using independence for simultaneous repairs. The same reasoning applies to the initial tensor challenges. Sum over all choices of first repair for each lane. The bound is (90/p)³ < 2⁻¹⁶³ for a single attempt under those conditions. The subsequent [EnergyGame theorem](energy-game.md) formalizes the adaptive first-repair argument as 20 tensor specializations and 25 scalar rounds. Its sharper algebraic bound is (1−(1−2/p)^45)^3. This is distinct from the Lean theorem for five M31 probes. It excludes broken randomness, selective retries, adaptive statement changes, failure of authenticated setup, and side channels.

The honest ordered run checked all 72 decisions. A second process moved an entire group's energy without changing the total, then used the true score vector to attempt the proof. The terminal verifier rejected it. This tests one tampering pattern. It does not establish a probability experimentally. The unit control shows how a premature final challenge permits choosing the last coefficient to satisfy an arbitrary final scalar.

## Cost and reproduction

One four-core Linux run used 123,984 bytes of private folding material and 1.857 s of preparation. It moved 4,469,760 bytes of energies for 72 draws, 1,200 bytes of coefficients and 1,080 bytes of challenges. Energy formation took 43.0 ms, prover folding 806.9 ms, and verifier field arithmetic 5.2 ms. Total pipe time of 900.2 ms includes those steps and loading the child fixture. Selection took an additional 329.9 ms and used 84,509 exact row dots, median 375 per draw, maximum 6,972. Dense score generation happened separately. No network timing or claim of low latency per generated token follows. At 20 ms per round trip, the 25 sequential rounds alone add roughly half a second. The provider also stores three padded vectors of 256 MiB each in this prototype.

Build [head_certificate.rs](../../scripts/epoch27/head_certificate.rs) beside energy_sumcheck.rs following [the Gram experiment](head-certificate.md). Use Linux with AVX512 VNNI and the same freshly generated private capture. From a new private job directory with capture present, run:

```sh
umask 077
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=4
swarm-build taskset -c 0-3 ./head_certificate "$model" export < capture
swarm-build taskset -c 0-3 ./head_certificate "$model" fold < capture
# This additional control must exit with "energy proof rejected".
swarm-build taskset -c 0-3 ./head_certificate "$model" tamper < capture
```

The export writes five private binary inputs with exclusive creation. The verifier reads the trusted capture from stdin and passes no coarse scores to its own terminal check. The test child reads the precomputed scores, public permutation and centers. The shared test directory and standalone timing driver are for local differential tests.

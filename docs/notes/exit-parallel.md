# One wallet, two notes and the search for a 2M solo exit

The last [funded one-note exit](p3-exit.md) cost 7,807,428 gas. The
[sign protocol](exit-signs.md) and the experiments below are research.
There is no 2M solo receipt. Two experiments put numbers on different
ways of getting closer.

## Share the commitment before making the proof

I built two traces for the same synthetic owner at positions 5 and 4
under the same root, with amounts 739 and 1 wei. Their salts, nullifiers
and destinations differ. The host checked both sets of equations against
38 independent loopback Keccak results. No funds moved.

Each logical table has 2²⁰ signs. Place one above the other, then pack
adjacent pairs of signs. The physical table has 2²⁰ base elements. For
two logical multilinear extensions A and B the combined extension at
(v,t) equals A(v) + t(B(v)−A(v)). The host evaluates both sides
independently and checks that the two readings differ in this fixture.
The instance bit costs one extra quartic round in the decoding proof.

The [Rust reduction](../../dsig-v2/crates/dsig-whir/examples/support/sign_pairs.rs)
and [Lean adapter](../../dreggference/lean/Dreggference/Evm/ExitSignPair.lean)
use different transcript labels for one and two traces. The adapter
replays all the decoding challenges and compares the point and final
value to a single hiding WHIR opening. For the comparison I used the
same initial domain size 2²⁶, same Johnson106 tier, 22 grinding bits,
one transaction, no deployment charge, synthetic deterministic coins.
The packed tables have different rates.

| Local Osaka measurement | One trace | Two traces together |
|---|---:|---:|
| WHIR alone | 3,456,524 | 3,896,923 |
| With decoding | 3,763,091 | 4,221,506 |
| With decoding per trace | 3,763,091 | 2,110,753 |
| Calldata bytes with decoding | 67,684 | 75,228 |
| Intrinsic gas | 1,098,436 | 1,218,408 |
| Calldata floor | 2,714,590 | 3,014,520 |
| General WHIR field products | 813 | 888 |

Adding the second trace cost 458,415 gas. That is 43.9% less per
trace than two separate executions at the matched geometry. The joint
native commitment and proof took 16.52 seconds on one run. The
75,228 bytes alone require 20 packets at 3,700 then 3,800 payload
bytes in the v1 meter. No CU claim follows.

This only checks the shared reading. The 5 changed opening calls, 11
changed adapter calls and a splice between different proofs were refused.
An inconsistent column in **the second trace** failed the host relation
check. Reproving over that changed commitment still passed the opening
and decoding checks. The missing outer proof must bind the ordered
statements, masks, shared root and two copies of the gate relation.
It must enforce each instance separately before algebraic combination.
Simply testing an interpolated witness in a nonlinear gate is incorrect.
The vault must check both nullifiers and execute the actual effects.
The decoding messages are currently unmasked. The schedule name implies
no end-to-end privacy or Everyday80 security result.

A 3M-per-note target leaves 1,778,494 total for all remaining work in
this sample. A 2M-per-note target is already exceeded by 221,506 gas.
The extra note was already in this wallet. It did not require a second
owner, operator or waiting time. A completely independent solo branch
must remain available.

## Who can share?

* **One prover with both witnesses.** The arithmetic above applies.
  It could also support two operations by the same Lair under separate
  authorizations. The app should never describe the average as the
  cost to a person who holds one note.
* **Independent wallets, already offline.** In the [funded 16-wallet
  experiment](p3-joint.md), the relay used only finished proofs to share
  the wiring evaluation. The individual commitments still had to open.
  Randomly interpolating two already completed transcripts cannot create
  the shared commitment above. An offline route needs an additional
  proof of verification or an aggregation-ready protocol at issuance.
* **Independent owners willing to cooperate.** [Code-based Scalable
  Collaborative SNARKs](https://eprint.iacr.org/2026/729), introduction
  and §1.1, explicitly treat witness privacy and collaborative encoding.
  The authors analyze honest-but-curious corruption and discuss a
  malicious compiler. This needs participants or secret-sharing servers,
  a threshold, and an account of aborts. [Distributed GKR, Appendix C](https://eprint.iacr.org/2024/143)
  is another useful design reference. Neither paper supplies our EVM
  price. A failed attempt must leave solo exit enabled and require
  fresh proof randomness for the retry.

## A shorter solo proof to investigate

[SmallWood+, §6.2 table 1](https://eprint.iacr.org/2026/2880) gives
37.9 KB and 41.3 KB estimates for 20 Keccak permutations, using two
different compilers. Compiler 1 splits the 24 rounds into four groups.
Its constrained-input/output example differs from our 19 linked
hashes. We need variable child selection, hidden index reconstruction,
owner and nullifier wiring, full destination binding and payment.
The paper reports a Sage proof of concept and no optimized timing.
[LiftWHIR](https://eprint.iacr.org/2026/1561) instead explicitly trades
some proof size and verifier time for faster proving.

For an illustrative 37,900 all-nonzero bytes, [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623)
gives 1,537,000 floor gas. The ordinary intrinsic is 627,400. Deducting
the previous 87,384 vault residual from a 2M budget leaves **1,285,216**
gas for the entire verifier. The floor and ordinary intrinsic are
alternative branches of the gas rule. Actual byte counts will differ.
At 45,000 nonzero bytes the verifier allowance is 1,171,616. The
all-nonzero limit is 49,475 bytes. The earlier 62,164-byte sign model
would have to shed 12,689 nonzero-equivalent bytes and still cut execution.

### Test one expensive matrix first

The [screen](../../dreggference/scripts/exit_smallwood.py) uses the
paper's degree-enforcing commitment (Fig. 4), LCS equation (5) and
section 4 size formulas. This deliberately models only a subset of
the work. Take 19 × (1,344 input bits + 3 × 1,600 checkpoint bits),
packed 16 per element. This gives 7,296 field elements in an analogous
CICO workload. It excludes the trace masks and application constraints.
Use 2,048 leaves, a 128-bit target for the two combinatorial terms
and an illustrative degree-eight extension of GF(2¹⁶). This is our
parameter example, not a reproduction of the paper's optimized run.

At packing width 36, the smallest draw count passing the binomial
test is 28. The degree test uses 34 outputs and the evaluation has
219 input rows including the mask lanes. Directly computing Γ P(E)
takes 34 × 219 × 28 = **208,488** base-field products. At the 37,900
byte budget that leaves 6.16 gas per product even if everything else
were free. This rules out paying one 8-gas MULMOD per product in that
layout. It is no lower bound on a different algorithm.

### Candidate change to the challenge distribution

Replace the dense matrix by a random Hankel matrix H[i,j] = h[i+j]
(Toeplitz with columns reversed). This is a new protocol proposal.
In the particular degree-test argument around Appendix D, for fixed
nonzero u chosen before the challenge one needs H u uniform. Let j
be the first nonzero coordinate of u. The submatrix of the map from
the seed to H u on seed coordinates j through j+h−1 is triangular
with u[j] on its diagonal for h output rows. Thus the map is onto
and each output has the same number of seeds. This proves that one
probability calculation over the interactive challenge. It does not
establish the full compiler, simulation, domain separation, entropy
expansion or Fiat–Shamir security under the changed distribution.

The challenge now needs 252 field words instead of 7,446. For a
square block [A B; B C] and split vector (x,y), compute B(x+y)
once, then XOR (A+B)x for the first output and (C+B)y for the
second. Recurse on squares, peeling rectangular portions. The host
checked **66,360** products against direct multiplication by the
same structured matrix on all 28 columns. That would leave 19.37
gas per product before XORs, loads, conversion, interpolation,
Merkle checks, transcript and all other work. No gas result is
claimed for this proposal. A decisive next experiment would meter
the matrix together with reconstruction of R from the opened and
completion evaluations. Measure both gas and SBF CU before adopting
a new proof format.

## Reproduce

Use a fresh scoped build of the [example](../../dsig-v2/crates/dsig-whir/examples/whir_capacity.rs)
as in [the sign experiment](exit-signs.md). The measured run used
rustc on the warm Cargo test dependency fingerprint. EXIT_REQUEST
may name the fixed single-note request at slot 5.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1
cargo build --locked --offline --profile test -j2 -p dsig-whir --example whir_capacity
python3 -B dreggference/scripts/exit_signs.py --two-notes --extra 6 --control
python3 -B dreggference/scripts/exit_smallwood.py
```

The second program tests uniform output counts exhaustively over
binary inputs up to four rows and four columns. It compares direct
and recursive products over GF(2¹⁶) at five illustrative widths.
Both reviews highlighted the distinction between witnesses held
together and finished public proofs. The measured floor and total
execution were checked separately from reviewer estimates.

# What can a successor prove after the old witness disappears?

The best first target for an independent relay is the **public polynomial part** of a verifier. It can already be evaluated at arbitrary field points using only a registered circuit and public proof bytes. It need not carry the original witness into the next session. A fresh relay can combine the resulting pending claims and leave one evaluation to a final verifier.

I tested that particular operation on the existing browser JoinSplit verifier. The new [host control](../../dreggference/scripts/row_public_fold.py) reduces all 23 public map answers to a *single scalar relation closed under the next merge*. A fresh process took two serialized pending claims, with no browser fixture arguments, and produced a third. The root equation agreed on both a chain and a balanced tree. This is an algebra experiment. The accepted payment path, proof profiles and custody rules remain unchanged.

## One extra coordinate makes the relation reusable

The [earlier Osaka check](row-accumulation.md) projects the errors of two sets of public answers onto powers of one random challenge and checks a single line. An independently prepared second pair could use a different projection. A successor needs a way to combine those two projections.

Let F have the 23 public outputs from the [ordinary compiler](../../dreggference/scripts/row_program.py). In the original wire order, the compiler's total degree upper bounds are

    30 20 45 23 7 | 16 23 23 23 23 23 23 | 13 15 15 15 15 15 | 37 20 | 28 28 28

Select a fixed permutation π in decreasing order of degree, with original index as the tie break. Keep the original wire order for the child's equations. Add a coordinate b and define

    H(x,b) = Σⱼ bʲ F_{π(j)}(x),   j = 0,...,22.
    Pending claim (x,b,s) asks whether H(x,b) = s.

The highest-degree result gets exponent zero. Every term has degree at most maxⱼ(deg F_{π(j)} + j) = 45. This is the minimum possible upper bound under this style of ordering because F already has a degree-45 output. Swapping an inverted degree pair can only decrease the larger bound. In original index order the degree bound would be 55, from output 18. Another valid approach carries a full 23-element projection vector as extra variables, at degree at most 46. Sorting gives us a one-coordinate carry without increasing the maximum degree of F.

### Leaf

Replay the child according to its own profile. Derive x from the checked transcript and public statement. Bind the registered map, child identity, x and all 23 proposed answers y before sampling b. Produce s = Σⱼ bʲ y_{π(j)}. The rest of the child verifier must actually use these exact y values. The public claim is a promise to validate them later.

### Merge

Given two ordered claims A and B, let L(T) interpolate their x and b coordinates, and S(T) interpolate their s values. In characteristic two use a + T(a + b) for the line between a and b. A relay computes

    Q(T) = (H(L(T)) + S(T)) / (T(T+1)).

For valid children the division is exact. Q has degree at most 43. Bind both complete claims, their histories and the 44 canonical coefficients of Q before sampling t. The verifier constructs the new claim directly

    (x', b') = L(t)
    s' = S(t) + t(t+1)Q(t).

The next relay gets the *same kind* of claim. The final verifier computes H once from the public circuit and checks equality to s. The intermediate b' generally depends on both child projections. It never needs to be a fresh leaf challenge or a native transcript value.

For a false fixed leaf answer the error polynomial in b has at most 22 roots. At a merge with at least one false child, H(L(T)) + S(T) + T(T+1)Q(T) is nonzero at 0 or 1. It has at most 45 roots. Thus for n leaves and n−1 merges, the interactive calculation gives at most

    (22n + 45(n−1)) / |challenge set|

for a wrong answer to disappear somewhere, conditioning on all previously fixed messages at each draw. This follows by a union bound on local failures. It needs correct leaf derivation and a checked history with the prescribed size. The host transcript uses domain-separated Keccak-256 digests embedded in the GF(2^320) wire field, so its idealized challenge set has size 2^256. The calculation does not cover Fiat-Shamir grinding across candidate trees, quantum queries, adaptive aborts or the native proof's errors. It confers no security-tier upgrade.

## What actually ran

I used two Everyday80 inputs (transfer and withdrawal) and a Standard128 control. They use the same public polynomial graph. The cross-profile test concerns that graph only. In deployment, enforce the selected profile on each child and bind the admissible profile set in the parent. The two same-profile files are independent verifier inputs rather than successive states of one funded ledger.

* All 578 coefficients and the send residual matched the Rust exports on each of the three inputs. A second run of that part of the program substituted exactly the 23 leaf answers, skipped their source subgraph and reproduced the same bank and residual for each child. This experiment imports the exported transcript tape, so this run alone establishes no transcript validity.
* A fourth leaf reused one input purely to exercise topology. The serial and balanced trees gave distinct history hashes. Both terminal equations checked. A production ledger still has to prevent repeated effects.
* A separate process computed a subsequent merge from two public claims and the local evaluator. The caller reproduced the exact resulting bytes by checking the step. Substituting a different parent history gave a different result.
* The test rejected an extra coefficient and an altered coefficient. Changing the first leaf's highest-degree answer and recomputing every later quotient still gave a false root, also when combined with an independently correct pair.

The arithmetic counts below concern just the public maps. They exclude hidden child checks, bank expansion, the final send dot, opening, transport, state and the policies that consume effects. Only the two-, three- and four-leaf controls were executed. Larger rows are analytic counts.

| Leaves | Direct products | Products with one decision | Additional answers and quotients | Relay map evaluations for merges |
|---:|---:|---:|---:|---:|
| 2 | 13,656 | 7,230 | 3,600 B | 46 |
| 4 | 27,312 | 7,946 | 8,960 B | 138 |
| 8 | 54,624 | 9,378 | 19,680 B | 322 |
| 16 | 109,248 | 12,242 | 41,120 B | 690 |
| 64 | 436,992 | 29,426 | 169,760 B | 2,898 |

F takes 6,828 live products. A leaf needs 22 more for the projection. A merge uses 289 products for the live input coordinates, two for b and s, 43 for Horner evaluation and two for the vanishing factor and final scaling. The root needs 6,828 + 22. This gives 358 products per additional leaf in a large tree. The simple prover evaluates the DAG at 46 line points per merge, plus projection and interpolation. Leaf answers have to be generated too. The table counts no intersection between subcomputations. Directly containing and sharing a repeated verifier layer could reduce these costs further, but requires checking the new degree bound and point layout.

Including the other 891 products of the bank and the 571 send products per child changes the eight-input comparison to 66,320 direct versus 21,074 shared. At 64 inputs it is 530,560 versus 122,994. The PCS and scalar still remain. In the earlier two-input [Osaka control](row-accumulation.md), the two independent tails alone took 86,614,820 gas. That experiment used a different, one-shot protocol. These operation counts do not justify a per-payment price.

A high-arity tree has no automatic quotient byte advantage. Interpolating k points uses degree k−1 in each input, giving degree at most 45(k−1) for H. Dividing by the k-point vanishing polynomial leaves 44(k−1) coefficients. Summed over a tree with n leaves this is always 44(n−1), the same as binary. Arity changes peak scratch, parallelism, prior state transport and interpolation work.

The pending public state is 289 field coordinates plus b and s at 40 bytes each, an eight-byte count and a 32-byte history digest, totaling **11,680 bytes**. At a digest-only host, an append carries the previous 11,680 bytes, 920 bytes of new answers and 1,760 bytes of quotient, plus the actual new child verification inputs. The 14,360 bytes alone cost up to 574,400 gas in marginal all-nonzero Osaka calldata floor terms. This is one reason to combine several new leaves before paying to transport the old state again. If an update log carries only the 32-byte digest, a future relay needs availability of the public state or a record sufficient to reconstruct it.

## Ownership, termination and service guarantees

The crucial distinction is between *computing* the next public claim and *trusting* where the old one came from. A self-asserted claim can satisfy the scalar equation while describing unrelated work. The terminal equation alone cannot establish that every requested child was included.

A plausible staged implementation on unmodified Osaka would use three checks.

1. **Pin the ordered work.** Lair chooses exact policy, program, scope, version, authorized leaf statement and release conditions. The host pins a canonical accumulator digest and count against that manifest. Every new child consumes an authenticated predecessor, reconstructs the intended x, and executes all remaining child checks using the proposed y. The step verifies the transition, then publishes enough state for another relay. No provisional claim authorizes a debit.
2. **Authorize only after the final decision.** On a final Anchorcall, evaluate H using the registered public program. Compare to s and verify that the history covers the required manifest and child effects. Split the root evaluation across hash-linked stages if it exceeds the transaction cap. The [staged payment verifier](../../dreggference/scripts/RowStages.sol.in) already has checks for exact continuation and final effect binding. The new polynomial merge itself has no EVM implementation here. A self-contained portable proof instead needs a proof of those state transitions or their full replay. A history digest cannot provide that service on its own.
3. **Consume under current policy.** Recheck live nullifiers and expiry at application. Preserve all-or-nothing consumption for linked trades. Keep an independently provable exit. If a false child contaminates a long prefix, dropping a subtree requires a replayable checkpoint, a disjoint split or a fresh proof from that child. Bound pending segments to limit abandonment cost. Separate escrow recovery through the existing Powercall policy if work can time out.

For disclosure, a relay that already knows every ordinary public packet can recompute these answers and quotient coefficients. They add no private inputs in that model. Publishing the same carry outside the original audience can link proofs, order, timing and program identity. For an inner proof whose transcript is itself hidden, these values can depend on the witness. Keep such values inside the proof or establish a joint simulator before making them visible. A genuinely secret state, such as unspent note openings or an unreleased model, needs its own continuity mechanism.

## What the papers contribute

- [Paslis, Ràfols and Zacharakis, 2026/538](https://eprint.iacr.org/2026/538), §§1.1 and 5.3, separate public holographic checks from witness-dependent PCS work. Their efficient decider combines homomorphic matrix commitments. The direct H evaluation here deliberately charges for the full fixed program. [Accordion, 2026/2160](https://eprint.iacr.org/2026/2160), §4.1, supplies a useful contrast. Its one-shot accumulator changes the relation. Our reusable scalar construction only handles a deterministic public map.
- [Akita setup deferral, 2026/3289](https://eprint.iacr.org/2026/3289), Lemma 2, is the replay test for independent provers. Substituting true deferred values must reproduce the verifier's later queries exactly. Its constant-depth results and classical random oracle are explicit. The workshop's [carried matrix code](../../dsig-v2/crates/dsig-slab/src/carried_public.rs) and [terminal registry](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) already have the right typed split. The present control tests nonlinear straight-line maps where a line restriction stays inexpensive.
- [WARP, 2025/753](https://eprint.iacr.org/2025/753), §1 and Theorem 1, has a linear-time prover and a split accumulator. Both the prover and decider use the long witness component. [Canopy, 2026/2790](https://eprint.iacr.org/2026/2790), §§6 and 8, replaces some paths with claims about a codeword of subtree roots. Its final decider is linear. Table 2 at N = 2^24 with eight fresh inputs reports 18,840 expected verifier hashes versus 21,140 for a rate-1/4 Merkle baseline, excluding the final decision. That ratio and the 5,322 inner permutations in a different payment circuit measure different workloads. Public witness data can sometimes be reconstructed from an archive of child proofs. If that data disappears, a small accumulator instance is insufficient for the next prover.
- [Zheng, Gao and Liu, 2026/289](https://eprint.iacr.org/2026/289), Theorems 1 and 3, separate the compliance predicate from accumulation verification in a zero-knowledge PCD construction. Their constant-depth compiler inherits quantum security only conditionally. Their example requires a hiding, binding homomorphic commitment. [Collaborative IVC, 2026/410](https://eprint.iacr.org/2026/410), §2, keeps shares of the folded witness. [Authenticated outsourced IVMPC, 2026/2721](https://eprint.iacr.org/2026/2721), §5, moves public work to an external prover while committees retain secret shares. These are options for a service with a continuing committee. They solve a different availability problem from letting an unrelated relay resume with public records alone.
- Two December ideas worth separate experiments are [Hotwire, 2026/3226](https://eprint.iacr.org/2026/3226), §§4–5, for one-hot links among unordered tables in binary fields, and [FUSE, 2026/3324](https://eprint.iacr.org/2026/3324), Lemma 7.1, for checking ties between raw and encoded operands during existing proximity queries. Hotwire's pointers could represent the wiring needed to prove the pending-transition log. FUSE requires commitments before the challenge and the right sampling independence. Neither paper establishes soundness of a replacement for our row opening.

### Reproduction

Run from the worktree root. This uses the [existing Rust line evaluator](../../dreggference/scripts/row_pair.rs) compiled in a temporary directory against a warm library. Paths can be replaced with other exports from [joined-row](joined-row.md) and the matching library. No shared build, live network, proof acceptance or wallet signing occurs.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/row_public_fold.py \
  --rlib target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib \
  /tmp/dww-row-transfer /tmp/dww-row-withdraw /tmp/dww-row-standard
```

The December 15 literature pass used the local mirror, paperbin and Kagi through research.py. Saved new primary PDFs and searchable text in paperbin include collaborative IVC (410), IVC without extraction (2219), Hotwire (3226), PCD from multi-folding (2023/1282) and FUSE (3324). The iO-based [IVC without extraction](https://eprint.iacr.org/2026/2219) result and the [Bulletproofs multi-folding instantiation](https://eprint.iacr.org/2023/1282) would change the assumptions of the payment experiment.

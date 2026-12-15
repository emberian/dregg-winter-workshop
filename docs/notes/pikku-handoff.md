# What survives Alice going offline?

[Question H](../foundations/questions-for-gemini.md#6-when-can-we-defer-a-decision-across-independent-provers)
asks Bob to continue after choosing his own transaction. **18,400 B is
unsupported.** The proposed response lives in a different ring, and the
7,630 B figure already buys an entire fold at a particular dimension.

## Count the actual fold

I split the four local EVM fixtures at `PKFK` and checked their lengths
against [the serializer](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs#L1352-L1365).
Standard128 uses degree 256 and 49-bit coefficients. Each packed ring
occupies 1,568 B. The fold contains a 64 B header, six 49 B traces, two
49 B values per round, 544 four-byte projections and two terminal rings.
The envelope adds the fresh commitment and 32 B CRS seed. Two further
32 B inputs identify the verifying key and statement outside the envelope.

| Fixture | Rounds | Rank | Fold B | Fresh commitment B | Envelope B |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bridge tip and both v4 fixtures | 4 | 4 | 6,062 | 6,272 | 12,366 |
| s128_lrp_n28 | 20 | 6 | 7,630 | 9,408 | 17,070 |

The [large generator](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs#L92-L114)
supplies a zero commitment and repeats a 16-ring tile. Its fast path
requires epoch zero. The [bridge generator](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs#L224-L232)
commits 4,096 actual ternary coefficients sampled independently of the bridge
statement. Neither demonstrates the transition relation.

The [ordinary prover](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs#L2719-L2812)
reads the previous integer witness at the new sumcheck point, absorbs the
two evaluations, derives the fold challenge and updates the witness. At
20 rounds it holds 2²⁸ signed 64-bit coefficients (2 GiB). Its
[public state](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs#L1393-L1419)
occupies 18,548 B including 3,072 B scratch. Neither size is a wire lower
bound. The old evaluation alone cannot supply the next one.

## Price the proposed replacement separately

For degree 64, 58-bit residues and a response of m rings at b bits per
signed coefficient, the two commitments to witness and mask take
`928 × κ` B together and the response takes `8 × m × b` B. At 16 bits,
10,700 B fits only 83 rings. Count the intermediate state, its opening,
the state commitment if transmitted, the mixed term, any other residual
coefficients and framing too. Specify which fields Bob recomputes. If
instead retaining the large fixture's rank and ring, two explicit fresh
commitments alone take 18,816 B.

Bob needs a checked relation tying the masked response to the transition
and the same intermediate commitment. For a homogeneous quadratic Q,
`Q(y + c z) = Q(y) + c B(y,z) + c² Q(z)`. Even with a zero residual for
z the constant term remains. Fix the mask residual and mixed term before
c, and the inter-owner mixed term before the terminal challenge. Budget
their authentication. The toy box of four coordinates bounded by 66 gives
a deterministic joint norm ceiling of 264 for a sign challenge. A 190
cutoff needs an additional argument or a retry path.

[Recording a checkpoint](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs#L1519-L1570)
checks the expected commitment digest and chains a supplied proof digest.
It assumes prior verification. [LNP-Lite](../../dsig-v2/crates/dsig-lattice-pcs/src/lnp_lite.rs#L37-L50)
does have a masked opening and OuterLab tail over Ring71. A compatible
transition encoding, masking and norm analysis, and terminal verifier
remain to be supplied before pricing a 28–38 kB receipt.

## A concrete UMEM control

The [two-turn test](../../dsig-v2/crates/dsig-slab/tests/zk_twist.rs#L158-L206)
uses 32 cells and 1,024 cycles per turn. Its [four trace segments](../../dsig-v2/crates/dsig-slab/src/twist.rs#L45-L60)
occupy 2¹⁴ + 3 × 2¹⁶ = 212,992 bits. Mapping one bit to one coefficient
and rounding to the next PikkuFold dimension gives 2¹⁸ coefficients,
or 524,288 B at an illustrative 16 bits per response coefficient, before
auxiliary constraints. This estimate tests that encoding only.

If Bob may know the intermediate image, try a dedicated random 32 B seed
for that snapshot alone. With fixed profile and implementation he could
replay [commit_umem_uniform](../../dsig-v2/crates/dsig-twist/src/umem.rs#L313-L349)
from 256 B of words plus the seed and check the 48 B digest. The **288 B**
covers private reconstruction only. Never share the randomness stream
used for Alice's other proofs. The replay regenerates 32 blind words,
the pad bank, random table blocks and PCS opening state.

Alice would also send her turn proof and initial boundary opening. Bob
can check the turn, initial opening and final claim against the rebuilt
image and blinds. Each boundary claim carries twelve 40 B coordinates
and one 40 B value. After his own turn Bob must open the interior snapshot
once against both claims, then open the final snapshot. The
[chain verifier](../../dsig-v2/crates/dsig-slab/src/twist.rs#L676-L728)
checks two turns and three boundary openings. This split is a proposed
replay experiment. Check recovery after a process restart and explicitly
handle joint blinding rank or general-position failure on a pinned root.
A completed one-turn receipt already consumes both openings. The replay
control discloses the shared memory to Bob and supplies no recursive
compression or unconditional settlement guarantee.

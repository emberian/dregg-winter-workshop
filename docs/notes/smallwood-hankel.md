# Cooperative checks for SmallWood+ degree enforcement

**Follow-up.** The [preprint and standalone checker](../papers/hankel/README.md)
extend this calculation to adaptive retries, sampling and a faster direct
algorithm. The 46.3% saving below uses the original recursive split.
With the [binary CRT schedule](../../dreggference/scripts/hankel_schedule.py)
at strip widths 219 and 56, the direct count falls to 487,256 products.
The assisted count is 480,229. XOR savings matter more than product
savings in this comparison. At the revised 34-query retry parameters
the assisted route actually uses 538 more products per group. Before
selecting a route, measure a full receiver including transcript, memory,
interpolation and data charges, then compare at the same error budget.
The 28-query example fails the enlarged three-term budget at 22 tables.

**Result.** We can use a random Hankel matrix in the interactive
degree-test counting argument. A second independent check can delegate
the product on columns that would already be opened. For the geometry
below Lean bounds the probability of either algebraic failure by 2⁻¹²⁸
per execution, even if the helper chooses its answer after seeing the
first matrix. There is no pairing or trusted setup in these checks.

The statement starts with fixed evaluation tables. It stops before
Merkle extraction, a proof of hiding and Fiat–Shamir. The [earlier
screen](exit-parallel.md) motivates the design. This experiment provides
no new gas receipt or withdrawal authority.

## What changes in SmallWood+

In [SmallWood+](https://eprint.iacr.org/2026/2880), Fig. 4, the prover
commits to evaluations of a vector polynomial P and masks M on a domain
of N points. A verifier challenges with a matrix Γ and the prover commits
to a polynomial R of degree at most d. At the opened points the verifier
reconstructs R from R(e) = M(e) + Γ P(e) and the completion evaluations.
Appendix D, proof of Theorem 1, uses uniformity of Γ u for each *fixed*
nonzero u to bound the event Deg. We replace Γ[i,j] by seed[i+j].
Reversing the column axis gives the Toeplitz convention.

The [field proof](../../dsig-v2/lean/Dsig/Crypto/SmallWoodField.lean)
uses the modulus X¹⁶ + X¹² + X³ + X + 1 and eight kernel-checked
inverse certificates for the Ben-Or irreducibility criterion. For h
rows and n columns, [fiber](../../dsig-v2/lean/Dsig/Crypto/SmallWoodHankel.lean)
counts exactly |F|^(n−1) seeds giving any prescribed output on u out
of |F|^(n−1+h) uniform seeds. Leading zeroes simply discard free seed
coordinates. At the first nonzero coefficient the first output fixes
one more seed coordinate for each admissible tail.

This does **not** give independent outputs on distinct inputs. Over
the binary field the two unit vectors of a two-by-two Hankel matrix
have only eight joint images, versus sixteen for a dense random matrix.
The Lean theorem `correlated` identifies their shared coordinate over
any field. No step in this reduction multiplies soundness probabilities
for different participants under the same challenge.

## From arbitrary inconsistent leaves to a counted event

1. [SmallWoodDegree](../../dsig-v2/lean/Dsig/Crypto/SmallWoodDegree.lean)
   fits a degree-d polynomial through d+1 distinct nodes and subtracts
   its prediction at a final point. The residual vanishes exactly when
   a degree-d fit exists. Interpolation commutes with both masking and
   the matrix product. Thus any bad column gives a nonzero residual
   vector u. All response columns fitting would force Γ u to equal the
   fixed negative mask residual. This is precisely one counted fiber.
2. [SmallWoodExtract](../../dsig-v2/lean/Dsig/Crypto/SmallWoodExtract.lean)
   proves that failure of a fit on any distinct sublist of openable
   points is witnessed by some d+2 of those points. The prover can
   select the sublist and the response polynomials after the challenge.
   The entire underlying table must already be fixed. The sublist
   models the set of points consistent with a response in the extraction
   argument. It need not equal the 28 points revealed in one run.
3. Union over the C(N,d+2) subsets. A second union over m snapshots
   permits one common matrix, without requiring independent conclusions.
   The snapshots may be jointly chosen, provided they precede the draw.

For N=2048, d=63, n=219, h=34, |F|=65536 the bound for one table
is C(2048,65)/65536³⁴, approximately 2⁻¹³²·⁵. Lean checks the integer
inequalities for 34 rows and the near miss at 33. The same calculation
permits 22 snapshots at 2⁻¹²⁸. The union bound no longer certifies 23.
This is a property of the counted event and this parameter choice,
not a limit on the number of users of a pool.

## A second check that participants can share

An untrusted helper receives opened P,M columns, their order and Γ.
It returns the values R that the verifier would otherwise compute.
Concatenate columns across all participating openings. Fix the complete
job, including the helper's answer, before drawing a second fresh Hankel
matrix B with b rows. The receiver checks

    (R − M) Bᵀ = Γ (P Bᵀ).

The [team proof](../../dsig-v2/lean/Dsig/Crypto/SmallWoodTeam.lean)
proves the projection identity and honest completeness. For a false job,
choose any fixed nonzero row of R − M − ΓP before B is drawn. Passing
requires that row to map to zero. The fiber theorem gives a probability
at most |F|⁻ᵇ for the whole job. One does not pay this term per column.
The theorem covers an arbitrary job function of the first seed. It does
not permit the job to depend on B.

The combined interactive bound in `team_extraction` is

    m · C(2048,65)/65536³⁴ + 1/65536ᵇ ≤ 2⁻¹²⁸

for m ≤ 22, b=9 and 616 slots. It counts pairs of tapes of lengths 252
and 624. The fixed-width theorem uses 616 columns. The generic bound
handles other widths. Eight projection rows already cost the whole
2⁻¹²⁸ allowance before adding the degree error. There is very little
slack at 22. The rest of the proof and retry budgets require separate
accounting. A 128-bit claim for the complete system does not follow.

The receiver must also authenticate opened columns and order, bind R
to its earlier hash via reconstruction, verify all other commitment and
sumcheck conditions, and bind the exact authorized effect of each
transfer. The helper theorem cannot rescue a receiver that omits those
checks.

## Cost of this calculation

The example has 28 columns per participant. The original dense product
costs 208,488 base-field multiplications per participant. The fast direct
column uses a recursive Hankel multiplication, with 66,360 products for
all 28 columns. The assisted receiver multiplies by B on 219 input and
34 residual rows, then uses Γ on just nine columns. The new answers
take 34 × 28 × 2 = 1,904 extra bytes per participant.

| Participants | Direct structured products | Assisted receiver products | Extra bytes |
|---:|---:|---:|---:|
| 1 | 66,360 | 57,003 | 1,904 |
| 2 | 132,720 | 91,664 | 3,808 |
| 4 | 265,440 | 160,480 | 7,616 |
| 8 | 530,880 | 297,353 | 15,232 |
| 16 | 1,061,760 | 578,942 | 30,464 |
| 22 | 1,459,920 | 783,872 | 41,888 |

At 22 the receiver saves 46.3% of these multiplications. The helper
still computes the answers. The whole system does more work. These
counts exclude XORs, memory, hashes, reconstruction, delivery and
scheduling. At all-nonzero density the extra bytes alone add 30,464
ordinary intrinsic gas or 76,160 gas to the calldata floor per participant,
depending on which cost branch binds. Materializing 22 whole proofs on
Osaka is not the proposal. A smaller batch or a further compressed proof
has to fit the transaction budget. A Solana evaluation must price the
extra packets, staging, CU peaks and retries too.

## Cooperation without sharing spending keys

A possible service design is for the Lair to authorize one operation
and bind its domain, price ceiling, recovery policy and deadline through
the existing Anchorcall and Powercall path. Before the first draw, fix
the ordered participant roots, statement digests, circuit, profile,
domain and scope. Each owner keeps their private proof state. Obtaining
one common Γ takes coordination at this point. Old independently
completed transcripts cannot be retrofitted to this protocol.

After the openings are available, any replacement can compute the
helper's response from that material. A failed group projection detects
an incorrect matrix answer but does not identify a participant to slash.
Recompute individual answers directly to resolve it. Preserve a direct
check against the same original openings for missing or incorrect helper
work. Before the openings are complete, a timeout may instead require
a fresh solo proof with fresh randomness. Never reopen reused masks on
a different transcript. Do not reserve a nullifier or gate a user's
exit on batch completion. These are proposed operating rules. No
wallet policy, deadline or settlement program was changed here.

Fresh interactive randomness is an explicit hypothesis. A real
noninteractive version needs independent labels and complete transcript
binding for the two draws, including the ordered answer vector before
the second draw. The 252 field words in the first challenge and 624
in the second are *uniform samples* in Lean. Expanding one public
32-byte seed is a different experiment. Grinding, selective aborts,
multiple attempts and adaptive corruption require analysis before
deployment. Seeing only opened columns does not itself prove privacy.

## Reproduce

Run `scripts/check-smallwood` from the repository root with warm Dsig
imports. It compiles five proof modules in a private directory with
warnings as errors, checks for standard axioms and compares 46 field
results from [Lean](../../scripts/SmallWoodVectors.lean) to both direct and
recursive [Python](../../dreggference/scripts/exit_smallwood.py) products.
The local square-split identity is proved. A refinement of the entire
recursive program is still open.

The arithmetic harness checks the full 22-table shape, malformed
columns, noncanonical words, cancelling errors, and replacement from
opened inputs. A tiny binary experiment tests every one-row, three-column
nonzero error under two projection rows. Each fixed error passes four of
16 seeds. Choosing the error after the seed succeeds on 16 of 16. This
led to the immutable input snapshot in the test verifier. The fixture
uses a deterministic RNG for reproducibility only. The Python test
does not implement a production channel.

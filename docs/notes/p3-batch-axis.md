# What repeats across eight independently proved payments?

The [funded joint wiring experiment](p3-joint.md) now settles eight or sixteen independent browser payments and withdrawals on local Osaka. It shares the two wiring calculations. Each payment still supplies its own full proof.

**One expensive part of the verifier can be evaluated once.** Eight Chrome
wallets generated eight distinct folded DirectP3Lab proofs at log inverse
rate 5. The [native verifier](../../dreggference/scripts/p3_batch_child.rs)
checked the complete public proofs. I took the ordinary wiring problem
from each transcript and measured two ways of checking the same eight
answers on local Osaka Anvil. Checking them in groups of four took
30,985,668 gas. A sumcheck over the three bits of the child index took
8,328,922 gas including all input projection and the final evaluation.

The EVM here checks one polynomial map given its inputs and claimed
answers. This experiment uses isolated browser statements and independent
roots. They have no shared funded ledger. It does not derive those inputs
from proofs on chain, check the remaining equations, authorize a payment
or provide encrypted note delivery. Gas below excludes deployments.

## The measurements

| Children | Separate calls | Grouped calls | One sumcheck | Per child | Extra proof bytes |
|---:|---:|---:|---:|---:|---:|
| 2 | 7,777,166 | 7,759,666 | 4,878,447 | 2,439,224 | 1,504 |
| 4 | 15,554,332 | 15,492,822 | 6,060,758 | 1,515,190 | 3,008 |
| 8 | 31,108,640 | 30,985,668 | 8,328,922 | 1,041,115 | 4,512 |

The grouped control calls the same deployed evaluator and checks each
pair of answers. It packs up to four rows into one transaction. The
eight-row control needs two. The one-call sumcheck uses 16,672 calldata
bytes at eight rows including the 4,512 polynomial bytes. The [archive](p3-batch-axis.json)
preserves all three results. Twelve controls per width refused changes
to raw inputs, claimed answers, ordering, round coefficients, unused
packing bits and framing. These tests establish functional agreement on
the sample. They are neither a formal soundness proof nor a deployment.

Going from four to eight adds 2,268,164 gas in this experiment. That is
567,041 gas per added child on this interval. Neither that slope nor
the average cost can be projected to an entire payment without measuring
the other stages. Starting from the current [12.95M rate-5 transfer](direct-p3-jaune.md),
even deleting this approximately 3.9M component entirely would leave
about 9M gas of work. Internal call costs differ from standalone receipts.

## Where the workshop already uses the ideas

| Technique | Existing consumer | Work still charged |
|---|---|---|
| Data parallelism | [Keccak in place](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs) groups permutation segments and gathers eight boundary claims. The [direct gate prover](../../dreggference/scripts/p3_native_gate.rs) processes many bit gates with one sumcheck. | Those are repetitions inside a proof. Independent browser proofs have distinct commitments and challenges. |
| Specialization | [Ordinary compiler](../../dreggference/scripts/p3_native_ordinary.py) factors fixed binary incidences, eliminates dead operations, and schedules by opcode. [Regular evaluator](../../dreggference/lean/Dreggference/Evm/P3NativeRegular.lean) exploits the Keccak layout. | The fixed 20,656-byte schedule is reusable. Its intermediate values depend on the transcript. Deploying a schedule does not pay for running it. |
| Holographic accumulation | [Carried public matrices](../../dsig-v2/crates/dsig-slab/src/carried_public.rs) fold claims against a common matrix. [PanZK](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) collects matrix IDs and builds the registered oracle lookup. | The final decider still calls the oracle at the combined point. These paths have different keys, fields and proofs from DirectP3Lab. |
| Specialized recursion | [EndpointIvc](endpoint-recursion.md) constrains the prior proof and an application block inside a registered Sheetpan transition. A cold verifier checked 32 calls covering 43 transfers using one 525,240-byte SSP1. | That endpoint experiment uses a different, transparent SemVM relation with TurboSHAKE12. Its receipt supplies no Osaka measurement or private Pool5 authorization. |
| Folding a public function | [Earlier incremental experiment](incremental-fold-research.md) folds 23 JSP2 public maps using a reusable line relation. | This is a distinct fixed-width check of a different GF192 map. It materializes all inputs and folds the child dimension in logarithmically many rounds. |

A succinct statement can still be expensive. For a 525,240-byte calldata
payload, the Osaka floor ranges from 5,273,400 gas for all zeros to
21,030,600 for all nonzeros. The actual receipt distribution matters.
Its byte length alone does not prove a single transaction is impossible.
Likewise, a 20 ms native check says little about EVM execution gas.

## What the new reduction checks

The [original map](p3-batch-algebra.md) accepts 46 challenge coordinates
and 44 public words projected onto the child's own low equality vector.
There are also two fixed inputs, zero and one. Each child supplies 1,456
bytes, then two packed 32-byte answers. The [projection entry](../../dreggference/lean/Dreggference/Evm/P3NativeOrdinary.lean)
derives all 90 field inputs before mixing children. This ordering matters.
A projected bit is a polynomial in the child's challenge and statement.
Projecting a combined raw statement generally gives a different answer.

The unscheduled graph contains 2,409 products. The live deployed tape
uses 2,352. Propagating degree zero for fixed constants, degree one for
inputs, maximum for XOR and addition of degrees for products gives degree
bounds 24 and 46 for the two outputs C and M. Each coordinate of the
multilinear interpolation of the 90 inputs is affine in any one child bit.
Composing with this map therefore costs at most degree 46 per child bit,
independently of the number of children.

Write Xᵢ for each projected input vector, cᵢ and mᵢ for its two answers.
Bind the domain, tape digest, count and ordered original rows and answers.
Draw β to compress the two output errors into one

    Eᵢ = M(Xᵢ) + mᵢ + β · (C(Xᵢ) + cᵢ).

All plus signs are XOR. Draw one ρ per child bit and start with the claim
that the sum of Eᵢ weighted by the product of the ρ values at the set
bits of i is zero. Independent bit weights prevent cancellation between
equal errors on two different rows. A plain sum in characteristic two
would lose such pairs.

In round j, the prover interpolates adjacent pairs of input vectors and
their projected answers along a line, evaluates the residual polynomial
there, and sums over the remaining Boolean suffix weighted by the remaining
ρ values. The verifier checks

    gⱼ(0) + ρⱼ · gⱼ(1) = previous claim.

The current bit weight is kept outside gⱼ. This avoids an extra degree.
The verifier absorbs all 47 coefficients before obtaining the next challenge
rⱼ. It sets the claim to gⱼ(rⱼ) and folds each input pair as
A + rⱼ · (A + B). After log₂(n) rounds it evaluates the program once on
the remaining vector and checks the resulting residual. The terminal point
will usually describe no real payment. It is a point of the polynomial,
which is the only property the reduction needs.

In the ideal interactive calculation with fixed rows and independent
uniform field draws, the initial nonzero error polynomial has degree at
most 1 + log₂(n) in β and the ρ values. A false sumcheck step survives
a new uniform challenge with probability at most 46 / 2¹⁹². A union bound
gives (1 + 47 log₂(n)) / 2¹⁹² for this map alone, or 142 / 2¹⁹² at eight.
The implementation uses Keccak Fiat–Shamir. No adaptive or quantum
Fiat–Shamir theorem, composite security tier or new hiding property is
inferred from the interactive calculation.

The [Rust prover](../../dreggference/scripts/p3_batch_axis.rs) samples
the polynomial on 47 distinct field points and interpolates it in Newton
form. At eight it evaluates the map 47 × (4 + 2 + 1) = 329 times. Round
construction took 5.63 ms here, excluding the initial answers, full native
child checks, file handling, browser and EVM. The [Lean program](../../dreggference/lean/Dreggference/Evm/P3BatchAxis.lean)
uses a fixed program digest and two immutable subprogram addresses. The
[driver](../../dreggference/scripts/p3_batch_axis.py) compares the original
and split entry points on every row. It derives the degree bound from the
same graph used by the prover and compares the projected vector to Python.

## Which limits matter

[Thaler, Theorem 2 and §7](https://arxiv.org/abs/1304.3812) exploits
repeated copies of a circuit even when the internal wiring is irregular.
The input extension still has a cost. The experiment above takes advantage
of a bounded total degree to avoid traversing each layer with a separate
GKR protocol. It does not use Thaler's full protocol or assume that its
challenge-dependent preprocessing is a permanent public setup.

[Paslis, Ràfols and Zacharakis, §5.3](https://eprint.iacr.org/2026/538)
combine matrix evaluation claims at a common point. Their inexpensive
final check uses homomorphic matrix commitments. A Merkle root of fixed
instructions does not provide that operation. Here the whole public map
is cheap enough to evaluate once. This avoids a new assumption.

[Bhadauria et al.](https://eprint.iacr.org/2025/1698) bound communication
cores associated with Hyrax, Bulletproofs and Dory. Those results give no
gas bound for our binary WHIR verifier. The hard quantitative constraint
here comes from the bytes we choose to make Ethereum read. Posting each
unmodified rate-8 packet in the [public boundary test](p3-batch-boundary.md)
already costs roughly 2.39M at its floor. Additional execution initially
fits beneath that floor. Billing the packet separately for every child
rules out 2M under that encoding. Compressing the verifier inside an outer
proof changes the bytes crossing the boundary.

[Flock](https://arxiv.org/abs/2607.27491) groups Boolean circuits with
input/output relations. Its [Plonky3 implementation](p3-flock.md) fits
the base and challenge fields here. For a wrapper, the costly part is
linking permutations to the correct child transcript and Merkle addresses.
Those links should be internal claims against one commitment. Exposing
all permutation states to the EVM defeats the savings. The existing
direct proof already uses bit packing and a single reading. Simply
replacing its verifier with a generic Flock circuit does not solve this.

## Recommended next cut

1. Keep low-degree, high-reuse public maps outside the recursive circuit
   only if their input vector is cheap to authenticate. Use a common
   child point for several residuals after binding all claims. Scalarize
   with independent weights. Pay once to fold each shared input vector.
2. Test this first on the regular wiring map next to the ordinary one.
   Both see the same u, v and γ. The [regular code](../../dreggference/lean/Dreggference/Evm/P3NativeRegular.lean)
   must be checked as a field polynomial on arbitrary combined inputs.
   A lookup or a bit decomposition can break the low-degree extension.
3. For recursive compression, keep proof-specific branches inside the
   witness. Bind the selected public effects, profile, row order and
   verification key and prove that every supplied map input was derived
   from that same child transcript. One option is to expose only the
   short u, v and γ tuples to the outer proof and independently derive
   public bit projections from the effects. Compare this to evaluating
   the maps entirely in the outer proof. Charge the complete binding,
   terminal PCS and effects in both experiments. This comparison is open.

The child-axis reduction does not automatically apply to the whole
verifier. Hashes and long dependent multiplication chains make naive
composition very high degree. Keep those regions in low-degree tables
or separately checked coprocessors. The [progress requirements](direct-p3-batching.md)
for stale rows, atomic groups, availability and direct exits remain.

## Reproduction

Use the existing direct browser dependencies, the warm native Plonky3
release rlibs and a fresh directory. All calls use synthetic data and
loopback Anvil. The export contains only public statements and proofs.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
work=$(mktemp -d)
(cd dreggference/web && node scripts/p3-native-check.mjs "$WASM" --export-eight "$work/wallets")
python3 -B dreggference/scripts/p3_native_trace.py --out "$work"
mkdir "$work/check"
cp -R "$work/wallets/0" "$work/check/packet"
python3 -B dreggference/scripts/p3_native.py --folded --rate 5 | python3 -c 'import json,sys;sys.stdout.buffer.write(bytes.fromhex(json.load(sys.stdin)["key"][2:]))' > "$work/check/packet/program.bin"
python3 -B dreggference/scripts/p3_batch_child.py --deps "$DEPS" --out "$work/child" --plan "$work/plan.bin" --rate 5 "$work/check/packet"
python3 -B dreggference/scripts/p3_batch_axis.py "$work/wallets" --deps "$DEPS" --child "$work/child"
```

WASM is the absolute path to a folded rate-5 wallet, DEPS the native
release/deps directory. Supplying the child verifier runs the complete
off-chain checks. Omitting it only tests the map inputs and outputs.

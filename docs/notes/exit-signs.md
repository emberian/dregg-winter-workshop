# A degree-five Keccak relation for one private exit

The [funded Exit2](p3-exit.md) paid 7,807,428 gas. Its 53,232 input bytes
had a floor of 2,134,260 gas and ordinary intrinsic charges of 866,304.
With the current bytes, [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623)
leaves 1,267,956 gas for all execution before it raises the bill above
the floor. The measured execution was 6,941,124. Reaching that floor
would require about 5.47× less execution. The floor changes with the
proof. It says nothing universal about the least cost of a private exit.

## Same hash, different arithmetic

Represent a bit b by (−1)^b. Over any odd prime field XOR becomes
multiplication. Let each state have 25 lanes and five column parities.
An input sign is checked by t² = 1. The parity of a five-element
column satisfies C·A₀·A₁ = A₂·A₃·A₄. Since the inputs are signs,
this uniquely forces C to be the product of the five inputs.

Each bit after theta, rho and pi is a product of three signs, one state
bit and two parities read at fixed offsets. Let the three adjacent
products be A = xyz, B = uvw, D = ijk. Let s be the round constant
sign and o the next state bit. Chi and iota give

    2o = s A (1 − B + D + BD).

The last term has degree nine. Multiply both sides by yzui and cancel
squares of known signs. The resulting **degree-five** check is

    2 o y z u i = s x ((u − v w) i + (u + v w) j k).

The coefficient of o is always ±2 by induction. No assumption about
the output is needed. This cancellation is valid on the Boolean gate
domain. Use the reduced polynomial itself for the sumcheck, since the
two polynomials need not agree at general extension-field points.

The same gate also handles column parity, input bitness, constants,
equality and the path selectors. For a two-way selector choose
(x,y,z) = (R,1,1), (u,v,w) = (1,t,1), (i,j,k) = (1,R,L), s = 1.
Then 2o = (1−t)R + (1+t)L. Two selectors followed by a third
choose one of four children. Read the selector signs directly from
the index in the nullifier preimage. Thus we can avoid a lookup
table and any additional algebraic hash.

The [executable check](../../dreggference/scripts/exit_signs.py) covers
all 1,024 local sign/round-constant assignments, all selector cases
and the 456 rounds of the fixed Exit2 example. It generates the
permutation forward and checks the trace by inverse permutation
indices. All 19 digests matched the loopback client's Keccak, and the
168-byte request matched the original browser fixture. Seven altered
cells failed host checks, including a non-sign and an intermediate
selector. A changed valid destination still satisfies the hashes. A
complete proof must bind the entire request before sampling challenges.

## Capacity and work

* 19 permutations × 25 states × 2,048 cells including parity space and
  alignment = 972,800. The first two selectors per path bit add 8,192
  intermediate signs. All 980,992 allocated cells fit in 2²⁰.
* The regular constraints use 456 × (1,600 + 320) = 875,520 gates.
  Initial sign checks take 30,400 and padding checks take 11,840.
  The owner, commitment, nullifier and public digests use another
  64 + 704 + 864 + 512 equations. The path takes 12,288 selectors.
  That is 932,192 equations before proof masking and unused slots.
* A proposed equality-weighted gate sumcheck has individual degree at
  most six if the round sign is folded into the fixed wiring for x.
  A second degree-two sumcheck could batch the ten operand readings
  against the same table. One unmasked message budget would be
  (20 × 6 + 10 + 20 × 2) × 40 = 6,800 bytes for Ext5 messages.
  The masks, transcript, wiring evaluation and linkage to the opening
  are **unimplemented**. Witness hiding needs its own argument for
  these disclosures, even with a hiding polynomial commitment.

## Opening receipts only

The [Rust example](../../dsig-v2/crates/dsig-whir/examples/whir_capacity.rs)
uses Fp61 with an Ext5 challenge, Keccak and the Johnson106 hiding
schedule with 22 grinding bits. Its deterministic seeds are for cost
tests only. The [Lean verifier](../../dreggference/lean/Dreggference/Evm/WhirKeccakVerifier.lean)
checks one MLE evaluation of that commitment in local Osaka Anvil.
The point is sampled by the fixture. No payment was requested from the
opening contract. Runtime was 22,024 bytes. Setup is excluded.

| Initial domain | Input bytes | Intrinsic | Calldata floor | Opening gas |
|---|---:|---:|---:|---:|
| 2²⁴ | 84,004 | 1,358,416 | 3,364,540 | 4,722,622 |
| 2²⁵ | 76,516 | 1,239,184 | 3,066,460 | 4,199,806 |
| 2²⁶ | 71,748 | 1,163,076 | 2,876,190 | 3,890,723 |

These first three receipts used the sign states and parities with
the spare area filled with +1. The final control includes the 8,192
intermediate selectors. The schedule figures are round-by-round
estimates. They establish neither Everyday80 nor Standard128 security.
The existing binary exit also has open soundness and privacy work.

With the selectors populated at 2²⁶ the 71,760-byte proof took
**3,894,821 gas** for 71,908 ABI bytes. Intrinsic was 1,165,516 and
the floor was 2,882,290. Native commitment and proving took 17.20 s
on one run with two DSIG threads. This is a real prover cost. The
initial 2²⁶ domain would occupy 512 MiB for just one dense vector of
8-byte field elements. Peak memory and browser proving are unmeasured.

Five changes to the call were refused. Following GLM's suggested
coverage control, I also changed one column sign **before** committing
and generated a new honest opening for the changed table. The host
gate check refused the table. The EVM accepted the opening as expected.
This separates the polynomial check from application correctness. The
degree-six estimate in the review misses the third cubic factor in
the original product. The reduced gate above avoids that extra degree.
Kimi raised transport and profile limits. For the workshop's signed v1
meter at 3,700 then 3,800 payload bytes, the raw opening would already
take 19 packets, before the outer checks. No SBF verifier or CU price
has been established for this candidate.

The 5M budget would leave 1,105,179 gas above this receipt. Using the
previous exit's 87,384 gas residual and charging 16 gas per byte for
6,800 provisional outer bytes and a 168-byte request leaves 906,307
for execution, further proof bytes and any new overhead. This is a
screening target. Reprice the actual combined frame. The decisive
next test is to derive the ten signed wiring readings directly from
a succinct permutation layout, price that evaluator and both masked
sumchecks, and force the inconsistent-column control to fail the
composed verifier. A new public address must also change the proof.
Until then the binary path remains the measured settlement path.

## Reproduce

From the workshop root with warm Lean imports and Foundry, use a
scoped offline build. The run here used rustc against the existing
Cargo test fingerprint while the shared Cargo directory was busy.
Set WHIR_CAPACITY to the executable when using a separate target.
EXIT_REQUEST optionally points to the fixed synthetic request from
p3_exit.py without --settle.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1
cargo build --locked --offline --profile test -j2 -p dsig-whir --example whir_capacity
python3 -B dreggference/scripts/exit_signs.py --extra 6 --control
```

Use --extra 4 or 5 for smaller domains. The runner always includes
the intermediate selectors now. Only local Anvil is used.

## Pair packing, with the decoding check charged

I packed adjacent signs a,b as x = a(3−b)/2, giving the alphabet
{−2, −1, 1, 2}. The first sign is (7x−x³)/6 and the second is
(5−2x²)/3. Define D as their interpolation at the low coordinate v₀.
The reading of the full table at v is

    sum over i in {0,1}^19 of eq(v[1..], i) · D(packed(i)).

Use a quartic sumcheck on the multilinear extension of packed. The
decoder is cubic and the equality weight adds one degree. Each message
sends h₀,h₂,h₃,h₄. The verifier reconstructs h₁ from the running sum.
After 19 rounds it needs exactly one WHIR opening. The [Rust prover](../../dsig-v2/crates/dsig-whir/examples/support/sign_pairs.rs)
derives v from the root and nonce for this probe. The [Lean adapter](../../dreggference/lean/Dreggference/Evm/ExitSignPair.lean)
checks the Keccak transcript, all 19 resulting point coordinates,
the closing evaluation and the linked WHIR verification in a single
transaction. Both the uncompressed reading and the 76 message elements
are charged, 3,080 bytes total. The adapter pins the first local verifier
deployment. Its refinement theorem addresses DSL compilation.

| Initial domain | WHIR alone | With decoding | Input B | Floor | Native prove |
|---|---:|---:|---:|---:|---:|
| 2²⁶ | 3,456,524 | 3,763,060 | 67,684 | 2,714,590 | 15.56 s |
| 2²⁷ | 3,294,779 | 3,600,094 | 65,612 | 2,632,280 | 24.21 s |

The second run uses a domain twice as large. A single dense 8-byte
vector at that size takes 1 GiB. This is a verifier experiment. There
is no corresponding browser profile. The latter input takes 18 packets
at the earlier v1 payload caps before adding any outer work. Real SBF
compute remains unpriced.

Five changed WHIR inputs and eleven altered adapter inputs failed,
including a changed point and message boundaries. The final control
also rejected a valid decoding proof spliced onto a different opening.
A fresh consistent opening and decoding proof on an inconsistent Keccak
trace still passes. GLM suggested checking the alphabet. For arbitrary
field elements the decoder simply defines two field outputs. The
missing outer argument must enforce all live decoded signs and gates.
The unmasked decoding sumcheck can disclose witness information. Its
point must come from the actual statement-bound wiring argument in a
complete system. The PCS mask alone cannot establish that privacy.

## How much smaller can the field be?

The [arithmetic screen](../../dreggference/scripts/exit_field_budget.py)
fixes the larger run's five trees, 22/15/13/11/10 draws, 22 grinding
bits, 1,024 blinders and out-of-domain counts. It evaluates the local
JohnsonLinear formulas at a fixed fractional slack of 1/256 above
the square-root agreement, checking every intermediate code. The
smallest arithmetic term is 106.51 bits at both three and five limbs.
At three limbs the smallest non-shift term gives 122.54 bits. At two
limbs it gives only 61.55. These are a screen for this one schedule,
without a proof of the new protocol, masking, channel, Merkle terms
or quantum security. No deployed tier changes.

For p = 2⁶¹ − 2⁵⁴ + 1 the polynomial X³ − X − 2 is irreducible.
The script checks X^(p³) = X and X^p ≠ X modulo that polynomial.
The [Lean arithmetic probe](../../dreggference/lean/Dreggference/Evm/ExitFieldBench.lean)
uses nine integer products and three reductions. On local Osaka it
cost 351 gas per iteration against 679 for the original quintic field.
Each includes a loop and result copy. The probes checked 35 input
pairs and chains of 11 and 1,011 products per field. Both receipts for
each slope were above the calldata floor.

A separate instrumented verifier counted 779 general Ext5 products
at 2²⁷. The decoding adapter uses another 19 × 6 + 5 = 119.
Under the microbenchmark slope those products save roughly 295k gas.
This excludes specialized fold kernels and does not scale the entire
receipt by the ratio of multiplication costs. At identical path counts
the 481 extension elements would shrink by 7,696 bytes, worth up to
123k ordinary gas at 16 per removed byte. The paths alone cost 39,648
bytes and would still dominate. Actual paths will change with the new
transcript. For context, [a different WHIR verifier](https://ethresear.ch/t/evm-verification-of-whir-over-a-31-bit-field/24902)
also found that extension arithmetic ate into small-field savings.

Applying those two adjustments alone gives a **model** of 3.18M for
the opening plus decoding. Add 4,080 provisional outer bytes, a 168-byte
request and the 87,384 gas historical vault residual. About 662k would
remain at 4M to check all remaining arithmetic, binding and masking.
The resulting 62,164 bytes have an all-nonzero floor of 2,507,560.
A 3M receipt allows 1,984,376 execution gas at that density. A 2M
receipt could carry at most 49,475 nonzero bytes even with free checks.

For 2–3M per withdrawal the more direct next experiment would place
two independent statements in the two halves of a single paired 2²⁰
table. Use a random instance coordinate to combine their gate checks.
The existing 2²⁰ opening alone costs roughly 1.95M per statement when
split two ways. Decoding, both statements, the outer proof, publication
and both vault effects still have to fit. This requires one prover who
can see both witnesses. Test a single wallet first. Independent owners
would need an additional privacy-preserving protocol. Keep the single
exit callable without a partner. Never make either exit depend on a
batcher's availability.

After the build above, run the following. The instrumented verifier
is deployed separately and excluded from receipt totals.

```sh
python3 -B dreggference/scripts/exit_signs.py --pairs --extra 7
python3 -B dreggference/scripts/exit_signs.py --pairs --extra 8 --control
python3 -B dreggference/scripts/exit_field_budget.py --bench
```

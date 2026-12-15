# Can the same encoding serve recovery, verification and computation?

A recovery worker, a polynomial verifier and a memory checker all ask linear
questions about a table. The opportunity is to choose the layout so that their
questions coincide. The hard part is preserving who can see what, when the
data are fixed, and which state survives if a worker goes offline.

## 1. A recovery set can be checked at one multilinear point

[Column fountain](../../dragons-breath/crates/dragons-breath-core/src/column_fountain.rs)
has a useful property. Split a public weight matrix into strips. A worker
holding a linear combination of the strips can multiply that combination
by the query. Encoding and multiplication commute. The experiment below
takes this idea to our binary field. It does not reuse the other field's
wire format.

Write K = 2ᵇ. Worker a returns the coded strip Cₐ = Σⱼ aʲ Xⱼ.
To see the structure of the coefficients at K = 4, expand

    [1, a, a², a³] = [1, a²] ⊗ [1, a].

For each binary digit i set bᵢ = a^(2ⁱ). Over a characteristic-two field at
a ≠ 1 put uᵢ = bᵢ/(1+bᵢ). Then (1−uᵢ, uᵢ) times (1+bᵢ) equals (1,bᵢ).
Consequently aʲ = D eq(u,j) where D = ∏ᵢ(1+bᵢ). The coordinates after
the first are repeated squares. One inversion suffices. The bit basis of
a GF64 word has the same structure with a equal to the polynomial basis
generator. The [Rust helper](../../dsig-v2/crates/dsig-binfield/src/geometric.rs)
uses this twice. A strip evaluation becomes a bit-table evaluation with the
six lane variables first, then the within-strip point and finally the strip
variables.

[GeometricStrip.lean](../../dsig-v2/lean-proximity/DsigProximity/GeometricStrip.lean)
proves the weights, scaled zero-padded evaluation, coordinate recurrence
and the exceptional case. For K ≥ 2, the all-ones vector at a=1 sums to
zero in this field. Any equality tensor sums to one. No scale works.
The worker can still return the XOR at one. It is the *normalized opening*
that must avoid one.

### Combining responses after erasures

The [recovery experiment](../../dsig-v2/crates/dsig-slab/examples/geometric_recovery.rs)
fixes the source commitment and K complete replies at distinct coordinates.
It absorbs all of them before deriving a fresh extension-field point r
within the strip and a fresh scalar z. Project each reply at r, then
interpolate the K projected values at z. The result is exactly the projection
of C_z at r for honest replies. Ask BinPcs for that single evaluation.

For fixed incorrect replies, subtract the true set. Distinct worker
coordinates make interpolation invertible, so some coefficient of the
difference is nonzero. The random test is a polynomial of degree at most
K−1 in z and at most one per coordinate of r. The usual independent uniform
challenge calculation thus has numerator at most K−1+log₂(width) over the
extension-field size, with singular z=1 rejected. This is an algebraic
observation. The composed Fiat–Shamir analysis, transcript grinding and
the underlying PCS error still need their own treatment.

| 8,192 public words, 16 returned strips | Reply data | PCS proof |
| --- | ---: | ---: |
| Sixteen claims in one direct BinPcs proof | 65,536 B | 116,608 B |
| Existing slab claim reduction and one opening | 65,536 B | 80,360 B |
| One interpolated claim | 65,536 B | 79,408 B |

The [slab](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs) already reduces
the claims to one for 1,560 B plus a 78,800 B opening. This is the relevant
comparison. Interpolation saves 952 B on this seed. It avoids the generic
claim-reduction sumcheck, while changing the query sampling and thus the
size of the multipath. A new proof that profits from linear recovery should
be compared against the slab, including its timing and hiding properties.

The 16 coordinates, root and framing are separate. All three runs check the
actual PCS proof. The example also checks a changed reply against the
original table, a repeated coordinate and insufficient replies. It checks
the chosen K replies only. More responses require a check of consistency
beyond that set. The recipient reads all replies, so this makes sense when
recovery is already required. It supplies no private-memory hiding.

## 2. A sampled row already pays for part of a sampled column

[ZODA](https://opencryptology.org/2025/034) and
[The Accidental Computer](https://opencryptology.org/2025/918) motivate
[our tensor implementation](../../dsig-v2/crates/dsig-binfield/src/zoda.rs).
For a public matrix M, encode X = GM, Y = MHᵀ and Z = GMHᵀ.
The three 48-byte roots bind three views. Each sampled row of X determines
one entry of **every** column of Z by re-encoding. That same entry is a
coded evaluation of the corresponding column of Y.

If there are s distinct sampled rows, transmit only max(0, rows−s) additional
evaluations per sampled column. The decoder uses the same missing positions
for every column and shares a barycentric interpolation plan. The sample
indices still follow the partial projections in the original transcript.
The [test codec](../../dsig-v2/crates/dsig-binfield/src/zoda/intersection.rs)
keeps those projections and all authentication paths, reconstructs the
exact original proof, replays verification and checks the next challenge.

| Public GF64 matrix | Original payload | With intersections | Decode | Verify |
| --- | ---: | ---: | ---: | ---: |
| 128 × 128 | 573,224 B | 310,056 B | 5 ms | 14 ms |
| 512 × 128 | 1,540,680 B | 810,168 B | 60 ms | 28 ms |

Both payloads still exceed the raw matrix. If the receiver wants every byte
and can recompute all three roots, send or recover the table directly. The
interesting setting is a client already sampling coded data and also checking
a computation. This experiment uses public rows. Applying it to a masked
commitment would require a proof that the released equations preserve hiding.
The additive LCH encoder here and the geometric Vandermonde encoder above
are different maps.

### When can two tables share a Merkle path?

The same [test](../../dsig-v2/crates/dsig-binfield/src/zoda/intersection.rs)
also measures a change to the commitment. X and Z always open the same row
indices. Hash the plan descriptor, the row of X and its computed encoding
in Z into one addressed leaf. Keep the Y columns separate.

| Shape | Distinct rows | Original X + Z siblings | Joint siblings |
| --- | ---: | ---: | ---: |
| 128 × 128 | 267 | 17,568 B | 8,784 B |
| 512 × 128 | 342 | 62,400 B | 31,200 B |

This also eliminates a 48-byte root if supplied on the wire. The test
reconstructs the joint root and rejects a modified row with its matching
re-encoding. It fixes the original sampled positions for comparison.
A different root changes the Fiat–Shamir transcript. Do not subtract these
numbers from the verified payloads above and claim the result verifies.

For a standalone computation, defining Z by X and the encoder might even
eliminate construction of Z's entire tree. A consumer with a previously
published Z root needs that root authenticated. Today
[coZODA](../../dsig-v2/crates/dsig-binfield/src/cosnark_zoda.rs) absorbs and
checks it and the [work pool](../../dsig-v2/crates/dsig-dark-coord/src/proof_workpool.rs)
exports it. A new scheme needs an explicit commitment contract with both.

Our [hiding PCS](../../dsig-v2/crates/dsig-binfield/src/zk_pcs.rs) already
combines a padded message fiber, mask fiber and salt in the same leaf.
The [four-plane EVM experiment](../../dreggference/evm/README.md#sharing-a-path-across-four-tables)
prices this layout separately. Each table must be fixed at the same stage.
An oracle computed in response to the previous root cannot go into that root.

## 3. Make time a coordinate of memory

The [state design](../../dsig-v2/notes/state-across-proofs.md) distinguishes
opening one root for two adjacent readers from merging two different roots.
[PrefixRadixUmem](../../panzk/crates/panzk-zkvm/src/prefix_umem.rs) provides
spatial separation and frames. [Twist](../../dsig-v2/crates/dsig-twist/src/umem.rs)
binds hidden page contents at boundaries. [Catena](../../panzk/crates/panzk-zkvm/src/catena_umem.rs)
mounts read-only and mutable pages under the spatial root. Those are useful
distinctions. The repeated work is paying for a page at each intermediate
point in time.

In the [four-push control](../../panzk/docs/WORKLOADS.md), linked RAM proof
components cost 963,768 B. One uninterrupted turn needed 280,256 B. The
former supports distinct boundaries. The latter can forget them. Can we
keep useful queries about interior states without separately committing
every state?

Consider a page with address x, bit coordinate y and ordered write e.
A write contributes an outer product. U(e,x) selects its address and V(e,y)
holds old XOR new. Within a frozen window use

    M_t(x,y) = M₀(x,y) + Σₑ [e<t] U(e,x) V(e,y).

For claims M̃_tᵢ(rᵢ,sᵢ)=vᵢ, freeze the commitments and ordered claims
before drawing α. Define public weights

    W₀(x,y)  = Σᵢ αⁱ eq(rᵢ,x) eq(sᵢ,y)
    W(e,x,y) = Σᵢ αⁱ LT_tᵢ(e) eq(rᵢ,x) eq(sᵢ,y)
    δ₀(e)    = ∏ⱼ (1−eⱼ).

Sumcheck the following identity on the Boolean cubes, using multilinear
extensions of the tables and cutoff predicates.

    Σᵢ αⁱ vᵢ = Σₑ,ₓ,ᵧ [ δ₀(e) M₀(x,y) W₀(x,y) + U(e,x) V(e,y) W(e,x,y) ]

The delta inserts the base once. Summing an unweighted base over an even
number of events would cancel it in characteristic two. The verifier can
evaluate the prefix predicate analytically using the [width-two comparator](../../dsig-v2/lean/Dsig/Crypto/TensorZoda.lean)
and reduce the private data to three evaluations at the final point.
[Twist and Shout](https://opencryptology.org/2025/105) already uses increments
and order. The proposed reuse is across queries at different times.
[Holography accumulation](https://opencryptology.org/2026/538) and our
[carried matrix claims](../../dsig-v2/lean/Dsig/Spine/CarriedMatrixClaim.lean)
suggest carrying common public wiring separately.

For 64 events, 1,024 addresses and 64 bits, the three tables contain
65,536 + 65,536 + 4,096 bits. The full snapshot stack contains 4,194,304 bits.
The individual degree bounds are 3, 2 and 2. With one endpoint omitted per
sumcheck round, 3×6 + 2×10 + 2×6 = 50 field elements cost 2,000 B, plus
120 B if the three final values are sent. This excludes the PCS, masking,
commitments, write validity and evidence of an authorized window. The [time tensor example](../../dsig-v2/crates/dsig-binfield/examples/time_tensor.rs)
uses the actual binary extension field, seven reads at six distinct cuts
and repeated writes. A single 2¹⁸-bit padded table holds the three factors.
The verifier checks the 22 rounds and a three-claim Qrom128 BinPcs proof
against the fixed root. The opening is 65,728 B, giving **67,848 B** with
the round messages and three terminal values, before root and public inputs.
The example tests altered cuts, claimed values, messages and opening bytes.
The padded input itself is only 32,768 B. Sending a public base page and
a sparse change log would be smaller still. The example materializes the
dense address selector. The log
still has to prove the right address, old value, permissions and write order.
A public checkpoint already consumed by another party cannot silently change
into a virtual index. Preserve an independent exit path at every such boundary.

### Lattice control

A different experiment keeps all intermediate states, but stacks independently
blinded snapshots in a single multilinear commitment with time as its high
axis. A Boolean vertex selects the snapshot. On an 8,192-cell page the current
UMU1 layout places the 2²⁰-bit blinded snapshot and mask bank in row zero,
using a 2²⁷-bit commitment shape. A local Standard128 estimator gave about
380,698 B per opening. [SLBZ v2](../../dsig-v2/crates/dsig-compress/src/labinius71.rs)
estimated 148,941 B for one 2²⁰-bit table and 157,436 B for a 2²²-bit stack
of four in the alternative layout. These are shape estimates. A rejected
lattice proof can require a fresh commitment. First test a window that can
still be recommitted before publication. Require the same cryptographic
assumptions, masking span, scope and recovery guarantees before comparing
with already-published UMEM boundaries.

## Reproduce the public experiments

```sh
export DSIG_THREADS=3
cargo run --offline --profile test -j2 -p dsig-binfield --example time_tensor
cargo test --offline -j2 -p dsig-binfield --lib geometric::tests
cargo run --offline --profile test -j2 -p dsig-slab --example geometric_recovery
cargo test --offline -j2 -p dsig-binfield --lib zoda:: -- --nocapture --test-threads=1
```

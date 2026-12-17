# Exact algebraic simulation at a fixed payment tape

The [Lean theorem](../../dreggference/lean/Dreggference/Evm/P3Privacy.lean)
and [constructive test](../../dreggference/scripts/p3_privacy.rs) establish
a stronger result than the earlier rank census. Under the explicit
linear-map hypotheses, the whole fixed-tape algebraic view has the same
distribution as a sampler that takes no payment witness. Lean checked
`P3Privacy.exact` with only propext, Classical.choice and Quot.sound.

The same coupling now runs as the cargo test `sampled_views_are_real_prover_outputs`
in [the crate](../../dreggference/crates/dreggference-p3/src/p3_native_hiding.rs),
against the stock opening's own fields and rows at a salted packet's coins.
[P3Hiding](../../dreggference/lean/Dreggference/Evm/P3Hiding.lean) lists what is
still assumed.

This is not a zero-knowledge theorem for the actual DWWP3N01 packet.
Its Keccak commitments determine the tape. Conditioning on those hashes
is different from externally fixing the coins. The exact theorem covers
the algebraic measurement model under independently uniform masks, a
bijective gate transform and two right-inverse hypotheses. It does not
instantiate those hypotheses for every tape or connect the executable
code to the abstract maps.

## The sampler and reversible coupling

Let H collect all strengthened opening measurements, and W the first
43 wiring elements. Let B embed the spare masks. The required hypotheses
are that H(Bm) covers the image of H on all table words, and that W on
the H-preserving spare directions covers every vector of 43 field values.
The latter also leaves the selected gate masks fixed. The gate masks
have a separate invertible transform at a non-Boolean first challenge.

The simulator samples

* 71 field values for the gate messages and endpoints,
* 43 field values for the free wiring messages,
* an unrestricted uniform table of 131,072 base-field words.

It computes H of that table and its final evaluation. The preceding
wire sum, the exact public constant, terminal evaluation and the two
final wiring weights determine the remaining two messages through an
invertible two-by-two system. Those are checked against the actual
transmitted pair on all seven saved tapes.

Lean proves equality of finite uniform distributions by a reversible
change of variables. Both experiments are padded with unused independent
random coins. A first XOR translation shifts the spare masks to match
the unrestricted simulator table and free wiring fields. A second
translation moves the unused simulator coins by the resulting real
table. The inverse runs these translations in the opposite order. The
gate map has a separate inverse. Thus the forward map permutes the full
coin set and matches the views. Any function of the modeled view has
the same distribution. This includes deterministic postprocessing of
that view, but not Merkle hashes of the original unmeasured table.

The distribution result does not follow merely from constructing one
successful solution. A deterministic solve can sample a biased subset
of a fiber. The explicit bijection is what proves equal multiplicities.

## Executable tests against the real prover

The native sampler is called before the optional synthetic witness is
read. It never writes a witness, mask vector or simulated proof to disk.

For each synthetic fixture the test keeps every actual program word
fixed. It selects gate masks to match all 71 simulated gate values,
repairs the low projection on spare words, and solves the high projection
across all 256 low columns using one shared right inverse. A final binary
elimination records its generator coefficients, producing an actual
correction of the witness shares. The test then runs the real wiring
prover again against the adjusted table.

The transfer, partial withdrawal and full withdrawal matched all 71
gate values, all 45 wiring values and the final reading. The dense high
measurements and all 512 low projections matched as well. Every used
logical word, including gate masks after the first correction, stayed
fixed. Independent fresh sampler seeds reproduced these checks twice.
A changed used bit changed the final reading.

The four public-only browser tapes at rates 5 and 8 have no exported
witness. They exercise H, the low projection, the 43 free messages and
the final evaluation. They also check the real final pair directly
from the public proof. They do not exercise the gate coupling against
a browser witness. Both modes preserve the synthetic credential boundary.

The original benchmark took roughly 924–975 ms per coupling check. The
optimized implementation took roughly 647–685 ms on that pass, and a
second pass with fresh seeds and controls took 694–728 ms. These tests
are algebraic checks and make no network or vault calls.

## Practical rank-check improvement

The original check rebuilt the same word-fold responses for each low
position. The new calculation first contracts the high blocks, caches
the eight within-block folds, and factors each later response into a
shared high value and a low equality weight. It preserves the same
8,256-bit rank condition. The constructive corrections pass against
the independent dense wiring prover. Rust and Python still produce
the same public challenge tape. Degenerate gate, high and low cases
remain refused.

The optional checked wallet was rebuilt with warm dependencies. Chrome
ran payment and withdrawal, generated each twice with different roots
and the same statement, and checked wrong-owner and cleared-wallet
refusals. First-call proving times were 8,773 and 8,897 ms, with
90,570,752 bytes of WASM allocation. The preceding checked wallet took
about 18.6 seconds. A fresh funded browser payment then used 12,959,505 gas and its independent
withdrawal used 13,026,186. Including 76,021 for publication, the path
cost 26,061,712 gas. Both calls refused 19 alterations. Their proof calls
took 9,031 and 8,934 ms. The [measurement record](p3-privacy.json) contains
the public receipt and the algebraic summaries. The rank check was an explicit build option then.
The crate now runs it on every S03 proof.
It does not turn a passing packet into a certified privacy profile.

## What remains for general privacy

1. Prove the modeled measurements cover every public algebraic message
   and opening in the actual implementation. The scripts and
   [earlier analysis](p3-native-hiding.md) are evidence toward that link.
2. Establish a witness-independent failure bound or a full simulator
   for bad tapes. The rank predicate is public, which helps analyze
   selective abort, but no termination or retry bound follows.
3. Prove hiding of the Merkle commitments jointly with adaptive oracle
   access. Entropy of individual unopened leaves does not automatically
   establish joint hiding after all hashes are revealed.
4. Establish the Fiat–Shamir transformation for this multi-round protocol
   with its actual domains, dependencies and commitment scheme. The
   [BCS construction](https://raw.githubusercontent.com/hash-based-snargs-book/hash-based-snargs-book/main/snargs-book.pdf)
   gives a framework using an appropriate zero-knowledge IOP and hiding
   Merkle commitments. Its hypotheses still have to be met here.
5. Relate seeded mask expansion to the ideal independently uniform
   model. Address fresh entropy, reuse, memory clearing, timing and
   speculative or repeated attempts as implementation obligations.
6. Treat delivery and metadata separately. Our local payments use retained
   invoices. The on-chain batch groups public statements and reveals
   a submission schedule. It supplies no general encrypted note delivery,
   network unlinkability or anonymous fee-payment mechanism.

Plonky3's existing `MerkleTreeHidingMmcs` salts rows and supports pruned
multi-openings. That is a concrete implementation to investigate for
commitment hiding. It requires a distinct profile, synchronized prover,
verifier, transcript/codec and EVM path, and a joint analysis of the
revealed leaves. Salting alone cannot hide unmasked opened data.
The [constrained interleaved-code IOPP](https://eprint.iacr.org/2026/391)
is another source of general honest-verifier ZK techniques. Neither is
silently substituted into the running payment key.

## Reproduce

The native driver reuses the existing Plonky3 release dependencies. Its
packet inputs contain only the key, statement and proof. If words.bin is
present it must be an explicitly synthetic local witness fixture.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/p3_privacy.py \
  --deps "$DEPS" --plan "$PLAN" --repeat 2 "$SYNTHETIC_TRANSFER" "$SYNTHETIC_WITHDRAWAL"
DSIG_THREADS=2 python3 -B dreggference/scripts/p3_privacy.py \
  --deps "$DEPS" --plan "$PLAN" --folded --rate 8 "$PUBLIC_TRANSFER" "$PUBLIC_WITHDRAWAL"
```

The Lean file needs only warm core dependencies and can be checked with
`lake env lean -j1 Dreggference/Evm/P3Privacy.lean` from dreggference/lean.
No privacy or soundness tier changed.

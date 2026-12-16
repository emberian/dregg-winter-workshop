# Salted commitment bridge for DirectP3Lab

The standard Plonky3 hiding MMCS fits the binary WHIR commitment API. A
host-only probe compiled against the existing release dependencies and ran a
2^23-bit rate-5 commitment, opening and verification. There is no need to
replace the binary encoder to try salting. This is an implementation result,
not a zero-knowledge result or a change to the accepted payment profile.

This review uses Plonky3 revision `0d803737b681774186cd283b1fd2d8e493655c82`,
its warm libraries in `/tmp/dww-p3.xaBHIh/target/release/deps`, and the local
source. It leaves the active Plonky3 tree and direct prover untouched.
The existing [fixed-tape result](p3-privacy.md) still does not cover hashes or
Fiat–Shamir.

## Working API and ownership

The probe's replacement for `keccak64::Mmcs` is:

```rust
type H = MerkleTreeHidingMmcs<
    Poly64, u8, keccak64::Hash, keccak64::Compress, StdRng, 2, 32, 4
>;
type Pcs = BitCommitment<Poly64, Poly192, H, keccak64::Challenger>;
```

`BitCommitment::new(..., |cap| H::new(hash, compress, cap, rng))` accepts this
without a new encoder. The binary domain implements `Encoder`; its row sink
is an optimization, not a concrete Merkle-tree type requirement.
`Mmcs::commit_matrix_streamed` defaults to producing the whole matrix and
calling ordinary commit. The hiding wrapper uses that fallback, so fused
encoding/leaf hashing can be lost. Measure this performance cost before
optimizing. The wrapper retains each original matrix as the left side of
`HorizontalPair<M, RowMajorMatrix<Poly64>>`, and stores random salt columns
on the right. `get_matrices` exposes only the left side. Salt is appended
**after encoding**; encoding random salt as extra message columns would
change the hiding distribution and is not this construction.

The extension adapter flattens each Poly192 value to three Poly64
coordinates before handing the row to H. The salt stays four Poly64 values,
not four extension elements. Both base and extension commitments therefore
get 32 salt bytes per row. All three trees need the wrapper.

The hiding MMCS `MultiProof` is
`(Vec<Vec<Vec<Poly64>>>, PrunedMerklePaths<u8, 32>)`: salts indexed by query,
then committed matrix, then salt element. Ordinary opened rows exclude
salts. Its commitment has the same Merkle-cap type as the ordinary MMCS;
that type alone does not distinguish profiles.

The RNG is locked only while drawing salts; hashing occurs after release.
Cloning draws a new RNG seed rather than copying the stream. Nevertheless,
recreating the constructor with the same seed reproduces the same commitment
for the same data, as the probe explicitly demonstrates. A trait bound
`CryptoRng` supplies no fresh entropy by itself. `BitCommitment::new` takes
an `Fn` factory and may try several parameter choices: do not silently
reset a production stream inside that factory. Use a factory that derives
fresh independent child seeds from one proof-session RNG, or construct
once from already selected public parameters.

A wallet implementation should take one fresh OS/browser seed per proof
attempt, derive independent mask and salt streams with versioned labels,
and never expose this seed in transcript or diagnostics. Repeated opening
of a stored commitment must retain the original salts so its paths verify;
it also accumulates algebraic disclosure. The current fixed-tape mask budget
covers one reading, not arbitrary repeated openings. For separate proofs,
regenerate masks and salts together. Do not retry a failed rank screen with
old masks, restore RNG state from a snapshot, or reinitialize each tree with
the same seed. Define failure and retry behavior in the privacy experiment.
Verifier-side dummy RNG initialization is safe only because verification
never invokes commit; keep that constructor separate from the prover API.

## Concrete profile integration

Introduce a new profile, not an in-place reinterpretation of DWWP3N01:

1. Replace all `keccak64::{Mmcs,ProverData,OpeningProof}` aliases in a new
   native PCS module with H, `BooleanWhirData<K,F,H>` and
   `BooleanWhirDeferredProof<K,F,H>`. Retain canonical postcard decode and
   re-encode checks. The wire cannot keep reading `b.proof.sibling_hashes`:
   paths are now `b.proof.1.sibling_hashes`, salts are `b.proof.0`.
2. Give `Tree` an explicit salt payload and fixed salt width; keep algebraic
   rows separate. Verify one salt batch per query, one matrix per batch,
   and exactly the configured salt width. The packet's query order must
   match WHIR's retained draws. Duplicate positions must have identical
   values **and salts**, while the pruned path frontier deduplicates them.
   An alternative codec sends salts only for distinct positions and expands
   them before verification, but this needs a specified canonical mapping.
3. Allocate a new program/key tag and bind profile, salt width, hash rules,
   layout, rate, statement, and commitment before gate challenges. Bind
   a distinct profile identifier into the PCS transcript too; the current
   native challenger starts with an empty input buffer and the generic
   MMCS type does not add a hiding identifier. Version the Rust and Lean
   transcript implementations and the Python tape replay together.
4. Specify disjoint Keccak input domains for leaf, internal-node and
   Fiat–Shamir operations. A prefixed leaf/node hasher is a further change
   beyond the probe's stock SerializingHasher and compression. Include
   matrix/row geometry and unambiguous framing in the profile definition.
   Do not claim BCS equivalence from renaming a packet header alone.
5. In Lean/EVM `P3Merkle.insertLeaf`, hash the algebraic row followed by its
   salt (and any newly specified domain prefix). Currently it hashes only
   128 base-row bytes or 384 extension-row bytes. Separate the arithmetic
   row width from authenticated width and adjust frame/sibling offsets,
   exact length checks, copy buffers, and folded-advice plumbing. The
   sibling path count and tree heights do not change solely from salting.
   Four Poly64 salts add 32 bytes per serialized query per tree, before
   framing; eight add 64. Obtain actual gas measurements after codec work.
6. Rebuild browser/WASM entropy ingress and verifier assets together.
   Native, EVM, and any Solana verifier/adaptor must select the same profile
   and authenticate the exact same bytes. An adaptor that only binds a
   public statement or transaction hash must still bind the new verifier
   identity/key; passing new bytes to an old verifier is not migration.
   Solana packet/account chunking, compute, rent and Keccak syscall costs
   need measurement for the new payload; the host probe establishes none
   of those limits. No live-chain migration is part of this review.

The hiding MMCS does not override `proof_geometry`; it inherits `None`.
Consequently callers using `proof_shape`/proof ceilings need new salt-aware
geometry support or an explicit bounded codec calculation, not the ordinary
MMCS's byte estimate. The host commit/open/verify path does not require this
metadata, which explains why it runs despite that integration gap.

## Security statement to pursue

The [BCS IOP compiler](https://eprint.iacr.org/2016/116), Sections 3.2 and
7.4, requires privacy of authenticated paths, not merely hiding of a root.
Its Theorem 7.1 and Lemma 7.5 preserve statistical honest-verifier ZK of the
underlying public-coin IOP in an **explicitly programmable random oracle**
model. Soundness additionally uses restricted state-restoration soundness.
The paper's concrete leaf construction uses `2λ` random salt bits for a
`λ`-bit oracle output. Thus its displayed privacy bound
`z(x) + p(x) * 2^(-λ/4 + 2)` cannot simply be assigned to the four-element
probe at Keccak-256. Even the paper's bound with λ=256 is a loose roughly
62-bit exponent before the proof-length factor, not a 104-bit privacy
certificate. The existing 104-bit PCS parameter targets a different claim.

Two actionable choices are:

- Use eight Poly64 salt words (512 bits) and explicitly map the implementation
  to the BCS construction, including framed/disjoint oracle roles and its
  simulator. Then assess whether its bound is adequate or tighten it.
- Keep four salt words (256 bits) and prove a separate computational-ROM
  authenticated-path simulation bound, parameterized by the adversary's
  oracle-query budget, total leaves, opened rows and sessions. Include
  salt guessing, hash collisions and oracle-programming collisions, plus
  the PRG replacement advantage. This may give a more appropriate concrete
  bound, but that reduction has not been supplied here.

Neither choice proves the required underlying IOP privacy. Remaining inputs
are: a complete measurement map for every public message and queried row;
a simulator under the actual adaptive public-coin schedule; an
instance-independent bad-tape/abort bound (or simulation of aborts);
fresh independent ideal masks and salts before the PRG hybrid; and a
compiler proof matching the real nested gate/wiring/ring-switch/WHIR
transcript. The fixed-tape coupling is useful toward the first two inputs
but cannot be conditioned on witness-dependent roots. Public rank checks
alone give no bound on failure or selective abort. Computational seed
expansion also prevents directly calling the deployed distribution
statistically identical to independent uniform field words.

A classical ROM reduction would not establish quantum-ROM security.
Concrete Keccak must be an explicit idealization/assumption. Timing,
rollback, memory disclosure, delivery metadata, and transaction linkage
remain outside this theorem. Salts revealed with openings never hide the
opened values themselves.

## Executable evidence and alternatives

Run the bounded native probe without Cargo or dependency rebuilding:

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/p3_salted_probe.py \
  --deps /tmp/dww-p3.xaBHIh/target/release/deps
```

The source uses public, deterministic test seeds and a synthetic constant
bit table. It checks salt retention, fresh and cloned commitment separation,
a seed-reuse negative control, pruned multi-opening verification, altered
salt/value/width rejection, and binary WHIR at the payment's 23-variable,
rate-5 shape at a non-Boolean point, canonical postcard round-trip, and
rejection of an altered final extension-opening salt. Both probe stages
passed on 2026-12-15. It does not read credentials or create payment packets.

The recommended next implementation is an isolated salted profile using
this working stock API. If a different dependency revision requires a
concrete unsalted tree or loses required streaming performance, first
materialize `encode_batch_borrowed` and call H's ordinary `commit_matrix`;
that preserves the codeword and gives the same salt semantics. To recover
streaming, pre-draw a row-indexed salt matrix outside hashing workers and
hash each completed row with its assigned suffix; retain the unsalted
matrix and salts for opening. Never draw from a shared RNG in worker order
or hold its lock across parallel hashing. Prefer adding a generic
streamed-commit implementation to the hiding MMCS over forking the binary
encoder. Another option is a separate row commitment wrapper with explicit
salt bytes, but then pruned proof, width checks, extension flattening and
proof geometry must all be implemented and tested anew.

Research grounding: `~/swarm/research.py kagi` located the BCS compiler and
later ROM work; the specific claims above were checked in the locally
archived `~/paperbin/2016-bcs-interactive-oracle-proofs-2016-116.txt`,
Sections 3.2, 7.1 and 7.4. This document makes no claim from search snippets.

# witness-enc

Witness encryption to Boolean quadratic systems (BQS) on BN254, written from the paper
*Praxis: Practical Witness Encryption for NP* (Tse, Vanjani, Vesely, ePrint 2026/2971,
Figures 9 and 10). A ciphertext is made for a public statement and opened by anyone who holds a
witness for it. No trusted party is involved: setup is deterministic and has no secret.

The crate also has relation front ends:

- `sha256`: SHA-256 preimages, with the carry-linear encoding (26,525 unknowns for a one-block
  message);
- `xorand`: panzk's XOR-AND circuits (Lean `PanZk.Zkvm.XorAnd`), so the SHA-256 circuit covered by
  `sha256_xorand_sound` can be encrypted to;
- `escrow`: "a leaf under this meter-signed Merkle root is a telemetry batch outside the
  envelope", which is aikwua's `Within` negated, under an RFC 6962 or one-compression Merkle tree;
- `horn`: positive Datalog (dsig-v2's `Dsig.Datalog.Positive`) over public facts and secret facts
  committed by SHA-256. The statement is "there are secret facts with this commitment under
  which the goal is derivable in at most `T` steps". With every fact public, derivability is
  decidable, and witness encryption would amount to publishing when true.

This is a research implementation. Nobody has audited it. Read **Security** before you escrow
anything with it.

## Using it

```rust
use witness_enc::{escrow, params::Params, scheme};
let (statement, _) = escrow::build(&st, None)?;           // public: root, depth, meter, epoch
scheme::encrypt(&statement, &Params::table4(), &key, &mut out, &mut rand::rngs::OsRng)?;
// later, whoever holds a violating batch and its path:
let (statement, w) = escrow::build(&st, Some(&evidence))?;
let (outcome, report) = scheme::decrypt(&statement, &Params::table4(), &w.unwrap(), &mut ct, &Default::default())?;
```

`src/bin/we_escrow.rs` runs the escrow end to end and prints sizes and timings as JSON.

## Security

**What the security rests on.** These are the paper's assumptions, at its Table 4 parameters
(`Params::table4()`):

- the **generic bilinear group model** for BN254 (Definition 3.1). The concrete attack this
  model does not capture is a discrete logarithm in `G_T` by the special extended tower number
  field sieve, estimated at about 2^103 operations for BN254;
- the **random oracle model** for the two hashes. `H_seed` expands the MSIS matrix from a
  seed, and `H_key` derives the key stream from `[kappa]_T`. Both are SHAKE256 with domain
  separators of this crate;
- **Module-SIS** `MSIS_{k,l,beta}` over `R_q = F_q[Y]/(Y^64 + 1)` with `k = 71`. The paper's
  lattice estimate is about 2^103.5. Its reductions lose about 4.5 bits against that estimate;
- **admissibility** (Section 5.4). `params::Layout::new` computes (P1), (P2) and (P5) exactly
  for each statement at Table 4, in `admissible.rs`. (P5) is the bound `E` of Definition B.1,
  evaluated in rational arithmetic over the statement's own label counts. A layout that fails
  any of the three is refused; for example, a statement with fewer evaluation points than the
  4,608 forms fails (P1). (P3) and (P4) are the inverse theorem's conditions and
  `24 beta^4 < q^3`. They depend on the statement only through `N`. With the paper's pinned
  certificate they hold up to **391,693** unknowns, and `Params::admit` refuses anything
  larger. This crate does not recompute that certificate. The 391,693 figure comes from an
  earlier probe, which ran another implementation's checker with the paper's rational
  constants.

Under these assumptions the paper proves extractability with error about `(Q + 1)/2^101`
plus the MSIS advantage, for adversaries making `Q < 2^100` queries (Corollary 5.10).

**Not post-quantum.** BN254 pairings fall to Shor's algorithm. A ciphertext published today
can be opened by anyone who later has a large quantum computer. So escrow **per-epoch
symmetric keys**, never a long-term secret, and assume that every ciphertext will eventually
be read.

**What this implementation adds or changes.**

- The first 32 bytes of `H_key`'s output are published as a check value, and the rest masks
  the message. In the random-oracle model this is one oracle with a longer output, so the
  check value is uniform until `[kappa]_T` is queried. It lets a decryptor tell a recovered
  key from garbage. The paper publishes no check value.
- The search names `G_T` elements by sign class, using the `F_{p^6}` part of a norm-one
  element. The search table holds fingerprints of that name taken from two limbs, not the
  paper's random linear form. A fingerprint match is always confirmed by a full scalar
  multiplication, so a collision costs time and never gives a wrong answer. A malicious
  encryptor could choose elements whose fingerprints collide often and make decryption
  slow.
- The ciphertext layout is this crate's own. It binds the statement digest, the parameters
  and the message length.

**What a decryptor should know.**

- Decryption is not constant-time. Its running time depends on the witness: the Boolean sums
  depend on its ones, and the search length depends on `r(w)`. Do not decrypt where an
  adversary can time you, if the witness must stay secret.
- A malformed ciphertext can make whether decryption succeeds, and what it returns, depend
  on any bits of the witness the encryptor chooses. For example, it can put the whole
  combination on `w_i`, so that decryption succeeds exactly when `w_i = 0`. A decryptor
  cannot check that a ciphertext is well formed. Publishing the encryption coins would let
  anyone re-encrypt and compare, but the coins determine the key, so that publishes the
  secret. Checking would need a zero-knowledge proof of well-formedness from the encryptor,
  which this crate does not have. So treat the outcome of decrypting an untrusted
  ciphertext, and anything you publish from it, as revealing your witness. In the escrow
  this costs nothing: the witness is a violating batch, which its holder means to expose.
- Points are decompressed with full subgroup checks (`DecryptOptions::validate_points`).

**What the escrow statement does and does not cover.** The meter's signature on the root is
checked by the encryptor, before encrypting and outside the statement. The statement
quantifies over batches under one root, one meter and one epoch. Batches the meter never
saw are outside it. The tree has exactly `2^depth` leaves, so the meter must pad a short
epoch with batches that are within the envelope.

## Parameters and sizes

`Params::table4()` is the paper's Table 4: `d_R = 64, k = 71, n = 4608, K1 = 192, K2 = 12,
c0 = 5, g = 1,736,375,024,658,487, J = J' = 11`. `Params::insecure_toy()` is for functional
tests only. `params::ciphertext_bytes` counts the layout exactly, and the escrow binary checks
the written file against it.

Measured sizes and timings are recorded in `notes/witness-encryption.md` at the repository root.

## Open items

- The admissibility certificate is not recomputed here (see above). Neither is a larger-N
  certificate, which would need the inverse theorem's conditions (I1) to (I6) of the paper's Lemma B.7
  and (P4) of Lemma B.9.
- Lean proofs of the front ends. `lean/WitnessEnc/XorAndBqs.lean` proves the XOR-AND
  translation sound (`toBqs_sound`): a solution of the system gives a circuit assignment
  satisfying panzk's `Sat` with the fixed inputs and the required outputs. With panzk's
  `sha256_xorand_sound` this covers SHA-256 compression statements built from panzk's
  circuit. An ignored Rust test compares `xorand.rs` with the Lean definition constraint by
  constraint. Still unproved:
  - the converse (honest assignments satisfy the system);
  - `WellFormed` of panzk's circuit inside Lean (panzk's parser checks it at run time);
  - the carry-linear SHA-256 encoding, the escrow relation and the Horn relation.

  The Rust tests check each front end against a native reference (`sha2`,
  `sha2::compress256` with panzk's evaluator, `escrow::holds`, `horn::holds` with a
  least-model evaluator). For SHA-256, XOR-AND and the escrow, they also check that no single
  unknown of an honest assignment can flip alone (`Bqs::free_single_flips`). The envelope
  comparator is checked exhaustively.
- The search does one full `G_T` multiplication per giant step. The paper's XTR-style trace
  recurrence (6 base-field multiplications per candidate) is not implemented.
- The whole scheme has not yet been cross-checked against an independent implementation.

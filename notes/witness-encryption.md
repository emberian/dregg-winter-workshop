# Witness encryption: the crate, the Merkle-root escrow, and what lies past the certificate

The crate is `crates/witness-enc`. Its README states what the scheme assumes and what a
decryptor exposes. This note records the design choices, the costs and the measurements.

## What exists

- **The scheme.** Praxis (ePrint 2026/2971), Figures 9 and 10, written from the paper on
  arkworks BN254. It is the direct BQS route, so there is no Groth16 setup and no trusted
  party. The earlier probe ran an outside implementation, which has no license, so we could
  neither vendor nor depend on it. This crate is our own code.
- **Relations.**
  - SHA-256 preimages, with the carry-linear encoding: 26,525 unknowns for one block;
  - panzk XOR-AND circuits, pinned to the panzk revision whose Lean `sha256_xorand_sound`
    covers the SHA-256 circuit;
  - the escrow statement: "a leaf under this root is a batch of this meter and epoch outside
    aikwua's envelope", over an RFC 6962 tree or a one-compression tree.
- **Tests** run on toy parameters, which have no security. They cover:
  - round trips with two different witnesses;
  - a non-witness forced through the decryption path, which is refused;
  - group elements that do not depend on the message;
  - every chunk path;
  - each front end against a native reference: `sha2`, `sha2::compress256` with panzk's
    evaluator, and `escrow::holds`. Every single-unknown flip of an honest assignment must
    break a constraint.

## Escrow design

The meter commits to `2^depth` batches per epoch with a Merkle tree and signs the root. The
encryptor checks the signature, then encrypts a fresh per-epoch key to the statement. The
signature stays outside the statement for two reasons:

- P-256 verification in a BQS needs millions of unknowns;
- the encryptor runs after the root exists, so it can check the signature itself.

A standing commitment, made before the root exists, would need the signature inside the
statement (see the last row of the options table).

Each leaf is RFC 6962's `SHA-256(0x00 || batch)`. A batch is `"AKW1" || meter || epoch ||
16 samples`, 45 bytes, so the leaf hash is one compression. The meter and epoch are constants
of the statement.

## Past the certificate ceiling (391,693 unknowns at Table 4)

| option | what it buys | cost | status |
|---|---|---|---|
| one-compression nodes (`NodeHash::Compress`) | about half the unknowns per level: depth 13 instead of 6 in one ciphertext (16 samples per batch; RFC 6962 depth 7 is N = 391,892, 199 over) | the meter must build its tree this way; the tree rests on the compression function | built, tested |
| split at a cut level (`escrow::split`) | any depth: one ciphertext per subtree, same key | 2^(depth − cut) ciphertexts; the meter publishes the cut level's nodes, and the encryptor checks they hash to the root | built, tested |
| a new certificate at larger N | up to the 1,209,788-unknown hard bound at 100 bits, about 3x | recompute conditions I1 to I6 of Lemma B.7 (and P4, Lemma B.9) with new constants. This is the paper's own machinery, not implemented here | not built |
| hash-based meter signature inside the statement | a ciphertext made before the root exists | Lamport over SHA-256 is about 256 compressions (6.8 M unknowns) and WOTS+ is hundreds. Neither fits even the hard bound | not built; per-epoch encryption after signing avoids it |

Measurements: pending the box run (see below).

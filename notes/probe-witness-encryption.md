# Probe: witness encryption (Praxis) on our relations

**Verdict: needs X.** Encrypting directly to a hash relation works at the paper's 100-bit parameters,
with no trusted setup. We measured one SHA-256 preimage statement end to end: 0.56 GiB of
ciphertext, 38 s to encrypt and 53 core-minutes to decrypt. The treaty-escrow use does not fit yet,
for two reasons:

- by our estimate, the meter's P-256 signature is far too large for the direct route;
- the Groth16 route that fits any relation brings back a trusted party who can decrypt every
  ciphertext.

What it needs is in the last section.

Source idea: §1 of the outside model's note (`gemini-7-0702-fresh-ideas.md`), "Zero-custodian
conditional secrets": witness-encrypt escrow keys or bounties to a Horn or SHA-256 relation.

## The paper and the code that exists

Tse, Vanjani and Vesely, *Praxis: Practical Witness Encryption for NP*, ePrint 2026/2971.

- Praxis encrypts to a **Boolean quadratic system (BQS)**: quadratic equations over F_q, where q is
  BN254's group order, in N Boolean unknowns (§1.1). Ciphertext and encryption are O(λ²N). The
  decryption search is O(2^{λ/4}·N^{1/4}).
- **Two ways to use it.**
  1. Encrypt to a *Groth16 verifier* with SP1's key. This serves every relation at 7.88 GiB. It
     rests on an honest Groth16 setup: "whoever ran the setup and kept its trapdoor can … decrypt
     every ciphertext made for this key" (§6.1). The paper's encoder of the verifier, with
     N = 391,693, is not published. Only its Lean proofs are (`psivesely/praxis-lean`).
  2. Encrypt **directly to the relation's own BQS**. "Praxis's Setup is deterministic, with no
     secret" (§6.1), so this route has no trusted party at all. Security rests on the bilinear
     generic group model, random oracles and Module-SIS. It is not post-quantum.
- **Independent implementation.** `matthewdgreen/praxis-witness-encryption` (Rust, arkworks BN254).
  It accepts an arbitrary sparse BQS. Its own Groth16-verifier encoding comes to N = 3,367,714, over
  the paper's admissibility ceiling of 1,209,788 unknowns at 100 bits. So it drops to a 98-bit
  profile with a 70.9 GiB ciphertext, and at the time of writing its full-size decryption had not
  finished. Two other repositories exist: a Go demo at toy tiers, and an empty repository.

## Falsifier and result

Before running anything we wrote down what would kill the idea: the direct route fails to round-trip
at the paper's parameters, or a single SHA-256 statement needs more than about 5 GiB or more than a
day to decrypt.

**Our relation as a BQS.** `probe/we/sha256_bqs.py` encodes "there is a 55-byte m with
sha256(m) = h":

- XOR3 and majority share one linear constraint, a + b + c = s + 2m.
- Ch is one product.
- Each addition mod 2^32 is one linear constraint with Boolean carries.

One compression comes to **N = 26,525 unknowns, 11,160 constraints, F_max = 1 and 97,526
nonzeros**. The paper's Groth16 verifier, by comparison, has 391,693 unknowns and 2^30 nonzeros. The
checks in `test_sha256_bqs.py`:

- agree with hashlib at six lengths;
- refuse the honest witness under three flipped digest bits;
- flip each of the 26,525 unknowns of an honest witness and confirm a constraint breaks every time,
  so no unknown is free.

**Size model.** `probe/we/praxis_size.py` transcribes Proposition 5.7. It first reproduces the
paper's statement: D = 3,861,007, Δ = 351,001, 2^27.2 G1 and 2^25.8 G2 elements, 7.90 GiB against
the stated 7.88, and 2^34.2 multiplications to encrypt. Ciphertext grows at about 21.5 KB per
Boolean unknown.

| SHA-256 compressions | N | ciphertext |
|---|---|---|
| 1 | 26,525 | 0.56 GiB |
| 4 | 106,100 | 2.15 GiB |
| 8 | 212,200 | 4.28 GiB |
| 14 (largest under the paper's certificate) | 371,350 | 7.5 GiB |

**Admissibility.** We ran the independent implementation's exact checker (`praxis/security.py`)
with the paper's pinned rational certificate. At N = 26,525, P1, P2 and P5 hold, and every I1–I6
clause holds. Searching over N, the certificate's I3 clauses hold up to **exactly N = 391,693, the
paper's own N**. Beyond that a new certificate is needed. The hard ceiling of 1,209,788 at 100 bits
caps even a new certificate at about 45 compressions.

**Round trip** (`probe/we/run_praxis.sh`, a 24-core Linux workstation, `-C target-cpu=native`, 8 threads,
backend at `7962a47`, the paper's Table 4 parameters with k = 71, n = 4,608 and g ≈ 2^50.6):

| step | result |
|---|---|
| encrypt | 598,574,544 B ciphertext (the model's group elements come to 598,574,432 B; the other 112 B are the seed, masked message and header), 37.7 s wall, 290 CPU-s, 17 MB RSS |
| decrypt, honest witness | 25 min 6 s wall, 3,181 CPU-s, 2.5 GB RSS; plaintext recovered (`ROUNDTRIP OK`) |
| decrypt, one flipped witness bit | refused by the engine's constraint pre-check (not a cryptographic test) |

Other tenants pushed the box's load from 5 to 24 during decryption, so the wall time is pessimistic.
The CPU time is the figure to use. Decryption is dominated by the search (about 2^31.0
multiplications at this N by the paper's count). This implementation spends about 1.3 µs of CPU for each
multiplication in the paper's count, where one BN254 field multiplication takes tens of nanoseconds
(not measured here). So the code is well off the paper's operation count. By the paper's model the
search grows as N^{1/4}: about 2× from N = 26,525 to 391,693. The linear part grows with N, so
expect one to a few core-hours per decryption with this code across the certified range. Only the
smallest point was measured.

## Does a concrete use fit?

- **Treaty escrow on a meter-signed batch** (aikwua-telemetry): not directly. The meter signs with
  ECDSA P-256. We have not written that encoding. Our estimate is that verifying it in a
  BN254-scalar-field BQS needs on the order of 5,000 non-native 256-bit multiplications, each
  costing hundreds of Boolean unknowns (product and quotient bits), so a few million unknowns. That
  is past the 1.21 M ceiling at 100 bits, and far past the certified 391,693. Encoding it would
  settle the number, but nothing short of a several-fold saving changes the conclusion. The Groth16
  route would take the signature, but it brings back exactly the trusted party the escrow was meant
  to remove: whoever holds the setup trapdoor decrypts every escrow.
- **Escrow on a Merkle-committed violation**: this fits, at small depth. Say the meter signs a
  SHA-256 Merkle root R over a window's batches, and the encryptor checks that signature outside the
  statement. Then the statement is "there is a leaf under R, with its path, whose batch is outside
  the envelope". A standard SHA-256 node hashes 64 bytes, which is two compressions:
  - the first, from the fixed IV, costs about 26.6k unknowns;
  - the second, from a variable state over the constant padding block, costs 19,336 (measured with
    `sha256_bqs.compress`);
  - the left/right selection costs about 0.5k.

  That is about 46.5k unknowns per level, so under the paper's certificate the path can be about 7
  levels deep (128 batches per window). A tree whose nodes are one raw compression, with no padding
  block, costs about 27k per level, which allows depth about 13. Either way the ciphertext is about
  7–8 GiB. This changes the meter, which must commit to a Merkle root rather than sign each batch,
  and the automaton must also be encoded as a BQS.
- **Theorem bounty** (a payout to whoever holds a Lean proof): only through the Groth16 route, with
  a Lean checker inside a zkVM. That is the trusted-setup route again, and its 7.88 GiB figure rests
  on the paper's unpublished encoder.

The use itself is thin. Whoever holds the violating batch can usually just show it to the inspector,
who can check it. Witness encryption pays off only when no one can be trusted to release the escrowed
key K, even after seeing valid evidence. In the treaty setting that is a commitment device ("our
inspection key is released to anyone holding proof of our violation"), not a verification tool.

## What would change the verdict

Promote, and build the Merkle-violation escrow into aikwua, when all of these hold:

1. a party in the treaty design wants a custodian-free release of a key on violation evidence;
2. the meter design adopts signed SHA-256 Merkle roots over batches;
3. we accept a non-post-quantum, generic-group assumption for that key.

The build would be:

- a BQS for Merkle path plus envelope automaton, generated from the same automaton the Lean
  theorem `envDescriptor_sound` is about, with a Lean proof that the BQS's Boolean solutions are
  exactly the relation's witnesses;
- the end-to-end round trip on a quiet box;
- an independent review of the Rust backend, or our own implementation, before any real key is
  escrowed.

Kill instead if the treaty design keeps per-batch P-256 signatures and no Merkle commitment.

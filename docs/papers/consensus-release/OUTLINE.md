# Release on Consensus: post-quantum encryption to the decisions of a BFT chain

Outline, 20 December 2026. Working title. Nothing here is implemented or proved yet.

## Thesis

A sender should be able to encrypt a message to a future decision of a chain: "round t finalizes outcome X". The message opens for everyone when that outcome finalizes, and stays sealed under every other outcome. We want this post-quantum and stateless (validators never see ciphertexts), with secrecy that fails only when consensus itself fails, and early or conflicting release that is provably slashable.

Classical versions exist: tlock over drand, McFly, Delorean (which ties release to smart-contract conditions and couples it to consensus votes). All use BLS or pairings, and drand's documentation says no post-quantum threshold IBE is available to replace them.

## Model

- **Slots.** A slot is (round t, outcome X). The outcome is whatever a predicate over finalized state yields: a block height reached, a batch settled, a price band crossed, a heartbeat missed.
- **Senders** encrypt offline to a slot, without contacting validators.
- **Validators** hold shares of per-slot secrets. When X finalizes at round t, every honest validator releases its share for (t, X) and for no other outcome of round t.
- **Secrecy.** The message stays hidden against any coalition smaller than the release threshold. Choose the threshold equal to the consensus quorum (2f+1 of 3f+1), so early release requires the same corruption that would already break safety. No trust is added beyond the chain's.
- **Liveness coupled to consensus.** A vote for the block that finalizes X must carry the voter's release share for (t, X), as in Delorean's use of CometBFT vote extensions. Release then has the same liveness as finality.
- **Accountability.** A share released before finality, or shares for two outcomes of one round, is self-proving evidence. Colluders who decrypt early must exchange shares, so any one of them can turn in another's share for a bounty. This makes collusion unstable but does not make it impossible. Wu (eprint 2026/2273) studies the private-fork version of this problem.

## Construction A: per-slot ML-KEM keys (post-quantum today)

1. Validator j holds `master_j`. The key for slot s comes from `seed_{j,s} = PRF(master_j, s)` through ML-KEM key generation, which is deterministic from a 64-byte seed. Validator j commits a Merkle root over its per-slot encapsulation keys for an epoch and makes the keys available.
2. To encrypt to slot s: a fresh key K seals the body under a committing AEAD. K is Shamir-shared t-of-n, and share j is wrapped to `pk_{j,s}`.
3. To release: validator j publishes `seed_{j,s}`, which is 64 bytes. Anyone regenerates the key pair, checks the public key against j's root, unwraps share j, and reconstructs K from any t shares.
4. Evidence: a seed for slot s, together with j's Merkle path, proves that j released s.

Sizes (to measure): one ML-KEM-768 ciphertext per validator, about 1.1 KB, so about 110 KB at n = 100. Two reductions to evaluate:
- Multi-recipient KEM with a shared public matrix (Katsumata et al., ASIACRYPT 2020, from memory): the shared part is sent once and each recipient adds about 100–200 B. This departs from FIPS 203 key generation.
- A committee sampled per epoch for chains with thousands of validators.

Closest prior work: lythiumseal (per-member ML-KEM-768 + GF(256) Shamir + committing AEAD, unaudited). It does per-ciphertext threshold decryption, so members see and process every ciphertext, and it has no conditions. Construction A is stateless and indexed by slot.

## Construction B: constant-size ciphertexts (research)

This is threshold GPV identity-based encryption with identity = slot. Senders derive the slot's key from public parameters, and the ciphertext size does not depend on n. Extraction routes:

- **Boneh–Laufer–Tas (eprint 2025/1254):** lattice batch IBE with a two-round preimage-sampling protocol for a secret-shared trapdoor (Waters–Wee–Wu sampler). Built for encrypted mempools. **Read in full first.**
- **Albrecht–Lai–Lapiha–Woo, Partial Lattice Trapdoors (eprint 2025/367, in paperbin):** non-interactive threshold extraction. Their open problems are the research content here: trusted setup, a super-polynomial modulus from noise flooding (their Remark 1 suggests elLWE as the fix, the same tool PQ-WOMBAT uses), preimages linear in t and parameters quadratic in t, and each releaser must know the other releasers.
- **Bendlin–Krehbiel–Peikert (eprint 2013/419):** threshold GPV trapdoor generation and sampling, robust, with offline precomputation.

Kavousi–Seres (eprint 2025/443) build the matching lattice witness encryption over GPV, with an optional Ring-LWE homomorphic mode that reveals only aggregates. They treat thresholdization as "orthogonal … and abstracted away", so their post-quantum scheme assumes one holder of the master trapdoor. Construction B fills that gap for a validator set.

## Applications (each one closes a gap in our market work)

1. **Who learns first.** Parties in a dishonest-majority MPC encrypt their last-round shares to (batch t, settled). Walking away after the batch finalizes gains nothing. This avoids Cleve's impossibility by using the chain's honest-majority resource, with no extra committee.
2. **Content-blind admission.** Orders are encrypted to (freeze round, finalized), so the book's contents open only after it is frozen. Nobody can censor by content. This is a post-quantum encrypted mempool, and stateless.
3. **Outcome-conditional settlement.** Liquidation fallbacks, dead-man switches, refund-or-deliver for cross-chain fills. Each is a resolution with pre-committed outcomes.
4. **Sealed-bid batches.** Bids open together at the close round.

## Evaluation plan

- Rust implementation of A using ML-KEM-768, SHAKE256 and a committing AEAD. Measure ciphertext size, encryption, release verification and reconstruction for n in {16, 100, 400, 1000}, with and without the multi-recipient KEM and committee sampling.
- Coupling to finality: a CometBFT simulation (or a Solana-style vote path) where a vote without the release share is invalid. Measure the added vote bytes and the latency to the first decryption.
- Evidence: an on-chain check of a released seed (key regeneration costs too much compute for a Solana program; use a fraud proof or a hash commitment of each public key per slot instead).
- For B: concrete parameters from the partial-trapdoor or Boneh–Laufer–Tas route, and a size comparison with A.

## Related work found (20 December 2026, mostly abstracts)

| Work | What it gives | Gap |
|---|---|---|
| tlock (2023/189), drand | time-lock via threshold BLS IBE, deployed | pairings; time only |
| McFly (2022/433) | witness encryption to a future committee BLS signature | pairings |
| Delorean (ChainSafe, 2024 hackathon) | contract-programmable release conditions; liveness coupled to CometBFT vote extensions | BLS; prototype not threshold (all validators sign) |
| lythiumseal (2026 repo) | per-member ML-KEM + Shamir + committing AEAD | stateful per-ciphertext decryption; no conditions; unaudited |
| Kavousi–Seres (2025/443) | homomorphic signature-based witness encryption, lattice and Ring-LWE variants | thresholdization abstracted away |
| Boneh–Laufer–Tas (2025/1254) | lattice threshold batch IBE, two-round shared-trapdoor sampling | mempool framing; concrete costs unknown to us |
| Agarwal–Babel–Das–Gilkalaye (2025/2048) | time-lock encrypted storage: requires inclusion and time | black-box threshold IBE; post-quantum not stated |
| BTE line (2024/1575, 2026/754, 2026/2463) | batched threshold encryption for mempools; Tree-BTE has a partial RLWE version (0.89 MB per ciphertext) | per-batch decryption by the committee |
| Wu (2026/2273) | slashable secrecy for witness encryption over Ethereum finality | witness KEM uninstantiated |
| Albrecht et al. (2025/367), Bendlin–Krehbiel–Peikert (2013/419) | threshold lattice trapdoors | building blocks, not the system |
| Threshold ML-KEM via MPC (2026/2220), Ladon (S&P 2027) | standard-compatible threshold decapsulation | 145–290 MPC rounds; per-ciphertext work |

## Novelty and risks

We found no work that combines all of: post-quantum, stateless release, slots indexed by consensus outcome, release coupled to votes, and slashable early or conflicting release. Each piece has a close relative. Construction A on its own is a modest systems contribution. The paper is stronger if B gets concrete parameters, or if the accountability argument (collusion is unstable because colluders must exchange shares) is formalized.

Before claiming novelty, read in full: Boneh–Laufer–Tas, Agarwal et al. 2025/2048, Tree-BTE's RLWE section, and Boneh–Partap–Rotem on accountability for threshold decryption (CRYPTO 2024, from memory). Also search the NIST threshold-call previews for timed-release entries.

## Open questions

- Can release shares for B be made verifiable without revealing the releaser set (their "indistinguishability of reconstructed preimages" problem)?
- What is the right outcome predicate language? It should match the generalized resolution conditions in the DreggFi work: shape fixed at founding, at most one outcome admitted, a deadline with failure as an outcome.
- Fork handling: a release share must name the finalized block, not just (t, X), so a share given for a private fork is evidence against its signer.

# L10: Threshold-reveal certificates and Quantumglow

Tags: [READ] = I read it in the cited source; [CLAIMED] = a source or third party asserts it and I did not verify it; [INFERRED] = my own reasoning or arithmetic.

Sources used (all copies in `dl/` under this directory):
- Alpenglow whitepaper v1.2, 29 July 2026 (Kniep, Sliwinski, Wattenhofer). Copied from `~/paperbin/2026-alpenglow-whitepaper-v1.2.pdf`, with a `.txt` alongside. Page numbers below are the printed page numbers.
- DQS: arXiv 2607.17700 (`~/paperbin/2026-bft-post-quantum-distributed-quorum-signatures-2607.17700.*`, plus my layout re-extract `dl/dqs-full.txt`).
- The Anza blog post of 30 July 2026, fetched with curl into `dl/blog/blog.txt`.
- QUASI: arXiv 2611.10403v3.
- PRAWNS: ePrint 2026/2142 (`dl/prawns.txt`).
- Fadavi–Jao–Jaques: ePrint 2026/2238 (`dl/tsig-ia.txt`).
- Dealing Haystack: ePrint 2026/1804 (`dl/haystack-dealing.txt`).

## Bottom line

**Verdict.** This is not worth a note to Anza in its current form.
- It makes no certificate on Solana's critical path smaller or faster.
- Its core component, a dealer-free public commitment H(v) to a jointly random secret, does not exist cheaply. PRAWNS names that as an open problem.
- Its 0-bit special case is the trivial instance of published threshold hash-based OTS work. All of that work needs a trusted dealer.

The idea becomes useful only if three things hold together:
1. a cheap hash-only DKG at n ≈ 1,000–2,000 exists;
2. it is pitched at external or on-chain finality records, not at consensus latency;
3. it is measured against the baseline Quantumglow already has, which is a bundle of a few KB.

**Cold question.** "Quantumglow's fast path runs on notarize votes. Which certificate on Solana's actual critical path would this make smaller or faster, if any?"

None.
- In Quantumglow, fast-finalization (80% NotarVote) and slow finalization (60% NotarVote, then 60% FinalVote) are local weak-cert events. They carry no certificate message and no approval round, so there is nothing to shrink or speed up [READ v1.2 §5.4 Def 60 and Table 18, p.58; DQS §6].
- The one certificate that leader handover needs is the strong notarization or notar-fallback cert behind ParentReady. That cert is about a block hash, which threshold-reveal cannot cover.
- The idea can only represent skip and finalization certificates:
  - Skip certs appear after timeouts, off the common path.
  - Finalization certs only help observers who come after finality.

## 1. Did the authors consider threshold-reveal or secret-sharing certificates?

**Not in the whitepaper or DQS.**
- [READ] Neither v1.2 §5 nor the DQS paper mentions secret sharing, Shamir, dealers, DKG, or pre-dealt shared secrets. I grepped both texts for these terms and read §5 and DQS in full.
- [READ] The only pre-dealt-secret mechanism in either paper is each validator's own per-slot one-time key material. For 0-bit votes this is a commitment c_j = h(s_j) per slot and message type, revealed to vote (v1.2 §5.2, Fig. 15, Table 14, p.51–52).
- [READ] That key material is exchanged all-to-all before the epoch: 13 · 18,000 · 24 B ≈ 5.36 MB per validator. It is rooted on chain as pk_ve (p.53).

**Threshold signatures are dismissed only as a category.**
- [READ] DQS Table 1 (p.1) is the only place they touch threshold signatures. It lists "Threshold sig.: messages *same*, quorums *thresholds only*† (†arbitrary weights must be virtualized), interaction *setup required*, attribution *not generally*, transferability *succinct*".
- [READ] The surrounding text says only that "no constant-size post-quantum quorum signature is known: all candidates grow with the number of signers and are slow to aggregate" (DQS abstract).
- [READ] v1.2 §5.1 (p.49–50) argues the same way against aggregate signatures. It cites Chipmunk, Squirrel, Lemur, leanMultisig and Falcon+LaZer, and concludes: "the situation for aggregate signatures appears bleak … we completely eliminate the need for signature aggregation".
- [INFERRED] So they did not reject a pre-dealt-secret approach for a stated reason. They never raised it.
- [INFERRED] Their framing still carries an implicit objection. Threshold-reveal is exactly a threshold signature for one fixed message, and it falls in Table 1's "setup required / attribution not generally" row.
- [READ] It also runs against their stated design goal for Quantumglow, which "simplifies the underlying cryptographic assumptions by eliminating aggregate signatures altogether, using only … single-signer digital signatures" (§5, p.47).
- [READ] The blog stresses that "the security assumptions didn't change from Alpenglow".

**Facts about their protocol that shape the assessment:**
- [READ] Ax already makes skip, skip-fallback and final votes into "0-bit messages", each signed by revealing one 24-byte secret (p.51–52).
  - So the vote types this idea targets are already the cheapest messages in the protocol: 76 B on the wire (Table 24, p.69).
- [READ] Quantumglow has approvals only for notarization, notar-fallback and skip. "The fast-finalization certificate and finalization certificate are not associated with an approval message" (Def 60, Table 18, p.58).
- [READ] Quantumglow's common-case Votor bandwidth is (2 · 1,036 + 1 · 76) · 1,500 B per 200 ms slot, about 129 Mbit/s. The two 1,036 B terms are the notar vote and the NotarApproval, both full Ax signatures (p.69).
  - The cost is dominated by notarize traffic, which threshold-reveal cannot touch.
- [READ] There are two editorial inconsistencies in v1.2, worth knowing before writing to Anza:
  - p.51 mentions "skip and final approvals".
  - p.69 says nodes broadcast a "fast-finalization approval, and finalization vote and approval".
  - Both contradict Def 60 and Table 18, which say finalization has no approval. The p.69 arithmetic also counts no such approval.

## 2. Assessing the idea against the protocol

### 2a. Which certificate types could use it

Alpenglow's certificate types are listed in Table 6 (p.20). Only two of them have a statement fixed in advance:
- **Skip cert:** SkipVote(s) or SkipFallbackVote(s), threshold ≥ 60%. [READ]
- **Finalization cert:** FinalVote(s), threshold ≥ 60%. FinalVote names only the slot; it finalizes "the unique notarized block in slot s" (Def 14). [READ]

Both work under the root's soundness argument [INFERRED]:
- Honest nodes cast skip or final in a slot, never both. Final requires that BadWindow is not set (Alg. 2, line 19).
- Skip and skip-fallback are both "skip s" and release the same share.
- Releasing the same share twice is harmless. Unlike a WOTS key, a 0-bit reveal has no one-time hazard, so crash-and-restart is safe.

These types cannot use it:
- **Fast-finalization, notarization and notar-fallback** all name hash(b), which is not known in advance.

The root's rule "does not work for notarize" needs refining [INFERRED from PRAWNS §1 and §3.2, and v1.2 Lemma 22].
- PRAWNS shows a threshold one-time signature is safe without coordination when t > (n+f)/2 and each honest party signs at most one message per key.
- Honest Alpenglow nodes cast at most one NotarVote per slot (Lemma 22, p.30). With f < 20%, (1+f)/2 < 60%.
- So a dealt per-slot threshold-WOTS key over hash(b) would be sound for the notarization and fast-finalization certs. This is the same arithmetic as Alpenglow's notarization uniqueness.
- It breaks for notar-fallback. An honest node may cast up to 3 notar-fallback votes per slot (Def 12, Table 14), so the key would need to be about 8-time secure. PRAWNS's w-time bound gives w(n−f)/(t−f) = 4 · 0.8/0.4 = 8.
- It is also impractical under Anza's constraints:
  - Each vote would carry ℓ ≈ 50 PRF-evaluation shares per virtual share, about 1.6 KB or more. That breaks their 1,120 B per-packet rule (p.49, 51).
  - The combiner key would be about ℓ(d−1) ≈ 1,500 hashes, roughly 37 KB, per slot key. That is about 670 MB per epoch.
  - It needs a dealer.
- So the root reached the right conclusion for the wrong reason.

### 2b. What it would replace

- **Finalization cert: nothing on the protocol path.** [INFERRED from Def 60/64, Thm 3]
  - Finalization is already a local weak-cert event, with no broadcast and no approval.
  - A reconstructed v_final(s) would be created after the node has finalized. It serves only consumers downstream of finality:
    - the "External Finalization Proof" (§5.7, p.63);
    - the on-chain record that Alpenglow's leaders embed in blocks (§2.7, p.26: "some space is reserved within the payload of a block for certificates proving a previous block's finalization");
    - catch-up/repair and standstill re-sync (§5.7, p.63–64).
- **Skip cert: it could replace the SkipApproval round.** [INFERRED]
  - A node that reconstructs v_skip(s) broadcasts the 32 B value, as Alpenglow broadcasts certificates. Every correct node then holds a transferable cert within Δ.
  - Today the path is the weak cert, then 60% approvals; Lemma 69 bounds ParentReady completeness at 2Δ.
  - This cuts at most about 1Δ from ParentReady, and only when the parent's notar or notar-fallback strong cert already exists and only skip certs are new. That is the crashed-leader case.
  - Δtimeout = 2Δ + 2Δ (Def 65) is a global constant sized for the notar-fallback path. Timeouts would not shrink unless they became case-dependent.
  - Size gains nothing: SkipApproval is already a 24 B signature, 76 B on the wire.
  - The protocol would then run two cert mechanisms side by side: reveal certs for skip, approvals for notar. That is more complexity, not less.
- **Approvals for notarize remain.** Notarize traffic is where the bandwidth and the leader-handover dependency live (p.69, Def 64).

### 2c. Stake weighting, epochs, validator-set changes

- **Epochs and set changes are not a problem.** [READ p.8] Participants and stake for epoch e+1 are fixed at the end of epoch e−1, and the node set is static within an epoch. Dealing for epoch e+1 can therefore run during epoch e, in the same window as Ax's pre-epoch key exchange [INFERRED].
- **Stake weighting needs virtual shares.** This is their own footnote † in DQS Table 1. [INFERRED]
  - Rounding means Byzantine stake below 20% can map to slightly more than 20% of the virtual shares. It also means 60% of stake may not reach 60% of shares, so a weak cert can exist while v cannot be reconstructed. This is only a liveness issue if v is optional, with a fallback to the vote-bundle cert of Lemma 73 [READ p.62].
  - Large validators hold many virtual shares, and every vote must carry all of them. Weight-reduction methods help here [CLAIMED, abstracts only]:
    - Swiper (ePrint 2023/1164, 2025/1076);
    - Goel et al., "Weights Come Almost for Free in Ramp Threshold Cryptography" (ePrint 2026/2793).
  - Alpenglow's gap between privacy (20%) and reconstruction (60%) is the ramp setting those papers target.
- **Robust reconstruction needs dealer-side commitments to each share.** [INFERRED]
  - Byzantine voters can attach garbage shares, and their Ax signature does not vouch for share correctness.
  - Berlekamp–Welch with degree t−1 = 0.6V−1 and e = 0.2V bad shares needs r ≥ t + 2e = V received shares. Under the 20+20 model, with 20% crashed, that is unreachable.
  - So per-share commitments are mandatory, and only a party that knows the shares can make them. Options:
    - Broadcast them per secret: 36,000 · V · 32 B ≈ 2.3 GB per dealer to every validator at V = 2,000.
    - Or ship a Merkle path of about 350–400 B with each share. That pushes votes from large validators past the MTU.

### 2d. Dealing cost vs bandwidth budget

All figures here are [INFERRED] arithmetic on [READ] parameters: n ≈ 1,500, Δblock = 200 ms, L = 18,000 slots, so an epoch is 3,600 s (Table 21, p.68). There are 2 secrets per slot (final and skip), so 36,000 per epoch. V = 2,000 virtual shares, 32 B per share.

- **Baseline Ax:** each validator sends its 5.6 MB of commitments to about 1,500 peers. That is about 8.4 GB outbound per validator per epoch, roughly 19 Mbit/s averaged over the epoch.
- **Root's plan (DN07-style random sharing):** about 1.25 · V field elements per secret, so roughly 2.9 GB network-wide per epoch. This is cheap.
  - **But nobody learns v, so nobody can publish H(v).** This is the gap in the root's synthesis.
  - Computing H(v) needs an MPC evaluation of a hash on a shared secret, once per secret.
  - [READ] PRAWNS §6 flags exactly this as the open DKG problem: "would require evaluating the one-way function f in an MPC … This can be costly". It suggests 20-of-30 as a practical target, not 1,000s of parties.
  - [READ] Dealing Haystack (ePrint 2026/1804) prototypes a full-DKG Haystack in MP-SPDZ for small trustee sets.
  - An MPC-friendly hash would also add an assumption beyond the SHA-only base Anza advertises.
- **Alternative: k independent dealers whose combined stake exceeds 20%,** so at least one dealer is honest.
  - The certificate is (v_1, …, v_k), k · 32 B, each value checked against a published H(v_d).
  - Each dealer sends about 2.3 GB of shares per epoch (≈ 5 Mbit/s), which is affordable next to Ax.
  - But every vote must carry k shares plus a path for each. Final votes grow from 76 B to roughly k · 400 B, which breaks the MTU rule for k ≳ 3 and multiplies the size of the "cheapest" vote.
  - The fix is to send shares only to a few aggregators. That costs the all-to-all liveness needed to replace SkipApproval, but is fine for external finality proofs.
  - [CLAIMED/unknown] The value of k for Solana depends on the current stake distribution, which I did not fetch.
  - [READ p.9] 80% of stake is held by about 150 nodes.
- **Common-case cost:** a single-dealer-equivalent design adds 32 B per virtual share to each FinalVote. All-to-all, that is about 48 KB per node per slot, ≈ 1.9 Mbit/s at one share each, against Quantumglow's 129 Mbit/s.
  - It saves nothing in the common case, because no skip happens and finalization is not propagated.

### 2e. Accountability lost

- [INFERRED] Votes would still be individually Ax-signed. So equivocation evidence, slashing (§5.3, p.56) and Lemma 67's attribution (p.60) are unchanged for anyone who saw the votes.
- [INFERRED] What is lost is attribution inside the transferable object. v carries no bitmap, so a holder of v cannot show who voted.
- [INFERRED] It also adds a new fault class: a dealer who knows v can forge the certificate.
  - A forged skip cert in a slot that was fast-finalized lets ParentReady skip a finalized block, which breaks safety.
  - Hence the k-dealer AND construction or MPC dealing is not optional.
- [READ] v1.2 does not describe reward accounting from certificate bitmaps. I did not check Solana's reward SIMDs.

### 2f. What baseline the idea must beat

- [INFERRED from READ p.9 and Table 14] Quantumglow can already transfer a finalization cert (Lemma 73) as the 0-bit reveals of fewer than about 150 validators plus a 188 B bitmap, about 3.8 KB. Validators hold every OTS commitment, so it verifies with about 150 hashes.
- For external verifiers, each reveal needs its 19-level Merkle path to pk_ve (p.52, 63), about 72 KB in total.
- A threshold-reveal finalization cert with a path to an on-chain epoch root of H(v)s would be about 0.5 KB.
- The external proof still needs the notarization half, binding hash(b) to slot s, because FinalVote names no block. §5.7 suggests 20%-stake notar approvals, roughly 10–20 full signatures plus paths, about 15–30 KB.
- So the end-to-end gain for an external finality proof is about 90 KB → 15–30 KB. That gain is off the critical path, and it can be had more cheaply by proving finality of a recent checkpoint only.

## 3. Prior art

1. **Fadavi, Jao, Jaques, "Threshold Signatures with Identifiable Abort from One-way Functions", ePrint 2026/2238.** This is the closest match.
   - [READ §1–3] Lamport/CFF-LOTS preimages are Shamir-shared by a dealer, and partial signatures reveal shares of the preimages selected by the message.
   - Per-share hash commitments ("verification keys") give identifiable abort.
   - Key generation is an ideal F_DKG, which "can be realized by a trusted third party".
   - They name the "message mismatch" attack and argue that thresholdizing OTS "implies a bulletin board", that is, consensus on which message each key signs.
   - [INFERRED] The root's threshold-reveal is the ℓ = 1, 0-bit case of this construction. The notarize caveat is their message-mismatch attack.
2. **PRAWNS, Boneh, Bünz, Drake, Litchev, Nazirkhanova, ePrint 2026/2142.** [READ intro, §2, §3.1–3.2, §6]
   - Threshold WOTS/XMSS/FORS from a context-aware threshold PRF, with a lattice instantiation that scales to large n and t.
   - It sets the coordination-free security bound t > (n+f)/2.
   - It needs a dealer. "Does not support an efficient DKG" is listed as a limitation and an open problem.
3. **Kelsey–Lucks, ePrint 2022/241, and Kelsey–Lang–Lucks, "Haystack", CiC 2025 (NIST threshold call material).** [CLAIMED from abstracts and search snippets]
   - Threshold and distributed LMS/XMSS with a trusted dealer and a CRV of "up to a few GiB".
   - NIST MPTS 2026 slides list practical sizes as "2-of-3, 3-of-5, 5-of-9; not practical: n>10".
4. **Dealing Haystack, ePrint 2026/1804.** [READ abstract and intro] A partial-DKG and a full-DKG via MPC for Haystack, for small trustee sets.
5. **QUASI, Ioffe and Malkhi, arXiv 2611.10403.** [READ §1–7]
   - Dealer-free hash-based quorum attestation of pre-validated statements.
   - Its security definition is weak-f-unforgeability: honest parties sign only one statement per context.
   - It targets "external attestation for signature-free consensus".
   - Its parameters are unweighted, with n = 3f+1 and a 2f+1 quorum. It would need re-analysis for 20%/60% stake weights.
   - [INFERRED] It fits Quantumglow's external notarization proof, since each honest node casts one NotarVote and one NotarApproval per slot. It does not fit notar-fallback. Because it needs no dealer, it is a better tool for the external-proof problem than threshold-reveal.
   - QUASI's related-work section also cites [31] and [10] above as needing "trusted-dealer preprocessing and share reconstruction".
6. **Hash-based AVSS and beacons: HashRand (ePrint 2023/1755), Silk/Mulberry (2026/2021), Rubato (2025/1041).** [CLAIMED, snippets only]
   - These produce jointly random values with hash-only share verification.
   - [INFERRED] They do not yield an a-priori public H(v), because the output is agreed on rather than checked against a pre-published hash. So they do not fill the gap in 2d.
7. **I found no source proposing threshold-reveal or secret-shared certificates for Alpenglow or Quantumglow.** One Kagi query covered this. The Solana Compass coverage says Quantumglow is targeted "by End of 2027" [CLAIMED].

## 4. Verdict and what would make it useful

**Not worth a note as it stands.** [INFERRED]
- It improves no certificate on the critical path.
- The certificates it can represent are either not propagated at all (finalization) or off the common path with 24 B approvals already (skip).
- Its dealing step either needs a trusted dealer, contradicting Anza's no-setup, hash-only framing, or carries an unsolved MPC-hash DKG at n ≈ 1,500. A third option, k independent dealers, multiplies vote size.
- The 0-bit threshold-OTS idea is already published (2026/2238; PRAWNS; Haystack).

**A note would be worth sending if all of these hold:**
1. It brings a concrete, benchmarked dealer-free way to publish H(v) for jointly dealt secrets at n ≈ 1,000–2,000. That means a batched MPC hash with an honest-majority guarantee, or a proof that the k-dealer variant fits the MTU with aggregator-only share delivery and Swiper-reduced weights. This would be a contribution in its own right, answering PRAWNS §6.
2. It targets the use Anza left open: compact external and on-chain finality records (§2.7 block-embedded certificates; §5.7). It should pair a reveal-cert for FinalVote with a QUASI-style dealer-free attestation for the notarization half, and should probably deal only every K-th slot (checkpoints), since finality is transitive to ancestors.
3. It quantifies the gain against the baselines above (about 3.8 KB internal, about 72 KB external for the final half) and corrects the root's notarize claim along the lines of §2a.

## What I did not read

- Kelsey–Lucks 2022/241 and Kelsey–Lang–Lucks CiC 2025 in full: abstracts, the NIST slide snippet, and descriptions in QUASI, PRAWNS and Dealing Haystack only.
- PRAWNS §3.3–§5 (security proofs, the lattice and hash threshold PRFs).
- 2026/2238 beyond §1–3.
- Dealing Haystack beyond the abstract and introduction, so not its MPC cost numbers.
- HashRand, Silk, Rubato, Swiper, Goel ramp weights, and the PQ PVSS (2026/813): search snippets only.
- QUASI's appendix.
- Alpenglow v1.2 §1.1–1.4, §2.1–2.3, §2.8 onward, §3 proofs beyond Lemmas 21–22, §4, §6.1–6.2.
- I did not byte-compare the paperbin PDF with Anza's server copy. The title page date, 29 July 2026, matches the blog.
- No live Solana stake distribution, so k (the number of dealers covering 20% of stake) and the count for 60% of stake are estimates bounded by the paper's "≈150 nodes for 80%".
- Solana reward SIMDs, to check whether certificate bitmaps feed rewards.

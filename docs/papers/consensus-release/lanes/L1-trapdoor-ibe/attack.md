# L1 attack: one-message, releaser-oblivious, dealer-free post-quantum threshold IBE

L1 lane, 20 December 2026. Continues report.md. Tags: [READ] read in the source, location given; [CLAIMED] a source asserts it, not checked; [INFERRED] my reasoning or arithmetic. Arithmetic: scripts/attack_numbers.py, output in attack-numbers-output.txt.

## Result in brief

The full target is not solved here. The best candidate, C1, takes 2026/021 (Boudgoust–del Pino–Lapiha–Prest) and changes where the noise comes from. In 2026/021 each releaser samples its own perturbation. In C1 a dealer-free sharing round, run once per proposal, deals that perturbation in advance with Shamir mod q.

What C1 achieves:
- after the condition holds, each validator sends one message, and that message does not depend on who else releases;
- any t correct shares combine exactly;
- there is no trusted dealer;
- the outcome part of the identity is unbounded (any string, such as a blockhash).

What C1 does not achieve:
- **It needs a second message per identity.** Each validator sends an identity-dependent but key-free share of the commitment w, which can ride on the prevote.
- **Its central security step is unproven.** It transfers 2026/021's Coset-Hint argument to a dealt perturbation whose challenge coefficient the adversary can steer.
- **The number of releases per long-term key is bounded** (Q ≈ 2^46 at 2026/021's parameters).
- **It is robust only against 16 bad shares at t = 67.** Robustness against 33 needs per-share verifiability, and I know no affordable way to get it.

Two structural obstacles (§2) explain why every simpler route fails at t = 67.

## 1. The problem as a definition

**Identities.** id = (π, μ). π ∈ ℕ is a *use index*: in a BFT chain, one per proposal (round, view). μ ∈ {0,1}* is unbounded: the outcome, a blockhash, or anything else. A scheme with no index is the special case where π is constant. Section 1.4 says why the index is there.

### 1.1 Syntax (n parties, threshold t)
- `DKG(1^λ, n, t)` is an interactive protocol with no trusted party. It outputs mpk, public transcript pub_0, and secret key shares sk_i.
- `Prep(π)` is optional. It is an interactive, identity-independent preprocessing step for index π. It outputs public pub_π and private state st_{i,π}.
- `Pre(st_{i,π}, sk_i, id) → ω_i` is optional. It is a pre-condition message. It may depend on id but must carry no key material.
- `Enc(mpk, id, m) → ct`. Offline; it uses only mpk and id.
- `Rel(sk_i, st_{i,π}, pub, id) → ζ_i`. This is the single post-condition message. Its inputs contain nothing about which other parties release.
- `Ver(mpk, pub, i, id, ζ_i) → {0,1}`. Public share verification.
- `Comb(mpk, pub, id, {(i, ζ_i)}_{i∈J}) → sk_id or ⊥`. It works for any J.
- `Dec(sk_id, ct) → m`.

The strict target (EF topic 26040; the coordinator's statement) is Prep plus Rel alone, with no Pre. C1 below needs Pre.

### 1.2 Correctness and robustness
- **Correctness.** For every id and every J containing at least t honest parties that ran Pre and Rel honestly on id, Dec(Comb(…), Enc(mpk, id, m)) = m except with negligible probability.
- **Robustness (G-ROB).** Let at most f parties send arbitrary values. If every honest party sends its share, Comb outputs sk_id. With public Ver, this needs only t valid shares. Without it, Reed–Solomon decoding needs |J| ≥ t + 2e, where e is the number of bad shares [READ ENP24 Alg. 4: "Fixes up to (|I| − T)/2 errors"].

### 1.3 Security game (IND-ID-CPA with release oracle; static corruption)
1. The adversary names C, with |C| ≤ t − 1. Corrupted parties may deviate arbitrarily in DKG and Prep. Their contributions may be any values that pass the protocol's own checks.
2. The adversary sees every public value: mpk, every broadcast and on-chain value, all ciphertexts in transit, all ω_i and ζ_i messages of honest parties, and all signatures. It also sees the full private state of every party in C.
3. Oracle `Release(i, id)` for honest i returns Pre and then Rel of i on id. It obeys the **release discipline**: an honest party runs Pre on at most one identity per index π, and Rel only on that identity.
   - Under BFT safety (f < n/3, t = 2f+1), this discipline makes at most one μ per π collect t shares [INFERRED: two would need 2t − f > n honest-or-faulty votes].
   - A relaxed game allows L identities per π. That models forks; see §5 item 9.
4. The challenge id* = (π*, μ*) is chosen adaptively. The condition is: the number of honest parties that ran Rel on id* is at most t − 1 − |C|. Releases of (π*, μ) for μ ≠ μ* are allowed and are the normal case: the round finalized a different outcome.
5. The adversary gets Enc(mpk, id*, m_b) and keeps querying. Advantage: |Pr[b' = b] − ½|.
6. **Release budget.** At most Q distinct indices π are ever released per mpk. A scheme meets "unbounded identities" if μ ranges over {0,1}* and Q is a parameter: polynomial, and as large as the chain's lifetime needs.

### 1.4 Why the index
The index is not a convenience. §2 and §4.4 show that each released key consumes fresh secret randomness that someone dealt in advance, and the index names that randomness. EF's design has an index of the same kind: identity = blockhash of the block of slot n, with one block per slot per fork [READ ethresear 26040 body].

### 1.5 Public verifiability (G-VER)
- For every PPT adversary and every party i, Ver(…, i, id, ζ) = 1 must imply ζ = ζ_i^honest. ζ_i^honest is defined by the shares that the DKG and Prep committed to i.
- G-VER gives robustness with only t shares.
- It does *not* give attribution. Once t shares of id exist, every party's share of id is computable from them. So an unsigned share proves nothing about who leaked it. Attribution must come from signed release messages [READ L6 spec §4.6, same argument].

## 2. Two structural obstacles

**O-A. Exact keys versus fresh releaser noise.**
- Lattice IBE keys (GPV, ABB, CHKP, ROHIBE) are short z̄ satisfying F_id·z̄ = t *exactly*. Decryption computes v − u·z̄, and any error r·(t − F_id z̄) is multiplied by the sender's secret r.
- Suppose each releaser adds its own fresh noise e_i, which hiding the master secret requires once identities are unbounded (§2, last bullet). Then the combined key satisfies F_id z̄ = t + F_id·Σλ_i e_i. That error is uniform-looking, not small, unless F_id·Σλ_i e_i was fixed before the key was computed. Fixing it is what the extra rounds in 2026/021 and BLT do: w = Σ_{i∈act} w_i, then c0 = Decomp(t − w) [READ 2026/021 Alg. 10–12; BLT §6.1].
- The only remaining option is noise that someone fixed *before* the release. That means dealt in advance: C1.
- Releasing a fixed linear function of a fixed secret without noise falls to linear algebra once enough identities are released. So that kind of scheme is bounded-collusion: C3 [READ L6 audit H1; spec §3.5].

**O-B. Short reconstruction weights do not exist at t = 67.** For releasers who do not know each other, the combiner applies the weights, so each party's noise is multiplied by its weight.
- Shamir over monomials (2026/1585): the bound B_λ in their Lemma 5 [READ formula] evaluates to 2^185 at t = 67 with ring degree 256 [INFERRED]. Their largest parameter set (n = 32, t = 16, Q = 2^60) already needs q = 2^93.8 [READ Table 2]. They state "supporting up to n = 32 parties" [READ §1.1].
- Vandermonde everywhere-short sharing (Hermine): up to 4,500 shares per party at N ≤ 64, and "only one share per user is used … all coefficients are zero but one". Which share gets used depends on the signer set [READ Hermine App. A; VandRecover takes act, READ 2026/021 Alg. 3]. A releaser who does not know act would have to release all its shares. Running their recursion (Alg. 2) at N = 100, T = 67 gives 47,053 shares per party [INFERRED].
- Ramp sharing (SEC/LaTSEC): at 60 parties it tolerates 6 corrupted, and a random set of at least 46 can sign [READ LaTSEC abstract]. Our setting needs privacy against 66 and reconstruction by 67.
- So releaser-oblivious release at t = 67 must be *exact*: Lagrange over Z_q applied to shares of an exact value, where large weights do no harm [INFERRED; the same conclusion as L6 spec §5].

**Consequence.** Combining O-A and O-B: a one-message, releaser-oblivious release at t = 67 must be a Shamir share mod q of an exact key. That key's secret-dependent part must be masked by randomness dealt before the release, or the scheme is bounded-collusion. C1 takes the first branch and C3 the second.

## 3. Candidates

### C0 (starting point): pipeline 2026/021's rounds onto BFT votes
- Rounds 0 and 1 (cmt_i, w_i) would ride on prevote and precommit, and z_i would be sent after finality.
- **Precise obstacle.**
  - w = Σ_{j∈act} w_j and z = Σ_{i∈act} z_i, and each p_i is held only by party i [READ Alg. 10–12, 14]. So every member of act must send z_i: one missing member blocks combination. Releasers must know act (VandRecover(…, act)) [READ Alg. 12 line 4].
  - The scheme also needs a trusted setup [READ §5].
  - Its verifiable variant is limited to N ≤ 32 [READ Table 1].
- **Meets:** one post-condition message. **Fails:** releaser-oblivious, no dealer, verifiability at n = 100.

### C1 (most promising): dealt perturbation, ROHIBE key, Shamir-mod-q release
Replace each releaser's own p_i in 2026/021 with one perturbation p_π. Dealers share p_π with Shamir mod q in advance. Then:
- the commitment w_id = F_id·p_π is reconstructed from Shamir shares (the Pre message);
- the key z̄ = p_π + c0·s̃ is reconstructed from Shamir shares (the Rel message).

Neither message depends on who else sends. Details are in §4.
- **Meets:**
  - one post-condition message, releaser-oblivious;
  - no trusted dealer: DKG plus dealing, in the style of ENP24;
  - unbounded μ;
  - ciphertext independent of n (≈31 KB).
- **Fails, or is unproven:**
  - needs the Pre message per identity;
  - the central hint lemma is unproven (§4.4, step H4);
  - releases are bounded by Q per mpk;
  - robust only against ⌊(n − t)/2⌋ = 16 bad shares without Ver [INFERRED, scripts];
  - dealing costs about 1.4 MB inbound per validator per proposal (§4.6).

### C1′ (one message, no Pre): make the identity-column component public
Variant: derive the identity-column component as x = Gauss(RO(π, μ)) publicly, the BLT split [READ BLT §2.2.3–2.2.5]. Then w_π = A·p_π is identity-independent and can be published at dealing time, and Pre disappears.
- **Precise obstacle (to the proof, not a known attack).**
  - The 2026/021 proof switches the Plover key b to uniform. After that, it keeps each released key valid (F_id z̄ = t) by sampling the identity-column component with a per-identity trapdoor *after* c0 is fixed [READ 2026/021 §1.1 item 2 and §7, "embed a trapdoor in H_id(id) (one for each identity queried)"].
  - In C1′ that component x is fixed, by the random oracle, before c0. Nothing is left to adjust. Once b is uniform, c0·(Â s + s' + b) ≠ c0·β, so the publicly checkable relation c0 = Decomp(t − w − H_2 x)_high fails [INFERRED].
  - BLT's explainable sampler [READ BLT §4] lets the simulator choose x after the fact. But the order "c0 depends on x" is then circular.
- **Status:** I found no proof and no attack.

### C2: releaser-local noise with short weights (the threshold Regev pattern, applied to keys)
- Each releaser sends c(id)·s_i + e_i, using a short-weight sharing.
- **Precise obstacles:**
  - O-B: no short-weight sharing exists at (n, t) = (100, 67).
  - O-A: even with short weights, the key relation is off by F·Σλ_i e_i.
- 2026/1585 solves the per-ciphertext analogue: non-interactive threshold Regev decryption without knowing the decryptor set, for n ≤ 32 [READ abstract, §1.1]. That is not per-identity release, and validators see every ciphertext.

### C3: exact linear keys (L6's TSKE and its cover-free extension)
- Per-slot keys from a DKG, released as Shamir shares mod q [READ L6 spec §3]. This gives:
  - one message, releaser-oblivious;
  - Reed–Solomon robustness at d = n − 2f − 1 = 33, so secrecy against 33 rather than 66 [READ spec Thm 2];
  - polynomial q ≈ 2^17, ciphertext ≈ 2.7 KiB [READ spec §7].
- **Fails "unbounded identities":** slots are enumerated before the epoch, and "σ cannot contain the block hash" [READ spec §1, O7]. The cover-free extension bounds releases quadratically in the number of master columns [READ spec §3.5; audit H1].

### Requirement table

| | one post-condition message | releaser-oblivious | no trusted dealer | verifiable shares at n = 100 | unbounded μ | proof |
|---|---|---|---|---|---|---|
| C0 (2026/021 pipelined) | yes | no | no | N ≤ 32 | yes | yes, for 2026/021 [CLAIMED] |
| C1 | yes, plus a Pre message | yes | yes (DKG + dealing) | no (RS: 16 errors) | yes, Q per mpk | sketch; H4 open |
| C1′ | yes, no Pre | yes | yes | no | yes | none found |
| C2 | yes | needs short λ: none at t = 67 | yes | — | yes | fails O-A |
| C3 (TSKE) | yes | yes | yes | RS at d = 33 | no (enumerated) | yes [CLAIMED by L6] |

## 4. C1 in detail

### 4.1 Setting
- R = Z[X]/(X^256 + 1), q prime ≡ 1 mod 512, module rank k = 8, so the total dimension is 2048, the same as 2026/021's d = 2048 ring.
- Gadget-free Plover trapdoor as in 2026/021 §3 [READ Eq. 6, Alg. 9–14]:
  - A = [I_k | Â | B̂], with Â ∈ R_q^{k×k} expanded from a seed, B̂ = β·I − (Â S + S′), and S, S′ ∈ R^{k×k} Gaussian;
  - s̃ = (S′, S, I) satisfies A·s̃ = β·I.
- The identity column is H_2(id) = RO(id) ∈ R_q^{k×k}, F_id = [A | H_2(id)], and t ∈ R_q^k is uniform and part of mpk.
- Decomp_β(y) = (c0, c1) with c0·β + c1 = y, as in 2026/021 [READ §2].

### 4.2 Algorithms
1. **DKG.** Shamir-mod-q shares of (S, S′) of degree t − 1. Every dealer proves the norm of its contribution with ENP24's V3S (random projection R·x + y, Merkle-committed shares, complaints) [READ ENP24 §2.1–2.2]. Output mpk = (seed_Â, B̂, t). The public B̂ is opened by reconstruction, as in ENP24's K3–K4 [READ §2.2].
2. **Prep(π)**, for the next proposal index, in any earlier block:
   - each dealer j in a set V_π with |V_π| ≥ f + 1 (one honest dealer is guaranteed) samples p_{π,j} = (p0, p1, p3) with p0, p1 ← D_{R^k, σ_p} and p3 ← D_{R^k, σ_p′};
   - it Shamir-shares p_{π,j} with a V3S shortness proof;
   - V_π is fixed by a finalized block, and p_π = Σ_{j∈V_π} p_{π,j}.
3. **Enc(mpk, id, m).** Exactly 2026/021 Alg. 9, with F_id = [A | H_2(id)] and the first block dropped: u = rᵀ[Â | B̂ | H_2(id)] + e, v = rᵀ t + e′ + Encode(m), with r ← D_{R^k, σ_r}. It needs nothing per index. **Senders can encrypt to any future id from mpk alone.**
4. **Pre (in the prevote for proposal id = (π, μ)).** ω_i = [p0]_i + Â[p1]_i + H_2(id)[p3]_i, a Shamir share of w_id = F_id·(p0, p1, 0, p3). Honest parties send at most one ω per π.
5. **Fixing w_id.** A validator reconstructs w_id from the ω shares it holds, using Lagrange or RS decoding, and its precommit names H(w_id). Finality certifies the block and w_id together.
6. **Rel (one message after finality).** (c0, c1) = Decomp_β(t − w_id), and ζ_i = ([p0]_i + [S′]_i c0, [p1]_i + [S]_i c0, [p3]_i). Signed, and naming the finalized block.
7. **Comb.** Lagrange or RS over any shares gives (z0, z1, z3). Set z̄ = (z0 + c1, z1, c0, z3), then check F_id z̄ = t and ‖z̄‖ ≤ B. Then F_id z̄ = w_id + c0·β + c1 = t [INFERRED, the same identity as 2026/021 Alg. 14].
8. **Dec.** As 2026/021 Alg. 14 line 5.

### 4.3 What the messages reveal
- ω_i: one Shamir share of w_id. Given w_id, the honest shares are perfectly simulatable from the corrupted shares (standard Shamir argument).
- ζ_i: one Shamir share of the key, simulatable the same way given z̄.
- w_id = F_id·p_π, where p_π is fresh per index.
- Nothing about (S, S′) is revealed beyond what the released key itself reveals [INFERRED].

### 4.4 Proof sketch (static corruption, ROM)
- **H0.** The real game.
- **H1.** Replace DKG and Prep by ideal functionalities. These output Shamir shares, let corrupted dealers fix contributions within the V3S norm slack, and leak nothing else. Because n − f ≥ t, the simulator learns the corrupted dealers' p_{π,j} from the honest parties' shares.
  - *Assumption:* V3S soundness and simulatability, plus the DKG theorem [READ ENP24: V3S protocols §4; Theorem 4 statement on DKG robustness with "at most T − 1" bounded adversarial contributions].
  - *Status:* known for ENP24's Plover keys. For our module shape and reuse it is plausible.
  - *Caveat:* ENP24's parameters take N = 3T, and robust reconstruction corrects only (|I| − T)/2 errors. At (100, 67) only the abort-on-detection V3S variant applies [READ §4 "VSSS protocol with detection… we assume … at least T honest parties"; INFERRED for N = 1.5T].
- **H2.** Compute the honest ω_i and ζ_i from (w_id, z̄) and the corrupted shares. Perfect (Shamir).
- **H3.** Guess which random-oracle query to H_2 is the challenge (loss Q_H). Program every other H_2(id) as an NTRU-trapdoored matrix.
  - *Assumption:* NTRU pseudorandomness, one instance per programmed identity. 2026/021's bound has the same term, (Q_H + Q_Dec)·Adv^NTRU [READ 2026/021 Eq. 31].
- **H4.** For every released id ≠ id*, keep c0 = Decomp(t − w_id) and z_{01} = p_{01} + c0·s̃ as they are. Change z3: instead of p3, sample it with the trapdoor of H_2(id) so that F_id z̄ = t. Then switch B̂ to uniform.
  - The only public relations between w_id and z̄ are c0 = Decomp(t − w_id)_high and F_id z̄ = t. Both still hold by construction [INFERRED].
  - The adversary's remaining view of s̃ is the hint z_{01} = c0 s̃ + p_{01}, whose mask lies in a coset fixed by w_id.
  - *Assumption:* Coset-Hint-MLWE (Lapiha–Prest: reduced to Hint-MLWE using a trapdoor embedded in an extra block [READ L-P §1.2]) and Hint-MLWE ≤ MLWE (Kim–Lee–Seo–Song Thm 1 [READ 2023/623 Def. 7, Thm 1]). This is the transition 2026/021 makes in its Hyb5–Hyb10 [READ 2026/021 §5 hybrid list; correctness CLAIMED].
  - **What is new and unproven** [INFERRED]:
    - (a) the honest mask is one dealt vector plus bounded adversarial shifts, not a sum of per-party samples;
    - (b) a corrupted party can shift the reconstructed w_id by sending a bad ω_i, and so choose c0 within the Decomp range. That is a hint with an adversarially chosen bounded coefficient, as in adaptive Hint-MLWE (2026/1585 [READ abstract]). The coset version of that adaptive lemma is not proven anywhere I read.
  - Kim et al.'s Definition 7 samples the coefficients from a fixed distribution C [READ]. So the non-adaptive lemma does not cover (b).
- **H5.** No release uses s̃ any more, and the DKG shares are Shamir-simulated. B̂ is uniform (plain MLWE with secret width D_h plus bounded adversarial shifts, as in L6 spec Thm 1 [READ]).
  - The challenge ciphertext is an MLWE sample in r with matrix [Â | B̂ | H_2(id*) | t], which is uniform: H_2(id*) is an unprogrammed RO output. Replace it by uniform.
  - *Assumption:* MLWE(χ_r) [known].
- **Releases of (π*, μ ≠ μ*).** Simulated in H4 like any other id ≠ id*. The release discipline ensures that only one w is revealed per π, so w_{π*,μ*} was never made public alongside the released one [INFERRED].

**What the sketch covers:** μ ∈ {0,1}* (unbounded), the adaptive choice of which ids are released and of id* (through random-oracle guessing), and up to Q released indices.

**What it does not cover:**
1. adaptive corruption;
2. the coset-plus-adaptive-coefficient hint lemma in H4;
3. the composition of the ENP24-style DKG and dealing at T > N/2;
4. more than one revealed w per index (forks);
5. QROM.

So C1 is **not a solution** by the coordinator's criterion. The gap that matters most is H4(b). If the Pre message counts against the target, that is a second gap.

### 4.5 Where C1 sits
- C1 is 2026/021 with its perturbation moved from "sampled by each releaser" to "dealt in advance by a set containing at least one honest dealer". Dealing in advance is what makes both messages Shamir shares and so releaser-oblivious.
- It is also Pelican's perturbation sharing (ENP24 rounds S1–S3 [READ §2.3]), moved offline and applied to an IBE target.
- Compared with L6's TSKE: TSKE deals one key per *enumerated slot*. C1 deals one perturbation per *proposal* and covers every outcome μ of that proposal through the trapdoor. The price is q ≈ 2^53 instead of 2^17, a ≈31 KB ciphertext instead of 2.7 KiB, and the Hint argument.

### 4.6 Sizes (n = 100, t = 67, κ = 128, R = Z_q[X]/(X^256+1), k = 8)
Parameters are taken from 2026/021 Table 1, non-robust row [READ]: q ≈ 2^50, σ_p = 2^35, σ_p′ = 2^27, β = 2^41, Q = 2^46. Since p is a sum over 34 dealers, q rises to ≈ 2^53 [INFERRED]. These are estimates: the lattice estimator was not rerun for module rank 8 over degree 256.

| item | size [INFERRED, scripts/attack_numbers.py] |
|---|---|
| ciphertext (u over three k-blocks, bit-dropped as in 2026/021, plus v) | ≈ 31 KB |
| mpk (B̂ ∈ R_q^{8×8}, t; Â from a seed) | ≈ 122 KB |
| Pre message ω_i (R_q^k) | ≈ 13.6 KB per validator per proposal |
| Rel message ζ_i (R_q^{3k}) | ≈ 40.7 KB per validator per finalized round |
| combiner input, t messages of each kind | ≈ 67 × 54 KB ≈ 3.6 MB |
| dealing per pool index, per dealer (34 explicit shares, 66 derived from seeds) | ≈ 1.4 MB plus V3S proof; ENP24's measured round-1 cost of 56·T kB at T = 67 gives ≈ 3.8 MB [READ formula, Table 2] |
| inbound per validator per index (34 dealers) | ≈ 1.4 MB |
| state per validator per index | ≈ 41 KB (erase after use) |

For comparison: Construction A uses 109 KB ciphertexts and 64 B releases with no dealing. TSKE uses 2.7 KiB ciphertexts, 2.15 KiB releases, and ≈ 21 MB or more of dealing per enumerated slot [READ L6 spec §7].

## 5. What would have to be true for C1 to work

1. Plover-style flooded trapdoor keys with RO identity columns give a sel-ID-IND TIBE with q ≈ 2^50 at Q = 2^46. **Known** [READ 2026/021 Thm 2 statement, Table 1; correctness of the proof CLAIMED].
2. Shamir shares mod q of an exact short vector reveal nothing beyond that vector to t − 1 holders, and combine exactly with large Lagrange weights. **Known** (standard; L6 spec Lemma 1).
3. A dealer-free sharing of Gaussian perturbations with proven shortness and bounded adversarial influence exists: V3S plus complaints. **Known for ENP24's setting** [READ ENP24 §2, Thm 4]. **Plausible** at N = 100, T = 67 with abort on detection. **Doubtful** for full robustness, because RS corrects only (|I| − T)/2 errors.
4. The aggregate p_π with one honest Gaussian contribution and at most f bounded adversarial ones is a good enough mask. **Plausible**. ENP24 Thm 4 handles the same "at most T − 1 arbitrary perturbations of norm bounded by B" structure for Pelican [READ].
5. Coset-Hint-MLWE with coefficients the adversary can steer within the Decomp range (H4(b)). **Plausible, unproven.** The pieces: Coset-Hint [READ L-P], adaptive Hint [READ 2026/1585 abstract], fixed-distribution Hint [READ 2023/623 Def. 7]. No source combines them.
6. Releases can be simulated by a per-identity NTRU trapdoor applied to the dealt p3 component after c0 is fixed. **Plausible**: the same mechanism as 2026/021 [READ §1.1 item 2], with dealt instead of local p3.
7. Honest validators agree on w_id before releasing. **Plausible** by certifying H(w_id) in the precommit quorum. With bad ω shares at t = 67, liveness can fail (no common w), but safety holds [INFERRED].
8. Verifiable shares at t = 67 at acceptable cost. **Doubtful.**
   - Shamir shares mod q are uniform, so shortness checks do not apply.
   - "Abort keys" A·[s]_i are not binding and leak A·s [READ L6 spec O2].
   - Per-share BDLOP-style commitments cost about 70 KB per share per index, so about 7 MB per dealer per index [INFERRED, rough].
9. Fork tolerance. **Doubtful as specified.**
   - With f ≥ 34 the discipline can be broken: two w's on one index. The proof then needs a trapdoor for the stacked [H_2(μ1); H_2(μ2)], which fails when one of them is μ* [INFERRED].
   - Releasing two keys on one index gives z − z′ = (c0 − c0′)·s̃ in the S-blocks. That is an exact linear image S·δ of the master secret, and k = 8 such images determine S [INFERRED].
   - A fix with K perturbations per index, z = Σ_k d_k(μ) p_k + c0 s̃, tolerates K − 1 extra releases. It multiplies dealing by K. An f-coalition can force at most ⌊(n − f)/(t − f)⌋ releases per index: 2 for 34 ≤ f ≤ 50, 5 at f = 60 [INFERRED, scripts].
10. The release budget Q = 2^46 per mpk is enough. **Known to be enough** for one proposal per second (about 2 million years). It is still bounded, and a DKG refresh restarts it.
11. The pre-finality ω message is acceptable to the application. **Plausible for BFT** (it rides on the prevote). **Doubtful for EF's strict "one message" requirement.**
12. C1′ (no Pre) has a proof. **Doubtful with this technique** (§3, C1′). Unknown in general.

## 6. Does L6's construction, or a variant, help?
- **L6's audit/spec (TSKE)** [READ spec §0–§9] is the exact-linear branch (C3). It helps C1 in four ways:
  - its Shamir-mod-q/RS release is the release layer C1 uses;
  - its robustness bound d ≤ n − 2f − 1 [READ spec Thm 2] is the same constraint C1 hits at t = 67;
  - its erasure rule (O8) applies to C1's per-index state;
  - its observation that unsigned shares are not attributable (§4.6) applies unchanged.
- **The variant that matters.** Make TSKE's per-slot key the *perturbation* of a single trapdoor key, instead of the key itself. That is C1. It turns TSKE's enumerated outcomes into unbounded μ per proposal, and its slot identity can contain the blockhash (L6 spec O7 notes TSKE cannot). The costs: Hint-MLWE, q ≈ 2^53, ≈31 KB ciphertexts, and the Pre message.
- **The cover-free variant** (spec §3.5) does not help with unbounded identities. Its release budget per key grows with the square root of the column count [READ spec §3.5, CLAIMED bound].
- **The Sperner per-round variant** (spec §3.5, last paragraph) relies on "at most one outcome per round released", as C1 does. Both depend on chain safety in the same way.

## 7. What I did not read
- 2026/021 §5 hybrid proofs and Lemmas 13–15 in full. C1's H4 relies on their transition, which I did not verify.
- Lapiha–Prest §3 (the Coset-Hint-MLWE reduction) beyond the overview.
- 2026/1585 beyond the abstract, §1, Lemma 5 and Tables 2–3, including the AHMLWE proof.
- ENP24 §4–5 proofs; I read only §2, the V3S algorithms, the robust protocol header, Thm 4's statement and Table 2.
- Hermine §4.2 simulation proofs.
- LaTSEC beyond the abstract and introduction.
- SEC (2026/2841): not read by me; numbers via L6.
- elLWE (2023/404): overview and experiment only.
- BLT §4 (explainable SampleLeft) proofs.

Lattice-estimator runs for k = 8, d = 256, q ≈ 2^53 were not done; the sizes reuse 2026/021's κ = 128 parameters at equal total dimension.

# L19: when may a validator release its slot-key share, and does verifiability help a briber?

L19, 21 December 2026. Research lane for the consensus-release paper. Tags: **[READ source, place]** means I read it there; **[RAN script]** means I ran it, with the output saved next to the script; **[INFERRED]** means my own derivation. Scripts are in `scripts/` (run with `python3 -I`). Text copies of the papers I used are in `txt/`. Fetched code and on-chain data are in `web/` (untrusted data).

Notation: n = 3f+1 validators, at most f of them Byzantine, asynchronous before GST. A slot key is the key for (h, X): height h, outcome X. "Exposure" E is the largest number of honest validators that can be made to send their share for a binding that is never decided. A release at reconstruction threshold k is safe only if f + E < k. Liveness needs k ≤ 2f+1 if honest validators alone must reconstruct.

## 0. Answers in brief

1. **The tension resolves cleanly, and both lanes were partly right.** Riding on a vote is safe only when two things hold together. The share must be bound to the protocol's own decision unit: the round or view and the block digest, not (h, X). The vote must be the one sent by a validator that is already locked. Then f+1 honest votes for the binding make it univalent. The threshold must also equal the finalization quorum (2f+1, or the stake equivalent). This is the "tight threshold" rule of Xiang et al. [READ arXiv 2407.12172, Alg. 2, Def. 4, Thm. 1]. TrX (Aptos) is safe in this sense because its share is bound to round and digest, not because it rides on the final vote. A key that the *sender* names as (h, X) cannot ride on any vote in Tendermint or the HotStuff family. [INFERRED from the rows below]
2. **Tendermint is worse than L12 said.** Six rounds suffice for *every* honest validator to precommit the losing value. Then the adversary holds all n shares of key(h, X), so no threshold survives, not even n. The exhaustive search finds this for f = 1, and the replay checks it for f up to 666. With the key bound to (h, round, value) instead, at most f honest validators can precommit a value that is not decided, so k = 2f+1 is safe. [RAN `tendermint_search.py`, `tendermint_six_rounds.py`; READ arXiv 1807.04938 Alg. 1]
3. **Aptos does not release in votes today.** On aptos-core `main`, a validator broadcasts its decryption-key share only after the block is *ordered*: `SecretShareManager` derives and sends it from `OrderedBlocks`. Mainnet's encrypted-transaction DKG config has secrecy 1/2 and reconstruction 2/3. The randomness fast path, which did release at the order vote with a second sharing at 2/3, was disabled in February 2026 and deleted in March 2026. L16's "release-in-votes, deployed" is wrong for the current code; it describes TrX §5.1's prototype. [READ `web/secret_share_manager.rs` l.134–218; RAN mainnet resource query, `numbers.py`; READ PRs #18644, #18870]
4. **Earliest safe release points** (cold question, §8):
   - Alpenglow: at the validator's `FinalVote(s)`, with the key bound to slot s and threshold ≥ 60% of stake.
   - Aptos: at the order vote, if the key is bound to (epoch, round, digest) at threshold ≥ 2/3. If the key is bound to (h, X), only after local ordering.
5. **Bribery.**
   - eprint 2026/1826 defends only coalitions *smaller* than t that pick themselves using secret information. It says outright that bribing ≥ t parties is handled by calibrating t. Its attack target is hidden-committee schemes. None of our designs samples hidden committees. [READ 2026/1826 §1, §4.3]
   - For coalitions of t or more, no share format stops a briber. The briber can always check the *reconstructed* key against the public key or a known ciphertext. In construction A each seed already checks itself against the member's published ML-KEM key.
   - Public verifiability therefore helps the slasher far more than the briber: it is the slasher's only source of attribution. But slashing only deters when the bought shares must *surface*. In the attested swap they must, so bribery costs at least t_rel times the slashable stake. For private reading of sealed content they need not, and only threshold, timing, short windows and value caps protect.
   - Recommended design in §6. [INFERRED from the sources in §5]

## 1. Re-checking the Tendermint script, and a stronger execution

**The L12 script is faithful to Algorithm 1.** [READ 1807.04938 Alg. 1 lines 22–67; READ L12 `scripts/tendermint_exposure.py`]
- Prevotes follow lines 22–33, including the `lockedRound ≤ vr ∨ lockedValue = v` test and the 2f+1 PREVOTE(vr, v) precondition.
- Lock and precommit follow lines 36–41. A process precommits on a polka while `step = prevote`, whatever it prevoted itself.
- Timeouts follow lines 57–64.
- One subtlety holds in the script: line 36 only updates `validValue` for the *current* round, so round-0 polkas seen late cannot steer later honest proposals. The script uses Byzantine proposers, so this does not matter there.

**Exhaustive search** (`tendermint_search.py`). [RAN]
- The adversary leads every live round. It picks who receives the proposal in time and who sees the polka in time. Byzantine validators prevote the proposed value and precommit only to complete the decision of w.
- The search is exact up to R rounds.

| f | rounds | honest that precommitted losing u: key (h, X) | max honest u-precommits in one round: key (h, round, value) |
|---|---|---|---|
| 1 | 4 | 2 (= 2f, L12's execution) | 1 |
| 1 | 6 | **3 = all honest** | 1 |
| 1 | 8 | 3 | 1 |
| 2 | 5 | 4 | 2 |

The f = 2, 7-round case did not finish in 600 s; the replay covers it.

**Six-round execution, any f** (`tendermint_six_rounds.py`). [RAN, every step asserted against its line's guard]
- Setup: honest groups G0 (f), G1 (f) and G2 (1); Byzantine Z (f).
- r0: u is proposed. G0 and G1 prevote u, G0 locks u.
- r1: w (vr = −1). G1 and G2 prevote w; nobody sees the polka in time.
- r2: u with vr = 0. G1 locks u.
- r3: w with vr = 1. G0 prevotes w, since lockedRound 0 ≤ 1.
- r4: u with vr = 2. G2 sees the polka and locks u.
- r5: w with vr = 3. G0 and G1 prevote and precommit w, and Z completes the decision.
- Output: "n=100 f=33: decided=w; honest that precommitted u: 67 of 67; adversary holds 100 of 100 shares of key(h, X(u)); max honest u-precommits in one round: 33". The same holds for f = 1, 2, 5 and 666.
- Z never signs two values in one round.

**Why the per-round binding is safe.** [INFERRED; consistent with the search]
- If f+1 honest validators lock u in round r, the first later polka for w needs f+1 honest prevotes. The remaining honest validators number only f, so at least one locked validator must prevote w.
- A locked validator prevotes w only with lockedValue = w, or with a valid round vr ≥ r that is a w-polka. Neither exists before the first w-polka after r.
- So u is univalent. Hence E(h, round, value) ≤ f, and k = 2f+1 is safe.
- The search attains E = f: the hrX column above.

**What does not follow.** A pure network adversary with zero Byzantine validators may also be able to expose all 2f+1. That would need honest proposers with the right `validValue` in each round. I did not construct it. [open]

## 2. Per-protocol table (question 1)

δ = one message delay. The "latency cost" column is extra delay before the key is available, compared with local finality.

| Protocol | Share bound to | Sent with | Safe? | Execution or argument | Latency cost |
|---|---|---|---|---|---|
| Tendermint | (h, X) | precommit | **No, at any k ≤ n** | 6-round execution, all 2f+1 honest exposed [RAN] | — |
| Tendermint | (h, round, block) | precommit | Yes at k = 2f+1 (only) | f+1 locked in round r ⇒ univalent; E = f [INFERRED, RAN search] | 0 (fallback +1δ when < 2f+1 precommits carry shares) |
| Tendermint | (h, X) | vote extension of h+1, or a message after local commit | Yes at any f+1 ≤ k ≤ 2f+1 | honest shares exist only for the decided X (agreement) [READ L12 §1.3] | one height (VE), or +1δ |
| Tendermint | any | prevote | No | all honest can prevote a value that loses [RAN search, prevote sets] | — |
| AptosBFT (Jolteon 2-chain + order votes, the protocol AIP-144 integrates with) | any | first vote | No | all 2f+1 honest vote for B, the QC is withheld, and a TC with lower hqc abandons B [INFERRED from `safe_to_vote`] | — |
| AptosBFT | (epoch, round, digest(cts, round)) | order vote | Yes at k ≥ 2/3 stake (fast path needs a second sharing, t′rec ≈ 0.83) | f+1 honest order-voters have one_chain_round ≥ r and no timeout at r, so every TC ≥ r contains one of them and every later certified block extends B; E ≤ f, attained in the replay [READ `safety_rules_2chain.rs`; INFERRED; RAN] | 0 in the good case; TrX: 8 ms against 56 ms [READ 2025/2032 §7]; randomness 24.7 against 85.5 ms [READ 2407.12172 Table 2] |
| AptosBFT | (h, X), or batch digest *without* round | order vote | **No, up to k = 3f** | B (X) is order-voted by A (f); F (Y) is certified and its QC hidden; B′ (X) is order-voted by A2 (f); a TC with Z reporting QC(F) lets C extend F. 2f honest plus f own [RAN `aptosbft_exposure.py`] | — |
| AptosBFT, deployed | (epoch, round, block_id, digest) | after ordering (`OrderedBlocks`) | Yes; secrecy 1/2, reconstruction 2/3 on mainnet | only ordered blocks get honest shares [READ `secret_share_manager.rs`; RAN `numbers.py`] | +1δ |
| HotStuff-2 / Jolteon / HotStuff | (view, block) | vote2 / second-phase / commit vote (sent once locked) | Yes at k = 2f+1 | Lemma 4.1 argument with f+1 locked honest validators [READ 2023/397 Fig. 1, §4.2; INFERRED] | 0 |
| HotStuff-2 / Jolteon | (height, X) | same | No (E ≥ 2f) | the AptosBFT construction transposes: locked A refuse F, and F's continuation gets votes from A, c and Z [INFERRED] | — |
| HotStuff (3-phase) | any | precommit-phase vote (before the lock) | No | votes do not lock [INFERRED] | — |
| MonadBFT | (view, proposal) | the vote on the child that carries QC_v | Yes at 2f+1 [INFERRED, standard 2-chain] | — | 0 relative to full finality (grandparent rule) [READ 2502.20692 §3 items 1–4] |
| MonadBFT | (view, proposal) | first vote | Only if the leader does not equivocate | tail-forking resistance: f+1 honest votes on a fresh proposal ⇒ in the chain unless the leader equivocated [READ 2502.20692 Thm 2, Cor. 1]; with equivocation, an NEC may abandon p [INFERRED, not replayed] | 0, but the leak then comes with provable equivocation, which is not privacy |
| Alpenglow v1.2 | slot s (or (s, X), or (s, b)) | NotarVote | **No** | correct NotarVoters up to about 60% of stake can be overridden by a skip certificate; with < 20% Byzantine, thresholds up to 80% are exposed [INFERRED from Def. 16, Table 6] | — |
| Alpenglow v1.2 | slot s (or (s, X)) | `FinalVote(s)` | **Yes at k ≥ 60% stake** | correct FinalVoters > 40% ⇒ no skip certificate and no other notarized block (Lemma 28's proof); later blocks need ParentReady through s, so b is univalent. Not finalized ⇒ correct FinalVoters ≤ 40% ⇒ adversary < 60% [READ v1.2 Def. 14–16, Alg. 1–2, Lemmas 21–28] | 0 against slow finality; +1 round against fast (80%) finality; BadWindow nodes never FinalVote and need the slow path |
| Cadence / Chorus (Monad research) | slot identity | at the slot deadline, threshold f+1 | Safe for its own goal, "too late to react"; **not** outcome-conditional | the key opens all proposals of the slot whatever is included [READ 2607.02275 App. C.2, p. 22 "Early voting"] | 0 (time-triggered) |

Notes.
- **Binding is the whole game.** Aptos's share binds the round twice. `SecretShareMetadata` carries epoch, round and block_id, and `Digest(cts, digest_round)` includes the round [READ `web/secret_sharing.rs` l.33–39; `decryption_pipeline_builder.rs` l.445]. AIP-144 requires "context-dependence: an adversary must not be able to combine decryption key shares across different rounds" [READ `src/aip-144.md`].
- In my AptosBFT replay, B and B′ could carry the *same* batch. If the digest did not include the round, their shares would pool to 2f honest plus f own, and the batch would open without inclusion. [INFERRED from RAN]
- TrX's CCA game encodes the same assumption: at most one batch per decryption context, and fewer than Δ honest shares per context for any batch holding the challenge [READ 2025/2032 Def. 3.5, Remark 3].
- **Xiang et al. already flag the Tendermint error elsewhere.** They cite an encrypted-mempool scheme on Tendermint that releases shares "when voting for a block" as insecure, because it "mistakenly assumes only a single round of consensus voting" [READ 2407.12172 §7].
- Their tight-threshold theorem needs PREFIN to have two properties: "at most one m per round" across honest validators, and "globally finalized iff t_fin parties PREFIN". Tendermint's precommit has them per (h, round) and lacks them per h. Their claim that Tendermint fits "or can be easily adapted" is true only at round granularity. [READ 2407.12172 Def. 4, §2.1; INFERRED]
- **The impossibility for ramp thresholds is real and practical.** With stake weighting, secrecy is below reconstruction, and no fast path is safe at the slow path's thresholds (Thm. 1). Aptos therefore needed a second DKG sharing at (2/3, 0.83) for the randomness fast path, and has since deleted that path. [READ 2407.12172 Thm 1, App. E.2–E.3; READ aptos-core PRs; neither PR states a reason]

### 2.1 General rule

A share may ride on vote type V with binding β only if all of the following hold [INFERRED, generalising 2407.12172 Def. 4 / Alg. 2]:
1. An honest validator sends V for at most one β per binding context.
2. f+1 honest V's for β make β univalent. In practice V is the vote of a validator that is already locked or prefinalized: Tendermint precommit, HotStuff-2 vote2, Aptos order vote (never after a timeout in that round), MonadBFT second-phase vote, Alpenglow FinalVote.
3. The share's binding includes everything that indexes the decision unit: round or view plus block digest, or the slot in Alpenglow.
4. The release threshold equals the finalization quorum (2f+1; stake 2/3; Alpenglow 60%) after rounding. Ramp weights need a second sharing.
5. A slow path releases after local decision whenever fewer than k V's carry valid shares.

Where the sender must name the key without knowing the round, release after local decision. That covers our slot keys (h, X) in Tendermint and the HotStuff family. Alpenglow is the exception: slots are clock slots, so the sender can name (s, X).

**Two-layer variant, zero added latency for (h, X) keys.** [INFERRED, not built]
- Each validator puts Enc(K_{h,r}, its share of dk_{h,X(v)}) into its non-nil precommit (or order vote) in round r, together with its share of the outcome-independent round key K_{h,r}, at threshold 2f+1.
- Within one round, honest non-nil precommits are all for the round's unique polka value. So K_{h,r} reconstructs only if f+1 honest validators locked that value, which is then univalent.
- A hash-only K_{h,r}: each validator wraps its inner key under the other operators' committed per-round seeds, construction-A style, costing about n·32 B per vote (3.2 kB at n = 100).
- This is [66]'s tight fast path, moved to a layer the validators can name per round.

## 3. What TrX and Aptos actually do

- **TrX paper.** Shares are released "optimistically … simultaneously with the final vote", with a slow path behind them. The paper defers the vote interaction to [66] = 2407.12172. Its measured overhead falls from 56 ms to 8 ms. [READ 2025/2032 §5.1, §7]
- **AIP-144.** A validator derives its share during voting but "does not broadcast this share until it receives consensus votes confirming the block". [READ `src/aip-144.md` flow]
- **aptos-core main.** `process_incoming_blocks(OrderedBlocks)` enqueues the derive, and `process_completed_derive` persists the share and then broadcasts `SecretShareMessage::Share`. That is post-ordering release. [READ `web/secret_share_manager.rs` l.134–218]
- **Mainnet config.** `ChunkyDKGConfig` V1 is secrecy 0.5000, reconstruction 0.6667. `RandomnessConfig` is V1 (no fast path), secrecy 0.50, reconstruction 0.66. [RAN `numbers.py` on `web/mainnet-*.json`, fetched 2026-12-21]
- Under secrecy 1/2, an order-vote fast path would be unsafe: f honest order votes plus f own is 2/3 > 1/2. Post-ordering release is the correct choice for that threshold. [INFERRED]
- **The consensus itself.** Jolteon 2-chain, order votes (AIP-89) and optimistic proposals (AIP-131).
  - `safe_for_order_vote` requires round > highest_timeout_round.
  - `safe_to_timeout` requires hqc.round ≥ one_chain_round.
  - The vote rule checks only the TC's highest hqc. It has no lock check.
  - I did not find Raptr in `main`'s consensus README. [READ `web/aptos-consensus-README.md`, `safety_rules_2chain.rs`, `safety_rules.rs`]

## 4. Bribery: what eprint 2026/1826 shows

Bormet, Othman and Wagner, "Threshold Encryption with Internally Motivated Corruptions". [READ the whole text: §1–4 and §7 closely; the proofs in §5.2–5.5 and §6.2–6.3 skimmed]

- **Model (IND-IMC-CCA).** Corruption and partial-decryption oracles take a set S and a "motivation function" ψ. Each party i in S is corrupted, or releases, iff ψ(pp, pk, i, sk_i, d_i, c) = 1. The game requires |Cor_sk ∪ Cor_pd| < t at the end [READ §3.2, Fig. 3]. The bribery story is a contract that "pays parties who reveal their decryption share", where each party decides on private information such as committee membership [READ abstract, §1].
- **Scope.** It protects only coalitions *below* t that select themselves. For t or more: "the canonical approach … would be calibrating the threshold t such that bribing ≥ t parties is too expensive compared to MEV gains" [READ §1]. Footnote 4: a briber would hide the purchased shares "using encryption together with zero-knowledge proofs".
- **Attacks.**
  - (§4.1) Bit extraction through many partial-decryption queries on non-challenge ciphertexts, with ψ = j-th bit of sk_i.
  - (§4.2) One query whose ψ decrypts the challenge internally, using t−1 static corruptions.
  - (§4.3) Committee schemes à la Hall-Andersen–Simkin–Wagner: the encryptor samples a hidden committee of M ≪ t members. ψ = "my partial decryption is not ⊥" makes exactly the committee release, and the message falls. The generic lesson is that motivation functions on non-challenge decryptions must not depend on sk_i.
- **Defences.** All are DDH/BDDH in the random-oracle model, so not post-quantum.
  - Π_ZEG: ElGamal with zero-sharing masks H_PDec(c)^{y_i}, a hashed mask H_mask(Z), and parallel repetition u·v. Secure for static corruptions plus internally motivated partial decryptions that do not read sk_i.
  - Π_Pair: constant size on BLS12-381, with partial decryptions of ℓ·576 B.
  - Π_CS: Cramer–Shoup-like keys, which also allow internally motivated adaptive corruptions.
  - The statistical core lemmas cost C(n, t−1)/p^{uv}. ℓ = 1 suffices up to n = 131 at λ = 128. [READ §5.1–5.4, §6.1, §7]
- **Not covered.** Coalitions of t or more, deterrence, and accountability. The paper points to threshold traitor tracing for that [READ §1.2].

**Applied to our designs.** [INFERRED unless tagged]
- *No hidden committees.* A's rosters are in the policy, so the §4.3 attack does not apply. But a sender that *samples* a small public roster for size makes the roster the bribery target: cost t_roster, not 2f+1.
- *The generic attacks do not transfer to per-tag release.* In A, and in per-slot threshold ML-KEM, a "partial decryption" is the release of the whole per-tag secret. Any release under the challenge's tag therefore counts against the budget, and releases under other tags reveal nothing about this tag's secret, which is independently derived (a GGM leaf or a fresh MPC key).
- *Statistical term.* A shares a 256-bit K limb-wise over GF(2^16). The paper's proof shape needs log2 C(n, t−1) + 128 ≤ 256, which holds for n ≤ 139 (n = 139: 124.5 bits) and is vacuous at n = 200 (180.9) or 1000 (913.7). This is a proof gap, not an attack; doubling K to 512 bits closes it to n ≈ 400. Threshold ML-KEM shares (768 coefficients mod 3329, about 8,987 bits) pass up to n = 2000. [RAN `numbers.py`]

## 5. Does verifiability help a briber more than a slasher?

**What a briber needs.** It needs to (a) know a purchase is valid, (b) pay atomically, and (c) keep the shares private.
- Per-share public verifiability gives (a) per share at once: a Keccak path for A, one hash plus one inner product for Route F.
- Without it, the briber still gets (a) *collectively*. Every slot key validates itself. A's seed must regenerate the member's published ML-KEM key, which is public because senders encrypt to it. A threshold ML-KEM dk checks against ek with KeyValid. Any key can be tested against a known ciphertext.
- So an escrow that pays on successful reconstruction always works. With extra shares, error-locating decoding identifies cheaters, as in Route D or the Berlekamp–Welch step of A's linear release. [READ L12 §3.1, A README "Linear release"; INFERRED]
- For A, the shares *cannot* be made non-verifiable: the public per-member key is itself a binding commitment to the seed.

**What a slasher needs.** It needs an attributable object that an honest validator could never have produced.
- Under V6, honest validators never release a share for an outcome that loses. So *any* valid, attributable share for a losing (h, X′) is a confession, at any time.
- That needs per-share verifiability plus attribution (A's member-bound Merkle leaf; Route F's root R_j). Deniable or designated-verifier shares (Route M's pairwise MACs) remove it: verifier j could have forged i's tag. [READ L12 §3.3; INFERRED]
- Without V6 the confession is worthless. Honest validators who re-locked would be slashed. That is the L12 finding, and §1 shows it reaches all honest validators in Tendermint.

**Verdict.**
- Verifiability helps the slasher decisively and the briber marginally: it only saves the briber an escrow and a few redundant shares.
- But slashing deters only if evidence surfaces. A ZK-private purchase (footnote 4) keeps the shares with the briber, and the briber can offer sellers insurance: a deposit forfeited if any seller is slashed. That neutralises its own power to snitch. The cost of bribery then falls back to the bribes plus locked capital.
- So the tension between accountability (transferable evidence) and bribery resistance (non-transferable shares) is real for the same object before the event. Choosing non-transferable shares buys almost nothing, because coalition-level verification remains. Keep verifiability and get deterrence from the *use* side. [INFERRED]

**The ideas, one by one.** [INFERRED unless tagged]
- *Deniable or non-transferable shares.* They break per-share pricing, but not pay-on-reconstruction escrow, and they destroy attribution. Net negative.
- *Designated-verifier shares* (Route M). The verifier's MAC keys can be bought, there is no public evidence, and a vote's validity becomes subjective [READ L12 §3.3]. Net negative.
- *Shares verifiable only after the event.*
  - The verification data must come from someone other than the share owner, or the owner sells it with the share.
  - This is possible only for jointly generated keys: for example, commitments salted by H(dk, j) and computed inside the generation MPC. After release dk is public and every share becomes checkable. Before, only a coalition that has already succeeded can check.
  - It removes per-share pricing before the event and keeps attribution after it.
  - It is impossible for A, whose public keys commit to the seeds. It is not worth its MPC cost, because coalition escrow still works.
- *Collateral and slashing above the bribe.* This works exactly when the purchase must surface.
  - In the **attested swap** it must. The claim on chain B publishes t_rel preimages for (k, o), and if chain A resolves the other outcome those preimages are self-proving evidence [READ L15 §4.2–4.3].
  - So the swap is bribery-safe while its value is below t_rel · s_min (minimum slashable stake): about (2f+1)·s_min.
  - This holds only if L15 §4.1's rule "the vote that finalizes it must carry it" is changed to release after local decision. Otherwise §1's execution lets Alice, with f validators, collect t_rel honest preimages for outcome 1 while her payment loses. That is theft with no bribe, and the honest validators who re-locked get slashed.
- *Self-incrimination.*
  - The strongest lever, and it exists in the literature as secret sharing with snitching (SSS): any illegal reconstruction, even inside MPC, leaves at least one participant with a proof for a judge. It rests on the assumption that massive hashing is infeasible in MPC ("individual cryptography"). [READ 2024/1610 abstract, §1, §3 toy construction]
  - The mechanism: the chair must brute-force partial preimages H(X‖Y) = Z, and any Y found is a fraud proof.
  - It is hash-based, so plausibly post-quantum. A briber who acts as chair holds the proof itself, so insurance again neutralises it unless the judge rewards the first snitch above any insurance.
  - It is not designed for publicly verifiable release.
- *Encrypting shares to a briber-proof aggregate* (my two-layer key, §2.1). It removes *honest* leakage from timing. It does nothing against bribery, because the owner still knows its plaintext share. If the DKG gave validators only Enc(K_{h,r}, share), the briber would buy 2f+1 outer shares instead: the same threshold. [INFERRED]
- *Traitor tracing* (2024/405 and the line cited in 2026/1826 §1.2). It needs black-box access to a decoder the briber never releases. [title and abstract only]

**A gap specific to jointly generated keys.** With L9's generation, f+1 validators who pool their generation views decrypt early, and pooling transcripts leaves no attributable evidence. The bribery threshold for threshold ML-KEM is therefore f+1, and silent, unless the 2f-private generation of L12 §4.3 is used. A has no generation step to buy. [READ L12 §0 item 1; INFERRED]

## 6. Recommended design

1. **Timing.**
   - Release (h, X) shares only after local decision: the CometBFT vote extension of h+1, or a message after local commit; in AptosBFT, on `OrderedBlocks`.
   - Ride on a vote only per §2.1: bound to (round, digest), the vote of a locked validator, threshold equal to the quorum, plus a slow path.
   - In Alpenglow, ride on `FinalVote(s)` at k ≥ 60% of stake, with the key named by slot.
   - Apply this to A (already in its README), to Route F, and to L15's attested swap (needs a change).
2. **Thresholds.** Release at 2f+1 (stake 2/3, rounded with margin). Use generation that is 2f-private, or A's local keys, so the bribery threshold is 2f+1 and not f+1.
3. **Evidence.**
   - Keep per-share public verifiability.
   - Add *LosingRelease*: one valid release for a tag whose lane resolved to another outcome. A's `Equivocation` needs two releases, and a seller who withholds its own winning release escapes it.
   - Add *EarlyRelease*: a release posted on-chain at a height before its admitting block.
   - Pay whistleblowers.
4. **Make use surface.** Prefer consumers that verify releases on-chain (the attested pattern), and cap the value per slot below t·s_min.
5. **For private reading of sealed content,** where nothing surfaces:
   - cap the value per key;
   - shorten the window with A's puncture at resolution, after which losing branches cannot be sold;
   - prefer per-item admission or reserved lanes (L16 opportunity 2) over keys that open many items;
   - never sample small or hidden rosters.
6. **Research bet.** SSS-style snitching on top of A: reconstruction of K requires hash work, and a coalition's reconstruction leaves a snitch proof. It is open how this combines with public release.

## 7. Open problems

- Is E = 2f tight for HotStuff-family (h, X) keys? I have the execution and an argument for siblings with the same parent, but no model check over forked parents.
- Can a network-only adversary (zero Byzantine) expose all honest Tendermint precommits using honest proposers and `validValue`?
- Write and prove the two-layer per-round key (§2.1) and measure its n·32 B per vote. Check Aptos's optimistic proposals against it.
- MonadBFT with an equivocating leader: replay the NEC path. Also check reproposals against digest-only binding.
- Alpenglow with keys indexed by chain height rather than slot. Check how BadWindow, skip-fallback and FinalVote interact under the 20+20 fault model (§3.3 of the whitepaper, unread).
- A bribery market model: the price of t shares given slashing, insurance contracts, ZK-private delivery and snitch rewards. When does the first-snitch reward beat insurance?
- Whether the IMC statistical gap for A above n = 139 is real or only a gap in the proof technique.

## 8. Cold question

*For Alpenglow and for Aptos's protocol, give the earliest moment a validator may release its share for (h, X) such that no execution with f Byzantine validators exposes a threshold of honest shares for an undecided outcome; and say whether making shares publicly verifiable helps a briber more than a slasher.*

**Alpenglow (v1.2).**
- The earliest moment is when the validator casts `FinalVote(s)`. At that point it holds the notarization certificate of the unique notarized block b in slot s, has voted notar for b, and has no BadWindow.
- Conditions: the key is bound to the slot (s, X(b)), and the release threshold is at least 60% of stake, equal to the finalization certificate. Under Alpenglow's assumption of < 20% Byzantine stake, an unfinalized slot has at most 40% correct FinalVoters, so the adversary holds < 60%.
- `NotarVote` is too early.
- A validator with BadWindow in s, or a key below 60%, or a key indexed by chain height, must wait for local finalization.
- [READ v1.2 Def. 14–16, Alg. 1–2, Lemma 28; INFERRED]

**Aptos (Jolteon 2-chain + order votes).**
- *If the share is bound to (epoch, round, block digest including the round) at a fast-path secrecy threshold of 2/3 stake or more:* the earliest moment is the order vote. That is on receiving QC(r), and only if the validator has not timed out at round r.
- *If the share is for a key named (h, X):* the order vote is unsafe. The replay exposes 2f honest validators plus f own. The earliest safe moment is local ordering (2f+1 order votes, or the 2-chain rule).
- Local ordering is what aptos-core main does, at secrecy 1/2.
- [READ `safety_rules_2chain.rs`, `secret_share_manager.rs`; RAN `aptosbft_exposure.py`]

**Verifiability.**
- It helps the slasher more. It is the only route to attribution, and the briber can verify a coalition anyway against the self-checking public key. In construction A, each seed checks itself against the member's published key, so verifiability cannot be removed.
- It helps the slasher only when the bought shares must surface. That holds in the attested swap, where bribery costs at least t·s_min. It fails for private reading, where threshold, release timing, short windows and value caps are what protect.

## 9. What I did not read

- The Raptr paper, and whether Aptos mainnet runs it. I read aptos-core `main`'s README and safety rules, not a mainnet release branch.
- AIP-89 and AIP-131 texts; I relied on the README and the code.
- CometBFT ABCI++; I relied on L12.
- Alpenglow v1.2 liveness and §3.3 (high crash faults).
- MonadBFT §4 onward beyond the rules and Thm 2 / Cor. 1.
- Cadence's full Chorus protocol (Alg. 2–6) and its hiding proof; I read C.2, the decryption paragraph and early voting.
- The original 3-phase HotStuff paper; that row is from memory of the protocol and marked [INFERRED].
- 2026/1826's proofs, skimmed.
- SSS (2024/1610) beyond the toy construction.
- Traceable secret sharing (2024/405) beyond title and abstract.
- HSW25 (2026/1826 ref. [52]).
- The SPOCK complete-knowledge paper in paperbin (eprint 2026/738).
- The dark-DAO and vote-buying literature, and ember's dark-coordination paper (memory says to read it before privacy design; this lane did not touch DreggFi).
- Whether Aptos's PRs #18644 and #18870 give a reason for dropping the fast path; their bodies do not.

No eprint papers were missing from the mirror, so I added nothing to WANTED.md.

## Files

- `report.md` (this file)
- `scripts/tendermint_search.py`, `.out`: exhaustive search, f = 1 (4/6/8 rounds) and f = 2 (5 rounds)
- `scripts/tendermint_six_rounds.py`, `.out`: all honest exposed, any f
- `scripts/aptosbft_exposure.py`, `.out`: 2f honest order votes for (h, X) with F decided; per-block ≤ f
- `scripts/numbers.py`, `.out`: Aptos mainnet thresholds; the 2026/1826 statistical term for A and for threshold ML-KEM
- `txt/`: TrX 2025/2032, 2026/1826, 2407.12172, 1807.04938, Jolteon 2106.10362, HotStuff-2 2023/397, MonadBFT 2502.20692, SSS 2024/1610, TSS 2024/405
- `web/`: aptos-core sources and mainnet JSON, fetched 2026-12-21

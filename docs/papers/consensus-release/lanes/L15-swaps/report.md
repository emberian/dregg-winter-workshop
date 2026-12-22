# L15: Are "griefless atomic swaps" our innovation?

21 December 2026. Lane L15 of the consensus-release paper. Tags: [READ] means I read that section of the paper, [RAN] means I ran it (scripts are in `scripts/`), [INFERRED] means my own reasoning, not checked by anyone.

## 1. Verdict

No, not as stated. Three separate things are true.

1. **The goal is old.** Griefing and the free option in atomic swaps have been named and attacked since 2018–2019, and three of the nine papers on the root's list are about exactly that (a fourth prices the option explicitly). [READ, Han–Lin–Yu §1, §8; Xue–Herlihy §1–2; 4-Swap §1–3]
2. **The root's conclusion was still wrong in an interesting way.** Every grief mitigation on the root's list works by premiums or collateral. They compensate the victim for a lockup; they do not remove the lockup, and they do not remove the option. Xue and Herlihy say so in their abstract: sore loser attacks "cannot be entirely eliminated". [READ] A release-on-consensus swap does something none of the nine does: it removes both timelocks and the counterparty-held secret, so there is nothing to wait for and nobody who chooses whether to reveal.
3. **But the nine were the wrong list.** That property already exists in a line of work the root did not cite: commit-chain swaps, where one chain decides commit or abort and the other chain follows the decision. Herlihy, Liskov and Shrira's CBC protocol (VLDB 2019, arXiv 1905.09743, §6), Zakhary, Agrawal and El Abbadi's AC3WN (arXiv 1905.02847), and the IBC atomic swap application (ICS-100) all give swaps with no hash timelocks, cancel at any time, and no premiums. [READ, all three] At the level of what each trader is guaranteed, a release-on-consensus swap is the same protocol as the CBC protocol with chain A as the certified chain.

What is left for us is narrow and real. In every commit-chain design the asset chain must *verify* the deciding chain: a light client, a relay contract, or a validator certificate checked on chain. In ours the decision arrives on chain B as hash preimages, so chain B needs only hashlocks and knows nothing about chain A. The closest cryptographic precedent for that delivery is verifiable witness encryption to threshold signatures (VweTS, eprint 2022/499), which is pairing-based and defined for one-way oracle payments, not swaps. Ours would be the hash and ML-KEM version of that idea, with the validator quorum of chain A as the oracle. That is a new instantiation and a new combination. It is not a new swap functionality, and I would not title anything "griefless atomic swaps".

One finding goes the other way and matters for the paper. The variant that uses no encryption at all (section 4, "attested") is both simpler and more accountable than the sealed one, because any early unlock on chain B must publish the validators' per-slot preimages on a ledger the cartel does not control. That repairs, for this application, the hole lane L3 found in Construction A.

## 2. The nine papers, read

### 2.1 Comparison table

"Txs" counts on-chain transactions on the success path. "Online" means a party must act again before a deadline or lose something.

| Paper | Threat model | What it solves | What it leaves | Assumptions | Txs / rounds | PQ | Online |
|---|---|---|---|---|---|---|---|
| 4-Swap (arXiv 2508.04641) | Parties and miners all rational; two UTXO chains with multisig; synchronous, global clock; mempools visible [READ §4] | A party that abandons after the other locked pays a penalty (Lemma 1). Fee-bribery of miners deterred by mutual destruction plus bribery premiums. Four transactions. [READ §5–6] | Reverse bribery (§7: fixing it costs 5–6 txs). The lockup itself: worst case both wait for refund timelocks (§5.2). An offline A loses its whole principal if B publishes A's lock and A does not answer within t1 (Lemma 1 proof, case 1). | Each party holds funds on the other chain for a griefing premium, plus a bribery premium (§4, §5.2). Premium sizes are assumed, not derived ("the value gained by exchanging the tokens is less than losing any of the premium"). UC proof is for a relaxed protocol with time removed (App. A). | 4 on-chain; off-chain setup with presigned claim and refund txs | Not discussed; 0 hits for "quantum" [RAN grep] | Yes, both, against t1, t2, t4 |
| Xue–Herlihy, hedged swaps (arXiv 2105.06322) | Byzantine parties; chains themselves not attacked; known delay bound Δ, suggested about 12 hours [READ §3, §5.1] | A compliant party whose escrow is not redeemed receives a premium it considers sufficient (Def. 1). Extends to n-party swaps, brokers, auctions. | States that the attack "cannot be entirely eliminated" (abstract) and that elimination "seems impossible" (§1). Aim is compensation, not deterrence (fn 3). The premium phase is itself exposed; bootstrapping rounds shrink that exposure (§6). | Premiums in the other chain's currency; pricing external (Cox–Ross–Rubinstein, §4); contracts that can express premium logic; Bitcoin would need a new opcode (§10) | 6 for two parties (Fig. 1), more with bootstrapping rounds | Not discussed | Yes, timeouts Δ to 6Δ |
| Han–Lin–Yu (eprint 2019/896) | Chains secure, HTLCs reliable, confirmation time small against timelocks [READ §3.1.1] | Shows an HTLC swap is a premium-free American call option held by the initiator; prices it at roughly 1–2.3% for a one-day window on crypto pairs (§4.3.2). Initiator posts a premium that goes to the participant if the initiator walks. | Only the initiator's option. The participant can still decline after the initiator locked, and then the initiator's asset and premium sit until the timelock (Listing 2). Initiator needs the other chain's asset first (§7.3). | Premium; stateful contracts, or a new Bitcoin opcode OP_LOOKUP_OUTPUT (§6.3) | About 6 on-chain actions (two locks, premium lock, two redeems, premium settle) [INFERRED from §5.2] | Not discussed | Yes |
| Oracle-based conditional payments, VweTS (eprint 2022/499) | Alice and Bob distrust each other; N oracles of which at most ρ−1 are corrupt; oracles do not coordinate and do not know the users [READ §I, §IV.A, App. E] | A payment that completes when ρ oracles sign an outcome, with no script beyond signature and timelock. Bob can verify in advance that the ciphertext will open to a valid signature. Double attestation is attributable when ρ > N/2 (App. E). | Not a swap; one-way payment with a timeout refund (fn 1). False or early attestation by ρ oracles is a total loss. | Oracle threshold honesty; BLS and Boneh–Franklin IBE under bilinear Diffie–Hellman in the random-oracle model (§III) | 1 funding + 1 payment; one off-chain message, under 25 s and 2.3 MB at 4-of-7 with 1024 outcomes (abstract) | No (pairings) | Bob must post before the timeout; oracles must attest |
| Time-release via smart contracts (eprint 2018/1166) | Rational participants in cliques of at most t−1; MPC among more assumed too costly [READ §3.1] | Time release by a deposited committee, with an informer bounty for anyone who shows a share leaked early. Owner can go offline. | Not a swap. Deterrence only, "a weaker security requirement" (§1). A clique of t is out of scope. Deposit sizing left open (§4.3 remark, §8). | Contract chain with safety and liveness; CDH, l-SDH, additive homomorphic encryption (§5); interactive handshake per secret | Per secret: owner hello, n participant hellos, n confirms, n claims | No | Participants must return at release |
| Swaps without time, AVTC (eprint 2022/717) | Two malicious parties; neither can block the other's transactions forever (§4.1) [READ] | Replaces chain timelocks by timed commitments with a zero-knowledge proof that the committed value is a hash preimage. Cooperative abort is instant. | The option: the initiator still decides whether to reveal x (§4.2). Uncooperative abort costs T sequential squarings, about 20 minutes at T = 2^30 (§4.2). Proofs are hundreds of MB (288–577 MB in the §5 evaluation table). | Boneh–Naor timed commitments: generalized BBS and quadratic residuosity (§3.2) | 4; plus two interactive proofs | No (factoring) [INFERRED] | Yes, and must compute |
| Cross-chain options (arXiv 2410.15724) | Δ-synchronous; contract chains; single deviators and colluding pairs (§IV.A.2, §V) [READ] | Makes the option explicit and paid for. Holder posts no collateral. If the writer fails to reveal on exercise, the holder is paid a guarantee (Thm 8). Fast position transfer with double-authentication-preventing signatures. | Exercise needs the writer online within Δ; on failure the holder gets compensation, not the asset. States the missing piece itself: the writer "cannot directly verify if the holder's collateral deposit has actually occurred on another chain" (§I). | Premium, writer collateral plus guarantee; Turing-complete contracts on both chains; Schnorr-family DAPS | About 8 for setup plus exercise [INFERRED from §IV.B] | No | Writer, yes |
| Discreet Log Contracts (Dryja 2017) | Alice, Bob, one oracle that broadcasts and does not know them [READ, all] | Payouts conditioned on an oracle's signature whose public point is computable in advance. Reporting two outcomes reveals the oracle's key. | Not a swap. An oracle that is also a counterparty can cheat. Refund by timeout if the oracle vanishes. Multiple oracles only n-of-n. | Oracle honesty; Schnorr | Funding + one execution tx | No | Parties must close within a delay |
| Universal Atomic Swaps (eprint 2021/1612) | Static corruption, UC, synchronous rounds; an adversary cannot stop a party computing for long (§II.A, §III) [READ §I–IV, part of V] | Swaps on chains that only verify signatures; n-to-ñ assets; transactions look ordinary. Timeouts simulated by verifiable timed signatures. | The option is in the ideal functionality: after both freeze, U0 may abort or buy (Fig. 3). No treatment of griefing (0 hits for "grief", "premium") [RAN grep]. | Time-lock puzzles, adaptor signatures, 2PC | 4 ordinary txs; 2PC off-chain | No [INFERRED from primitives] | Yes, or solve a puzzle |

### 2.2 What the list shows when read under the surface

- **"Grief-free" in these papers means "compensated", not "not locked".** 4-Swap's Lemma 1 is a penalty statement. Hedged swaps define success as the victim receiving a premium "it considers sufficient". The victim still waits out a timelock. [READ]
- **The premium has to be worth more than the option, and nobody derives it.** Han et al. price the option; 4-Swap and Xue–Herlihy take premium sizes as given. A premium set too low leaves the option in place at a discount. [READ; the last sentence is INFERRED]
- **Premiums need funds on the other chain before the swap.** All three premium designs say so (4-Swap §4, Han §7.3, Xue–Herlihy §4). A trader who holds only chain A's asset cannot start. [READ]
- **Timelocks tie safety to being online.** In 4-Swap an honest party that goes offline at the wrong moment loses the principal, not just time (Lemma 1, case 1). AC3WN's abstract makes this the motivating flaw of all hashlock designs: "an honest participant who fails to execute a smart contract on time due to a crash failure or network delays ... might end up losing her assets". [READ]
- **The two papers that drop chain timelocks keep the option.** AVTC and Universal Atomic Swaps replace the chain's clock with sequential computation. The secret holder still chooses. [READ]
- **None of the nine conditions one chain's leg on the other chain's consensus.** VweTS and DLC condition a payment on an external oracle. The cross-chain options paper names the gap and works around it with a guarantee deposit. [READ]

## 3. Work the root's list missed

### 3.1 Commit-chain swaps (same guarantees as ours)

| Work | What it does | Evidence transport |
|---|---|---|
| Herlihy–Liskov–Shrira, CBC protocol (arXiv 1905.09743 §6) [READ §6] | Parties vote commit or abort on a "certified blockchain", which "might be a stand-alone blockchain or one of those already being used in the deal". Escrow contracts release on a proof of commit and refund on a proof of abort. A party "can rescind an earlier commit vote by voting to abort". No timed escrow; safe under asynchrony. They also argue that no protocol tolerating asynchrony can avoid a single deciding chain. | For a BFT chain with 3f+1 validators, a certificate of f+1 signatures; the validator set is passed to each escrow contract as an argument (§6.5). |
| AC3WN (arXiv 1905.02847) [READ abstract, §1, §4.1–4.3, §6 fork risk, §7] | A witness-chain contract moves from Published to exactly one of Redeem-authorized or Refund-authorized. Asset contracts redeem or refund on evidence of that state. If a participant "changes her mind before the commitment", anyone can request the refund state. The precursor AC3TW has a trusted witness issue one of two "commitment scheme secrets". The witness chain "should be chosen from the set of involved blockchains" (§6.4). | Relay contract checking the witness chain's headers and proof of work, d blocks deep (§4.3). |
| IBC ICS-100 atomic swap [READ life-scope section] | Maker escrows on its chain; taker takes on the taker chain. "Orders without takers can be cancelled." A cancel that races a take is decided on the taker chain: "the refund only occurs if the taker chain confirmed the cancellation request". | IBC light-client packets and timeouts. |

These three already give: no hash timelocks, cancel at any time before the decision, the race between cancel and take ordered by one chain, no premiums, and no loss on crash. [READ for each stated feature; the summary is INFERRED]

### 3.2 Decryption conditioned on consensus, applied to cross-chain value

| Work | Relation to a swap |
|---|---|
| VweTS (2022/499), McFly (2022/433) | Witness encryption to threshold BLS signatures. VweTS applies it to payments; McFly to timed release with a BFT committee. Neither mentions swaps: 0 hits for "swap" or "cross-chain" in either [RAN grep]. McFly's introduction motivates it with sealed-bid auctions and front-running [READ abstract; grep hits in §1; §4.5 not read]. |
| tlock (2023/189) | Time only. 0 hits for swaps [RAN grep]. Says of post-quantum threshold networks that few such signature or IBE schemes exist (§ "Quantum-resistant threshold network") [READ that paragraph]. |
| eWEB (2020/504) | Committee releases a secret on a witness. Applications listed: time-lock encryption, dead-man's switch, fair MPC, one-time programs, voting. No swaps or fair exchange of assets [RAN grep; READ §10 headings]. |
| Hioki, "Trustless Bitcoin bridge creation with witness encryption" (ethresear.ch, 2022) [READ first half] | The closest in spirit. A Bitcoin key is witness-encrypted to "wrapped BTC was burned and finalized on Ethereum". Uses a general-purpose witness-encryption candidate with no security reduction; a bridge, not a swap; notes that validators could finalize a hidden fork to decrypt. |
| Wu, slashable secrecy (2026/2273) [READ abstract, §1, §1.3] | Studies exactly that hidden-fork problem. Its witness KEM "remains uninstantiated". |
| Fairblock FairyRing docs [READ search excerpts only] | Deployed threshold IBE where the condition can be a block height, "a price trigger, a zero-knowledge proof, or a specific contract call", and a relayer "delivers the derived private key ... to the destination chain". Used for encrypted transactions and auctions. I found no hashlock swap built on it. |
| IBE-IBE (eprint 2025/241) [READ §1–2] | Threshold IBE for sealed-bid auctions over cross-chain intents. Notes that a long expiry "gives the user a 'free option' on the solver's quote". Does not use decryption for settlement. |
| A vendor blog, "Why witness encryption solves the fair exchange problem" (chainscorelabs, undated) [READ excerpts; unreliable, several numbers look invented] | States the idea in one sentence: "the decryption key for funds on Chain B is the proof of a finalized deposit on Chain A". No construction. So the idea is public folklore. |

### 3.3 More of the premium line, for completeness

- Nadahalli–Khabbazian–Wattenhofer, Grief-free Atomic Swaps (eprint 2022/700): premium-based, Bitcoin-compatible [READ abstract and part of §I]; five transactions according to 4-Swap §3.2 [READ].
- Mazumdar, Quick Swap (arXiv 2211.15804): griefing premium plus a cancel path through cancellation hashes [READ abstract, §I].
- LightSwap (eprint 2022/1650): a timeout on only one of the two chains [READ abstract only].

## 4. The protocol, stated precisely

Everything in this section is my construction from the outline's Construction A and the brief's sketch. [INFERRED throughout, except where tagged RAN]

### 4.1 Setting

- Chain A is a BFT chain with n = 3f+1 validators that runs release-on-consensus with release threshold t_rel = 2f+1. It can run a small program (a "resolution").
- Chain B is any ledger with safety and eventual liveness. It needs no knowledge of chain A.
- Bob (maker) holds b on B and wants a on A. Alice (taker) holds a on A and wants b on B.
- A resolution k on chain A has terms (a, Bob's A-address, deadline round t, Alice's addresses) and two outcomes. Outcome 1: `pay(k)` by Alice finalized at a round ≤ t; the same transaction moves a to Bob. Outcome 0: Bob's `cancel(k)` finalized first, or round t passed with no payment. The chain admits at most one outcome, and `pay(k)` reverts unless k is open.
- For each slot (k, o) each validator j has a secret r_{j,k,o} = PRF(master_j, k, o) and a public commitment g_{j,k,o} = H(r_{j,k,o}), bound to j by its epoch Merkle root (as the outline's Construction A does for encapsulation keys) or by a signed quote. Honest validators publish r_{j,k,o} when and only when outcome o of k is finalized, and the vote that finalizes it must carry it.

### 4.2 Two instantiations

**Attested (no encryption).** For chains B that can check a t-of-n set of hash preimages.

1. Bob opens resolution k on A. (1 tx on A. It locks nothing.)
2. Bob escrows b on B with two branches. Claim: pay Alice on t_rel preimages of {g_{j,k,1}}. Refund: pay Bob on t_rel preimages of {g_{j,k,0}}. No timelock. (1 tx on B.)
3. Alice checks that the escrow is final on B and that its claim commitments match the validators' published ones. Then she sends `pay(k)` on A. (1 tx on A.)
4. Outcome 1 finalizes; validators publish r_{j,k,1}; anyone submits them to B and b goes to Alice. (1 tx on B, by anyone, no deadline.)
- If Alice never pays: Bob cancels whenever he likes, or the deadline passes; outcome 0 finalizes; anyone refunds Bob on B.
- Size on B at n = 100: escrow 6.4 KB with both commitment lists, or 64 bytes with two Merkle roots; claim 2.2 KB against lists or 17 KB with Merkle paths. [RAN, `scripts/sizes.py`]

**Sealed (the brief's version).** For chains B that can afford only one hashlock, or where the footprint must look like an ordinary hashlock.

- Bob picks s, puts H(s) on B, and seals s to slot (k, 1) under the validators' per-slot ML-KEM keys with Shamir sharing, as in Construction A. About 112 KB of ciphertext off-chain at n = 100. [RAN]
- Alice must know that the ciphertext really opens to a preimage of H(s) before she pays. Construction A has no such proof. If Bob seals garbage, Alice pays and b is stuck: Bob has the payment, Alice has nothing. This is the verifiability property that is VweTS's main contribution [READ, 2022/499 §I], and we do not have it.
- A hash-only fix exists when B can check "preimage of any one of these hashes": Bob makes N sealings, Alice opens half, the escrow accepts any unopened one. Cheating probability 1/C(N, N/2): 2^-41 at N = 44 (4.9 MB at n = 100), 2^-128 at N = 132 (14.8 MB). [RAN]
- On a ledger with a single plain hashlock and a timeout (a Lightning-style HTLC), that trick is unavailable, the refund branch is a timelock, and Alice's safety again needs the release and the claim to land before the timeout. [RAN: the model's `htlc` variant violates Alice-safety under asynchrony and satisfies it under a bounded-delay assumption]

### 4.3 What each party is guaranteed

Checked by exhaustive search of a small abstract model with fully adversarial scheduling, 20 to 88 states per configuration (`scripts/model.py`, output in `scripts/model.out`). This is a sanity check of the state machine, not a proof. [RAN]

| Corruption | Bob (maker) | Alice (taker) |
|---|---|---|
| Counterparty Byzantine; at most f validators Byzantine; both ledgers safe | b leaves the escrow toward Alice only if a was paid to him on A. He can force outcome 0 at any time before a payment finalizes, so his lockup is his own cancel latency. He never needs to come back online to be paid or refunded. | She never has funds locked. If her payment finalizes, b is claimable for her by anyone with no deadline, and Bob can never refund. If it does not finalize by round t it is void. |
| Chains asynchronous for an unbounded time | Same guarantees; only delay. (Attested variant.) | Same guarantees; only delay. (Attested variant. Not the single-hashlock variant.) |
| t_rel or more validators collude with Alice | Loses b: the quorum releases outcome 1 without a payment. In the attested variant the unlock itself publishes t_rel validators' slot preimages on chain B. Chain A then either finalizes outcome 0 or the quorum must finalize an invalid block, so the evidence is public and needs no cross-chain clock. In the sealed variant no evidence exists (lane L3, attack 1). | — |
| t_rel or more validators collude with Bob | — | Loses a: the quorum releases outcome 0 after she paid and Bob refunds first. Same evidence remark. |
| Committee is a staked operator set, not the validators | Same, with the committee's threshold in place of the chain's. | Additionally needs t_rel live honest operators, because release is no longer forced by finality. Withholding costs her a. |

Remarks.

- The trust is chain A's own assumption, at most f Byzantine of 3f+1. Between f+1 and 2f Byzantine, secrecy still holds but chain A can fork, honest validators on each fork release a different outcome, and the swap breaks with the chain.
- The option does not vanish. Alice can still decline to take. What goes away is the involuntary lockup and the secret holder's choice after both sides committed. What remains is the option to hit a resting quote that the maker can pull, bounded by the maker's cancel latency on chain A and by the deadline t the maker chose. That is the last-look exposure of any limit order. The brief's "nobody holds a free option to walk away" should be weakened to this.
- Because safety does not depend on the deadline, the maker can set t to a few blocks. In hashlock designs the timelocks must cover the counterparty's reaction time and congestion on both chains, which is where the 24- and 48-hour defaults come from [READ, Han §3.1.1 for the defaults; the comparison is INFERRED].
- With no timeout branch on B, censoring a claim gains nothing, so the timelock-bribery attacks that 4-Swap spends its second half on do not arise on B. On A the leg is a plain payment.
- Fee griefing remains: a fake taker costs the maker three transaction fees. Premium designs compensate that; this one does not.
- Count: 4 transactions on success (2 on A, 2 on B), or 3 if the slot is named by a hash of the terms and validators answer signed commitment quotes off-chain, so that `pay` both registers and resolves. 3 on the refund path.

## 5. Against the strongest prior designs

| | 4-Swap (strongest premium design) | HLS CBC / AC3WN / ICS-100 (commit-chain) | VweTS payment with validators as oracles (closest crypto) | Release-on-consensus swap, attested |
|---|---|---|---|---|
| Lockup after counterparty walks | Until refund timelock; victim paid a premium | Own cancel latency | Until timeout T | Own cancel latency |
| Premium or collateral | Griefing and bribery premiums on both chains | None | None | None |
| Needs funds on the other chain first | Yes | No | No | No |
| Counterparty model | Rational | Byzantine | Byzantine | Byzantine |
| Safety needs synchrony | Yes | No | Yes (timeout refund) | No |
| Crash can cost principal | Yes | No | Bob must post before T | No |
| What chain B must do | Bitcoin script, timelocks, multisig | Verify chain A: light client, relay, or validator certificate | Verify one ordinary signature | Check t-of-n hash preimages (or one, sealed) |
| Extra trust beyond the two ledgers | Miners rational | Deciding chain's consensus, as seen by B's verifier | ρ of N oracles | Chain A's quorum (same threshold as its consensus) |
| Evidence if the trusted set cheats | n/a | Conflicting certificates or forks | Double attestation attributable (App. E) | Preimages published on B (attested); none (sealed) |
| Post-quantum | Hashes plus chain signatures; not claimed | Depends on the verifier's signature scheme | No | Hashes only (attested); hashes and ML-KEM (sealed) |
| Verifiable that the lock will open | n/a | n/a | Yes, by proof | Yes by inspection (attested); needs cut-and-choose or a proof (sealed) |
| Txs | 4 | 6 for AC3WN, counted from its §4.2 | 2 | 3–4 |

Rows for 4-Swap, the commit-chain designs and VweTS are [READ] from the sections cited in sections 2 and 3; the last column and the VweTS-with-validators reading are [INFERRED].

Two honest notes on the post-quantum row.
- A swap secret lives for seconds to minutes. There is no harvest-now-decrypt-later risk. Post-quantum here is about not building on BLS, which a quantum attacker would forge in real time, not a present-day advantage. [INFERRED]
- A commit-chain design with a hash-based light client would also be post-quantum. So post-quantum is not unique to the decryption transport; "chain B verifies nothing about chain A" is.

## 6. What is and is not new

Not new:
- Naming or pricing the option (Han et al. 2019).
- Removing grief by compensation (Xue–Herlihy 2021, Nadahalli et al. 2022, Mazumdar 2022, 4-Swap 2025).
- Removing timelocks by letting one chain decide and the other follow, with cancel at any time (HLS 2019, AC3WN 2019, ICS-100).
- Delivering an oracle's decision as a decryption key so that the asset chain stays dumb (DLC 2017; VweTS 2022, with verifiability).
- Tying decryption to a chain's finality to unlock value elsewhere (Hioki 2022, informally; the vendor blog as folklore).
- A staked committee with slashing for early release (2018/1166; lane L3 lists the modern versions).

Not found in anything I read, each a modest increment:
- The commit-chain swap with the decision delivered as hash preimages released by the deciding chain's own validators, so that chain B needs no light client, relay or signature check. Equivalently: the HLS CBC protocol with one-time hash commitments as the certificate, or a two-outcome VweTS payment whose oracles are a BFT quorum.
- A hash-only or hash-plus-ML-KEM instantiation of that.
- The observation that the attested form forces any harmful early release to publish self-proving evidence on the other chain, with no cross-chain clock, because harm implies the released outcome is not the one chain A finalizes.

Recommendation for the outline: keep swaps as an application (it is a clean instance of "outcome-conditional settlement"), cite HLS CBC, AC3WN and VweTS as the direct ancestors, claim the transport and the evidence property, and do not claim griefing resistance as a contribution.

## 7. Open problems

1. **Verifiable sealing under ML-KEM.** A proof that a Construction A ciphertext opens to a preimage of a given hash. Cut-and-choose works only where B accepts any-of-N preimages. For a single hashlock one needs a post-quantum proof over n ML-KEM encapsulations and one hash; AVTC did the analogous job for timed commitments at hundreds of MB [READ, 2022/717 §5 evaluation table]. Cost unknown.
2. **Per-swap slots.** The outline's epoch Merkle root covers slots fixed in advance. A swap needs a slot per resolution. Options: a numbered pool claimed by on-chain registration, signed per-slot quotes from each validator (interactive, off-chain), or identity-based keys (Construction B). None is evaluated.
3. **Value at risk against stake.** One quorum's slot secrets can guard unbounded value on other chains, and chain A cannot see that value. Every bridge has this problem. Registration on A could carry a declared value and a premium for slashing-funded insurance, as Kelkar et al. suggest for threshold decryption (via lane L3); unexplored here.
4. **Who slashes.** A cartel of 2f+1 controls chain A's slashing. The evidence sits on chain B, outside its control, but turning it into a penalty needs a social or external process.
5. **Open orders.** With the taker unknown in advance, the release must bind the taker's B-address. That needs a one-time hash signature over the address, verified on B, which is a full hash-based bridge message (tens of KB). The directed swap above avoids it.
6. **Chain B reorganization.** Alice pays after seeing the escrow final on B. If B is proof-of-work and reorganizes the escrow away, she loses a. Shared with all swap protocols.
7. **Single-hashlock ledgers.** Whether a sealed secret can drive a Lightning payment in practice (hold times, route timeouts) is unchecked. I did not read the Lightning specifications for this.
8. **A formal statement.** The model here is a toy. A real claim needs the slot-release functionality composed with two ledger functionalities, and a definition of "lockup bounded by own latency" that a referee would accept.

## 8. Cold question

*Name the closest prior protocol and the single property our swap has that it lacks, or admit there is none.*

Closest prior protocol: the CBC commit protocol of Herlihy, Liskov and Shrira (VLDB 2019, §6), with chain A as the certified blockchain. AC3WN is the same shape over a proof-of-work witness chain.

The single property: chain B verifies nothing about chain A. The commit or abort decision reaches B as hash preimages that A's validators release with their finality votes, so B needs only hashlocks, and the mechanism rests on hashes (plus ML-KEM in the sealed form). In CBC, B's escrow contract must hold A's validator set and check a signature certificate.

If the property has to be a guarantee to a trader, about griefing, optionality, liveness or staying online, there is none. On those, our swap and the CBC protocol are equivalent.

## 9. What I did not read

- 4-Swap: Appendix B (Bitcoin scripts) not read; Appendix A (UC proof) skimmed, long lines only.
- VweTS: the construction details and batching (§IV.B–C), Appendix C (BLS variant) and the security proofs. I read the definitions, overview, evaluation text, and Appendices E–F.
- 2018/1166: appendix proofs.
- AVTC: §5.2–5.3 (the proof system) and appendices.
- Cross-chain options: appendix proofs, evaluation details.
- Universal Atomic Swaps: §V past the definitions, §VI, all appendices (generic construction, cyclic swaps, proofs).
- HLS: only §6 and the surrounding half-page; not the timelock protocol's proofs or the cost section.
- AC3WN: §2–3, §5 proofs, §6.1–6.2.
- ICS-100: the data structures and handler code; I read the properties and life-scope text.
- Nadahalli et al., Mazumdar, LightSwap: abstracts and introductions only. Rapidash (2022/1063) and He-HTLC: not opened; I rely on 4-Swap's description of them.
- Hioki's post: second half and the discussion thread. Wu 2026/2273: past §1.3. Kavousi–Seres 2025/443, Calypso 2018/209, Cassiopeia: not read (grep for swap terms only, or not at all).
- tlock, McFly, eWEB, Shutter (2024/1981): grep for swap and cross-chain terms plus abstracts or section headings. A zero-hit grep is weak evidence that swaps are absent.
- FairyRing: documentation excerpts returned by search, not the code or a paper.
- Not searched: Lightning-specific oracle or hold-invoice swap designs; Glimpse, zkBridge and other light-client swap systems; van Glabbeek–Gramoli–Tholoniat on cross-chain payment feasibility; Zamyatin et al.'s SoK beyond its abstract and the lines stating the impossibility. Any of these could contain a hashlock-only commit-chain swap that I missed.
- The semantic-scholar tool failed to connect in this session, so I did no citation-graph search. Web searches used: 3 of the roughly 8 allowed; the rest were direct fetches of known documents.

## Files

- `<scratch>` (this file)
- `<scratch>` and `model.out` (state-space check)
- `<scratch>` and `sizes.out`
- `<scratch>` (text of every paper read), `papers/` (fetched PDFs and pages)

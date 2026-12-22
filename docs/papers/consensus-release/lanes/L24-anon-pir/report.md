# L24: an anonymity layer for pqois — who submitted, who paid, who read

L24 lane, 21 December 2026. Research and design only. Nothing here is implemented or proved.

**Tags.**
- [READ source §] means I, or one of three reading sub-lanes, read that part of the source. The sub-lane is named (W, P or F) and its notes carry the detail.
- [RAN] means a script was run; scripts and outputs are in `scripts/`.
- [INFERRED] means my reasoning or arithmetic. Every piece of the recommended design is [INFERRED] unless tagged otherwise.

**Sub-lane notes** (each ends with its own "what I did not read"):
- W, private writes: `W-work/notes-writes.md`
- P, private reads: `P-work/notes-pir.md`
- F, fees and admission: `F-work/notes-fees.md`

**Symbols.** n validators, f < n/3 Byzantine, t = f. M = submissions per round. L = bytes per submission: 1.5 kB for a B-sealed cell, 112 kB for an A-sealed one at n = 100 [READ L17 yardstick]. A, B, ticketed lanes: as in L13 and L17.

---

## 0. Answers in brief

A cold reviewer attacked the first draft of this report and found ten gaps. §10 lists them. The answers below are the corrected ones.

### 0.1 The cold question

*"With your design, what does a coalition of f validators learn about which client submitted a given sealed transaction, and what does a malicious client cost everyone else?"*

**What f = 33 of 100 colluding validators learn about one transaction, before its slot opens.**

| About | They learn | Why |
|---|---|---|
| The paying account, from the envelope | Only that it is one of the accounts that bought admission keys of this class in this epoch. Their best guess weights each account by its unspent keys and its habits. | Admission keys are one-time verification keys that all validators shuffled jointly; 33 of them hold no information about the permutation (§5.2). |
| The fee | The fixed part: nothing, every cell of a class shows one key. A priority bid is visible as the number of keys attached. | §5.2, §5.5 |
| The network origin, direct submission | The validator that receives the cell sees the sender's address. | No anonymity step. |
| The network origin, batch venue | Nothing. The batch is shuffled by all validators with a privacy threshold of 33 and guaranteed output. | §5.3 tier 2 |
| The network origin, relay chain of h validators, coalition follows the protocol | Nothing, unless all h relays are in the coalition: 3.4% at h = 3, 0.3% at h = 5 [RAN `costs.py` §7]. | §5.3 tier 1 |
| The same, coalition willing to deviate | It can single out a target: a corrupt relay ahead of the honest one replaces every other item with its own. It is exposed only if a displaced sender complains, and a complaint reveals that sender's own path. | §5.3 "what tier 1 does not give" |
| Which key or record the client fetched | Nothing, unconditionally, while at most 33 collude. | Information-theoretic PIR over the validators (§5.4). |

**Over many transactions** the per-transaction statements do not add up to a lasting one. [INFERRED; the reviewer's items 1 and 10, lane W Part 8, lane F Part 11]
- Each opened payload names its account. So the adversary learns in which round each account entered a cell, and can intersect the sets of addresses seen entering in those rounds. No tier stops this; only cover traffic does, and a cover cell costs a key.
- A 3.4% chance per use means a 50% chance that at least one of 20 uses went through an all-corrupt chain, and 82% for 50 uses [RAN `costs.py` §11].

**After the slot opens** the payload names its account, unless execution is shielded. What the layer can protect is therefore: the pre-open inference (who is trading in this batch), the link between a network address and an account for as long as intersection allows, and anything that never opens.

**What a malicious client costs everyone else.**
- One key per junk cell, per junk relay entry and per junk key fetch. Nothing cryptographic makes abuse cost more than use; the price of a key is the only defence [READ lane F Part 10]. Keys are not refunded, expire, and each epoch's sale is capped.
- Filling a round's 4,096 places takes 4,096 keys out of that capped public sale. Lane F's escalation figures (73,640 times the starting price to hold every place for 10 rounds) apply only if keys were sold per round by a rising-price controller; with epoch sales the bound is the cap and the sale price.
- It cannot collide with, overwrite or delay another client's cell. The design has no shared write slots, which is where every DPF-style system pays (§2).
- It can shrink the key anonymity set only by buying most of an epoch's keys, in public, at full price.

**What a single validator can cost a client** is a separate matter, and larger: a proposer can delay an entry, a relay can drop an item, and a corrupt final relay can withhold a whole batch. Under B, withheld cells are opened by the slot key anyway and only that relay holds them. So the relay tier must not be used with slot-keyed sealing that has no tickets (§5.3).

### 0.2 Verdict on the two ideas in the question

**DPFs and function secret sharing for anonymous submission: the wrong shape for a mempool, the right shape for reads.**
- Every DPF write system makes each server expand each write over all S slots: Riposte, Express, Spectrum, Pepper, Blinder and ZIPNet all say so in their own cost tables [READ lane W Part 6]. When every writer is a broadcaster, S ≈ M and a round costs M²·L per server.
- At M = 4,096 and L = 1.5 kB that is 25.8 GB of AES or field work per server per round: 6.6 core-seconds at an ideal 3.9 GB/s, minutes in the published prototypes. At M = 65,536 it is 6.6 TB. At L = 112 kB it is out of reach at any M. [RAN `costs.py` §5]
- Two-server DPF systems give one-of-two trust, not a threshold over the validators. The one many-server threshold design is Blinder: information-theoretic, robust, measured at n = 100, but t < n/4 and quadratic [READ lane W §1.5].
- Key size is not the obstacle any more: an honest-majority multi-party DPF with perfect security and keys of size N^(1/3)·log n exists for n ≥ 3t + 1 (eprint 2026/1970 Thm 1.4) [READ lane W §2.1]. Server work, additive reconstruction that needs every server, and the lack of a malformed-write check for many servers are the obstacles.
- For reads the same DPF is the cheapest PIR query there is: about 1 kB, 15 GB/s per core, AES only [READ lane P §0, survey Table II]. Its limit is the two-server trust.

**PIR for key fetching: works, but only where a fetch can leak something, and the load is quadratic too.**
- Under B, and under A without tickets, every sender fetches the same per-slot keys. Nothing needs hiding. PIR is needed for per-ticket keys and for condition calendars.
- The best fit is not a lattice scheme. It is Shamir-based information-theoretic PIR over the validators with ramp coding of both query and table: about 0.4 MB up, 0.5–0.7 MB down, 20–29 MB scanned per validator per query at 4,096 tickets, unconditional privacy against 33 [READ lane P §A3, §A6; RAN `costs.py` §10].
- Load: if all 4,096 tickets of a slot are fetched, each validator scans 83–117 GB per slot. At 1,024 tickets it is 5–7 GB. This is the same M² as the write side.

### 0.3 The recommended design in one screen

All [INFERRED]; §5 has the detail and §6 what must be proved.

1. **Admission keys replace the account in the envelope.** An account buys keys with a public payment. Each key is a fresh hash-based one-time verification key (32 B). Once per epoch the validators shuffle all new keys of a class with a robust threshold computation that runs off the hot path. A cell is admitted if it carries a one-time signature (0.3–2.1 kB) under an unspent key from the shuffled list. No blind signature and no zero-knowledge proof. This removes the one envelope leak that has been measured (§1.2), and it is the part of the design I am most confident in.
2. **Uniform cells.** Fixed size classes, a fixed rule for which slot a cell names, a small fixed set of sealing policies. The account's own signature, the nonce and any refund address live inside the sealed payload.
3. **Network anonymity comes in two strengths, and only the slow one meets the threshold claim.**
   - Batch venue: the whole batch goes through the same threshold shuffle as the keys. Privacy against any 33 validators, guaranteed output. At least 21–47 s of round latency for 256–4,096 cells; the one measurement is about 2 minutes for 4,096 messages of 32 B at n = 100.
   - Relay chain of h validators, layered ML-KEM, +1.1 kB and one round per relay. It hides the origin from outside observers and from validators that follow the protocol. It does not withstand relays that deviate, and it must be combined with ticketed lanes.
   - For transactions that need second-scale latency, neither the literature nor this design has network anonymity of threshold strength (§0.4).
4. **Private reads.** Ramp-coded Shamir PIR over the validators for ticket keys and condition keys. For results, a lattice query answered from coded fragments (Undine's shape).
5. **Every anonymous action that costs the validators work shows a key first.** A relay entry, a key fetch, a mask request and an inclusion each spend one.
6. **Rules that close leaks found while designing and reviewing.**
   - Verify every fetched key, relay keys included, against its on-chain commitment before use (§5.4, the marked-key attack).
   - Re-seal and re-key before any retry (§5.5).
   - Never draw relay keys from a calendar whose seeds are released (§5.3).
   - One key list per class per epoch, so that a key's list says nothing (§5.2).
   - A ticket claim must travel as anonymously as the cell it is for (§5.5).

### 0.4 What the literature does not have

- A shuffle that is at once post-quantum, linear in M·L, constant-round, robust, and secure against a third of 100 servers. Lane W looked for it and found the gap; the published options trade linear work against a number of rounds that grows [READ lane W Part 8].
- A post-quantum blind signature that 100 validators can issue. The only threshold scheme stops at 16 signers, needs a trusted dealer, and makes 115 kB tokens [READ lane F Part 2].
- A single-server verifiable PIR that is post-quantum, safe against selective failure and free of per-table client state [READ lane P §C2].
- Any evaluation of t-private information-theoretic PIR near n = 100, t = 33; the largest experiment is 32 servers [READ lane P "did not read"].

---

## 1. What leaks today, and what the layer has to hide

### 1.1 Channels

[INFERRED from L13 §2.1, L16 §22, L17 §2.3 and the sub-lanes]

| # | Channel | Who sees it today | Closed by |
|---|---|---|---|
| 1 | Sender account and signature in the envelope | everyone | admission keys (§5.2) |
| 2 | Fee, gas limit, nonce | everyone | fixed-price keys; the rest inside the payload |
| 3 | Size | everyone | size classes |
| 4 | Sealing policy and roster (A lists member IDs and the slot in clear [READ L13 §2.1 "The policy is public"]) | everyone | a few standard policies per class |
| 5 | Network address and arrival time | first validator, network observers | batch shuffle; relay chain against observers only (§5.3) |
| 6 | Ticket reservation bound to the sender's signing key [READ L17 §2.3] | everyone | reservation bound to an admission key, and sent as anonymously as the cell (§5.5) |
| 7 | Which keys a sender fetches [READ L13 §2.1] | the server asked | PIR, or no per-sender keys at all (§5.4) |
| 8 | Which results a client reads | the server asked | PIR (§5.4) |
| 9 | Retries after a failed inclusion | everyone | re-seal, fresh key (§5.5) |
| 10 | The opened payload | everyone, after finality | out of scope: needs shielded execution |

### 1.2 The "23.7×" number, corrected

[READ lane F Part 8: eprint 2026/2265 §5.1, Table 3]

- The result is in §5.1 and Table 3, not §4.
- The population is synthetic: seven hand-drafted trader personas, 20 senders each.
- The predictor is "the sender's most frequent historical label". Random forests over the same features did worse. So the whole signal is the sender address used as an index into public history. Fee, gas limit, size and timing are in the envelope but carry no measured signal in this paper.
- 23.7 is 0.339 / 0.0143 for the "automated bot" persona against uniform guessing. Against the content-blind population prior the factors are 2.5 to 7.2.
- With the sender fully hidden the adversary still scores 0.047 against 0.0143, which is 3.3× uniform.
- Rotating addresses barely helps typical senders (0.339 → 0.214). The paper's conclusion is to hide the sender "at the protocol level rather than the account level".

Consequences for the design [INFERRED]:
- Channel 1 is the measured leak. Admission keys remove exactly that factor.
- Nothing removes the population prior except hiding the action itself.
- The paper also finds that period boundaries synchronise users into bursts (§5.3). Key epochs are such boundaries; §5.2 overlaps them for that reason.

### 1.3 Two kinds of anonymity that should not be confused

[INFERRED]

- **Until open.** For an ordinary transaction the payload names the account a few seconds later. The layer has to hold only until the slot is final. Harvest-now-link-later is not a threat to this link.
- **Forever.** The network address of an account, the sender of an item that is excluded and never opens, and the sender of an item whose result is released only to a recipient (L13 item 3). These need the layer to hold indefinitely, so the shuffle's secrets must be erased and its privacy should not rest on an assumption that may fall later.

---

## 2. Literature: anonymous writes

Detail, formulas and per-paper post-quantum status: `W-work/notes-writes.md`. All rows [READ lane W, section given]; per-round figures are lane W's extrapolations from one measured point each and are order-of-magnitude.

### 2.1 The mechanisms

| Mechanism | Servers and privacy bound | Robust | Server work | Server-to-server rounds | Post-quantum | Measured |
|---|---|---|---|---|---|---|
| Riposte, 3-server (§1.1) | 2 + auditor, no two collude | no | S·L AES per write | 1 audit per write | yes | 32.8 writes/s at 65,536 rows of 160 B |
| Express (§1.2) | exactly 2, one malicious | no | S·L AES per write | O(1) per write | yes | 15 s per write at 10^6 mailboxes of 1 kB |
| Spectrum (§1.3) | 2, or n with a DDH DPF; any-trust | no, blame protocol | S·L AES per write | 1 audit per write | symmetric variant only | 1 MB to 10,000 users in 50 s |
| Pepper (§1.6) | 2 per cohort | no | S·L AES per request | 1 audit per request | no (Schnorr, DDH) | 100 kB over 2,048 channels in 33 s |
| ZIPNet (Part 5) | hundreds, any-trust | no | S·L AES per participating client | 1 | symmetric, plus TEEs in clients for disruption | — |
| Blinder (§1.5) | n, t < n/4, information-theoretic | yes, synchronous | S·L field multiplications per write | O(1) | yes | n = 100: 10,000 clients in 11 s |
| Clarion, 3-server (§4.1) | 3, one malicious | no, abort | O(L) per message | about 5 | yes | 1M messages "in minutes" |
| Clarion k-server; eprint 2024/1936 (§4.1–4.2) | k, any-trust | no, abort | O(L) per server online | k sequential | online yes; preprocessing needs OT | not at large k |
| RPM (§4.3) | n, t < n/2 (robust: t < n/3) | optional | O(M²) or O(M^1.5) local per round | 1 to 15 | yes in honest-majority form | 10,000 × 16 B in 0.58 s, 3 parties |
| AsynchroMix switching network (§4.4) | n, t < n/3, asynchronous | yes online | M·log²M multiplications | log²M: 144 at 4,096 | arithmetic yes; substrate as built no | n = 100: 4,096 × 32 B in about 2 min |
| DumboMix (§4.5) | n, t < n/3, asynchronous | yes | O(M²) local | O(1) | no as built (Pedersen, Bulletproofs) | n = 31: 2,048 × 32 B in 9 s |

Also relevant, read by me:
- **Flashnet** (Flashbots, 17 February 2026): clients secret-share an array with their message at a random position among honest-majority servers; servers add shares; a leader reconstructs. Well-formedness is enforced by TEEs in the clients and "additively homomorphic vector commitments". Stated purpose: an anonymous mempool with lower latency than mixnets. It is the same array-per-client shape as the DPF line. [READ `txt/flashbots-nam.txt`, the whole post; it gives no costs and no cryptographic detail]
- **Gyges** (NDSS 2025): four servers, one corruption, a "silent" shuffle with no online communication, guaranteed output. A small-committee option, not a threshold over 100. [READ abstract and §I only]
- **Lattice verifiable mixnets** (eprint 2025/658): under 3 kB of ciphertext per layer, but each mixing server's proof is about 110 kB per user with four servers. Public verifiability by lattice proofs is too heavy for a per-round chain. [READ abstract and §5 size paragraphs]
- **Outfox** (arXiv 2412.19937): a layered packet format with ML-KEM-768. Header for a layer adds one 1,088 B KEM ciphertext and two security-parameter-sized values. Packet creation 1.13 ms for four layers, per-hop processing 244 µs. [READ Table 6, Table 7, "Communication cost"]

### 2.2 What the sub-lane concluded, and the corrections to my own brief

[READ lane W Parts 2.3, 6, 8]

1. **My claim "DPF designs cost M²·L, shuffles cost M·L" was right about DPFs and Clarion, wrong about RPM and every constant-round Shamir mixer.** RPM is quadratic in local work. PowerMix is cubic. The only quasi-linear Shamir mixer is the switching network, at log²M rounds. The real trade is linear work for a growing number of rounds, or constant rounds for super-linear work.
2. **My claim "threshold multi-party DPFs need exponential keys or non-post-quantum assumptions" is out of date.** See §0.2.
3. **A single server that can invalidate one client's write, unobserved, is a deanonymisation oracle.** Spectrum Appendix A: "a server can act as if a user was malicious to prevent aggregation of their request, learning whether that user was responsible for the expected message". Riposte and Express used for broadcast are exposed. Clarion needed blind MAC checks for the same reason, and its k-server version was then broken again (eprint 2023/1794: the attacks "reveal 'who sends to whom'").
4. **Retries leak.** DumboMix names it re-attempt linkability and says Blinder exposes at least 4% of senders this way. Every collision-based design tells the loser to resubmit.
5. **Every paper's anonymity set is the clients who sent in that round, and none defends against intersection across rounds.**
6. **Pre-assigned slots need an anonymous assignment first.** Spectrum assumes a slower anonymous broadcast for registration; Pepper adds a registration round with collisions; ZIPNet reserves one round ahead. A ticket reservation is the same step.
7. **Write access control without discrete log does not exist at usable cost.** Symmetric variants let a server that colludes with a client write anywhere. The published post-quantum replacement costs 114 s per proof against 44 ms [READ lane F Part 6].

### 2.3 What this means for pqois

[INFERRED]

- A design with per-writer slots inherits items 3, 4, 6 and 7. A shuffle has no slots, so it has none of them. That is the reason to prefer shuffles even where the quadratic cost would be affordable.
- No published shuffle fits the hot path of a chain with second-scale rounds and a threshold over 100 validators. So the threshold shuffle is used where minutes are available, for keys and for batch venues, and the hot path gets at most a relay chain, which is cheap and weak (§5.3).
- The one published mechanism with the right trust model and a measurement at n = 100 is the switching network. Its 144 to 256 rounds are a cost in latency only, and the key mint does not care about latency.

---

## 3. Literature: private reads

Detail: `P-work/notes-pir.md`. All [READ lane P, section given] unless tagged.

### 3.1 Many servers with a collusion threshold

- **Goldberg 2007.** Each of k servers holds the table. The client Shamir-shares the unit vector for its index with threshold t. Privacy is information-theoretic against any t servers. Upload is one field element per record per server; download is one record per server; every server reads the whole table. (§A1)
- **Devet–Goldberg–Heninger 2012.** Corrects v < k − t − 1 wrong answers, but needs several queries decoded jointly and a heuristic decoder; single-query unique decoding stops at v < (k − t)/2. Byzantine servers are identified. Measured server speed in 2011: 1 GiB in 1.4 s over GF(2^8). (§A2)
- **Henry 2016 (eprint 2016/598).** Ramp-share the query and store a ramp-coded fragment of the table on each server. Needs k ≥ t + u + q − 1 answers; upload and server work fall by q·u and download by q. Measured at 32 servers, t = 16. (§A3)
- **Costed for our table** (4,096 tickets × 118.4 kB = 485 MB, n = 100, t = 33) [RAN by lane P, `P-work/itpir_costs.py`]:

| Setting | Upload | Download | Scanned per validator | Tolerates |
|---|---|---|---|---|
| Goldberg, no coding | 410 kB | 11.84 MB | 485 MB | 33 wrong answers |
| ramp-coded, c = u = 24 | 410 kB | 493 kB | 20.2 MB | 20 silent or 10 wrong |
| ramp-coded, c = u = 34 | 410 kB | 348 kB | 14.3 MB | none |

- My brief's claim that Goldberg-style PIR is cheaper than lattice PIR was false as written and true with coding (§A6).
- **Wrong answers.** With a linear multi-server scheme and a Merkle root the client already holds, a wrong answer is always detected, and neither the abort nor a fallback query depends on the index, because the colluders' errors and views are independent of it (§C0; proved for the error-correcting case by Alon–Beimel, eprint 2025/683, §C1; lane P's own argument for the detect-and-fall-back case).
- **Fewer than n servers is strictly worse.** At k = 34 nothing can be coded and one silent validator fails the query. At n = 2,000 a sampled committee of 100 needs t = 67 for a 2^-40 privacy failure, and the rate collapses (§A6 item 4).
- **This does not carry to a table of millions of small records**: at least 270 GB of scanning across the validators per receipt (§D4).

### 3.2 One server, lattice assumptions

Measured, each on its own machine (§B1–B6):

| Scheme | Query up | Response down | Server time | Per-table preprocessing |
|---|---|---|---|---|
| OnionPIRv2 | 15 kB + 1.5 MB reusable key | 11 kB per 3 kB | 1.0–1.4 GB/s | NTT encoding, time not given |
| HintlessPIR, 537 MB | 480 kB | 1.16 MB | 768 ms | 93.6 s |
| YPIR+SP, 1 GB of 32 kB records | 686 kB | 120 kB | 415 ms | 63 MB/s |
| InsPIRe, 1 GB of 32 kB records | 84 kB keys + 91–308 kB | 96 kB | 0.28–4.3 s | 72–307 s |
| SandwichPIR on one GPU, 8 GB of 128 kB records | 320 kB | 448 kB | 0.39 ms per query in batches of 64 | 1.7 s |
| EpochPIR (abstract only) | 26–74 kB per query amortised | — | 10.7 GB/s | — |

- My brief's claim "tens of milliseconds per query at 485 MB" was wrong on CPUs by 10–30× for a 118 kB record: response packing dominates. It holds on a GPU. (§B7)
- Client-hint schemes are unusable for the key table, but for a different reason than I gave: a client reads one record per table, and the hint is 60–130 MB against a 118 kB record (§B7).
- **Selective failure.** A single server can corrupt one record and watch whether the client proceeds. "Authenticated PIR" (eprint 2023/297 §2.3) states the attack; no published single-server scheme that is post-quantum avoids it without per-table client state; eprint 2026/3039 reports breaking one that claimed to (abstract only). (§C0, §C2)
- **Undine (eprint 2026/2834)** is the closest published system to "validators privately serve committed data": each maintainer holds a coded fragment of a Merkle tree, the client sends one identical lattice query to all, and Reed–Solomon decoding corrects wrong replies. Privacy holds against any coalition; the threshold buys robustness and a 1/κ scan. Its Theorem 3 requires "fixed public timing and no reply-dependent follow-up". Measured: 100 ms per maintainer at 4 GiB with κ = 64; client 380 ms with 64 corrupted replies. (§A5)
- Doubly efficient PIR is not usable: 171 GB of server state for 2^23 small elements (§D6).
- Two-server DPF PIR: 1 kB query, twice the record down, about 15 GB/s. With a random pair of validators both are corrupt with probability 11% (§D5).

### 3.3 What this means for pqois

[INFERRED]

- The validators' threshold assumption buys unconditional query privacy and safe failure handling for tables with few, large records. That is exactly the ticket-key table.
- For tables with many small records it buys only robustness. Results need a lattice scheme.
- Per-query cost is not the problem. The problem is that M fetches each scan a table of size proportional to M.

---

## 4. Literature: paying without being linked

Detail: `F-work/notes-fees.md`. All [READ lane F, part given].

### 4.1 Blind signatures and tokens

| Scheme | Token | Issuer or verifier cost | Assumption | Threshold issuer |
|---|---|---|---|---|
| BLNS (2023/77) | 22 kB | issuer verifies a ≈115 kB proof: 0.62 s measured in 2026/1289 | NTRU, Ring-SIS, Ring-LWE | none published |
| Jeudy–Sanders (2024/1289) | 41 kB | issuer 197 ms, verify 91 ms, measured | M-SIS, M-LWE | none |
| Blazy–Mallordy–Wen (2026/1690) | 4.7 kB | issuer verifies ≈110 kB proof | conditional proof | none |
| MAYO + VOLE-in-the-head (2026/109) | 6.7 kB | issuer 6 ms, verify 91 ms | new one-more-MAYO assumption; multivariate | none |
| ML-DSA issuer + hash-based proof (2026/2961) | 88 kB | verify 1.7 s (Python prototype) | ML-DSA unforgeability | n plain signatures, unmeasured |
| Faller–Niot–Reichle threshold (2025/1566) | 115 kB | verify 1.27 s | one-more-ISIS, trusted dealer, no robustness | T ≤ 16 |

- Atlantis, a lattice anonymous token, carries its authors' disclosure of attacks on unforgeability (Part 3.1).
- Lattice rate-limited tokens: 899 kB per show (Part 3.2). Lattice k-times authentication: about 314 MB (Part 3.6).
- "Failure Is Not Silent" (2026/2043): a malicious signer makes the user's final check abort on a predicate of the hidden message, and breaks a post-quantum OPRF candidate this way (Part 1.9). It is the same selective-failure pattern as in §3.2.

### 4.2 Membership instead of a signature

Lane F's main observation (Part 5): on a chain the validator set does not need to sign. A purchase carries a 32-byte commitment that consensus appends to a Merkle tree; a show is a proof of knowledge of a leaf plus a one-show tag. This is a hash-based linkable ring signature.
- Hash-based STARK (2024/553, measured): 29 kB up to 2^13 purchases, 38 kB at 2^14; verify 0.3 ms; conjectured FRI soundness. Lane F would budget twice the bytes for proven soundness.
- AES with VOLE-in-the-head (2025/113, measured): about 10 kB, but verification is linear in the ring: 47 ms at 2^12, 830 ms at 2^16.
- Privacy holds against all n validators, not a threshold.
- At 4,096 shows per round the proofs are 119–156 MB against 6.3 MB of cells [RAN `costs.py` §2].
- The client needs its own Merkle path without naming its leaf: seal the tree per epoch, or use PIR.

### 4.3 What deployed systems do, and denial of service

- Zcash, Penumbra, Namada, Aztec, EIP-8105, LUCID (EIP-8184) and Aptos AIP-144 all keep the fee and a payer public and charge at inclusion. None is post-quantum. (Part 9)
- BAT (2026/1074) is the closest published system to prepaid one-show fee tokens for an encrypted mempool: "Encrypted mempools, though, require that metadata—specifically sender payment data—be revealed, so as to ensure fee payment. Otherwise, an adversary can mount costless denial-of-service attacks." Classical cryptography, one collateralised issuer, anonymity set per issuer. (Part 3.4)
- A priority bid that decides who gets a place must be visible when places are allocated. A bid sealed in the payload can only order what was already admitted. (Part 11)
- Prepaid tokens defeat a price controller unless they expire (2023/414 §5 on token hoarding). (Part 10)
- Fixed denominations still leak through behaviour: five heuristics cut Tornado Cash anonymity sets by 27% on average (2023/341). (Part 11)

---

## 5. The recommended design

Everything in this section is [INFERRED] design. Sources are tagged where a number or a property is taken from one. Points marked "(review)" were added or changed after the cold review (§10).

### 5.1 Principles

1. **No shared write slots.** Per-writer slots bring collisions, retries, write access control and the audit attack (§2.2 items 3, 4, 6, 7).
2. **Shuffle small things slowly, not large things fast.** A robust threshold shuffle of 32-byte keys can take minutes. The same shuffle on every transaction cannot.
3. **One assumption per property, and state it.** Key unlinkability: fewer than a third of validators. Batch-venue unlinkability: the same. Relay unlinkability: one honest relay among h, ML-KEM, and relays that follow the protocol. Read privacy for keys: fewer than a third, information-theoretic. Sealing: as in L13.
4. **Whoever can make one client's item fail, alone and unobserved, can deanonymise it.** So every failure path should be impossible below the threshold, or attributable with evidence, or handled the same way whoever fails. Tier 1 does not meet this principle, and the text says where.
5. **Anything that costs validators work is paid for by a key shown in the clear before the work is done.**

### 5.2 Admission keys

**What a key is.** A hash-based one-time verification key, committed as 32 bytes. A signature under it is 288 B to 2,144 B depending on the Winternitz parameter and the hash length, and costs 525 to 8,670 hash calls to verify [RAN `costs.py` §9; the WOTS+ length formulas are from memory, and no specific instantiation was sized]. One-time signing is needed because a bare hash preimage could be copied off a cell in flight and attached to another cell. A key that must sign more than once (§5.5) commits a small Merkle tree of one-time keys under the same 32 bytes.

**Buying.** An account posts a public transaction: payment for k keys of a class, and k masked values. Each masked value is a fresh key commitment plus a random mask that the validators hold in shared form. This is the AsynchroMix client input method: each server "sends their share of [r] to C, who robustly interpolates r. The client then blinds its message m := m + r and broadcasts the blinded message" [READ eprint 2019/883, "Receiving Client Inputs using Preprocessing and Asynchronous Broadcast", in `W-work/raw/2019-883.txt`]. Validators release mask shares only against an ordered payment (review: otherwise mask requests are unpaid work). Up to 33 wrong mask shares are corrected by decoding and link nothing.

**Minting.** Once per epoch, for each class, the validators run a switching network over Shamir shares of all commitments bought in that epoch, and reconstruct the outputs. The output is the same multiset of commitments in an order no coalition of 33 can predict. The list goes on chain.
- **One list per class per epoch** (review). The list a key belongs to is public, and so are that list's buyers. With many small batches, a key shown at a network address would tie that address to a handful of buyers, and two keys from one purchase would be recognisable as coming from the same batch. With one list per epoch, and two epochs live, a key's list carries at most one bit.
- Which purchases go into a list is fixed by consensus: all purchases of the class ordered in the epoch. An adversary can choose a victim's company only by buying.
- Published basis: AsynchroMix, t < n/3, asynchronous, guaranteed output online; 4,096 messages of 32 B at n = 100 in about 2 minutes, Python prototype on five continents; each input makes each server send "nearly 30 kilobytes" [READ lane W §4.4].
- Scaled [RAN `costs.py` §3]:

| Keys per list | Rounds | Sent per server per key | Sent per server per list |
|---|---|---|---|
| 4,096 | 144 (≥ 47 s at 328 ms) | 27.6 kB | 113 MB |
| 65,536 | 256 (≥ 84 s) | 49.2 kB | 3.2 GB |
| 1,048,576 | 400 (≥ 131 s) | 76.8 kB | 80.5 GB |

- At n = 2,000 the per-server traffic per key should be unchanged and the total should grow twentyfold: "the total communication cost grows with O(n) ... as additional nodes are added, the bandwidth required by each node remains constant" [READ eprint 2019/883, the paragraph on batch reconstruction]. A later sentence in the same paper gives the switching network's per-server cost as O(n log² k) per input, which contradicts this unless it means computation. I did not resolve it; the measured line, 32·6·log² k bytes, has no n in it.
- The substrate must be rebuilt post-quantum. AsynchroMix's secret sharing and agreement layers use pairing or discrete-log commitments as implemented, and DumboMix's preprocessing uses Pedersen commitments and Bulletproofs [READ lane W §4.4, §4.5]. Construction B already needs a robust Shamir computation among the validators (pqtr-mpc), so this is shared work, not new work. I did not size the offline phase (random bits and multiplication triples: about 1.2 million triples for 4,096 keys with four field elements each).

**Spending.** A spend is (key, one-time signature over what is being authorised). Validators check the key is in a live list and unspent, verify the signature, and mark it spent when the action is ordered. Checking needs no sealed content. An action that arrives too late to be valid (a stale relay entry, for example) is rejected without spending its key.

**Epochs, price, expiry.**
- Each list is valid for two consecutive epochs, so boundaries overlap and the deferral burst of §1.2 has somewhere to go.
- Each epoch's sale is capped near the epoch's capacity and priced at sale by a controller or an auction.
- **No refunds** (review). The first draft refunded unspent keys at expiry. That makes it nearly free to buy up a list or an epoch's supply and get the money back, and it lets anyone compute, per account, bought − opened − refunded, which is the number of keys the account spent on items that never opened. Unspent keys simply expire. Keys are small units; a wallet buys what it expects to use.

**What it gives.**
- No coalition of 33 validators learns anything about the permutation from the shuffle, provided shares are erased afterwards. More than 33 colluding validators that kept their shares can recompute it.
- This is unconditional only if the channels that carry mask shares and shuffle shares are private. They are ML-KEM channels, so against an adversary that records traffic the mint is as strong as ML-KEM, not information-theoretic (review). That matters for the links of §1.3 that must hold forever.
- The anonymity set of a spend is the accounts holding unspent keys of that class and epoch, weighted by activity. The adversary knows that set exactly, because every opened payload shows who spent [READ lane F Part 11]. Wallets should buy fixed-size batches well before use.
- Cost per spend: 32 B on the list plus one signature of 0.3–2.1 kB, against 29–38 kB for a membership proof and 22–115 kB for a blind signature [RAN `costs.py` §2].

**The alternative that needs no validator trust.** The membership proof of §4.2. Use it instead if key unlinkability must hold against all validators, or forever without relying on erasure and on ML-KEM channels. It costs twenty times the cell in bytes at 1.5 kB cells. Offering both for one class splits the anonymity set.

**Prior art.** The principle is DiceMix and CoinShuffle++: peers mix fresh output addresses so that nobody can link them to inputs (eprint 2016/824) [READ abstract only]. The difference here is that the validators run the mix as a robust threshold computation for paying buyers, and the outputs are one-time fee keys. I found no paper that does exactly this; lane F's search for post-quantum fee tokens found only blind signatures and membership proofs.

### 5.3 Entering a cell

**Cell.** A sealed payload padded to its class size, naming its slot by a fixed rule (entry round plus a fixed offset), sealed under one of the class's standard policies. Under B the header is 1,104 B [READ L13 §1.2].

**Tier 0, direct.** The cell and a spend go to several validators. A coalition containing one of them learns the sender's network address. Nothing else in this section applies.

**Tier 2, batch venue: the tier that meets the threshold claim.** For an auction or a market with a freeze round, where everything sealed to the slot is meant to open together (L16 lesson 1).
- Each participant posts an entry spend, then receives mask shares, then broadcasts its cell masked by the shared random mask, as in minting. The validators run the switching network on the batch and reconstruct the sealed cells in shuffled order. The slot key opens them at finality as usual.
- Cost [RAN `costs.py` §4]. The times are lower bounds from round count at 328 ms per round. The one measurement is about 2 minutes for 4,096 messages of 32 B; cells are 48 times larger, and nobody has measured that.

| Cells | L | Rounds | Sent per server per batch | Mask shares the client downloads |
|---|---|---|---|---|
| 256 | 1.5 kB | 64 (≥ 21 s) | 151 MB | 154 kB |
| 1,024 | 1.5 kB | 100 (≥ 33 s) | 944 MB | 154 kB |
| 4,096 | 1.5 kB | 144 (≥ 47 s) | 5.4 GB | 154 kB |
| 1,024 | 112 kB | 100 (≥ 33 s) | 68.9 GB | 11.2 MB |

- Guarantee: unlinkability of entry to cell against any 33 validators and the whole network, with guaranteed output, so no stalling, no dropping and no retries.
- A-sealed cells are too large for this at any useful batch size. Batch venues should seal under B.
- Sealing still matters here: the shuffle output appears before the block is final, and release must stay tied to finality (L16 lesson 2).
- The entry spends of a venue are a public participation list in the weak sense that an address entered. Who the address is stays behind the key.
- The constant-round alternative is Blinder: seconds instead of tens of seconds, but t < n/4, 5% of writers collide and must retry, and the work is quadratic (about 110–150 core-seconds per server at 4,096 × 1.5 kB) [READ lane W Part 7].

**Tier 1, relay chain: cheap, and weaker than the first draft said.** Per round, a public beacon picks an ordered chain of h validators.
- The client wraps the cell in h layers, one ML-KEM encapsulation per relay, and posts (entry key, signature over the wrapped cell's hash, wrapped cell). Proposers put entries into the round's batch; the batch is fixed by consensus.
- Each relay, in turn, removes its layer from every item, rejects duplicates, sorts the outputs, signs the hash of its output list and passes it on. One relay per round.
- The innermost cell carries a second spend, the inclusion key. Without it a last relay could put cells of its own into the places others paid for. Entry and inclusion keys come from the same epoch list. A priority bid (extra keys) is attached at inclusion only, so it cannot be matched to an entry.
- Relay keys are per round, verified by the client against their commitment, and erased after use. An honest relay processes one list per round. **Relay keys must come from a calendar lane whose seeds are never released**: construction A releases a 64-byte seed per slot [READ L13 §1.2], and a layer encrypted to a released key can be peeled by everyone afterwards.
- Cost: +1,120 B and 244 µs of relay time per layer per cell [READ Outfox Table 6, Table 7, header formula]; 4,096 cells cost each relay about one core-second per round.

*What tier 1 gives.* Against outside observers and against validators that follow the protocol: if at least one relay is honest, entries cannot be linked to exits. Every relay is corrupt with probability 3.4% at h = 3, 0.3% at h = 5, 2^-42 at h = 21, zero at h = 34 [RAN `costs.py` §6, §7], for a static adversary and an unbiased beacon.

*What tier 1 does not give* (review; I had written that dropping or replacing items "reveals nothing", which is wrong).
- **Replacement.** A corrupt relay placed before the honest one drops every item but the target's and substitutes onions of its own. The honest relay cannot tell. At the exit, the one cell the coalition does not recognise is the target's. Junk substitutes cost the attacker nothing; the displaced senders have paid.
- **Drop and watch.** A corrupt relay drops one exit and watches which address enters again.
- **Complaints do not deter.** A sender proves a drop by opening its own layers, which publishes its path. A sender protecting a lasting link will not do that.
- **Stalling.** A relay that withholds its output is visible, but the batch is lost and every sender must re-wrap. If the coalition stalls every chain that contains an honest relay, the chains that complete are all-corrupt 10.2% of the time at h = 3 and 2.4% at h = 5, not 3.4% and 0.3% [RAN `costs.py` §11]. At h = 34 almost every chain contains a corrupt relay, so the "zero" above comes with no liveness unless stalling is punished hard.
- **Withholding by the last relay.** One time in three the last relay is corrupt. It can keep the batch. Under B, or A without tickets, the slot key is released anyway and opens cells that only this relay holds: it reads accounts and intents that were never executed, before their senders retry.

*Consequences.*
- Tier 1 is only for cells sealed under ticketed lanes, where a withheld cell stays sealed because its ticket is never released.
- Tier 1 is not for links that must last (§1.3), and not for repeated use from one address without accepting the 50%-in-20-uses arithmetic of §0.1.
- Making short chains withstand deviating relays needs proofs of correct processing at each hop. Lattice shuffle proofs cost about 110 kB per item per relay [READ eprint 2025/658 §5]. I did not read the cheaper classical techniques (randomised partial checking, trap items) or work out whether they can be instantiated with ML-KEM; see §7.

**Why not a threshold shuffle on every round.** 144 rounds at 4,096 cells. The linear alternatives are chains: a secret-shared permuter chain needs at least 34 sequential hops for a threshold guarantee, per-shuffle OT preprocessing, and aborts if any hop stalls [READ lane W Part 8].

### 5.4 Private reads

**What needs no PIR.** Under B the slot key is one public value. Under A without tickets, every sender wants the same n keys per slot (118 kB at n = 100). Clients fetch the same thing; the request reveals only the slot. The check below still applies.

**The marked-key attack, and the rule it forces** [INFERRED].
- A server answering a key request can return encapsulation keys of its own making, different for each requester. When a cell later arrives sealed to one of them, the server recognises it by decapsulating, whatever anonymity the cell travelled under.
- So a client must verify every key against the operator's on-chain Merkle commitment before sealing to it. The path must come with the key. The same holds for relay keys.
- And the client's reaction to a failed check must not single it out. If it drops that operator from its roster, the roster marks the cell. If it retries elsewhere, the retry is visible. Either the fetch scheme makes wrong answers correctable without a visible reaction, or the client abandons the slot.
- This is the selective-failure attack of §3.2 with the client's own ciphertext as the signal. It rules out fetching a ticket key from the one operator that owns it, by any single-server scheme, which was the layout I first favoured because it needs no replication.

**Ticket keys and condition keys: ramp-coded Shamir PIR over the validators.**
- Every validator holds every operator's ticket-key table for the slot in the clear, checks it against the operator's on-chain root, and computes its own coded fragment locally (review). The first draft had operators send fragments. An operator could then distribute a table that differs from its root in one row; only the client that fetched that row would fail and fall back, visibly. Full tables are public data: 121 MB per slot at 1,024 tickets, 485 MB at 4,096.
- Settings [RAN `costs.py` §10; formulas READ lane P §A2, §A3]:

| Setting | Answers needed | Tolerates | Download | Scan per validator per query, 1,024 / 4,096 tickets |
|---|---|---|---|---|
| c = u = 24 | 80 | 20 silent or 10 wrong | 493 kB | 5.1 MB / 20.2 MB |
| c = u = 17 | 66 | 34 silent or 17 wrong | 696 kB | 7.1 MB / 28.5 MB |
| c = 1, u = 17 (fallback) | 50 | 50 silent or 25 wrong | 11.8 MB | 7.1 MB / 28.5 MB |
| uncoded (last resort) | 34 | 66 silent or 33 wrong | 11.8 MB | 121 MB / 485 MB |

- Only 67 answers are guaranteed, so the default must be c = u = 17, not the c = u = 24 that the first draft quoted (review). Upload is one byte per ticket per validator: 102 kB at 1,024 tickets, 410 kB at 4,096.
- Privacy is unconditional against 33. A wrong answer is caught by the Merkle root. The client's fallback sequence is fixed in advance, and neither a failure nor a fallback depends on the index [READ lane P §C0].
- A fetch spends a key. A fallback spends another, priced for the larger scan.
- Load per validator per slot if every ticket is fetched, at c = u = 17: 7.3 GB at 1,024 tickets, 117 GB at 4,096. At an assumed 1–4 GB/s per core that is 2–7 and 29–117 core-seconds. No paper lane P read measures this arithmetic on current CPUs; the one measurement is 0.71 GiB/s from 2011.
- So ticketed lanes with private fetch are workable to about a thousand tickets per slot and too heavy at four thousand.
- At n = 2,000 this scheme does not survive sampling a committee (§3.1). Use the lattice form below.

**Results.**
- Default: the Undine shape. One lattice query, gossiped once, answered by every validator from a coded fragment of the receipt tree; Reed–Solomon correction; fixed client timing. Privacy against any coalition. Measured in the paper at 100 ms per maintainer for a 4 GiB log [READ lane P §A5]. Not yet evaluated with a keyword layer or under appends at our rate.
- Fast opt-in: two-server DPF PIR against two validators the client picks. About 1 kB up, twice the record down, AES only [READ lane P §D5]. Private only if the two do not collude.

### 5.5 Composition

**With sealing.** The layer never opens or inspects a sealed payload, and it checks keys on the envelope only. Release shares, their binding to (round, digest) and their timing are untouched. It can delay a payload: tier 1 adds h rounds and a relay can stall (§5.3).

**With ticketed lanes.** Replace "the reservation binds j to the sender's signing key" [READ L17 §2.3] by "the reservation binds j to an admission key".
- **The claim must be as anonymous as the cell** (review). The first draft posted the claim in the clear and signed the cell with the same key. The claim's network origin was then linked to the cell through the key and the ticket. So the claim travels by the same tier as the cell will: it is itself a small item with an entry spend outside and the ticket-owning key inside.
- Claim: "next free ticket of slot s for key K". Consensus assigns tickets in order, which keeps releases to a contiguous prefix as L17 recommends, and leaves nothing to race for.
- Fetch: the n keys of that ticket, by PIR, paid with another key. The fetch follows the assignment closely; that timing ties the address to the set of tickets assigned in that round, not to one of them.
- Seal, enter, admit: the cell's inclusion spend is K's second signature.
- For a venue planned minutes ahead there is a shorter way: let a key's position in the shuffled list be its ticket. Then there is no claim step at all. I have not worked this out beyond the idea.

**With fees.** The key is the fixed fee and must be priced for the worst case of its class: bytes, release shares, gas cap. A refund of unused gas is paid in the clear after opening, to the account the payload names; the sender is public by then [READ lane F Part 11]. Priority, when places are contended, is the number of keys attached at inclusion; it is a visible bid.

**With timing.** For a ticketed cell through a relay chain of h:

| When | What |
|---|---|
| epoch e − 1 | buy keys in public; the mint runs in the background, minutes |
| epoch boundary | shuffled list for e goes on chain; valid through e + 1 |
| round r − 2h − 5 | post the claim's entry |
| round r − h − 4 | claim exits; ticket assigned |
| round r − h − 3 | fetch the ticket's keys by PIR; seal to slot r |
| round r − h − 2 | post the cell's entry |
| rounds r − h − 1 … r − 2 | one relay per round |
| round r − 1 | cell with its inclusion spend is admitted |
| finality of slot r | release shares in votes, open, execute, refund in clear |

- The slot named is a fixed function of the entry round, per class, so that the choice is not a fingerprint.
- A batch venue fixes its entry deadline before its freeze round by the shuffle's duration, which today means minutes.

**When a cell misses its slot.**
- Under B, or A without tickets, the slot key opens it though it was not executed. The payload must be valid only for its slot, or anyone can replay it. This is why tier 1 is restricted to ticketed lanes.
- Under ticketed lanes it stays sealed.
- In both cases a resubmission must be a new sealing under new keys. The same bytes in two rounds are linkable across two anonymity sets (§2.2 item 4).
- An observation, not part of the recommendation: in tier 2 the cells exist only in masked form until the shuffle reconstructs them, so an item that is not admitted is never unmasked. That gives non-inclusion privacy under the shuffle's own threshold with no tickets and no key fetch. It is sealing rule 4 of L16 §0.1 applied to the envelope.

### 5.6 Threat model, per component

| Component | Privacy holds against | Liveness needs | A malicious client can | A malicious validator can |
|---|---|---|---|---|
| Mint | any 33 of 100, given erasure and private channels | 67 honest; asynchronous | waste its own purchase | nothing below 34 |
| Spend check | — | consensus | spend once per key | delay an entry it cannot attribute |
| Batch shuffle | any 33, given erasure and private channels | 67 honest | waste one entry key | nothing below 34 |
| Relay chain | all but one relay, if relays follow the protocol; ML-KEM | every relay of the round | waste one entry key | replace, drop, stall, withhold (§5.3) |
| Key PIR | any 33, unconditional | 66 of 100 answers at c = u = 17 | make each validator scan one fragment per key spent | force a fallback |
| Result PIR, lattice | any coalition, RLWE | κ + 2b answers | cost one query's work | be corrected and identified |

### 5.7 Cost per transaction

[RAN `costs.py`; sources as tagged there]

| Item | n = 100 | n = 2,000 |
|---|---|---|
| Key on the list | 32 B | 32 B |
| Mint traffic, per server per key (list of 65,536) | 49 kB | 49 kB per server; total ×20 (see §5.2 caveat) |
| Mask shares the buyer downloads per key | 3.2 kB | 64 kB |
| One spend | 0.3–2.1 kB | same |
| Tier 2, 1.5 kB cell in a batch of 1,024 | 922 kB sent per server per cell, ≥ 33 s | same per server |
| Tier 1 relay, h = 3 | +3.4 kB, 3 rounds, 3 × 244 µs | same; P[all corrupt] 3.7% |
| Ticket-key fetch at 1,024 tickets per slot, c = u = 17 | 102 kB up, 696 kB down, 7.1 MB scan per validator | not viable by sampling; use the lattice form |
| A ciphertext, for scale | 112 kB | 2.24 MB |

At 4,096 cells per round each spend per cell adds 1.3–8.9 MB to 6.3 MB of cells; a ticketed cell through the relay chain makes about five spends (two entries, two signatures of the ticket key, one fetch). Membership proofs would add 119–156 MB per spend.

---

## 6. What must be proved

Each item is a property in words, with the adversary and what it sees. None has a proof.

1. **Mint unlinkability.** Adversary: at most t validators, any buyers, the whole network, and all later spends and opened payloads. Two honest buyers each contribute one fresh key to the same list. Claim: the adversary's view has the same distribution whichever of the two output positions belongs to which buyer. Needs: the shuffle realises an ideal shuffle with guaranteed output for t < n/3 in the asynchronous model over a post-quantum substrate; keys are uniform; shares are erased; channels are private. State separately what holds against an adversary that records the ML-KEM channels and breaks them later.
2. **No admission without purchase.** The number of accepted spends per list never exceeds the number of keys minted, and an adversary who sees an honest spend in flight cannot get any other message accepted under that key. Needs: one-time signature unforgeability; the spent set is updated at ordering; safety of consensus.
3. **Batch-venue unlinkability.** As item 1, for cells instead of keys, with the entry spends public. Also: an entry that is not admitted is never unmasked.
4. **Relay unlinkability, in the model where it can hold.** Adversary: all relays but one, any clients, the network; corrupt relays follow the protocol but pool what they see; the batch is fixed by consensus. For two honest entries, the adversary cannot tell which exit cell came from which. Needs: ML-KEM IND-CCA and an AEAD per layer, duplicate rejection, per-round erased relay keys, one list per round per relay, and item 7. The proof should be accompanied by the list of deviations that break it (§5.3), so that nobody reads it as more.
5. **Relay accountability.** If a delivered entry's cell is missing or altered at the exit, its sender can produce evidence that identifies a relay that deviated, and no honest relay can be accused. The reviewer's suggestion: a complaint discloses the encapsulation randomness of each layer and is checked by re-encapsulation. Not verified.
6. **Read privacy with failures.** For at most t colluding validators: their joint view, whether the client accepts, which validators it marks faulty, and whether it falls back are all independent of the queried index. Lane P gives the argument for linear schemes and cites Alon–Beimel for the error-correcting case; the detect-then-fall-back case needs writing out. Needs: the client's choice of servers, its timing and its fallback sequence are fixed in advance; every validator's table equals the committed one.
7. **Envelope uniformity.** Given everything public, all cells of a class in a round are identically distributed up to the sealed content: size, policy, roster, slot name, signature format, key list. For B this needs ML-KEM ciphertexts to be indistinguishable across senders. I recall, but did not read in this lane, published results that ML-KEM is anonymous under chosen-ciphertext attack.
8. **Fetched keys are committed keys.** A cell is never sealed or wrapped to a key that failed its Merkle check, and the client's behaviour after a failed check is independent of which operator or record failed (§5.4).
9. **No value appears twice.** Across claim, fetch, entry, exit, retry and refund, no key, ticket, ciphertext or count is visible at two points that the design means to keep unlinked. The cold review found three violations of this in the first draft (a claim key reused on the cell, mint batch identifiers, refund counts); it should be checked mechanically, by listing every public value of every message.
10. **Non-interference with release.** No validator action in this layer depends on sealed content, and no release share is sent earlier than L19 allows.
11. **Pricing.** With expiry, no refunds and a per-epoch cap, state what it costs to hold a fraction of an epoch's capacity, and to hold a fraction of one list.

---

## 7. Open problems

1. **A robust, linear, constant-round, post-quantum shuffle for a third of 100 servers.** Lane W found none. Candidates it names: eprint 2024/1936 instantiated over Shamir sharing with a robust backend, which its authors did not evaluate at large n; lattice verifiable mixnets, at 110 kB of proof per server per user. Until one exists, transactions with second-scale latency cannot have network anonymity of threshold strength.
2. **The post-quantum substrate for robust asynchronous Shamir computation**: verifiable sharing and agreement without pairings or discrete log, and the cost of the offline phase. Shared with construction B.
3. **Short relay chains against relays that deviate.** Randomised partial checking and trap items are the classical cheap answers; I did not read them here, and do not know whether opening a relay's ML-KEM decapsulations for audit can be made sound. Without this, tier 1 is a courtesy against observers, not a defence against validators.
4. **Intersection.** After every round the adversary learns who spent and can intersect the addresses that entered. Cover cells cost a key each. Nobody has measured how fast a realistic population's anonymity decays under this; the fee-token papers define blindness for two sessions and stop [READ lane F Part 11]. This bounds what any tier can deliver while payloads open in public.
5. **Read load.** Fetching every ticket of a slot privately costs each validator work quadratic in tickets per slot. Batch codes or bucketing would trade anonymity-set size for work. GF(2^8) scan throughput on current CPUs is unmeasured in what we read and scales every number in §5.4.
6. **Private results by keyword from validators.** Undine with a keyword layer, under appends at 1,000–64,000 receipts per round. Lattice preprocessing after an append is only 1.3–3.7× cheaper than starting over [READ lane P §A5].
7. **n in the thousands.** Honest-majority committees cannot be sampled from a population that is one-third corrupt: at n = 100 the smallest committee with a corrupt minority except with probability 2^-40 is 67, and at n = 2,000 it is 343 [RAN `committee.py`]. The mint can run on all validators; reads need the lattice form.
8. **A post-quantum blind signature issued by the validator set**, if keys must be issuable on demand without waiting for the epoch's mint. Open [READ lane F Part 2].
9. **Sender-chosen policies under A are a fingerprint.** L13 values them. The layer needs them reduced to a few standard classes, or hidden rosters with key-private encapsulation, which L13 §3 item 7 mentions and nobody has built.
10. **Many-server DPF writes with Shamir-shared outputs.** This is the ingredient lane W says is missing for robust DPF-style writes. `WANTED.md` shows another lane (L25) asking for exactly such a paper; I did not coordinate with it.
11. **Non-inclusion privacy for B.** The withholding attack of §5.3 is the non-inclusion problem of L16 with one party able to cause it. Tickets fix it for A. For B the only fix in this report is to avoid relays. The tier-2 observation in §5.5 (unadmitted items are never unmasked) suggests per-item shared masks as a ticket for B; I did not develop it.

---

## 8. Prior designs in our own repositories

These are agent-written. The root lane told me that code under `~/dev/dregg-winter-workshop` has been found broken in places; I use it as a pointer only, and none of it is evidence that a design works.

- **`~/dev/dwwn/protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md` §1.** Agent-written roadmap in the dense style of that repository's other roadmap files. It names "`ObliviousNaming`" and a "`7.6 ms` `BsgsSubringEngine` EpochPIR": a name directory where lookups run "1-server subring-automorphism `EpochPIR`" and return either a hit (an ML-KEM-1024 key) or a "gap-verified" miss. §3 names "`dregg-onion`": ML-KEM-768 circuits with 180-byte reply blocks. [READ lines 12–19 and §3; the 7.6 ms figure is a document claim that I did not trace to a measurement]
- **`~/dev/dregg-winter-workshop/dreggference/crates/dreggference-sdk/src/oblivious_naming.rs`** (6,009 lines) and **`dreggference/lean/Dreggference/ObliviousNaming.lean`** (2,687 lines), first committed 13 December 2026. A two-phase lookup over a sorted tree of name digests: phase 1 privately fetches a bucket and checks a Merkle opening for presence or absence; phase 2 always fetches a record, with a dummy index on a miss so that hits and misses look alike. [READ module header only; not built, not run]
- **The PIR underneath** is `hfhss/crates/dark-pouw/src/stream_reinspire.rs` (12,719 lines), which its own header calls "the ReinsPIRe two-mask packing re-derived from the algebra above; it was not transcribed from the paper". Its shipping parameter set is named **Everyday80**: ring degree 2,048 with a 58-bit modulus, which by its name targets 80-bit security. A second set, Standard128, uses degree 4,096. An internal review note lists nine findings against the file. [READ module header, `BsgsSubringConfig`, `docs/review/notes/stream_reinspire_a.md`]
- **Name collision.** "EpochPIR" is also a paper: Mahdavi, Patel, Seo, Yeo, eprint 2026/3025, 24 November 2026, in paperbin. Its idea is that one uploaded encrypted secret serves d consecutive queries, giving 26–74 kB per query at 10.7 GB/s [READ abstract]. The workshop code post-dates it by three weeks and borrows the name; I did not check how much of the scheme it follows.

What carries over [INFERRED]:
- The always-query-twice rule (a dummy second fetch on a miss) is the same discipline as "fixed timing, no reply-dependent follow-up" in §3.2. Keep it.
- The header's comment that the client's verdict must be "a function of public values and the client's own upload, never of [the secret]", citing eprint 2026/3039, is the right rule for any lattice PIR we use.
- A single untrusted mirror is the model there. For pqois the marked-key attack (§5.4) makes that model unsafe for anything a client will later encrypt to.
- An 80-bit parameter set must not be the default of anything that guards a link meant to hold forever (§1.3).

---

## 9. What I did not read

- **Mixnets.** Only Outfox's size and timing tables, the abstract and size paragraphs of eprint 2025/658, and the abstract of Echomix. Not read: cMix, Riffle, Atom, XRD, Karaoke, randomised partial checking, Trellis beyond lane W's one paragraph, Karuta (eprint 2026/3154, not mirrored), or any analysis of active attacks on decryption chains. Tier 1 rests on classical principles I recalled, and the cold review showed how much that missed.
- **Gyges**: abstract and introduction only. **Flashnet**: the blog post is all that exists publicly as far as I found; it has no protocol detail.
- **AsynchroMix**: I read the client-input protocol and two cost sentences myself; for the rest, and for **Blinder, Clarion, RPM, DumboMix**, I rely on lane W's reading. Lane W did not read proofs in any paper, and extrapolated per-round costs from one measured point each.
- **HoneyBadgerMPC's offline phase.** The triple count is my arithmetic. For per-server traffic at larger n I read two sentences of eprint 2019/883 that disagree (§5.2).
- **One-time signature sizes** are computed from the WOTS+ length formulas as I remember them, not checked against the specification.
- **ML-KEM anonymity results**: recalled, not read.
- **Lane P** read many single-server papers at abstract or main-table depth, did not find a current measurement of GF(2^8) scanning, and found no evaluation of threshold IT-PIR near n = 100. **Lane F** read the blind-signature papers' statements and tables, not their proofs, and found no measured hash-based shielded transfer. Each lists its gaps at the end of its notes.
- **Sabre** was not obtainable. **eprint 2026/3351, 3180, 3301, 3307, 2174, 3286** are not mirrored; they are in `WANTED.md`.
- **pqtr.** I read its README, the opening of `docs/IDEAS.md` and the header of `pqtr-tske`. I did not check how its sharing layer would carry a switching network.
- **The workshop code**: headers only, as §8 says.
- I did not look for prior work on shuffle-minted fee keys beyond one search and the DiceMix abstract.
- The corrected design in §5 has not been reviewed again. The changes of §10 are mine.

---

## 10. The cold review, and what changed

A fresh reviewer read §5 and §6 of the first draft before §0 and tried to break the design. Its findings, in its order, and what I did with each:

| # | Finding | Change |
|---|---|---|
| 1 | A key shown at an address ties the address to the public buyers of that key's mint batch; batches intersect. | One list per class per epoch (§5.2). The composed leak and the intersection limit are now in §0.1. |
| 2 | Entry and inclusion keys from one purchase share a batch, and a priority count is visible at both ends. | Same fix; priority keys only at inclusion (§5.3). |
| 3 | A ticket claim posted in the clear and a cell signed by the same key link the claimant's address to the cell. | The claim travels by the same tier as the cell (§5.5); timeline redone. |
| 4 | The relay chain falls to replacement, drop-and-watch and selective stalling; my "reveals nothing" was wrong. | §5.3 now states these, restricts tier 1, and §6 item 4 claims only the follow-the-protocol model. §0.1 separates the two cases. |
| 5 | A corrupt last relay can withhold a batch and read it when the slot key is released; "never delays" was false. | Tier 1 only with ticketed lanes (§5.3, §5.5); §7 item 11. |
| 6 | Refunds make buying up a batch or an epoch nearly free; the escalation figures did not apply to epoch sales. | No refunds (§5.2); §0.1 no longer cites the escalation as ours. |
| 7 | Refund counts reveal how many keys an account spent on items that never opened. | No refunds. |
| 8 | The coded PIR needed 80 answers when only 67 are guaranteed; the fallback needs full tables; an operator can distribute a table that differs from its root in one row. | Default c = u = 17; validators hold and check full tables (§5.4). |
| 9 | Mask shares and fallbacks were unpaid work. | Mask shares only after an ordered spend; a fallback spends a key (§5.2, §5.4). |
| 10 | 3.4% per use is 50% over 20 uses. | In §0.1 [RAN `costs.py` §11]. |

It also called these overstated, and I agree: "information-theoretic" for a mint whose shares cross ML-KEM channels; "21–47 s" for a batch venue when the only measurement is 2 minutes for 32-byte messages; "the fee: nothing" when priority is a visible key count.

It checked and found sound: the table arithmetic; that wrong mask shares are corrected and link nothing; that a copied spend cannot authorise another message; that tagging and cross-round replay fail given per-round erased relay keys and one list per round.

---

## Files

All under `<scratch>`:
- `report.md`: this file.
- `W-work/notes-writes.md`, `P-work/notes-pir.md`, `F-work/notes-fees.md`: sub-lane notes. Their scripts: `W-work/keysize.py`, `W-work/round_cost.py`, `P-work/itpir_costs.py`, `F-work/scripts/arith.py`.
- `scripts/costs.py`, `scripts/costs.out`: the arithmetic behind §0 and §5. `scripts/committee.py`, `scripts/committee.out`: exact committee-sampling tails (takes about two minutes). Run with `python3 -I`.
- `brief-common.md`, `brief-W.md`, `brief-P.md`, `brief-F.md`: what the sub-lanes were asked. Two of my paper pointers in `brief-W.md` were wrong (Sabre and Ruffle); lane W reports them.
- `txt/`, `dl/`, `search/`: fetched text (untrusted data) and search output.
- `draft/report-v1.md`: the first draft, as the cold reviewer saw it.

Added to `~/paperbin/` (each with a `.txt`):
- `2025-dong-jiang-duan-wang-ring-of-gyges-accountable-anonymous-broadcast-secret-shared-shuffle-ndss25.pdf` (by me)
- `2015-corrigan-gibbs-boneh-mazieres-riposte-anonymous-messaging-1503.06115.pdf`, `2019-eskandarian-corrigan-gibbs-zaharia-boneh-express-metadata-hiding-1911.09215.pdf` (lane W)
- `2026-ilie-lee-stewart-compact-shielded-csv-post-quantum-private-2609.32015.pdf`, `2025-abdolmaleki-post-quantum-access-control-pacl-fss-iacr-cic-2-3-20.pdf` (lane F)

Appended to `WANTED.md` by the sub-lanes: eprint 2026/3307, 3351, 3180, 3301, 3154, 2174, 3286, and Sabre (IEEE S&P 2022).

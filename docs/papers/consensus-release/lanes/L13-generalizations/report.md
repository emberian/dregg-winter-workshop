# L13: the general primitive behind release-on-consensus, and which generalizations to build

L13 lane, 21 December 2026. Research lane for the consensus-release paper. Nothing here is implemented or proved.

Tags: [READ source §] = I read it there. [RAN] = I ran it; scripts and outputs are in `scripts/` and `search/` next to this file. [INFERRED] = my own reasoning or arithmetic. Where an [INFERRED] claim rests on memory of a paper I did not open, it says "from memory".

Names used throughout: construction A = committed per-slot ML-KEM keys per operator (pqtr-sched). Construction B = dealer-free exact ML-KEM keys by MPC (L9). C1 = the dealt-perturbation threshold IBE candidate (L1 attack). "The paper" = ember's dark-coordination preprint v0.3.0.

## 0. Answers in brief

**The general primitive.** It is encryption to a monotone access structure over atoms, where an atom is a pair (authority, event). Each atom has a public encapsulation key that exists before the event. The authority releases the atom's secret, once and for everyone, when its own evidence rule says the event happened. The release does not depend on any ciphertext. Section 1 gives the definition and shows that A, B, C1, tlock, McFly and discreet log contracts are instances. [INFERRED]

**Two axes and two extensions.** The primitive has two axes that prior work treats separately: *who* (a policy over independently keyed parties; the literature calls this distributed monotone-policy encryption or silent threshold encryption) and *what happened* (tag-indexed stateless release; the literature calls this threshold IBE or signature-based witness encryption). Items 1, 2, 5 and 6 of the brief live inside these two axes. Items 3 and 4 leave them: item 3 changes *to whom* the release goes, item 4 changes *how much* is released. [INFERRED]

**Cold question.** "Which of these generalizations gives a confidential market something it cannot get from plain release-on-consensus, and what exactly?"

Plain release-on-consensus opens, to everyone, everything that was sealed to the slot that finalizes. It controls timing and nothing else. Two generalizations give a market something that timing cannot:

- **Item 3, release to a recipient.** The content stays hidden from the public and from the validators after the event, and the owner can still recover it alone from public data. Plain release gives a sealed-bid market whose book and fills become public at the close. Item 3 gives owner-only fills, with delivery that survives the departure of the counterparty and the operator. Cost: one more ML-KEM ciphertext, 1,088 B. [INFERRED §2.3]
- **Item 4, release of a function.** Individual orders never open at all; only f(book) does. Without it, a dark clearing needs either a separate committee that holds the book, or a book that becomes public when the key is released. The linear case (sums, demand histograms, hence a uniform clearing price) can be built over construction A now. The general case cannot be built at market size now. [INFERRED §2.4; READ Tulva Tables 4–7]

Item 2 adds one thing to plain release: unrealized branches become unrecoverable by anyone, including a later full compromise, once keys are erased. Construction A as built cannot do this, because one master opens every slot [READ pqtr-sched README "Trust boundary"]. Item 1 adds sender-chosen trust that does not reduce to one chain. Items 5 and 6 add no capability beyond plain release: item 5 is a by-product of B, and item 6 is the interface that makes the other items well defined.

**Ranking.** Details in section 4.

| | by value to a confidential market | by feasibility |
|---|---|---|
| 1st | 4 function release | 3 recipient release |
| 2nd | 3 recipient release | 6 resolution interface |
| 3rd | 6 resolution interface | 1 predicates |
| 4th | 2 branch-private disclosure | 2 branch-private disclosure |
| 5th | 1 predicates and composition | 5 beacon (needs B) |
| 6th | 5 beacon | 4 function release (linear: months; general: not now) |

**Build first.** One extension of pqtr-sched: resolution lanes (item 6), the recipient layer (item 3), k-branch sealing with a puncturable master (item 2), and general monotone policies (item 1). All of it runs on construction A with FIPS 203 keys. Then the linear function release over A (section 2.4, route M) as the first research build. B follows as a compact atom for the few slots every market shares, and brings the beacon with it.

**Why construction A is more useful than it looked.** [INFERRED unless tagged]
1. It is the only construction where the sender picks the authorities and the policy, and the authorities never coordinate.
2. Its secrecy threshold is the sender's choice, up to the consensus quorum: 67 of 100 [READ README example; L11 bench line `n=100 t=67`]. B's privacy threshold is f, so 34 of 100 learn a key [READ L9 §4.2, §7].
3. Key generation costs no communication, so a wide and mostly unused calendar is nearly free. B pays 11–103 kB per validator per key [READ L9 §5.1].
4. Each operator holds its own slot key and can use it privately without releasing it. That is what makes the linear function release of section 2.4 possible without any homomorphic encryption. Under B nobody holds the key, and private use would need MPC decapsulation (145–289 rounds [READ L9 §1.2, citing 2026/2220 Table 1]).
5. A released seed is a unique, publicly checkable value fixed by an earlier commitment. That is a verifiable unpredictable function on an enumerated domain, which gives private sortition (section 2.5).
6. Stake weights cost 32 B per weight unit inside one wrap, not one ciphertext per unit.

Its real costs: ciphertexts grow with n times the number of policy leaves (113.6 kB per leaf at n = 100 [RAN numbers.out §1]); a compromised master opens every slot in both time directions [READ README]; and it gives no common coin.

## 1. The general primitive

### 1.1 Definition: event-indexed policy encryption

This is my proposed definition. I use the working name EPE. [INFERRED]

**Parties and names.**
- An *authority* is an independently keyed party (an operator, a guardian, an oracle) or a quorum holding a joint key (a validator set under B or C1).
- A *tag* is the name of an event. In A and B, tags are enumerated and committed before the epoch: a slot (chain, epoch, round, outcome) [READ README "Wire contract"]. In C1 a tag is (index, arbitrary string) [READ L1 attack §1].
- An *atom* is a pair (authority, tag).
- A *conflict relation* ⊥ on tags says which events exclude each other. In a slot calendar, two tags conflict when they share a round and differ in outcome.

**Algorithms.**
- `Commit(sk_A, epoch) → com_A`. A public calendar commitment. For an IBE-type authority this is the master public key.
- `Key(com_A, τ) → ek_{A,τ}`. The atom's encapsulation key, with whatever opening proof the commitment needs. The sender must be able to obtain it before the event.
- `Enc(Γ, ctx, m) → ct`, where Γ is a monotone access structure over atoms.
- `Rel(sk_A, τ) → ρ`. The release. Its inputs contain no ciphertext. `Ver(com_A, τ, ρ)` checks it publicly.
- `Dec(ct, {ρ_α}_{α ∈ S}) → m` whenever S satisfies Γ.

**Release rule.** Not cryptography. Each authority has an evidence procedure and releases τ only when it accepts τ. An honest authority never releases two conflicting tags.

**Secrecy game (G-EPE).**
1. The adversary names a static set C of corrupted authorities. For a quorum authority with threshold t_A, the authority counts as corrupted when at least t_A of its members are.
2. It gets every commitment, every key, and the state of C. It may call `Rel(A, τ)` for honest A, adaptively, before and after the challenge.
3. It submits (Γ*, m_0, m_1) and gets `Enc(Γ*, ctx, m_b)`.
4. Let K be the set of atoms (A, τ) with A in C, plus every released atom. The adversary wins if it guesses b and K does not satisfy Γ*.

**Accountability.** A pair of releases (ρ, ρ') by one authority for conflicting tags, both verifying against com_A, is evidence. An honest authority never produces it. Construction A already has this as its "Keccak-only evidence" [READ README].

**Forward branch secrecy.** After an authority has released τ, it erases its secrets for every tag that conflicts with τ. A later corruption of that authority adds none of those atoms to K. L6 states this as erasure rule O8 for its own scheme [READ L6 spec §4 "Erasure rule", §9 O8].

### 1.2 The instances

| Scheme | Authority | Tags | Γ | Ciphertext | Release |
|---|---|---|---|---|---|
| Construction A | one operator | enumerated slots, Merkle-committed | t-of-n over operators, one slot | n × (1,088 + 48) B; 114,201 B measured at n = 100 [READ L11 `sched_bench_subset.txt`] | 64 B seed [READ README] |
| Construction B | validator quorum, joint key by MPC | enumerated slots | one atom | 1,088 B + AEAD [READ L9 §5.3] | 1,200 B per validator unpacked, 100.5 B at ℓ = 12 [READ L9 §2.4] |
| C1 | validator quorum, shared trapdoor | index plus arbitrary string | one atom | ≈ 31 KB [READ L1 attack §4.6] | 13.6 KB before finality and 40.7 KB after, per validator [READ L1 attack §4.6] |
| tlock / drand | one quorum (threshold BLS) | round numbers | one atom | pairing-based | [READ OUTLINE "Related work"] |
| McFly SWE | signers with individual keys | one tag | threshold over signers | pairing-based; encryption 9.8 s at 500 signers | a threshold multi-signature on the tag [READ 2022/433 abstract] |
| Discreet log contracts | one oracle (or several) | (event, outcome), with numeric outcomes as digit prefixes | chosen by the contract parties | adaptor signatures | the oracle's attestation [INFERRED from memory; the digit-prefix compression is READ in the dlcspecs search result, `search/s3.txt`] |

Two neighbouring primitives are *not* instances, and the difference is the point:

- **Distributed monotone-policy encryption and silent threshold encryption.** Users publish their own keys, and a sender encrypts to any monotone policy over a chosen list of them [READ 2026/1609 abstract; 2026/372 abstract; 2024/263 abstract]. This is the *who* axis. Decryption there is a partial decryption per ciphertext, so the parties see ciphertexts [READ 2026/1716 intro lines 56–57]. It has no tags. Construction A, with the slot removed, is exactly the construction that this literature calls trivial: "the ciphertext simply consists of vanilla encryptions of a T-out-of-N Shamir secret sharing of the message under the N public keys" [READ 2026/1716 §1]. What that literature works for is a ciphertext sublinear in N. The post-quantum results are asymptotic: ciphertext τ^6 · poly(λ) with τ = min(t², N − t) for thresholds, compact for DNF, under decomposed or succinct LWE [READ 2026/1609 abstract; 2026/1547 abstract]. I found no concrete sizes in them [RAN grep for KB/MB in the first three pages of 2026/1609 and 2026/1547: none].
- **Multi-authority ABE.** Any party can become an authority, and a sender encrypts to a boolean formula over attributes from chosen authorities [READ 2010/351 abstract; 2020/1386 abstract for the LWE version restricted to DNF]. Its hard part is collusion resistance between users with different identifiers [READ 2010/351 abstract]. EPE is multi-authority ABE in which every key is issued to the public. There is one "user", so that hard part disappears, and plain KEM keys with linear secret sharing suffice. [INFERRED]

So the contribution of construction A is not the secret sharing. It is the tag axis with commitments: one committed key per (operator, slot), a 64-byte release that serves every ciphertext, and evidence. [INFERRED]

One more observation. Kavousi and Seres state that homomorphic signature-based witness encryption needs unique signatures in some settings, and that "there is no known post-quantum unique signature scheme" [READ 2025/443 abstract and "Post-quantum secure HSWE schemes", mirror copy dated 7 March 2025]. A committed schedule is a post-quantum unique signature on an *enumerated* message space: the signature on slot s is the seed, and the Merkle path proves it is the only one. Enumeration is the price. [INFERRED]

### 1.3 The generic construction and its proof shape

**Construction.** Choose a linear secret sharing scheme for Γ. Share a fresh body key K. Wrap the share of each atom to that atom's KEM key. Seal the body under a committing AEAD. This is what pqtr-sched does for the threshold case [READ README "Wire contract"]. [INFERRED for general Γ]

**Proof sketch for G-EPE, random-oracle model.** [INFERRED; not written out]
- The wrap key is a hash of the KEM shared secret and the header [READ README]. In the random-oracle model this makes each wrap non-committing: the simulator sends a random string and programs the oracle when the atom is released.
- A linear scheme gives every unauthorized set a share distribution that does not depend on the secret. So the simulator can answer adaptive releases with shares of zero, as long as the released set stays unauthorized.
- The loss is about (number of leaves) × (one-wayness advantage against ML-KEM), plus hash and AEAD terms.
- The README says no completed proof or tight adaptive bound exists for the code [READ README "Threshold argument and limits"]. This sketch does not change that.

**A composition subtlety.** When each event is attested by a threshold of operators, there are two ways to nest. *Event-major*: the formula is over events, and each event leaf is a t-of-n sharing over operators. *Operator-major*: a t-of-n sharing over operators, and each operator's share is split by the formula over that operator's keys. They differ. For "e1 OR e2", suppose 40 operators released e1 and 40 others released e2. Operator-major opens (80 operators each satisfy the formula). Event-major does not (neither event has 67). Event-major is the one that means "a quorum attested the event". Use it. [INFERRED]

## 2. The six generalizations

### 2.1 Predicates over an event calendar

**Definition.** A *calendar* is a set of lanes. Each lane has a finite outcome set, and its outcomes are exclusive (at most one is ever released) and exhaustive (exactly one eventually is, because failure or timeout is an outcome). A *predicate* is a monotone formula over atoms (authority, lane, outcome). [INFERRED]

**Why monotone is enough.** On an exclusive and exhaustive calendar, "not x on lane ℓ" equals the OR of the other outcomes of ℓ. So monotone formulas express every boolean function of the outcomes. With two outcomes, negation is free. This is the reason to insist on the calendar shape that ember already asked for: "shape fixed at founding, at most one outcome admitted, a deadline with failure as an outcome" [READ OUTLINE "Open questions"]. [INFERRED]

**Security notion.** G-EPE from section 1.1. The calendar adds one fact: for honest authorities, the released atoms are consistent with a single valuation of the lanes.

**Constructions and costs.** Sizes exclude the payload and header. [RAN numbers.out §1]

| leaves | n | A | A with shared-matrix mKEM | B |
|---|---|---|---|---|
| 1 | 100 | 113,600 B | 18,560 B | 1,136 B |
| 2 | 100 | 227,200 B | 36,160 B | 2,272 B |
| 8 | 100 | 908,800 B | 141,760 B | 9,088 B |
| 30 | 100 | 3,408,000 B | 528,960 B | 34,080 B |

- The mKEM column uses the decomposition of Katsumata et al.: for Kyber-768 the shared part is 960 B and the per-recipient part is 128 B [READ 2020/1107 Table 1]. It needs all keys to share one public matrix, which departs from FIPS 203 key generation [READ OUTLINE "Construction A"].
- B needs one MPC-generated key per leaf: 103 kB per validator unpacked, 11 kB packed at n = 100 [READ L9 §5.1].
- C1 costs about 31 KB per leaf, and every released identity consumes one dealt perturbation of about 1.4 MB inbound per validator [READ L1 attack §4.6, §5 item 9].

**The four shapes the brief asks about.**

1. *"Outcome X at round r OR deadline passed."* Two leaves. The message opens at the earlier of the two. Note what this does and does not say: the same payload opens either way. Different payloads per branch is item 2.
2. *Sender-chosen authorities.* "Personal guardians AND a validator quorum" is K = K1 ⊕ K2, with K1 shared among guardian atoms and K2 among validator atoms. AND takes the stronger secrecy and the weaker liveness of the two sets. OR takes the reverse. A threshold over several chains sits between. Only construction A supports this, because the authorities need not know of each other. Guardians need no chain: the sender pins their roots directly. They are then not slashable unless bonded somewhere. [INFERRED]
3. *Time.* "Open at or after round T" is one clock atom. A window that *closes* cannot be expressed: a released key stays released. "X happened before the deadline" is fine, because it is a latched fact. [INFERRED]
4. *Ranges by dyadic intervals.* Needed only on a *generic* calendar, where the sender picks the range after the calendar is committed.
   - Range over rounds: the authority releases, when X first occurs at round r, the keys of every dyadic interval that contains r. The sender covers its window with dyadic intervals. For a domain of 2^16 rounds the sender needs at most 30 leaves and the authority releases 17 keys [RAN numbers.out §2, exhaustive up to 2^10, formula above].
   - Numeric outcomes (a price in a band): the same over the value domain, as discreet log contracts do with digit prefixes, which reduce O(L) to O(log L) [READ dlcspecs NumericOutcomeCompression.md via `search/s3.txt`]. Prefix keys must be independent of each other. A key for a range must not yield the keys of its sub-ranges or the reverse. So a derivation tree is the wrong tool here. [INFERRED]
   - Cost at 256 ticks and n = 100: up to 14 leaves, so 1.59 MB under A or 247 kB with mKEM; the operator generates 511 keys per round per feed. Under B the same 511 keys cost about 5.6 MB of MPC traffic per validator per round. Under C1, nine releases per round cost about 12.6 MB of dealing per validator. [INFERRED from the per-item costs above]
   - On a *founded* calendar (item 6) none of this is needed. A market fixes its band at founding and gets one lane with two or three outcomes. The dyadic machinery is the price of a sender who never touches the chain. [INFERRED]

**Clock lanes can be cheaper.** For a pure clock lane under A, derive seeds as a reverse hash chain: seed_r = H(seed_{r+1}). A release at round r then opens every earlier clock slot, so missed releases heal themselves. [INFERRED; this is the classical hash-chain timed release, from memory]

**What breaks.**
- *Exclusivity is the whole semantics.* If t operators release two outcomes of one lane, negation fails and both branches open. Under A this is slashable when done in public. A quorum that decrypts privately leaves no evidence: "Neither evidence type dates a disclosure or detects private early decryption by a quorum" [READ README].
- *The policy is public.* The header lists the member IDs and the slot in clear [READ README "Wire contract"].
- *A malicious sender can share inconsistently.* "No library check makes a malicious sender distribute consistent shares" [READ README]. The cold audit shows the consequence: decryption can succeed or fail depending on which t releases arrive [READ L11 audit P1-2 heading]. For formulas the same holds per gate.
- *Fetching keys leaks the condition.* An offline sender on a generic calendar must fetch the keys of the atoms it uses, n × (1,184 B + path) per atom. The request reveals which condition it cares about. C1 avoids this because keys are derived, at C1's price. [INFERRED]
- *The accountability hole.* A Byzantine member can today pass the vote check with a release that opens nothing and cannot be slashed [READ L11 audit P1-1]. Every policy inherits this until it is fixed.

### 2.2 Branch-private contingent disclosure

**Definition.** For a lane with outcomes x_1 … x_k, the sender prepares payloads P_1 … P_k and seals P_i to atom (authority, lane, x_i). All k ciphertexts are padded to one length; absent branches get dummies. *Branch privacy*: when the lane resolves to x*, P_{x*} opens and no information about the other P_i is ever available, to anyone, including every authority after it has erased. [INFERRED]

**Security notion.** G-EPE with forward branch secrecy (section 1.1): the adversary may corrupt *all* authorities after the lane has resolved and the erasure has happened, and still must not distinguish the unrealized payloads.

**Construction.**
- Over A: k ciphertexts, one per outcome. Cost 454 kB for k = 4 at n = 100, or 71 kB with mKEM [RAN numbers.out §5].
- Over B: k keys per lane from the pool, 4.5 kB of ciphertext for k = 4 [RAN], and each validator erases its shares of the unrealized outcomes, as L9 already prescribes [READ L9 §2.5 "Proactive refresh"].
- Over C1: one index per lane; the outcome is the string. The proof already assumes at most one identity released per index [READ L1 attack §1.3 item 3].

**Construction A needs one change.** Today `Seed = X(master ‖ S)` [READ README]. An operator cannot erase one slot's seed while keeping the master. The README says so: "A compromised master opens every covered slot in both time directions." Two fixes, either sufficient: derive seeds through a tree (GGM style) and puncture the unrealized leaves at resolution; or use an independent master per epoch and delete it when the epoch's lanes have resolved. [INFERRED]

**Opaque lanes.** If the meaning of an outcome index is private to the parties, the calendar need not reveal the policy. The sender permutes its branches secretly; the clearing admits index π(x*). Observers see that lane ℓ resolved to index 2 and nothing about what 2 means. This needs a generic lane pool, which A supplies cheaply (section 3). [INFERRED]

**Connection to the paper.** The paper separates three reasons a value can be absent from a wallet: freedom, chance and secrecy [READ paper §2]. It also separates "deferring choice" from "deferring disclosure" [READ paper §11]. Branch sealing is on the disclosure side only. The choice is fixed when the ciphertexts are made.

| Paper | What the paper proves is unavoidable | What branch sealing removes |
|---|---|---|
| §3.1, Theorem 2: private types that vary independently per action | Nothing needs disclosing: one plan serves every profile for guaranteed upward-closed goals [READ] | Nothing to remove. No sealing is needed in this class. [INFERRED] |
| §3.2, Table 1: one bit shared by two actions | No common plan exists, and "Bob can infer the bit from his own participation on success" [READ] | Bob's inference stays. What goes: anyone learning Alice's rule *before* the other party's decision is final, anyone learning it if the batch expires, and the instruction she prepared for the branch that did not happen. [INFERRED] |
| §4.2: a fill identifies a seller | The fill probability is bounded by δ unless independent cover exists; "the same test applies at maturity" [READ] | Nothing. This is a property of the allocation rule. [INFERRED] |
| §4.3: suppliers and house lots | A cost of k·min(D/n, 1) house lots for exact invariance; accumulation helps: "If eight purchases accumulate before assignment, all four eligible suppliers sell" [READ] | Nothing at the level of the rule. Sealing results to the common exit *enforces* the accumulation window: a supplier cannot learn whether it sold before the exit slot. [INFERRED] |
| §6: preview | With preview the holder's success probability rises from V0 to V1; the worst case is 1 − 1/χ_f(G) [READ §6.1–6.2]. The paper separates this from "the protocol question of who can actually do so" [READ §6] | That protocol question. An alternative answer needs the key of an unrealized slot. Below the threshold, nobody can inspect it. The paper's own control "assumes a missing contribution remains necessary to obtain a usable answer" [READ §6]; the slot key is such a contribution. [INFERRED] |
| §10.1: the owner leaves before the available set is known | N membership bits of state are necessary [READ] | The bits must exist but need not be readable. Stored as N sealed ciphertexts, only the bits for realized events open. [INFERRED] |
| §10.3: two interfaces for Bob | A fresh decision cannot be replaced by a prediction [READ] | Nothing. Sealing implements the first interface (an irrevocable conditional instruction, owner offline) and cannot implement the second. [INFERRED] |

**The limit that matters.** Branch sealing covers policies conditioned on *exogenous public* events: a deadline, a price band, a batch that settled, an event on another chain. It does not cover policies conditioned on other participants' private policies. In Table 1, Alice's legs depend on Bob's participation and Bob's on Alice's. Sealing to that would require the mutual dependency to be resolved in public, round by round, which leaks which legs died. That case is item 4 or an MPC. [INFERRED]

**History-bound keys need C1.** The paper notes that "binding an output mask to a particular history prevents reuse of that mask across histories" [READ §6]. With A or B a slot is an outcome *index*. After release, anything derived from the key and an alternative book can be computed. Only an identity that contains the book root (C1's unbounded string) gives a key per history. This is the clearest thing C1 buys for the paper. [INFERRED; C1's blockhash identities READ L1 attack §4.5, §6]

**What breaks.**
- A safety violation: f + 1 Byzantine validators can finalize two outcomes, and then both branches collect a quorum of releases. Under A that produces equivocation evidence. [INFERRED]
- Unrealized ciphertexts stay public forever. After erasure their secrecy rests on ML-KEM alone, for as long as the information matters. [INFERRED]
- The sender is not bound to seal valid payloads. A counterparty who relies on a branch needs either a proof about the plaintext or a funded penalty that treats "sealed payload invalid" as the failure outcome. [INFERRED]
- Padding and dummies are needed, or the number and size of branches reveal the policy's shape. [INFERRED]

### 2.3 Release to a recipient

**Definition.** `Enc(Γ, ek_R, m)`. The recipient R can decrypt after Γ is satisfied. Nobody else can, ever. R cannot before. [INFERRED]

**Security notion.** Three cases, all required. [INFERRED]
1. R honest, every authority corrupt: m is hidden.
2. R corrupt, Γ not satisfied by corrupted and released atoms: m is hidden.
3. Outsiders: m is hidden in every case, and with a key-private KEM the recipient's identity is hidden as well. Kyber's KEM is ANO-CCA secure in the QROM [READ 2022/1696 Corollary 1 via `search/s4.txt`; I did not open the paper].

**Construction.** A KEM combiner. Encapsulate to R, and derive the body key from both secrets: K_body = X(K_Γ ‖ ss_R ‖ ct_R ‖ header digest). The existing context field already binds a sender-chosen context [READ README "Wire contract"]. Nothing changes for the authorities: the release is still the public slot key. [INFERRED]

**Cost in bytes.** One ML-KEM-768 ciphertext, 1,088 B. A fresh recipient key per claim, if unlinkability or forward secrecy is wanted, is 1,184 B wherever that key is published. Over B the whole ciphertext is two encapsulations, 2,176 B plus the AEAD. [INFERRED from FIPS 203 sizes, READ via L9 §3.1]

**The real costs are not bytes.**
- *Public checkability is lost.* Nobody but R can confirm that the sealed content is what was promised. An escrow counterparty needs a proof of the plaintext. Lattice verifiable encryption exists: one scheme reports a 9 KB ciphertext and a 9 KB proof for its own Ring-LWE encryption [READ 2017/122 as quoted in `search/s5.txt`; paper not opened]. I found no measured proof for ML-KEM-768 with a hash-based AEAD body, and expect it to be much larger because of the hashing. Open. [INFERRED]
- *In a clearing, avoid the proof.* The paper's wallets already hold pads: "Each wallet uses its pads and salt, the approved roots, the program and the receipt to recover one claim" [READ paper §7.3]. Padded outputs are already owner-only. What they lack is an order of learning. So let each clearing role seal *its share* of the padded output to the settle slot with an ordinary local encryption. No ML-KEM runs inside MPC. Shares are checked against the output commitments after release. With three roles and any two reconstructing [READ paper §7.3], one bad role is tolerated. [INFERRED]
- *Availability becomes the delivery guarantee.* R needs the ciphertext (data availability) and the release (chain liveness), and nothing from the sender. This is the paper's requirement for recovery: "we specify what the wallet retains, which services must answer, and which deadline applies" [READ paper §2.1].

**What it gives a market.**
- Owner-only fills that the owner cannot read before the batch is final. The notes list this as a separate, stronger service: publish encrypted outputs first, then conditional key release to owners after finality, which "requires a surviving release mechanism" [READ private-market-functionality.md item 5]. Release that rides the finalizing vote is such a mechanism [READ OUTLINE "Liveness coupled to consensus"].
- The paper's "decisive test": the owner authorizes, gets a receipt and leaves; after the authorized reply is lost, "a replacement operator should recover it or execute the agreed fallback" [READ paper §12]. Sealing the opening to the outcome and to the beneficiary is one way to meet the first half. [INFERRED]
- Cross-chain fills without a shared hash. The filler receives the spend opening when the home chain admits evidence of the fill. There is no common preimage on both chains to link them. [INFERRED]

**What breaks.** R loses its key and the content is gone. R's key leaks later and old deliveries open, unless keys are per claim. The outer layer's metadata (which lane, how many ciphertexts) is still public.

### 2.4 Releasing a function instead of a key

**Definition (one-shot function release).** A function f is fixed at founding. Inputs c_1 … c_B are sealed. A finalized root ρ fixes the batch for round r. The authorities release material from which anyone computes y = f(m_1, …, m_B) and nothing else. They do this for at most one root per round. [INFERRED]

**Security notion.** Simulation: the view is computable from y and the corrupted parties' inputs. Five properties must hold. [INFERRED]
1. *One shot.* Two releases for batches that differ by one order reveal that order by subtraction. This is the same "at most one outcome per round" discipline that C1's game calls the release discipline [READ L1 attack §1.3 item 3]. A signed release for a non-finalized root is evidence.
2. *Input independence.* Copying an honest ciphertext into the batch doubles it and exposes it. Willow needs a verifier role for exactly this: "to prevent a malicious server to copy/replay contributions from honest clients" [READ 2024/936 §3].
3. *Input validity.* The paper's own control: "a correctly signed message contributed two lots instead of one" [READ paper §9].
4. *Robustness* against wrong partial releases.
5. *Non-inclusion privacy.* Inputs not in ρ never contribute and never open. Plain release fails this: the slot key opens every ciphertext sealed to the slot, admitted or not. Agarwal et al. name the property and build it from a threshold IBE plus batched threshold decryption [READ 2025/2048 abstract, §1.2].

No cryptography removes what y itself reveals. An adversary who fills a batch with its own orders learns the one honest order from the sum. That is the paper's subject: what "a participant can deduce from the authorized answers of a perfectly faithful service" [READ paper §4.1].

**Route M: mask-sum release over construction A (linear f; build this first).** [INFERRED; the classical version is READ in 2025/443 §1.4.4, §6.1 and Figure 6]
1. A trader with demand vector x over T ticks picks a random mask r, publishes x + r mod p, and Shamir-shares r among the n operators. Share j is wrapped to operator j's key for the batch slot.
2. When root ρ finalizes, operator j decapsulates the wraps addressed to it in ρ, adds its shares, and releases the sum. It does *not* release its seed. It erases the seed afterwards.
3. Any t sums reconstruct Σr, and so Σx. No individual mask is ever reconstructed.

What route M has going for it:
- It is post-quantum with no homomorphic encryption, no noise flooding and no key generation protocol. The mask is information-theoretic. Transport is stock ML-KEM.
- Operators exchange nothing with each other. Each sends one aggregate share per batch: 1,024 B for 256 ticks of 32 bits [RAN numbers.out §6].
- Non-inclusion privacy holds by construction. Shares of orders outside ρ are never used.
- Operator work is linear in the batch: one decapsulation per order. At tens of microseconds per decapsulation (L11 measured 2.47 ms for a full 100-wrap decryption [READ L11 bench]) that is a few tens of milliseconds for 1,000 orders. [INFERRED]

What it costs and what breaks:
- Order size at n = 100 and 256 ticks: 214 kB plain, 119 kB with mKEM, 25 kB with mKEM and packed sharing at ℓ = 12 [RAN numbers.out §6]. Packing has the threshold catch L9 documents [READ L9 §4.2].
- The privacy threshold is f, not 2f, if releases are to be error-corrected, for the same reason as B [READ L9 §4.2 (C2), (C3)]. So 34 of 100 learn an order.
- A malicious trader can deal an inconsistent sharing and spoil the whole batch. This needs verifiable sharing from hashes, for example Merkle-committed shares with a random projection as in the V3S protocol [READ L1 attack §4.2 item 1, citing ENP24]. I have not designed the complaint path. Open.
- Input validity (each tick's quantity in range, funded) needs a proof about x. Open.
- Operators now read data from ciphertexts, so the "validators never see ciphertexts" property of the thesis is given up for this lane. They still see only a uniformly random share.

What a linear f gives a clearing: aggregate supply and demand per tick, hence the uniform price and volume. It reveals the whole aggregate curve, which is more than price and volume. It does not rank ties or issue payments; the paper found the same of its histogram path: "It had discarded the data needed to rank ties, carry positions and issue payments" [READ paper §9]. Each owner can compute its own fill from the public price and prove it against its committed order, which requires the owner to return. [INFERRED]

**Route H: one threshold decryption of an aggregate ciphertext (linear f).** Each order carries a key-additive symmetric ciphertext of its vector and a threshold additively homomorphic encryption of its key. The committee decrypts the sum of the keys once per batch.
- This is the structure of Willow [READ 2024/936 abstract, §3] and the first step of Tree-BTE [READ 2026/2463 §2.2 "Step 0"].
- Measured building blocks: one partial decryption of 9.7 KB per server independent of the batch, 21.7 ms, with ring degree 4096 and a 76-bit modulus [READ 2026/2463 §3.2, Tables 2 and 4]. The threshold ciphertext is 48.6 KB per order [READ Table 3].
- Willow's committee generates its key additively and backs it up by secret sharing, with security with abort [READ 2024/936 §2.2, §4.2, Figure 3 header]. Clients prove knowledge of their keys in zero knowledge [READ §3].
- Against route M: the order is smaller and does not grow with n, and operator work does not grow with the batch. But it needs a threshold lattice key, flooding noise, and a long-lived decryption capability. If t members collude once, every order ever sent under that key opens. Route M has per-slot keys and erasure.

**Route H′: a fresh homomorphic key per batch (research).** Generate one threshold additively homomorphic key per batch with the same MPC that B uses for ML-KEM keys, and deal the flooding noise as a Shamir sharing in that same MPC. The release is then one exact Shamir share of (inner product + noise), which is releaser-oblivious and error-correctable, as in C1's dealt perturbation [READ L1 attack §2 "Consequence", §3 C1]. Each key answers exactly one query, so the flooding has to hide one sample, not 2^64 as in Tulva's parameters [READ Tulva §5.2]. I have no parameters and no proof. [INFERRED]

**Route F: threshold FHE (general f).** What Tulva gives [READ]:
- A compiler from an FHE with linear decryption to an asynchronous threshold FHE: any t parties decrypt, each with one message, without knowing the others (abstract, §1.2).
- Security when the adversary sees fewer than t − |C| partial decryptions of challenge ciphertexts (§2.3). This matches the release-oracle shape of G-EPE.
- Key generation by a trusted dealer; distributed generation is left to future work (§2.2, Remark 1). Static corruption (§2.3). I found no robustness or verifiable partial decryption [RAN grep for "robust", "verifiab", "malicious": no protocol hits].
- A 67-of-100 quorum has min(t, K − t) = 33, so of the published sets only K = 128 with window 64 applies (S.4, L.4): modulus 2^329, public key 4.75 MB, partial decryption 2.5 kB, 2.8 ms, and 0.36 s of public preprocessing per ciphertext (Tables 1 and 2). The 16-of-512 headline does not apply to a BFT quorum. [INFERRED from Table 1's window rule]
- Evaluation times: sealed-bid auction with 4 bidders and bids below 4, 513 ms; dark-pool DEX with 4 resting orders, 10 rounds, prices and volumes below 4, 9.3 s; median of 128 values below 8, 28 s (Tables 4, 6, 7).

Verdict: the decryption layer is practical. The evaluation is not, at market size. The paper's allocation experiment has 8,192 traders and a 256-tick grid [READ paper §7.1]; Tulva's dark pool has 4 orders on a 4-price grid. A hybrid is plausible: aggregate linearly, then evaluate only "find the crossing tick" on 256 encrypted sums, and decrypt two values. I estimate seconds on many cores, and I have not measured it. [INFERRED]

**The batched threshold encryption line.** These schemes open a chosen *subset* of ciphertexts with committee communication independent of the batch. They release keys, not a function. They are the right tool for non-inclusion privacy.
- 2024/1575, Batched IBE: one succinct key per batch for a publicly aggregated digest of identities; KZG and a modified BLS; generic group model [READ abstract, §1.1]. It names "conditional batched threshold decryption" and fair dishonest-majority MPC as applications [READ §1.2].
- 2026/754, BTX: epochless and collision-free; ciphertext the size of ElGamal; 598 ms to decrypt a batch of 512 on one core; BLS12-381 [READ abstract, §1, Table 1].
- 2026/2463, Tree-BTE: generic from a key-and-message homomorphic symmetric scheme and a threshold homomorphic scheme. DDH: 7.7 KB ciphertexts, 41 ms per server for 1,000 messages. RLWE: 0.89 MB per ciphertext and about 20 s per server per batch of 1,024; described by its authors as a proof of concept implemented mostly with language models; IND-CPA only [READ §1, §2.3, §3].

**What is practical now.** [INFERRED from the above]

| Goal | Post-quantum today? | Status |
|---|---|---|
| Open a chosen subset, the rest stays sealed | No. Pairings: yes, sub-second. RLWE Tree-BTE: 0.89 MB per ciphertext, 20 s per batch | Usable for slow auctions only |
| Reveal a sum or histogram of the batch | Yes. Route M from stock ML-KEM; route H from measured RLWE blocks | Buildable. Open: verifiable sharing, input validity |
| Reveal only price and volume | Not measured. Linear aggregate plus a small FHE tail | Research |
| Reveal only f(book) for general f | No, at market size | Tulva works at toy size with a trusted dealer |

**Trust placement.** A clearing can also be computed by a separate MPC committee, with release-on-consensus used only to order who learns the output (OUTLINE application 1). Then privacy rests on that committee. Routes M, H and F place it on the validator set and add no committee. That is the reason to want them. [INFERRED]

### 2.5 Self-sustaining randomness

**Definition.** A beacon value β_r per round that is *unique* (fixed before anyone can see it), *unpredictable* below a threshold, and *verifiable*; and a loop in which β selects whoever generates later keys. [INFERRED]

**From B.** [INFERRED unless tagged]
- A released B key is exact MPC output, and the valid secret for a given public key is unique: the expected number of other valid pairs is about 2^−5423 [READ L9 §2.4 item 3].
- Take β_r = H(s_r), from the secret vector of a *single-outcome* clock slot. Anyone verifies s_r against the public key, which was committed epochs earlier. The 32-byte value z is not bound by the public key, so leave it out.
- L9 already proposes "H(previously released dk)" as the matrix seed for later keys and notes that f + 1 colluders can predict it but not bias it [READ L9 §2.2].

**What bias or grinding remains.**

| Adversary | Predict early? | Bias? |
|---|---|---|
| at most f validators | No. Shares hide the key information-theoretically up to f [READ L9 §4.1] | No. Their view during generation is the public key only, so an abort cannot depend on β. Withholding at release changes nothing, because the value is unique. |
| f + 1 to 2f | Yes [READ L9 §2.2, §7] | Not through release. Through generation: they see the key forming and can abort runs they dislike. Each abort is identified and costs a seat [READ L9 §2.5], so the bias is about log2 of the number of seats they burn. |
| any, if β depends on a multi-outcome slot | — | Whoever influences which outcome finalizes chooses among k values. A coalition that can stall a round chooses between the outcome and the timeout. Fix: draw β only from single-outcome clock slots. |

- *No last-revealer problem.* This is what uniqueness buys, and construction A cannot match it. A hash of whichever t seeds were released depends on the subset, so withholders choose among subsets.
- *Recovery.* Every key carries fresh joint randomness from its own generation. If corruption falls back to f or fewer, later beacons are clean. A pure hash chain would not recover. [INFERRED]

**From A: private sortition.** A seed is unique given the operator's root [READ README: the seed leaf commits H(seed)]. So operator j can be selected for a duty when H(β ‖ seed_{j,σ}) is below a threshold, for a dedicated sortition tag σ. Only j knows until it reveals the seed with its path. The operator committed its root before β existed, so it cannot grind. This is hash-only and costs 64 B plus a path. [INFERRED]

**The loop.** β_r → sortition or public sampling of the next generation committee → that committee's keys → later β. Three caveats:
- A sampled committee is weaker than the full set. At n = 2000 with 666 corrupt, a 200-member committee is one-third corrupt with probability 0.50 [READ L9 §6]. For sender-sampled rosters at n = 100 with 33 corrupt, a 40-member roster loses secrecy with probability 3.2 × 10^−3 at its best threshold; with 20 corrupt it is 2.6 × 10^−10 [RAN numbers.out §3]. Sampling pays only when there is a corruption gap.
- Public sampling exposes the committee for the whole lookahead, at least one epoch because keys are generated ahead [READ L9 §2.5 "Key pools"]. Private sortition hides members until they speak, but the MPC is interactive, so they speak early.
- The stake snapshot must precede the beacon that samples from it. [INFERRED]

**What breaks.** The first epoch needs outside randomness or the full set. A coalition of f + 1 sees every coin of its epoch early, which is enough to front-run any lottery drawn from it.

**For the paper.** The paper leaves "private draws, access patterns and prevention of rerolls" to further mechanisms [READ §5.2]. A draw of H(β_r, s) with s committed by the venue before round r cannot be rerolled (β is unique), cannot be biased (β was unpredictable when s was committed), and stays private to holders of s. The paper's other condition is not cryptographic: which entrants may dilute an earlier claim "must be decided as part of the original offer" [READ §6.3]. [INFERRED]

### 2.6 Release-on-consensus as the resolution-admission interface

**Definition.** A *resolution* is fixed at founding: an identifier, a finite outcome set that includes failure, a deadline round, and admission clauses. Each clause names an evidence kind, its verifier parameters and the outcome it admits. The home chain admits at most one outcome, once; at the deadline it admits failure. A resolution owns one lane. When the block that admits outcome x finalizes, validators release the lane's key for x, and erase the rest. [INFERRED; the shape is ember's, READ OUTLINE "Open questions"]

This *is* the exclusive and exhaustive calendar of section 2.1. Items 1 and 2 assume it. Liquidation triggers and cross-chain fills are resolutions with different clauses.

**Slot naming must change.** A pqtr-sched slot is (chain, epoch, round, outcome) [READ README]. A resolution's round is unknown at sealing time. The lane, not the round, is the name. Under A this is a relabeling: commit a pool of generic lanes per epoch and bind a lane to a resolution at founding. Under B, bind keys from the pool [READ L9 §2.5 "Key pools"]. [INFERRED]

**Every evidence kind becomes own-ledger state, and what differs is who can make it false.** The release is always the home quorum's. [INFERRED throughout; sources where tagged]

| Evidence | How the lane gets its outcome | Trust added beyond home consensus | Hazard specific to release |
|---|---|---|---|
| Own ledger | A predicate over finalized state holds: batch settled, health factor below 1, flag set | None | None beyond the state machine being right |
| Clock | Height reaches the deadline | None. Timestamps add proposer skew; heights do not | None |
| Light-client state of another chain | An on-chain light client verifies a finality proof and a state or receipt proof | The other chain's consensus safety at that time, and the light client's own committee assumption if it uses a sampled one | Release cannot be undone. Evidence from a chain with probabilistic finality can be reorganized after the key is public. Choose a depth; the residue is a leak on reorganization |
| Signed packets | A named signer set signs (resolution, outcome); the chain checks the threshold | That threshold of signers. If they sign two outcomes, the home chain admits whichever arrives first, so a proposer who colludes with them picks | The first admission is final. A later correct packet cannot retract a release |
| TLS-notarized receipts | A notary's signature over a transcript commitment, plus a disclosure or proof of the fact | The notary: "the Verifier must absolutely trust the Notary to accept the signed proof" [READ Kalka et al. review §4.1]; the web server's honesty and certificate chain; freshness | The weakest kind: one notary, or a threshold of them, plus web PKI |

**Two observations.**

1. *The system is only as post-quantum as its evidence.* Other chains' finality proofs, packets and TLS are classical signatures today. A forger does not need to break ML-KEM; it needs a false admission. One-shot admission plus erasure bounds this in time: a forgery must land before the lane resolves, and afterwards the unrealized keys no longer exist. So classical evidence is acceptable exactly as long as it cannot be forged during the lane's open window. [INFERRED]
2. *There are two wirings, and they compose.* In *admit-then-release*, evidence goes to the chain and the validators release. Exclusivity comes from consensus. In *direct release*, the evidence source is itself an authority with its own committed schedule, as an oracle is in a discreet log contract. No chain is needed; exclusivity is enforced only by slashing wherever the source is bonded. Construction A supports both. A sender can require both with an AND (item 1). [INFERRED]

**What breaks.**
- *Long-dated resolutions.* A lane that outlives a validator set forces resharing under B, at about the cost of one generation per key per change [READ L9 §2.5]. Under A, a departed operator still owes its seeds; the simple rule is a bond held until its last lane resolves. [INFERRED]
- *Vote size.* A vote carries one release per lane resolved in its block: 64 B each under A, 100–1,200 B under B [READ L9 §2.4]. One thousand lanes in one block is 64 kB per vote under A [RAN numbers.out §4].
- *Privacy of the resolution.* The founding transaction, the evidence and the admitted outcome are public. Opaque outcome indices (section 2.2) hide the meaning, not the existence.

## 3. Doing it at scale

ember asked specifically for scalable ways. These are the levers, most useful first. [INFERRED unless tagged]

1. **Mix atoms by role.** Use B for the two or three slots every participant shares each round (freeze, settle): 1.1 kB ciphertexts, and the beacon. Use A for the long tail: per-market lanes, guardians, other chains. The policy language is the same.
2. **A generic lane pool under A.** 1,000 lanes × 4 outcomes at 12 s rounds is 28.8 million slots a day per operator. At an assumed 30 µs per key generation that is 14 minutes of one core, and 0.9 GB of leaf hashes; storing the keys instead of regenerating them would be 34 GB [RAN numbers.out §4; the 30 µs is an assumption, not a measurement]. At 400 ms rounds the same pool is thirty times larger and no longer comfortable.
3. **Lazy calendars.** Commit only the seed tree, one hash per slot. Produce and sign an encapsulation key when someone asks for it. A signed key that the later seed contradicts is a fraud proof of the kind pqtr-sched already defines [READ README "FraudProof"]. Cost then follows use, not calendar size. It adds one post-quantum signature per served key.
4. **Shared-matrix mKEM.** 113.6 kB → 18.6 kB per leaf at n = 100 [RAN]. Not FIPS 203 key generation.
5. **Weights inside wraps.** Give operator j its w_j shares in one wrap. The number of KEM ciphertexts stays n. B's weighting interacts with the field-size bound n + ℓ ≤ 3328 and is unexamined [READ L9 §8 "Not checked"].
6. **Committees as atoms.** Split validators into committees; each runs B's MPC among its own members (41–96 kB per validator per key at n = 16 [READ L9 §5.1]); the sender takes a threshold over committee atoms. The ciphertext is (number of committees) × 1.1 kB. An adaptive adversary needs only one-third-plus-one of each of a threshold of committees, which is fewer than f + 1 overall. This is a trade, and the sender can see it.
7. **Sender-sampled rosters.** Only with a corruption gap (section 2.5 numbers). A hidden roster, using key-private encapsulation and trial decryption, stops an adaptive adversary from targeting the sample.
8. **Hash chains for clock lanes** (section 2.1).

## 4. Ranking

**By value to a confidential market.** [INFERRED]

1. **Item 4, function release.** It is the only one that makes the clearing itself dark without a second trusted committee.
2. **Item 3, recipient release.** Without it nothing stays private after the event. It also carries the paper's recovery requirement.
3. **Item 6, resolution interface.** No new capability, but every market action that is conditional (liquidation, expiry, fills on another chain, refund) goes through it, and items 1 and 2 are undefined without it.
4. **Item 2, branch-private disclosure.** Conditional instructions with the owner offline; counterfactual branches destroyed. Limited to exogenous public events.
5. **Item 1, predicates and composition.** Guardian recovery of private positions, deadlines, conditions across chains. Most markets need two or three leaves.
6. **Item 5, beacon.** Tie-breaks and draws. Useful, and it arrives with B.

**By feasibility.** [INFERRED]

1. **Item 3.** A combiner. Days.
2. **Item 6.** A state machine and a naming change. No new cryptography.
3. **Item 1.** Linear secret sharing over existing wraps; the proof sketch of section 1.3 has to be written.
4. **Item 2.** Item 1 plus a puncturable master and padding.
5. **Item 5.** Free once B exists with active security. pqtr-mpc is semi-honest today [READ L11 audit P1-5].
6. **Item 4.** Route M: months, with two open sub-problems. Routes H′ and F: research.

**Build order.**
1. Fix L11's P1-1 and P1-2 in pqtr-sched. Every item inherits them.
2. Lanes, the recipient layer, k-branch sealing, monotone policies, per-epoch or punctured masters. One release of pqtr-sched.
3. Route M on top of that.
4. B as a compact atom and beacon.
5. C1 only if history-bound keys or sender-private conditions turn out to be required.

## 5. Open problems

1. Write the adaptive G-EPE proof for general linear secret sharing over ML-KEM wraps, including the committed-schedule hashes the README says are not yet justified.
2. Verifiable sharing for route M that needs no interaction between operators: commitment, complaint path, and its effect on vote timing.
3. Input validity for route M: a proof that a masked vector encodes an in-range, funded order.
4. Route H′: parameters and a proof for a one-query threshold decryption with dealt flooding noise. How small can the modulus be when each key answers one query?
5. A measured hybrid for "price and volume only": linear aggregation plus an FHE evaluation of the crossing on 256 sums.
6. Verifiable encryption for ML-KEM-768 with a hash-based body, or a design that avoids needing it everywhere (section 2.3 avoids it for clearing outputs only).
7. Non-inclusion privacy for plain sealed orders without batched threshold encryption. Ticketed lanes (seal to a lane assigned at admission) work but cost one release per admitted order per operator.
8. A puncturable seed derivation for pqtr-sched whose evidence format stays Keccak-only.
9. Long-dated lanes: bonded exit under A; packed resharing under B (L9 open item 4).
10. Whether the endogenous case of section 2.2 (policies conditioned on each other) has a cheaper route than a full function release.
11. A definition of slashable secrecy for EPE with several authority sets. Wu treats one chain's validators and leaves the witness KEM uninstantiated [READ 2026/2273 abstract].
12. Hiding the policy. The roster and slot are in the clear header. Hiding them costs trial decryption and loses early rejection.

## 6. What I did not read

- **Tulva (arXiv 2610.20521).** Read: abstract, §1, §2, §4.2 definitions, §5, §6. Not read: §3 preliminaries, the §4.3 construction details, all appendices and proofs.
- **2024/1575.** Read: abstract, §1.1, §1.2. Not read: the construction, the security proof, §6–7.
- **2026/754 (BTX).** Read: abstract, §1, Table 1. Not read: the rest.
- **2026/2463 (Tree-BTE).** Read in full (it is short). I did not check its parameter estimates.
- **Willow (2024/936).** Abstract, contents, and the lines my searches hit in §2–§4. Not read as a whole.
- **Kavousi–Seres (2025/443).** The mirror copy is dated 7 March 2025. It has BLS, RSA and Rabin constructions and lists post-quantum security as future work. The OUTLINE describes a lattice and Ring-LWE variant; that must be a later revision, which I did not find or read.
- **Abstracts only:** 2022/433 (McFly), 2024/263, 2010/351, 2020/1386, 2026/372, 2026/1609, 2026/1547, 2026/1716 (plus its first page), 2026/1820, 2025/1364, 2024/1477, 2025/1064, 2026/2273, 2022/499, 2021/1423, DECO, the lattice multi-authority paper 2505.11744, the registered ABE paper 2025/044.
- **2025/2048.** Abstract and §1.2 only.
- **2020/1107 (mKEM).** Abstract and Table 1 only. I did not check that its construction applies to ML-KEM-768 as standardized, or its CCA transform.
- **Search-result text only, papers not opened:** 2022/1696 (Kyber anonymity), 2017/122 and 2020/1448 (lattice verifiable encryption and decryption), 2026/3379 (LiSTEn, not in the mirror), the dlcspecs compression document, 2025/1384.
- **Not read at all:** the original discreet log contracts paper; Goyal–Yadugiri; the Delorean code; tlock (2023/189); Boneh–Laufer–Tas (2025/1254) beyond what L1 reports; BEAT-MEV and its successors; anything on hash-based verifiable secret sharing beyond L1's summary of ENP24; any TLSNotary specification beyond one passage of the Kalka review.
- **Local lanes.** Read in full: OUTLINE, pqtr-sched README, L9 report, L1 attack, the paper, the private-market notes. Read in part: L11 audit (summary, P1-1, the P1 headings, the bench file), L6 spec (two lines on erasure). Not read: L1 report.md, L2, L3, L4, L5, L7, L10, pqtr source code.
- **Not measured:** ML-KEM key generation and decapsulation times (section 3 assumes 30 µs), anything about route M, any FHE evaluation.
- **Web.** Five Kagi searches, saved in `search/`. I did not search for prior work on per-slot one-query threshold decryption (route H′), on puncturable timed release, or on opaque outcome lanes, so I make no novelty claim for them.

## Files

- This report: `<scratch>`
- Arithmetic: `<scratch>`, output `<scratch>`
- Search results: `<scratch>`
- Extracted paper text: `<scratch>`

# L16: how every serious project seals, orders and reveals, and what each leaks and trusts

L16 lane, 21 December 2026. Survey lane for the consensus-release paper. Nothing here is implemented or proved by us.

Tags: [READ source] = I read it there; fetched copies are in `src/` and `txt/` next to this file. [RAN] = I ran it today; outputs in `search/`. [INFERRED] = my reasoning. "From memory" inside an [INFERRED] tag means I did not open a source for it. "Kagi excerpt" inside a [READ] tag means I read only the search engine's excerpt of that page, not the page.

Names: A = per-operator committed slot keys with sender-chosen policies and 64-byte releases. B = dealer-free exact threshold ML-KEM keys by MPC, released in votes. C1 = threshold IBE for arbitrary identities (research). "Non-inclusion privacy" = a sealed item that the chain did not admit stays sealed.

## 0. Answers in brief

**Cold question: which deployed system comes closest, what does it leak that we would not, and what does it do that we cannot?**

Closest by mechanism: **Fairblock FairyRing**. A sender seals to a target block height named in advance, the ciphertext goes on chain first, validators put their key share for that height in CometBFT vote extensions, and the height key opens everything sealed to that height [READ `src/fairyring/msg_submit_encrypted_tx.go`; `src/fairyring/pep_module.go` BeginBlock; L2 report for `app/voteext.go`]. It also releases keys for arbitrary condition identities [READ L2 report, architecture page]. Its production network has five validators [READ `src/fairyring/issue-267.txt`, 16 Dec 2026].

Closest by trust placement and scale: **Aptos encrypted mempool** (AIP-144). The validator set itself holds a stake-weighted threshold key and releases shares after consensus on the block [READ `src/aip-144.md` Summary]. The feature flag is on for mainnet today [RAN: flag 108 set in `0x1::features::Features` on chain 1, epoch 18444; the node's index endpoint returns an `encryption_key`]. Aptos chose the opposite sealing rule from ours and says why (section 11).

*What FairyRing leaks that we would not.* For the same payloads the content leak is the same class as ours: one key per height opens every ciphertext that targets the height, admitted or not. The differences are in time and evidence, not in content. [INFERRED from the sources above]
1. It has one long-lived BLS12-381 master secret per key epoch [RAN `gh api` on `FairBlock/DistributedIBE` go.mod: `drand/kyber-bls12381`; READ `src/fairyring/msg_submit_encrypted_tx.go` for the key expiry check]. A threshold collusion, or one compromise of the sharing, opens every identity of that key, past and future. Under B each slot has its own key. Under A each operator still has one master for all its slots, so A does not win this point without a puncturable master [READ L13 §0].
2. Everything sealed to it is harvest-now-decrypt-later material for anyone who can break pairings. See 0.2 for why that sentence reads differently this month.
3. Early release leaves no evidence. Its slashing covers wrong or missing shares only [READ L2 report]. Our seed plus Merkle path is self-proving evidence of which slot an operator opened.
4. A vote without the share is accepted [READ L2 report, `voteext.go:130-135`], so release is not actually tied to finality.

*What it does that we cannot.* [INFERRED unless tagged]
1. Identities are unbounded and free. A condition can be minted after setup with no calendar. A must commit a key per (operator, slot) in advance; B must run an MPC per key; C1 is research.
2. Ciphertexts do not grow with the validator count. A is 114 kB at n = 100 [READ L13 §1.2].
3. Private key delivery to one requester [READ `src/fairyring/` file list: `msg_request_private_decryption_key.go`; not read in full].
4. It runs. DKG, key rotation, slashing and a client exist.

**The finding that most changes our positioning.** Two published consensus designs already contain our release rule in classical form, and their post-quantum successor leaves it out:
- Cadence (Category Labs, July 2026) hides each proposal with threshold Boneh–Franklin IBE whose identity is the slot. Validators publish extraction shares for the slot at the slot's deadline, and "the same reconstructed slot key opens all well-formed proposal encapsulations for slot s" [READ `txt/arxiv-2607.02275.txt` App. C.2].
- Quantum Cadence (October 2026), the post-quantum version, says of that step: "We leave this step out, as this paper does not address hiding" [READ `txt/arxiv-2610.32803.txt` §4.1].
- Monad's roadmap lists post-quantum consensus for the first half of 2027 and the encrypted mempool as "Research; later priority" [READ `src/monad-pq.md`].

So the exact gap our constructions fill has a named, dated customer. Section 23 develops this.

**The finding that most threatens our positioning.** Aptos considered "IBE with ID = block height" and rejected it in writing: "this fails to provide a meaningful notion of security. This is because any encrypted transaction which targets a specific block is completely revealed, even if it fails to be included in the block" [READ `src/aip-144.md` "Alternative Solutions"]. The TrX paper adds a usability requirement that our sender cannot meet: "Users should not be expected to be up to date with the latest state of the chain such as slot/round number" [READ `txt/2025-2032.txt` §1]. For a general user mempool, slot-keyed release is the design the field left behind. It remains the right shape where everything sealed to the slot is meant to open together (lesson 1).

### 0.1 Five ways the field answers "how do you seal to a block that does not exist yet"

[INFERRED classification; each instance is tagged in its section]

| Rule | What the sender names | Who uses it | Non-inclusion privacy |
|---|---|---|---|
| 1. Name the slot | a height, round or time | FairyRing, Cadence, drand tlock, Radius SKDE, Shutter "per epoch" mode, **us** | No. The slot key opens all |
| 2. Name yourself | a per-ciphertext identity; the committee decides later which identities to open | Shutter on Gnosis, EIP-8105, LUCID, Ferveo, SKALE BITE, TACo, Seal | Yes, while the committee is honest |
| 3. Name nothing; the key is a function of the block | the committee signs a digest of the chosen batch | Aptos TrX and the batched-threshold line, Solana's weighted scheme | Yes, by construction |
| 4. Share the payload itself | secret shares or coded symbols go to validators or lanes; no key exists | Anza's MCP paper, Sei's Sedna | Yes. Unused shares are never released |
| 5. Seal to hardware or to yourself | an enclave key, or a commitment the sender opens | BuilderNet, BAM, Unichain; LUCID self-decryption | Depends on the enclave, or on the sender |

Solana's own answer to ember's question is rule 1 applied to a different party. In its multiple-proposer design the *proposer* seals its own proposal to its own slot; the user never names a slot (section 8). That is why "Solana does that" works there and fails for a user mempool.

### 0.2 Context I did not expect: the December 2026 cryptography announcements

I read this second-hand and did not open the advisories. Treat every line as [READ `src/fb-6172.json`, a Flashbots forum post of 15 Dec 2026 that cites them], except where tagged otherwise.
- On 2 December 2026, NSA, CISA and ONCD reported that AI companies had disclosed discoveries "that impact the security of some cryptography currently in use", with the assessment that they "do not present an immediate and widespread threat".
- On 5 December, Anthropic and OpenAI said their researchers had found the weaknesses "in the underlying mathematics" and that they "do not affect NIST's post-quantum standards". No official source has said which algorithms are affected.
- Browser vendors plan to stop trusting P-256 certificate authority keys by 15 March 2027.
- The NSA advisory asks organizations to inventory algorithms outside its approved suites and lists "pairing-based cryptography" among the examples. The post stresses this is an inventory request and not a statement that any of them is broken.
- The Ethereum Foundation wrote on 6 December that BN254 "should now be treated as insecure, including against classical, non-quantum attackers".
- Ethereum's core developers removed FOCIL as the Hegotá headliner in favour of post-quantum work. The champions "cited concrete classical cryptography threats from frontier AI labs" [READ `src/eth-acde250.html`, pq.ethereum.org brief dated 19 Dec 2026].

Consequence for this survey: every threshold system below except the keyless ones is pairing-based. BLS12-381: Shutter [READ `src/gnosis-shutter-low.md` type table], drand [RAN quicknet `/info`: `bls-unchained-g1-rfc9380`], FairyRing, Seal [READ `src/seal-design.mdx`], vetKeys [READ ICP docs: `bls12_381_g2`]. BN254: SKALE's libBLS [READ libBLS README: "alt_bn128 ... for threshold encryption"], and the TrX paper's prototype [READ `txt/2026-1643.txt` §2.5]. No official source I saw says BLS12-381 is broken. "Post-quantum status" in each section should be read with this in mind: it is no longer only a long-horizon column. [INFERRED]

---

## 1. Shutter (Gnosis Chain, Shutter API, and the Ethereum proposals)

**Mechanism.** Threshold Boneh–Franklin IBE. A permissioned committee ("keypers") runs a DKG per "eon" and holds Shamir shares of the master secret with threshold t > n/2 [READ `txt/2024-1981.txt` §3]. On Gnosis the sealing rule is rule 2, not rule 1: the identity is (random prefix, envelope sender), one key per transaction [READ `src/gnosis-shutter-high.md` "Transaction Submission"].

**Ordering before reveal.** The user wraps the ciphertext in an ordinary envelope transaction to a Sequencer contract and burns gas for it. The contract's event order is the commitment [READ `src/gnosis-shutter-low.md` "Sequencer"].

**Release.** Keypers start generating keys for slot s "when they receive the block in slot s − 1 or when 1/3 of slot s − 1 has passed", and only if the proposer of s has opted in. They release keys for the next slice of the queue that fits the encrypted gas limit [READ low-level spec "Decryption Key Generation"]. Keys are public before the block that includes the transactions exists.

**Non-included transactions.** Not opened while they wait in the queue. Opened without inclusion if the proposer is offline or dishonest: "the decryption keys for the transactions become public and the producer of the next block can frontrun them" [READ high-level spec, scenarios].

**Metadata.** Envelope sender, gas limit, eon, ciphertext length and queue position are public [READ Sequencer interface].

**Trust and failure.** The spec lists five assumptions, among them "participating proposers are honest and online", "there are no reorgs", and a threshold of honest keypers [READ high-level "Security Analysis"]. Early decryption by a keyper threshold is not detectable. Shutter's own roadmap names this and proposes keeping shares in TEEs and "secret sharing with snitching" [READ `src/shutter-road.md` "Preventing collusion"].

**Post-quantum.** No.

**Deployment and measurements.**
- Gnosis Chain mainnet, out of protocol, opt-in validators, 7 keypers at launch [READ `src/shutter-road.md` "Recap"]. The beta went live in July 2024 [READ Kagi excerpts of blog.shutter.network titles]. The Flashbots SoK dates Shutter on Gnosis to October 2022 [READ `txt/2026-1643.txt` §2.1]; I did not resolve the difference. The DAO has since approved 22 keypers [READ Kagi excerpt of explorer.shutter.network].
- Inclusion latency: "Shutter transactions currently average about three minutes to inclusion" against 5-second blocks, because few proposers opted in [READ Kagi excerpts of two blog.shutter.network posts; about 4% of validators at beta launch].
- Key generation: most keys arrive just over 1 s after the trigger and nearly all within 3 s; key share generation under 2 ms; encryption about 1.5 ms; keys and shares 48 B [READ `src/shutter-op-perf.json`, Shutter forum, 27 Oct 2025, measured on the Gnosis keyper network].
- I found no reported incident of early decryption. I did not search incident trackers.

**Shutter API.** A general service: register an identity with a release timestamp or an on-chain event trigger (contract, topic, argument conditions, time-to-live); keypers watch the chain and release the key when the trigger fires [READ `src/shutter-api-how.md`]. This is conditional release by a separate committee reading the chain, with no coupling to consensus.

**"Per epoch" mode.** Shutter's own text describes the slot-key mode and its flaw: "encrypted transactions that fail to be included in the next block lose their privacy" [READ `src/shutter-road.md` "Stuck in the mempool privacy"].

**What A, B, C1 would change.** [INFERRED]
- A or B replaces the eon key by per-slot keys and makes the Gnosis design post-quantum, but only in "per epoch" mode. The per-transaction identity that gives Shutter its non-inclusion privacy needs IBE, so only C1 preserves it.
- A's releases (64 B per operator per slot) are comparable to Shutter's 48 B shares. A's ciphertext is about 1,000 times larger than a Boneh–Franklin ciphertext at n = 100.
- Moving release into validator votes would remove the "honest proposer" and "no reorgs" assumptions. That is a consensus change Gnosis deliberately avoided.

## 2. Ethereum research: ePBS, FOCIL, EIP-8105, LUCID

**ePBS (EIP-7732, Last Call; Glamsterdam scheduled for 26 January 2027** [READ `src/eth-acde250.html`]**).** Commit-reveal of the whole payload: the builder's bid goes in the beacon block, and the builder reveals the payload after attestations. The EIP itself records the "free option problem": a builder "may choose to withhold their payload in the event that it would be profitable" [READ `src/eip-7732.md` "Free option problem"]. Any design where the revealer is one party has this option.

**FOCIL (EIP-7805, Draft).** A per-slot committee forces inclusion of transactions; attesters enforce it through fork choice [READ `src/eip-7805.md` abstract]. It orders nothing and hides nothing. It was withdrawn as the Hegotá headliner on 3 December 2026 and declined on 10 December [READ `src/eth-acde250.html`]. LUCID requires it.

**EIP-8105, Universal Enshrined Encrypted Mempool (Draft, Jannik Luhn, 17 Dec 2025).** [READ `src/eip-8105.md` throughout]
- Mechanism: scheme-agnostic. Anyone registers a "key provider" contract with a decryption function and a key-validation function. Threshold committees, TEEs, delay encryption and FHE are all admissible providers.
- Sealing rule 2: the envelope names (key_provider_id, key_id). The envelope pays gas in the clear.
- Release: after the builder publishes the payload, each provider publishes the key or a "key withhold notice", referencing the beacon block hash. The payload-timeliness committee attests to which keys arrived. Decrypted transactions execute at the top of the next block.
- Non-included: protected only if the provider namespaces key ids by envelope signer; the EIP describes the "key ID front running" attack otherwise.
- Reorgs: "Decryption keys are published before the corresponding encrypted transactions are finalized. Thus, in the event of a chain reorg, a transaction may become public even though it is not necessarily included."
- Trust: the user trusts its provider, and "to a lesser degree" every provider used earlier in the block, because each has one bit of influence by withholding.
- No in-protocol slashing or fees for providers.
- Stated goal: "not to improve user privacy ... as transactions are publicly revealed eventually."

**LUCID (EIP-8184, Draft, 4 March 2026).** [READ `src/eip-8184.md` Motivation, Overview, Key message, Key release, Rationale]
- Mechanism: a "sealed transaction" is a signed ticket plus a ciphertext envelope. The ticket carries a hash commitment to the symmetric key. The key message is valid if `keccak256(k_dem) == commitment_key`. The symmetric cipher is ChaCha20-Poly1305. So the enshrined part is hash-and-symmetric only.
- Who holds the key: a "key publisher" chosen by the sender, following off-protocol instructions, or the sender itself ("trustless self-decryption").
- Release: the publisher releases "when the key publisher is confident that the beacon block will become canonical (for example after observing attestations for it)". Committee members vote on key timeliness. Execution is in the next block.
- Non-reveal is priced: the sender forfeits a small fraction of its top-of-block fee on reveal and all of it on non-reveal.
- The motivation states why nothing is enshrined: a viable scheme needs "silent setup with small public keys, non-interactive decryption, no trusted setup, practical ciphertext sizes, CCA2 security, and a credible path to quantum safety. No known construction fully satisfies these requirements at Ethereum's scale."
- Status: spec and a draft execution-layer implementation exist; consensus specs and fixtures do not [READ Kagi excerpt of etherworld.co]. Its FOCIL dependency is now deferred.

**What A, B, C1 would change.** [INFERRED]
- LUCID is the most natural host for A or B. Its validity check is already post-quantum (a hash). What it lacks is a post-quantum key publisher with a threshold. A is one, with a catch: LUCID wants one key per sealed transaction, and A keys are per slot. Section 23, item 2 gives a "reserved lane" fix.
- Against the LUCID requirement list: A has silent setup (each operator commits alone), non-interactive release, no trusted setup, and post-quantum security. It fails "small public keys" and "practical ciphertext sizes" at Ethereum's validator count. B fails "silent setup". Neither is CCA2-proved.
- Neither A nor B removes the reorg leak: LUCID and EIP-8105 release before finality by design, because Ethereum finality takes two epochs.

## 3. Ferveo, Anoma/Namada, Osmosis and Skip

**Ferveo (ePrint 2022/898, Bebel and Ojha).** [READ `txt/2022-898.txt` abstract, §1, Table of assumptions]
- Mechanism: a DKG per epoch over the validator set, with shares approximating stake weight, and threshold public-key encryption of each transaction. Validators produce a decryption share per transaction after the transaction is finalized. Sealing rule 2.
- The paper's own comparison table has a row "Misbehavior: Tendermint: Penalties (Reportable). Ferveo: Silent (Unreportable)". Collusion of 2/3 of voting power is needed to decrypt early, and it leaves no trace.
- Fees stay public [READ Kagi excerpt of arXiv 2307.10878 §5.5.1].
- Not post-quantum.

**Namada.** Ferveo was removed before mainnet. Issue #2109 (7 Nov 2023): "We will not be using Ferveo with Namada in production for the foreseeable future". Issue #2550 (Feb 2024) removed "the encrypted/decrypted tx semantics, the block space allocator" and says it can come back "when we have time to properly structure and audit it" [READ GitHub issues, quoted in my transcript; RAN `gh api`].

**Osmosis.** Planned to adopt Ferveo inside a protocol-owned builder [READ Kagi excerpt of forum.osmosis.zone post]. The Osmosis repository today has no Ferveo code [RAN `gh api search/code`: 0 hits for "ferveo", 1 for "threshold decrypt"]. I count it as never shipped.

**Skip.** Skip's Block SDK (lanes inside a proposal) is what FairyRing uses for its keyshare lane [READ `src/fairyring/abci-README.md`]. I found no Skip encrypted mempool product. I did not search further.

**What A, B, C1 would change.** [INFERRED] Ferveo is the only early design that put decryption in the voting path, and the only one that says outright that misbehaviour is unreportable. A changes exactly that row: a released seed is reportable. A and B give up Ferveo's per-transaction decryption, and with it non-inclusion privacy.

## 4. Fairblock FairyRing

**Mechanism.** Threshold BLS IBE on BLS12-381 with a DKG among validators. Identities are block heights or request ids for general conditions [READ L2 report; `src/fairyring/ibe-fix.patch`].

**Sealing.** `MsgSubmitEncryptedTx` carries `TargetBlockHeight`. It is rejected unless the target is above the current height and at or below the active key's expiry. The ciphertext, the creator address and the target are stored on chain [READ `src/fairyring/msg_submit_encrypted_tx.go`].

**Release and execution.** Per-height shares travel in vote extensions; the aggregated key is stored; `BeginBlock` decrypts and runs the queued transactions for each height. If no key exists for a height, the queued transactions are marked expired [READ `src/fairyring/pep_module.go` lines 230–250].

**Non-included.** A ciphertext for height H that never reached the chain is still opened by H's key. [INFERRED from the IBE structure]

**Trust and failure.** 2/3 of validators [READ L2 report]. Votes with empty extensions are accepted; slashing is for wrong or missing shares [READ L2 report].

**Deployment and incidents.**
- A live chain; v1.0.0 released 28 July 2026 [READ Kagi excerpt of the releases page]; five production validators [READ issue #267].
- A commit titled "ibe security fix" (15 Dec 2026) sits on an unmerged branch. It replaces `AggregateSK` (whose error result was discarded) with `AggregateSKWithThreshold(..., expectedThreshold)` and adds a bounds check on the share index. A coordinated binary upgrade is being rehearsed [READ `src/fairyring/ibe-fix.patch`, `issue-267.txt`, `pr-269.txt`]. I did not analyse exploitability, and the fix was not deployed when I looked. Handle with care.

**Post-quantum.** No.

**What A, B, C1 would change.** See section 0. In one line: same shape, post-quantum, per-slot keys, evidence of early release; worse ciphertext size and no free identities. C1 is the like-for-like replacement and is not ready.

## 5. Penumbra (sealed-bid batch swaps)

**What is deployed.** "Penumbra V1 provides swaps wherein the user publicly burns their input assets, and privately mints the output assets." The swap reveals the trading pair and the input amounts; the sender and the claim address stay shielded. Validators sum the amounts per block, execute the total against liquidity, and each user later proves its pro-rata output in zero knowledge [READ `src/penumbra-dex-swap.md`].

**What was designed and not shipped.** Flow encryption: amounts encrypted under a threshold additively homomorphic key (ElGamal on decaf377) generated by a validator DKG each epoch; validators sum ciphertexts and decrypt only the batch total. "Flow Encryption will not ship in Penumbra V1, because ABCI 2.0 was delayed. Instead, flow contributions will be in the clear until a future network upgrade" [READ `src/penumbra-crypto-flow.md`, `src/penumbra-concepts-batching_flows.md`].

**Leakage, by Penumbra's own account.** Even with flow encryption, a batch with one swap reveals it, and "limited protection when there are only a few other swaps" [READ swap spec "Privacy for Market-Takers"]. Claims reveal the block and the pair.

**Trust.** Designed: a stake-weighted threshold of validators, long-lived key per epoch. Not post-quantum.

**What A, B, C1 would change.** [INFERRED]
- Penumbra's design is L13's "function release", linear case, in classical form. L13's route M (mask-sum over A) would give the same batch total post-quantum with no DKG and per-slot keys.
- Route M is worse on order size: 25–214 kB per order at n = 100 and 256 ticks [READ L13 §2.4] against a few hundred bytes of ElGamal.
- Penumbra's ordering trick is worth copying regardless: inputs are burned and committed in the block, so the batch is fixed by inclusion, and the output is claimed later by the owner alone. There is no slot to name and nothing to open.

## 6. Radius

**Mechanism.** Two delay-encryption modes for rollup sequencing [READ `radius-delay-encryption` README; `src/radius-dkg-mod.md`; Kagi excerpts of docs.theradius.xyz].
- PVDE: the user seals the transaction's symmetric key in a time-lock puzzle and attaches a zero-knowledge proof that the puzzle is well formed. The sequencer issues an order commitment and then solves the puzzle.
- SKDE ("single key delay encryption"): a committee's key generator "generates both keys at a regular interval ... A decryption key is generated only after a certain amount of time". This is sealing rule 1 with time as the slot.

**Trust.** PVDE: a sequential-computation assumption and the sequencer's honesty about ordering. SKDE: the committee. The docs repository was last pushed in November 2024 and the org's recent repositories are about other things [RAN `gh api`]. I treat the encrypted mempool as testnet-stage and possibly dormant. [INFERRED]

**Post-quantum.** Time-lock puzzles of the RSA type are not. Not checked in code.

**What A, B, C1 would change.** [INFERRED] SKDE is A's nearest relative in shape: a per-interval key that a committee releases later. A adds commitments, evidence and a consensus trigger instead of a timer.

## 7. Flashbots: SUAVE, BuilderNet, and the MEV-Boost relay precedent

**SUAVE.** `flashbots/suave-geth` is archived; last push December 2024 [RAN `gh api`]. Abandoned as a chain.

**BuilderNet.** [READ `src/buildernet-docs.html`, fetched today]
- Mechanism: several operators run the same open-source builder; users send private transactions and bundles to it; refunds return value to order-flow originators. The design is sealing rule 5: encrypt to an attested enclave (Intel TDX).
- Current state, verbatim: "BuilderNet is currently transitioning to a new security model. During this period BuilderNet nodes are not running in TEEs, but backrunning and routing services continue to run in TEEs."
- So today the privacy of order flow sent to BuilderNet rests on its operators. [INFERRED]
- Background: the TEE.fail, Battering RAM and Wiretap attacks (October 2025) need physical access; Flashbots' answer was that operators are permissioned and must run in vetted clouds [READ `src/fb-5349.json`]. TDX attestation uses ECDSA P-256, and Intel does not plan post-quantum attestation for current Xeons [READ `src/fb-6172.json`].
- Incident: 9 December 2025, 55 minutes of degraded building from a dependency missing a fork parameter [READ `src/fb-5417.json`]. A liveness bug, not a confidentiality one.
- Scale: about 25% of Ethereum blocks [READ `txt/2026-1643.txt` §4.1.1].

**MEV-Boost relays: the incident every release rule should be tested against.** A relay is a trusted party that reveals a block body after the proposer signs its header. On 3 April 2023 a proposer signed an *invalid* header; the relay revealed the body anyway; the proposer took about $20M from the transactions inside. "The relay did not check if the block header that was signed was valid" [READ `src/fb-1540.json`, Flashbots post-mortem].

**What A, B, C1 would change.** [INFERRED]
- They replace the enclave by the validator quorum, and remove the hardware vendor and the attestation chain from the trust base.
- They lose what the enclave buys: computing on the plaintext before reveal (simulation, back-run auctions, refunds). The Flashbots SoK argues this loss is the real cost of encrypted mempools: "blind ordering and binary decryption together suppress ... the same-block auction mechanisms that return value to users" [READ `txt/2026-1643.txt` abstract]. L13's function release is the cryptographic answer and is not practical at market size [READ L13 §2.4].

## 8. Solana: Gulf Stream, Jito, BAM, Alpenglow, and the multiple-proposer line

**Gulf Stream and the base protocol.** No public mempool: clients and RPC nodes forward transactions straight to the upcoming leaders, whose schedule is known an epoch ahead. A transaction names a recent blockhash and expires after it ages out. Nothing is encrypted; the leader sees everything it receives. [INFERRED, from memory; I opened no Solana protocol document for this]

**Jito.** Out-of-protocol block engine and bundle auction; Jito is a trusted intermediary that sees bundles in the clear. [INFERRED, from memory]

**BAM (Jito's Block Assembly Marketplace).** [READ `src/bam-overview.md`, `src/bam-preconf.md`, `src/bam-maker.md`, `src/bam-attest.html`]
- Mechanism: a "BAM Node" in a TEE ingests transactions and bundles, schedules them by fixed rules in 40 ms rounds, and streams them to the leader, which must "execute all received transactions in that exact order". A verifier checks blocks against the schedule; a deviating validator can be disconnected.
- Trust today, in BAM's own words (28 Sep 2026): "Today, trust in BAM still resides on Jito's reputation." TLS is live on mainnet nodes; binding attestation to the TLS session was in internal testing.
- Reveal: when the leader acknowledges a batch, BAM publishes it on a "preconfirmation" stream "before those transactions are shredded". The docs add: "It is not finality. The leader can still skip its slot, or the block can land on a fork."
- A "maker priority" lane puts enrolled market makers' quote updates first in every batch; enrolment is managed by Jito.
- I found no statement in the docs I read that users encrypt to an enclave key. The "encrypted mempool" description comes from secondary write-ups [READ Kagi excerpt of helius.dev]. Unverified.

**Alpenglow** is live: BAM's FAQ says Frankendancer support "ended when Alpenglow activated on mainnet in October 2026" [READ `src/bam-overview.md`]. Its votes are direct validator messages with sub-second finality [INFERRED, from memory; I read only the title of SIMD-0326]. This matters to us: Solana now has a vote path a release could ride on.

**Multiple concurrent proposers: three stages of one idea.**
1. *"Multiple Concurrent Proposers: Why and How"* (Garimidi, Neu, Resnick, Sep 2025). Hiding by sealing rule 4. Each proposer encodes its batch with a "hiding erasure-correcting code" (Reed–Solomon with random padding, that is, packed secret sharing) under a hiding Merkle commitment, and sends one shred to each relay. "An honest relay only releases its shreds once the block for that slot is confirmed." Hiding holds if at most T relays are Byzantine; their theorem uses resilience n/5. A leader that withholds leaves batches unreconstructable, which needs a recovery gadget [READ `txt/arxiv-2509.23984.txt` §4.1, §4.5, §5.2]. There are no keys, and the commitment is hash-based.
2. *Weighted batch threshold encryption with efficient DKG* (Frolov, Partap, Resnick, Tas; ePrint 2026/2053). Sealing rule 3, for "hiding proposals in Solana's Multiple Concurrent Proposers consensus design". Stake-weighted, one group element per validator per batch regardless of weight. At total weight 1,580 and 16 proposals per batch: 147.5 ms to decrypt on 12 cores (21 ms if the committee is known ahead), against a 400 ms block; public decryption key 4.6 MB, 5.2–5.4 MB with verification keys. BLS12-381 via blst [READ `txt/2026-2053.txt` abstract, §1, §6, Tables 5 and 7].
3. *Constellation* (Anza's proposal for Agave). Proposers send erasure-coded shreds to attesters in 50 ms cycles; attesters timestamp and forward to the leader; a proposal with enough attestations must be included [READ `src/constellation.html`]. It ships "partial hiding": the receiving proposer sees its transactions, the leader sees everything after the cycle deadline, and "threshold encryption and similar cryptographic hiding primitives are not in scope for the initial proposal" [READ Kagi excerpts of helius.dev and blog.anagram.xyz; not verified in the whitepaper]. The syscall ABI was amended on 18 Dec 2026 for "a future, still-TBD MCP design" [READ SIMD PR #767].

**What A, B, C1 would change.** [INFERRED]
- The proposer-sealing setting removes both objections Aptos raised. The sealer is a validator that knows the slot, because it is its own slot. And a proposal that misses its slot has no later slot to hide for.
- Against stage 1 (shares to relays): A lets the ciphertext travel through the ordinary public erasure-coded path, because only the 64-byte seeds are secret. Stage 1 needs a private link to each relay and makes relays hold state. A needs commitments to per-slot keys an epoch ahead: at 400 ms slots that is 216,000 keys per operator per day per outcome.
- Against stage 2: A or B is post-quantum and needs no 5 MB structured key and no pairing work in the 400 ms path. Stage 2 keeps non-inclusion privacy and constant-size ciphertexts; we do not.
- Solana has on the order of a thousand validators [INFERRED, from memory]. A's header is one wrap per operator, so about 1.1 MB per proposal unless a committee is sampled; B's is 1.1 kB but needs an MPC among them per key. Neither is comfortable. This is our worst-fitting large chain.

## 9. Monad and Category Labs: Cadence and Quantum Cadence

**Monad today.** No global mempool; RPC nodes forward a transaction to the next 3 leaders and retry up to 3 times [READ `src/monad-mempool.md`]. Nothing is hidden from those leaders.

**Cadence (arXiv 2607.02275, July 2026).** [READ `txt/arxiv-2607.02275.txt` abstract, §4, §7.2, §7.3, App. C.2]
- Mechanism: multiple proposers per slot; each proposal is encrypted, erasure-coded, and committed by a Merkle root; validators agree on the roots.
- Sealing rule 1, by the proposer: identity = slot, threshold Boneh–Franklin IBE, "the threshold operation is not proposal-specific decryption. Instead, validators release shares of the slot secret key".
- Threshold: f + 1 of 3f + 1. The paper notes "both the timing of share release and the decryption threshold (f + 1 or more) are protocol choices".
- Release: at the slot's *deadline*, "decoupled from its vote". Not at finality. Hiding there means only that a faulty proposer cannot react in time.
- The user's transaction is in the clear at the proposer it was sent to. The paper says client-side encryption "can compose" and does not replace proposal encryption.
- Performance (simulation on Monad's 200 validators, 5 proposers): 219 ms average finalization.
- Not live on Monad [READ `src/monad-pq.md`].

**Quantum Cadence (arXiv 2610.32803, October 2026).** Post-quantum consensus without certificates, target first half of 2027, and no hiding: "we do not address hiding" [READ `txt/arxiv-2610.32803.txt` §4.1, §4.2; `src/monad-pq.md`].

**What A, B, C1 would change.** [INFERRED] This is the best fit in the survey.
- B is a drop-in for Cadence's slot IBE at the same interface (one key per slot, a share per validator at release) with a 1,088 B header. Its privacy threshold is f, which is what Cadence already uses (f + 1 to open) [READ L13 §0 item 2 for B's threshold].
- A fits with n = 200: about 228 kB per proposal header against megabyte proposals, and lets the threshold be 2f + 1.
- Both are worse than Boneh–Franklin on setup: Cadence needs one DKG per epoch; B needs an MPC per slot key, and Cadence is evaluated at 100 ms block intervals [READ abstract]; A needs a committed calendar of the same density.
- Cadence's deadline-based release is weaker than ours on purpose. If we want release at finality we pay a round; Cadence's authors measured that f + 1 shares arrive "around the time a slot is speculatively finalized".

## 10. Sei: Giga and Sedna

**Sei today and Giga.** Autobahn (per-validator lanes, a leader commits "cuts"), asynchronous execution after ordering, and a deterministic merge rule ordered by priority fee. Autobahn is not active on mainnet [READ `src/sei-giga-specs.html`, `src/sei-llms.txt`]. Sei v1's batch-auction order matching is not covered here; I did not read it.

**Sedna (arXiv 2512.17045, Sei Labs and Mysten Labs).** Sealing rule 4, by the *user*. The sender commits to the payload, encodes it into verifiable rateless symbols, and privately sends addressed bundles to chosen proposer lanes. "Execution follows a deterministic order once enough symbols are finalized to decode." The guarantee is "until-decode privacy", which "depend[s] on the coding parameters and the number of colluding lanes". The paper claims similar pre-execution privacy to threshold encryption "without an extra decryption round" [READ `txt/arxiv-2512.17045.txt` abstract; `src/sei-giga-specs.html` "Sedna"]. Planned after Autobahn mainnet. I did not read the privacy theorem.

**What A, B, C1 would change.** [INFERRED]
- Sedna has no key and no release at all: inclusion *is* the reveal. That removes the committee, the extra round and the non-inclusion leak in one move. Its weakness is that privacy rests on the few lanes the sender chose, not on a consensus quorum, and the SoK on multiple proposers warns that "a bound on bits leaked by coded fragments does not by itself establish semantic hiding until reconstruction" [READ `txt/2026-2684.txt` §"Content hiding"].
- A composes with it rather than replacing it: seal the payload to the slot key, then disperse the *ciphertext* in the clear. Privacy then rests on the validator threshold, at the cost of the release round Sedna was built to avoid.

## 11. Aptos (TrX, AIP-144)

**Mechanism.** Batched threshold encryption, sealing rule 3. The validators run a DKG each epoch; a ciphertext is bound to no height. After consensus on a block, each validator broadcasts one constant-size share bound to the digest of that block's ciphertexts; the key opens exactly those [READ `src/aip-144.md` "flow of transactions"; `txt/2025-2032.txt` §1].

**Release timing.** Shares go out "optimistically ... simultaneously with the final vote of the consensus protocol", with a slow path if reconstruction fails [READ TrX §5.1 "Fast-path decryption"]. This is release-in-votes, deployed.

**Non-included.** Stay sealed. This is the design goal.

**Metadata.** "Hiding the transaction sender and other metadata is currently out-of-scope" [READ AIP-144]. The sender address is in the associated data. The AIP also notes that simulating a transaction in the clear at the same fullnode before submitting it encrypted can link the two.

**Trust and failure.** A stake-weighted threshold of validators, "no additional trust assumptions". A one-time trusted setup ceremony (shifted powers of tau). "A failure could lead to the chain halting in the worst case", with a kill switch [READ AIP-144 "Security, Liveness, and Privacy Considerations"]. Early decryption by a threshold is undetectable. [INFERRED]

**Costs.** Shares 48 B. Latency overhead "<10 milliseconds" claimed in the AIP; 27 ms (14%) measured on 50 nodes in the paper. Setup under 1 GB for two-hour epochs at ten blocks a second. Encrypted throughput is lower than plain; target "over 1000 TPS" [READ AIP-144; TrX abstract and §5.2].

**Post-quantum.** No. Pairings and KZG.

**Deployment.** Status "Accepted"; flag on for mainnet and testnet [RAN]. I did not measure how many encrypted transactions are being sent.

**What A, B, C1 would change.** [INFERRED]
- Nothing Aptos would want for a mempool. Their two stated requirements (no slot naming, non-inclusion privacy) are the two things slot keys cannot give.
- What they lack and we have: post-quantum security, no trusted setup, no per-epoch DKG (A), and evidence of early release.
- Their closing remark is an opening: the AIP "enables more generic threshold cryptography on the Aptos network". Timed and conditional release is not in it.

## 12. Arbitrum Timeboost

**Mechanism.** No encryption of transactions. A sealed-bid second-price auction sells a 60-second "express lane"; everyone else is delayed 200 ms. Bids go by RPC to an "autonomous auctioneer", which "is trusted to follow the instructions" and "will often be the same party who operates the sequencer" [READ `src/timeboost-spec.md`]. Live on Arbitrum One since April 2025 [READ `src/arb-timeboost.md`].

**Leaks and trust.** The centralized sequencer sees every transaction. Bids are sealed only from other bidders; the auctioneer sees them all. Not post-quantum, and not relevant: it is a policy, not cryptography.

**What A, B, C1 would change.** [INFERRED] The bid auction is a clean small target for slot sealing: bids for round r sealed to (r's closing time), opened together. It needs a committee, and Arbitrum has one sequencer. No fit until the sequencer is decentralized.

## 13. Unichain

**Mechanism.** Block building inside a TEE (with Flashbots' Rollup-Boost), which enforces priority ordering, issues 200 ms "Flashblocks" pre-confirmations, and drops reverting transactions. Live since 1 May 2025 [READ `txt/unichain-wp.txt` §3; `src/unichain-live.md`]. The whitepaper lists "Encrypted Mempool: Users could encrypt transactions" as something the TEE could later support. It is not a current feature.

**Leaks and trust.** Verifiable ordering, not hidden content. Trust in the enclave vendor and attestation chain; see section 7 for the state of that chain.

**What A, B, C1 would change.** [INFERRED] Nothing without a committee. A single-sequencer rollup has no quorum to release anything.

## 14. Espresso

**Mechanism.** A shared sequencing and finality layer (HotShot). No transaction encryption. Its research note on fair exchange between proposer and builder walks through our problem and rejects the committee version: secret-share the block with a committee of stakers, who reveal after the commitment is decided; but "learning and modifying the block content through a collusion of parties can be done covertly". Their answer is to have the builder reveal once a quorum certificate exists, relying on HotShot's invariant that a block with a certificate will be decided [READ `src/espresso-fair-exchange.md` Strawman 2 and following].

**What A, B, C1 would change.** [INFERRED] The note states precisely the objection our accountability claim must answer: covert collusion. A's evidence helps only if a seed surfaces.

## 15. Chainlink Fair Sequencing Services

**Mechanism as proposed.** Two layers: "secure causal ordering" (users threshold-encrypt to an oracle network, which orders, then decrypts) and Aequitas-style receive-order fairness [READ Kagi excerpts of two chain.link posts; the Aequitas paper ePrint 2020/269 is in `txt/` and I read only its title].

**Deployment.** A proof of concept on Sepolia was reported in early 2023 with "a potential pilot" planned [READ Kagi excerpt of the Q1 2023 product update]. I found nothing later. I count it as not deployed.

**What A, B, C1 would change.** [INFERRED] Nothing to compare against in production.

## 16. Sui Seal

**Mechanism.** Boneh–Franklin IBE on BLS12-381 used as a KEM, with AES-256-GCM. The identity is (Move package id ‖ application-chosen bytes). The package's `seal_approve` function is the policy [READ `src/seal-design.mdx`].

**Who holds keys.** Independent "key servers", each with its own master key. The *sender* picks the servers and a threshold; the SDK secret-shares the data key and makes "separate ciphertexts for each selected key server" [READ `src/seal-wp.txt` §4]. A server can itself be an MPC committee with DKG and rotation.

**Release.** On request, to the requester only: the server evaluates `seal_approve` by a read-only dry run on a full node "using the latest state of the chain", then returns its key share encrypted to the requester's ephemeral key [READ whitepaper §4]. Servers are stateless.

**Trust and failure.** Fewer than t servers compromised, *and* the full node each server trusts, *and* the package owner (an upgradeable package "can be changed at any time by the package owner"). "Seal key servers do not emit onchain logs of key delivery events, there is no onchain audit trail showing which user or wallet obtained the key" [READ `src/seal-design.mdx`, `src/seal-sec.mdx`]. The policy is checked against unfinalized, node-local state. [INFERRED from "latest state" and the dry run]

**Time-lock pattern.** Identity = a timestamp; anyone may fetch the key after the on-chain clock passes it [READ `src/seal-tle.move`]. This is sealing rule 1 per server.

**Post-quantum.** "Post-quantum primitives are planned to be added in the future" [READ design doc].

**Deployment.** Mainnet, with a list of verified key-server operators [READ Pricing doc].

**What A, B, C1 would change.** [INFERRED]
- Seal is A's closest relative on the *who* axis: independently keyed servers, a sender-chosen threshold, one wrap per server. Replace each server's IBE by a committed calendar of ML-KEM keys and Seal's time-lock pattern becomes A.
- A adds: post-quantum, public release tied to finality, and evidence. Seal has none of the three.
- A loses: arbitrary identities, hence arbitrary Move policies; and private delivery to a requester, which is most of what Seal is used for.

## 17. Lit Protocol

**What it was.** A node network holding threshold BLS keys inside SEV-SNP enclaves; encryption to "access control conditions" checked by the nodes at decryption time; decryption shares combined by the client [READ `src/lit-lit-actions-migration-encryption.md` "The Lit V1 SDK Approach"; `src/lit-secintro.md`].

**What it is now.** The threshold network "Naga" was shut down: "April 1: Naga fully sunsets" [READ `src/lit-naga-sunset.html`, post of 5 Mar 2026]. The replacement, "Chipotle", is one TEE service: "TEE Enclave — holds the root key" (AMD SEV-SNP on Phala's dstack), with release of the root key to an enclave gated by contracts on Base that Safe multisigs control [READ chipotle README; `src/lit-architecture-verification-onchain-kms.md`]. Slashing in the old network was "specifically designed to enforce availability and liveness rather than correctness" [READ `src/lit-crypto.md`].

**Post-quantum.** Its docs now carry a guide to hybrid ML-KEM inside an action, with a warning that deriving the post-quantum key from the enclave's elliptic-curve key hierarchy "gives zero offline HNDL protection" [READ `src/lit-lit-actions-post-quantum-encryption.md`].

**What A, B, C1 would change.** [INFERRED] Lit is the cautionary tale for operations, not cryptography: a ciphertext sealed to a committee's key lives exactly as long as the committee. A's bonded per-slot seeds have the same exposure for long-dated slots [READ L13 §2.6 "Long-dated resolutions"].

## 18. Threshold Network TACo

**Mechanism.** Ferveo DKG among a sampled "cohort" of m-of-n nodes; per-ciphertext conditions (time, RPC calls, contract state, JSON APIs, JWTs, compound logic); each node checks the conditions itself and returns a decryption fragment to the requester [READ `src/taco-arch.md`, `src/taco-trust.md`].

**Trust.** At least n − m + 1 honest nodes for secrecy. Each node evaluates conditions through its own RPC and, for API conditions, the open web. Cohort sampling adds its own assumptions [READ trust model]. Sealing rule 2; stateful per ciphertext; not post-quantum; mainnet [READ docs file names "mainnet-*"; not verified further].

**What A, B, C1 would change.** [INFERRED] TACo shows the price of rich conditions: every node becomes an oracle. Our admit-then-release wiring (L13 §2.6) moves the oracle question to the chain once, which is cleaner and less expressive.

## 19. drand tlock

**Mechanism.** Threshold BLS on BLS12-381 by the League of Entropy; a round's signature is the IBE private key for identity = round number. Sealing rule 1 with time as the slot [READ `src/drand-tlock.md`].

**Deployment.** The `quicknet` chain emits every 3 s; latest round 35,026,410 today [RAN `api.drand.sh .../info` and `/public/latest`]. It "started with 18 organizations running 22 nodes" [READ timelock doc].

**Leaks and trust.** Everything sealed to a round opens at that round, forever, for everyone. A threshold of members "could generate all future random values and decrypt future timelock ciphertexts". If the League shuts down, later ciphertexts never open [READ timelock doc].

**Post-quantum.** No, and the doc says: "Currently, no widespread quantum-resistant schemes exist for threshold identity-based encryption".

**Incident.** A bug shipped in v2.0.0 (June 2024) let a network member issue DKG commands on another member's behalf, so that "a rogue operator [could] run successive resharing protocols to kick out other nodes ... and iteratively reduce the threshold ... allowing them to recover the group secret key". The authors call it "a full group private key recovery attack". Reported 18 Feb 2025, fixed the next day, believed unexploited [READ `src/drand-v2-postmortem.md`].

**What A, B, C1 would change.** [INFERRED]
- A is tlock without the group key: each operator's schedule is independent, there is no DKG and no resharing protocol, so the bug class above has nothing to attack. The price is n wraps per ciphertext against one short IBE ciphertext.
- B is tlock with a fresh key per round: a compromise of one generation opens one round.
- Neither matches tlock's best property: encrypt to any round arbitrarily far ahead from one fixed public key. A and B reach only as far as the committed calendar or key pool.

## 20. Additions that matter

**SKALE BITE.** Live on "SKALE Base" mainnet [READ `src/skale-enc.md`]. The validator committee of a chain holds a threshold key from an on-chain DKG, rotated each epoch. A user encrypts the `to` and `data` fields; consensus finalizes the ciphertext; "after finality, the validator committee runs threshold decryption". A second feature lets a contract hand ciphertexts to the validators for decryption with a callback ("conditional transactions") [READ `src/skale-intro.md`, `src/skale-ctx.md`]. Sealing rule 2, validators as committee, release after finality: the same trust placement as ours, deployed. Its library uses alt_bn128 for threshold encryption [READ libBLS README]; whether BITE uses that library I did not verify. See 0.2 on that curve.

**Internet Computer vetKeys.** Subnet nodes hold a threshold BLS12-381 key. A canister asks for a key derived from (canister, context, input); a threshold of nodes derives it and returns it *encrypted under the caller's transport key*, so "no node, no subnet, and no canister ever holds the client's raw derived key". Production key `key_1` is on mainnet; time-lock encryption is a documented use [READ `src/icp-vetkeys.html`; `txt/2023-616.txt` abstract]. This is the deployed form of L13's "release to a recipient".

**Secret Network.** Transactions are encrypted to a network-wide key held in SGX enclaves, and that key was extracted by researchers in 2022 using a CPU vulnerability. [INFERRED, from memory; I opened nothing for this]

---

## 21. Comparison table

Columns: Rule = sealing rule of §0.1. Opens non-included = does release expose items the chain did not admit. PQ = post-quantum.

| System | Rule | Key holder | Release trigger | Opens non-included? | Metadata in clear | Fails when | PQ | State |
|---|---|---|---|---|---|---|---|---|
| **A (ours)** | 1 | each operator, own committed per-slot ML-KEM keys | finality of the slot's outcome, in votes | **Yes** | slot, policy, size | t operators collude (evidence only if a seed surfaces); an operator's master leaks | Yes | design + bench |
| **B (ours)** | 1 | validator quorum, per-slot key by MPC | same | **Yes** | slot, size | f + 1 collude; MPC aborts | Yes | design |
| **C1 (ours)** | 1 or 2 | validator quorum, shared trapdoor | same | Yes for slot ids; no for per-item ids | identity, size | research | Yes | research |
| Fairblock FairyRing | 1 | validators, DKG, BLS IBE | height reached; shares in vote extensions (not enforced) | Yes | creator, target height | 2/3 collude, undetectably | No | mainnet, 5 validators; fix pending |
| Cadence (Monad research) | 1, by proposer | validators, BLS IBE | slot deadline | Yes (proposals) | proposer, size | f + 1 collude | No; PQ successor has no hiding | paper, simulation |
| drand tlock | 1 | League of Entropy | wall-clock round | Yes | round | threshold of ~22 nodes; network ends | No | mainnet; 2024–25 key-recovery bug |
| Radius SKDE | 1 | committee | timer | Yes | — | committee | not checked | testnet, possibly dormant |
| Shutter (Gnosis) | 2 | 7–22 permissioned keypers | before the slot of an opted-in proposer | No while queued; yes if proposer fails | envelope sender, gas | keyper threshold; dishonest proposer; reorg | No | mainnet since 2024; ~3 min inclusion |
| EIP-8105 | 2 | any registered provider | after payload published, before finality | No if provider namespaces ids | envelope signer, fees, provider | provider; earlier providers (1 bit each); reorg | provider's choice | draft |
| LUCID (EIP-8184) | 2 / 5 | sender-chosen publisher, or sender | publisher "confident" block is canonical | No | ticket signer, fees | publisher; sender's free option (priced) | enshrined part is hash-only | draft; FOCIL dependency deferred |
| Ferveo / Namada / Osmosis | 2 | validators, DKG per epoch | after finality, per transaction | No | fees | 2/3 collude; "Silent (Unreportable)" | No | removed before Namada mainnet; never in Osmosis |
| SKALE BITE | 2 | chain's validator committee | after finality | No | sender, value | committee threshold | No (BN254 library) | mainnet |
| Aptos (AIP-144) | 3 | validators, stake-weighted | with the final consensus vote | **No** | sender, fees | stake threshold collude; trusted setup | No | mainnet, flag on |
| Solana weighted scheme | 3, by proposer | validators, stake-weighted | after block confirmed | No | — | 2/3 stake | No | paper; MCP design "TBD" |
| Anza MCP paper | 4, by proposer | relays hold shares | after block confirmed | No | — | > n/5 relays | hash-based; channels not stated | paper |
| Sei Sedna | 4, by user | chosen proposer lanes hold symbols | decode threshold finalized | No | header, fees | the chosen lanes collude | not stated | paper; roadmap |
| Penumbra (designed) | function | validators, DKG, homomorphic ElGamal | batch end; total only | n/a | pair; (V1: amounts) | stake threshold; small batches | No | not shipped; V1 amounts public |
| BuilderNet | 5 | builder operators (enclave when enabled) | on block publication | No | to operator: all | operators; today no TEE on builder nodes | TDX attestation is P-256 | mainnet, ~25% of blocks |
| Jito BAM | 5 | BAM node in TEE | leader commit, before shreds, not final | No | to node: all | Jito; attestation not yet shipped | no | mainnet |
| Unichain | 5 (ordering only) | TEE builder | — | — | all | enclave, single sequencer | no | mainnet |
| MEV-Boost relay | 5 (trusted party) | relay | proposer's signed header | — | to relay: all | relay bug: $20M, April 2023 | no | mainnet |
| Arbitrum Timeboost | none | — | — | — | all, to sequencer | sequencer, auctioneer | n/a | mainnet |
| Sui Seal | 2 (1 for time-lock) | sender-chosen key servers, IBE each | on request, to requester, after a dry-run policy check | n/a | identity, package | t servers; their full nodes; package owner | planned | mainnet |
| ICP vetKeys | 2 | subnet nodes | on canister request, to requester | n/a | canister, context | subnet threshold | No | mainnet |
| Lit | was 2, now 5 | was node threshold; now one TEE | on request | n/a | — | TEE, Safe signers; old network shut down | optional hybrid in user code | threshold network sunset April 2026 |
| TACo | 2 | sampled cohort, Ferveo | on request, each node checks conditions | n/a | conditions | n − m + 1 dishonest; nodes' RPC and web views | No | mainnet |

Costs, where I have numbers:

| System | Ciphertext overhead | Release size | Added latency |
|---|---|---|---|
| A | 114 kB at n = 100 [READ L13] | 64 B per operator | one vote |
| B | 1,088 B [READ L13] | 100–1,200 B per validator [READ L13] | one vote; MPC per key beforehand |
| C1 | ≈ 31 kB [READ L13] | 13.6–40.7 kB per validator [READ L13] | — |
| Shutter | Boneh–Franklin, not measured here | 48 B per keyper per transaction | ~1 s typical, ≤ 3 s [READ] |
| Aptos | "two G2 elements plus a symmetric payload" [READ SoK §2.5] | 48 B per validator per block | < 10 ms claimed; 27 ms measured [READ] |
| Solana weighted scheme | one G1 + one GT class | one G1 per validator per batch | 147.5 ms at 16 proposals [READ] |
| Cadence | one G element + pad | one share per validator per slot | none on the vote path [READ] |
| LUCID | DEM only in protocol | 32 B key per sealed transaction | one slot [READ] |
| Lattice batch IBE (Boneh–Laufer–Tas) | "kilobyte-scale" [READ SoK §2.6] | two-round | not measured |
| Silent threshold, post-quantum (Hall-Andersen et al.) | 1.431 MB at 1 MB plaintext [READ SoK §2.6] | O(n) per ciphertext | — |

## 22. The three most important lessons

**Lesson 1. Slot-keyed release is the right primitive for batches and conditional secrets, and the wrong one for a user mempool. Say so first.**
- Two production teams examined our sealing rule and wrote down why they rejected it: Aptos ("completely revealed, even if it fails to be included") and Shutter ("lose their privacy") [READ AIP-144; `src/shutter-road.md`]. The research line since 2024 exists to fix exactly this [READ `txt/2026-1643.txt` §2.1–2.2].
- TrX adds the usability half: users should not have to know a round number [READ].
- Where rule 1 is used without complaint, the sealer knows the slot and wants everything in it opened together: a proposer sealing its own proposal (Cadence), a time capsule (tlock), a scheduled batch (FairyRing's target height, Radius).
- So the paper should claim: auctions and batches with a freeze round, last-round shares of an MPC, proposals in multi-proposer consensus, and outcome-conditional disclosure. It should concede the general mempool to rule 3, and say that no post-quantum rule 3 exists at usable size (0.89 MB per ciphertext for the RLWE prototype [READ L13 §2.4]).
- Copy from the others: Penumbra's and FairyRing's "admit the ciphertext on chain first, open later". Admission fixes the batch before any key exists and makes "non-included" mean "never broadcast".

**Lesson 2. Tie the release to finality of one specific block. Every weaker trigger has already cost someone.**
- A signature is not finality: $20M in April 2023 [READ post-mortem].
- A slot time is not finality: Shutter releases before the block exists and must assume honest proposers and no reorgs [READ spec]. Cadence releases at a deadline and gets only "too late to react" [READ].
- A published payload is not finality: EIP-8105 states the reorg leak [READ].
- A leader's acknowledgement is not finality: BAM says so itself [READ].
- A single revealer has a free option: ePBS records it; LUCID prices it [READ both EIPs].
- And a release rule that is specified but not enforced is not a rule: FairyRing and Delorean both accept votes without shares [READ L2 report].
- Aptos is the precedent to cite for doing it right: shares with the final vote, slow path behind it [READ TrX §5.1]. Our share must also name the block, as the OUTLINE already says.

**Lesson 3. What breaks in practice is the long-lived shared key and the machinery around it, and nobody can see a committee cheat.**
- drand: a control-plane bug made the group key recoverable by one member for eight months [READ post-mortem].
- FairyRing: key aggregation discarded its error value; a fix is pending on a live network [READ patch].
- Lit: the threshold network was wound up in a month; the product is now one enclave [READ].
- BuilderNet: builder nodes are out of TEEs "during this period" [READ].
- Namada removed Ferveo before launch for lack of time to "structure and audit it" [READ].
- Every committee design here concedes covert early decryption: Ferveo's table, Espresso's note, Seal's "no onchain audit trail", Lit's slashing "for availability ... rather than correctness", Shutter's snitching research [READ each].
- Design choices to copy: no interactive key ceremony on the hot path (A); one key per slot with erasure, so a compromise is bounded in time (B, and A only with a puncturable master); release values checkable with a hash.
- Design choice to avoid: opt-in participation. Shutter's three-minute inclusion comes from it [READ], and a simulation study finds builders "starve" optional encrypted traffic so that "voluntary adoption then collapses" [READ `txt/2026-2265.txt` abstract].
- One caution against our own claim. A share that anyone can verify is also a share that a bribery contract can verify. A paper from this year models exactly that: "a smart contract that pays parties who reveal their decryption share", and shows schemes proved secure under ordinary corruptions that fall to it [READ `txt/2026-1826.txt` abstract]. Our evidence property and this attack are the same property seen from two sides. The accountability section must address it.

A fourth observation that did not make the three: metadata. Every deployed system leaves the sender and the fee in the clear, and Aptos lists hiding them as out of scope [READ]. The same simulation study reports that an adversary using only the envelope reaches 23.7 times the accuracy of uniform guessing on what a transaction does [READ `txt/2026-2265.txt` §4, Table 3 text]. Slot sealing does nothing about this, and a slot name is itself metadata.

## 23. Ambitious opportunities

Each is [INFERRED] from the sources tagged in the sections above.

1. **Be the hiding layer that post-quantum multi-proposer consensus is missing.** Quantum Cadence omits hiding; Monad targets post-quantum consensus for the first half of 2027 and lists the encrypted mempool after it; Solana's design is "still TBD" and its hiding scheme is pairing-based; Constellation ships partial hiding. In this setting our two standing weaknesses vanish: the sealer is a validator that knows its slot, and a proposal has no "next block" to stay private for. Header cost is per proposal, not per transaction: 1.1 kB (B) or about 228 kB (A, n = 200) on a megabyte proposal. Concrete next step: write B and A against Cadence's interface in its Appendix C.2 (`DSetup`, `ShareExtract`, `VerifyShare`, `CombineExtract`) and state what changes in its hiding proof. Their proof programs a random oracle on the pad; ours would need the non-committing wrap argument L13 §1.3 sketches.
2. **Reserved lanes: give A non-inclusion privacy without IBE.** Borrow LUCID's ticket. A sender first reserves a lane from each operator's committed pool by an on-chain ticket; operators release a lane's seed only when the ticket's ciphertext is admitted; unreleased lanes are erased. A lane is then a per-item key, which is sealing rule 2 built from rule 1 parts. It answers the Aptos objection directly. Costs: an extra on-chain step, the ticket as metadata, and a calendar sized to peak demand (L13 §3 item 2 has the arithmetic). The EIP-8105 "key ID front running" attack is prevented by the reservation, as namespacing prevents it there. Not designed in detail; I have not checked griefing by reserving and abandoning lanes.
3. **Plug A or B into LUCID as the first post-quantum threshold key publisher.** LUCID's in-protocol check is a hash and its authors say no scheme has "a credible path to quantum safety". With reserved lanes the publisher's key message is a set of seeds whose hash commitments are already on chain.
4. **Ship the sum-only batch that Penumbra designed and never shipped.** Route M gives batch totals with no DKG, no homomorphic encryption and per-slot keys. Penumbra's swap-then-claim flow supplies the missing half (how an owner collects its fill alone). A post-quantum sealed-bid batch swap would be a first.
5. **Release to a recipient, as vetKeys and Seal already do.** Both return keys under the requester's transport key, so the committee's output is never public. L13 item 3 is the same move for 1,088 B. The deployed demand is visible: it is most of what Seal and Lit are used for.
6. **First deployed evidence of early release.** No system above has it. Design it together with the bribery problem of lesson 3, not after.
7. **Timing.** With pairing-based cryptography on an inventory list and the Ethereum roadmap reordered around post-quantum work this month (0.2), "post-quantum release with hash-only verification and no ceremony" has an audience it did not have in November. drand's and Seal's docs both say the post-quantum version does not exist yet [READ].

## 24. Where our constructions are worse, in one place

[INFERRED from the per-section comparisons]
- **Non-inclusion privacy.** Worse than every rule 2, 3 and 4 system: Shutter, Aptos, SKALE, Ferveo, Sedna, the Anza paper. Fixable only by reserved lanes (untested) or C1.
- **The sender must name a slot.** Worse than Aptos, Shutter, SKALE, LUCID for end users.
- **Ciphertext size (A).** Two to three orders of magnitude above pairing schemes at n = 100, and unusable unsampled at Solana's or Ethereum's validator counts.
- **Key supply.** IBE gives unlimited identities from one setup; A needs a committed calendar; B needs an MPC per key. Chains with 50–100 ms slots make both heavy.
- **Reach into the future.** tlock encrypts to any future round today. We reach the end of the calendar.
- **No computation before reveal.** Enclave systems and Penumbra's design act on sealed data. We open or we do not, except for the linear route M.
- **Maturity.** Shutter, Aptos, drand, SKALE, Seal and FairyRing run on mainnets. We have a benchmark.
- **B's privacy threshold is f.** Aptos and FairyRing use the stake or 2/3 threshold. Cadence also uses f + 1, so this is not unusual, but it is weaker than A.
- **Proof status.** The pairing schemes have CCA-style proofs in idealized models [READ SoK Table 1]. A has a sketch.

## 25. What I did not read

- The NSA, CISA, Mozilla, Google and Ethereum Foundation statements of December 2026. I read Flashbots' summary of them and one pq.ethereum.org brief.
- Constellation's whitepaper. "Partial hiding" and "threshold encryption out of scope" are from two secondary excerpts.
- BAM's source code and any specification of how users' transactions reach the enclave. The "encrypted mempool" label is unverified.
- Solana's Gulf Stream, Jito and Alpenglow primary documents. Those lines are from memory, except the Alpenglow activation date.
- Sedna's privacy theorem and parameters; the Anza MCP paper's algorithms (I read the analysis section and proof sketch); Cadence's hiding proof.
- TrX beyond §1 and §5; the Aptos implementation; how many encrypted transactions Aptos mainnet carries.
- The weighted-scheme paper's DKG and security sections.
- Shutter's paper beyond the setup section; the rolling-shutter code; any incident history for Gnosis keypers.
- FairyRing's general-condition and private-key flows; whether the pending fix corresponds to an exploitable bug.
- SKALE's BITE implementation. The BN254 statement is about its library's README.
- Seal's formal proofs and committee protocol; TACo's code; Lit's old node code.
- Radius' current docs (JavaScript-only pages); its code.
- Chainlink's whitepaper and the Aequitas and Themis papers (titles only). Espresso's protocol documents beyond one research note.
- Sei v1's batch auction; Injective; CoW Protocol; MEV-Share; Oasis; Secret Network (one line, from memory); Zama and Fhenix; Aztec.
- The Ethereum "Encrypt the Mempool" call notes; the ethresear.ch threads on LUCID, the hybrid mempool (Wagner and Ma), and Shutter's 2022 beacon-chain post. L2 read two neighbouring threads; I reused its EIP-8184 copy and read it myself.
- The lattice batch IBE paper (2025/1254), the silent-threshold papers, and BEAST-MEV: known here only through the Flashbots SoK.
- I made 13 Kagi searches. No paper I needed was missing from the local mirror, so I added nothing to `WANTED.md`. Three arXiv papers and Sedna came from arxiv.org directly.

## Files

All under `<scratch>`:
- `report.md` — this file.
- `src/` — fetched specs, docs, code and forum posts (treat as untrusted data; some issue texts contain instructions addressed to other agents).
- `txt/` — text of local ePrint papers and four arXiv papers.
- `search/` — Kagi outputs `k01`–`k13`, forum search results, and the Aptos mainnet index response.
- `scripts/` — two small HTML-to-text helpers.

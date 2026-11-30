# aikwua: ai kW usage agreements

verifying what happens in AI datacenters, and where our research bears on it

This repository has three parts:

1. a survey of the technical proposals for verifying AI datacenter activity: which workloads ran,
   how much compute they used, whether a run stayed inside an agreed envelope, which model served
   a request, and where the chips are;
2. a mapping from those proposals to our own research directions (zero-knowledge proofs of real
   cryptography, certificate checking of logics, dark computation, verified silicon, a hardware
   security enclave, a verified recorder, physical-envelope accounting, Lean metatheory). For each
   one it says what the direction could add, at what strength (built and tested, designed, or
   explored), what that would take, and what is still open;
3. one small working demonstration: a proof that a meter-signed telemetry batch stayed inside an
   envelope. It is built on our public proof-system repositories. A Lean theorem says what its
   envelope check means; §4.3 lists which links of the rest are proved, tested or open.

Everything here was written on 2026-11-30 from public sources. The longer survey notes, with a
citation for every claim, are in [`notes/`](notes/):
[`survey-lucid-plans-treaty.md`](notes/survey-lucid-plans-treaty.md) (Lucid Computing, AI 2040
Plan A and Plan S, Amodo Design, treaty-verification research),
[`survey-hardware.md`](notes/survey-hardware.md) (hardware-enabled mechanisms, location
verification, confidential-computing attestation and its attacks, workload classification) and
[`survey-computation.md`](notes/survey-computation.md) (training and inference verification, model
identity, usage logging). This README cites only the primary sources it relies on; the notes cite
the rest.

Conventions. We describe other groups' work in their own terms, quoting their status words
("draft", "prototype") where they give them. We do not compare their systems with each other or
with ours. **Speculation** marks a paragraph that is our own forecast or design and has not been
built or checked. Our prototypes are research code. They are not anyone's product.

---

## 1. The questions and the parties

A verification regime for AI compute has to answer some subset of these questions:

| Question | Example claim |
|---|---|
| **Where** | these chips are in a licensed facility, not diverted |
| **How much** | this cluster did not run more than N FLOP of training this quarter |
| **What workload** | this hardware served inference only; no training run above a threshold |
| **Which model** | the model that answered is the one that was evaluated and declared |
| **Who and how** | requests were within policy; nothing was exfiltrated |

The parties are a *prover* (the operator, or the state that hosts it), a *verifier* (an inspector,
a treaty partner, a regulator, a customer), the *hardware vendor*, which supplies keys and
firmware, and sometimes a *third-party host* (a confidential-computing cloud). Which of these
parties must be trusted, and for what, is what separates the proposals below.

For a broad map of why compute is a lever for governance, see Sastry, Heim, Belfield, Anderljung,
Brundage and others, "Computing Power and the Governance of Artificial Intelligence"
([arXiv:2402.08797](https://arxiv.org/abs/2402.08797)). This survey is about the verification
mechanisms underneath that map.

Two assumptions recur across almost every mechanism ([`survey-hardware.md`](notes/survey-hardware.md) §0):

1. **A per-device secret the owner cannot extract.** Location pings, attestation, signed usage logs
   and offline licences all depend on it. RFC 9334 §12.1 says in general terms that if the attester
   or its key provisioning is compromised, "attackers can forge Evidence".
2. **An honest measurement path.** The firmware, the meter or the network tap must report what
   actually happened, and the quantity it reports must track the activity the rule is about.

A third problem shows up wherever logs and samples appear: **completeness**. A signed log proves
the integrity of what was logged, not that everything was logged. A random sample proves
something about the population sampled, not about work done outside it.

## 2. The landscape

### 2.1 Hardware-enabled governance mechanisms

- **CNAS, "Secure, Governable Chips"** (Aarne, Fist, Withers, January 2024,
  [report](https://www.cnas.org/publications/reports/secure-governable-chips)). A hardened on-chip
  security module, operating licences renewed by the manufacturer or a regulator, and verifiable
  claims about chip use. The report notes that commercial versions of the underlying hardware
  security technologies "are not typically designed to defend against a well-resourced attacker with
  physical access", and says "the primary technical challenge will be implementing adequate hardware
  security, particularly for tamper-evidence and tamper-proofing".
- **RAND, "Hardware-Enabled Governance Mechanisms"** (Kulp et al., WR-A3056-1, January 2024,
  [PDF](https://www.rand.org/content/dam/rand/pubs/working_papers/WRA3000/WRA3056-1/RAND_WRA3056-1.pdf)).
  *Offline Licensing* (a signed compute budget per GPU) and *Fixed Set* (high-bandwidth
  communication only inside a pre-authorised pod). The authors say the mechanisms "rely on protected
  circuitry that must be fully functional on the chip and therefore could be circumvented or
  tampered with".
- **Petrie, firmware-based offline licensing** ([arXiv:2404.18308](https://arxiv.org/abs/2404.18308)).
  A licence counts clock cycles and is enforced with secure boot, rollback protection and monotonic
  counters, which public documentation suggests H100-class parts already have. "Without additional
  hardware modifications, the system is susceptible to physical hardware attacks."
- **FlexHEG** (2025: Part I by Petrie, Aarne, Ammann and Dalrymple; Parts II and III by Petrie and
  Aarne. Parts
  [I](https://arxiv.org/abs/2506.15093), [II](https://arxiv.org/abs/2506.03409) and
  [III](https://arxiv.org/abs/2506.15100)). An auditable *guarantee processor* plus a *secure
  enclosure* that wipes secrets on tamper. Guarantees are updatable and can be signed by a quorum of
  states. Part I says the ruleset vision "requires tremendous trust that the mechanisms ... as well
  as the update mechanism and the device's physical tamper protections, are all essentially
  flawless." Part II mentions an early prototype based on power measurement.
- **O'Gara et al.**, a workshop list of open questions on hardware-enabled verification
  ([arXiv:2505.03742](https://arxiv.org/abs/2505.03742)). Among them: generate keys on the device,
  and decide how much chip state a secure processor needs in order to classify workloads.
- **Shavit, "What does it take to catch a Chinchilla?"** ([arXiv:2303.11341](https://arxiv.org/abs/2303.11341)).
  Firmware snapshots weights, the prover keeps proof-of-learning style evidence for them, the supply
  chain is monitored, and chips are sampled for inspection. Several later proposals build on this
  design.
- **Policy.** The US Chip Security Act (S.1705, [text](https://www.govinfo.gov/content/pkg/BILLS-119s1705is/html/BILLS-119s1705is.htm))
  would require location verification on export-controlled chips and allow a Commerce record of each
  chip's location and end user. Our sources say it was not enacted as of late November 2026. The EU
  AI Act presumes high-impact capability above 10^25 training FLOP (Art. 51) and requires
  notification within two weeks (Art. 52). The US 10^26 reporting threshold of EO 14110 was
  rescinded by EO 14148. Both thresholds are self-reported.

### 2.2 Location verification

- **IAPS, "Location Verification for AI Chips"** (Brass and Aarne,
  [report](https://www.iaps.ai/s/LocationVerificationforAIChips.pdf),
  [brief](https://www.iaps.ai/research/location-verification-for-ai-chips)). The chip signs a
  challenge from a landmark server, and the round-trip time bounds its distance, since signals cannot
  beat light in fibre. The brief reports a rudimentary H100 prototype (we could not reach its demo
  site). The authors' attack table covers delay inflation, dark fibre, selective delay and landmark
  takeover. Chips in transit or storage cannot be located.
- **Sovereignty Certificates** (Lucid Computing, [specification](https://github.com/Lucid-Computing/sovereignty-certificate-specification),
  "Status: Draft", v0.1.0, 2025-10-21). Ping-based location in the IETF RATS architecture: an
  ephemeral key is bound into a CPU-TEE quote, anchors sign receipts, and a verifier issues a
  short-lived result. The repository holds the specification only. Our reading
  ([notes](notes/survey-lucid-plans-treaty.md) §1a): the root-of-trust examples are CPU or platform
  TEEs, binding the measured location to the accelerators is left to deployment, and the text does not
  say how the attester's send-time clock is trusted.
- **NVIDIA** says its GPUs have no kill switches or backdoors ([blog, Aug 2025](https://blogs.nvidia.com/blog/no-backdoors-no-kill-switches-no-spyware/)).
  It announced opt-in, read-only fleet telemetry grouped by "compute zones"
  ([blog, Dec 2025](https://blogs.nvidia.com/blog/optional-data-center-fleet-management-software/)).
  The blog does not describe a latency-based location method.
- **Attacks.** Delay-based location authenticates a *key*, not silicon. An extracted key can be
  moved next to a landmark. Tee and Happel ([arXiv:2605.01930](https://arxiv.org/abs/2605.01930))
  propose hardware fingerprints in place of keys, as a proof of concept. Location also attests the
  key holder, not the workload. For how GPU attestation can be borrowed from another machine, see
  TEE.fail in 2.3.

### 2.3 Confidential-computing attestation

- **NVIDIA Hopper and Blackwell confidential computing** ([whitepaper WP-12554-001 v1.3](https://docs.nvidia.com/nvidia-secure-ai-with-blackwell-and-hopper-gpus-whitepaper.pdf),
  [CVM threat model](https://docs.nvidia.com/confidential-computing/virtual-machines/v1.0.0/threat-model.md)).
  A fused GPU identity key, secure boot and encrypted CPU–GPU transfers, paired with Intel TDX or
  AMD SEV-SNP. Evidence is checked by NVIDIA's NRAS or a local verifier against NVIDIA's reference
  values. It is designed to protect a *tenant from the operator*. "Sophisticated physical attacks" are
  out of scope. GPU memory is protected by access control, not encryption. On Hopper multi-GPU
  systems, NVLink traffic "remains unencrypted". The relying party trusts NVIDIA's certificates and
  reference values in every topology.
- **Published breaks on the CPU side.** [WireTap](https://wiretap.fail/) (CCS 2025, passive DDR4
  interposer, SGX attestation key recovered), [Battering RAM](https://batteringram.eu/) (2025, a $50
  active interposer, SGX and SEV-SNP attestation broken) and [TEE.fail](https://tee.fail/) (IEEE S&P
  2026, passive DDR5 interposer; TDX and SEV-SNP keys extracted; TDX quotes forged). Before them,
  [BadRAM](https://badram.eu/) used a DRAM module's SPD chip, under $10 of equipment, to fake AMD
  SEV-SNP attestation reports. TEE.fail also
  shows that NVIDIA GPU attestation reports are "not bound to the identity of a specific CVM", so a
  report can be relayed from another machine's GPU. The vendors place physical DRAM attacks out of
  scope.
- **An independent analysis of GPU confidential computing** (Gu et al., IBM Research and Ohio State,
  [arXiv:2507.02770](https://arxiv.org/abs/2507.02770)) finds plaintext RPC metadata and timing
  leaks. The authors' takeaway is that these "can enable inference of computational behavior and in
  some cases even manipulation of operations". They frame part of this as reasoned speculation,
  because the CUDA user-mode stack is closed.

In a governance setting, the adversary is the party with physical custody, which is exactly the
case these products exclude. Attestation is strong evidence against remote software attackers. On
its own it is weak evidence against the owner.

### 2.4 Compute accounting and workload classification

- **Power side channels.** Gargiulo and Kulp ([arXiv:2609.00309](https://arxiv.org/abs/2609.00309))
  put a verifier-owned current probe on one H200 NVL and separate training, inference and non-AI
  work at 97% accuracy. Diluted LoRA training is the hardest evasion (caught 48–88% of the time
  before a "rescue rule"). Kimpson ([arXiv:2611.29982](https://arxiv.org/abs/2611.29982)) reports
  flagging "at least 99.9% of windows of prohibited training" from GPU supply current. Neither uses
  cryptography; both assume an intact probe.
- **Software telemetry.** Rahman and Tajdari ([arXiv:2606.19262](https://arxiv.org/abs/2606.19262))
  report 98.2% training detection from NVML telemetry across nine GPU models, and 43–87% against the
  hardest disguised workloads. NVML is software-reported, so in an adversarial setting it needs an
  attested measurement path.
- **Interconnect limits.** These come from RAND's Fixed Set and from Scher and Thiergart
  ([arXiv:2506.15867](https://arxiv.org/abs/2506.15867)): bandwidth enough for inference tokens but
  not for training gradients. A MIRI/SPAR prototype ([post, July 2026](https://techgov.intelligence.org/blog/de-risking-interconnect-limits-for-ai-verification))
  "withstands basic subversion attempts, including ... DiLoCo". In it the prover attests the
  exported metrics, either on trust or with a TPM or TEE, and "the attestation must cover two core
  claims": every inter-node link is monitored, and the metrics are untampered.
- **Inference-only retrofits and chips.** Plan A's retrofit is covered in 2.8. The Working Group on
  AI Pause Feasibility's report on a hardwired pause (October 2026) proposes inference-only chips.
  We read only a [news summary](https://news.berkeley.edu/2026/10/09/a-global-hardwired-pause-of-frontier-ai-training-is-feasible-says-new-report/),
  not the report.

### 2.5 Training verification

- **Proof-of-Learning** (Jia et al., S&P 2021, [arXiv:2103.05633](https://arxiv.org/abs/2103.05633))
  is a heuristic, not cryptography. Zhang et al. ([arXiv:2108.09454](https://arxiv.org/abs/2108.09454))
  and Fang et al. ([arXiv:2208.03567](https://arxiv.org/abs/2208.03567)) spoof it cheaply. Fang et
  al., several of whom are original authors, conclude that a provably robust version needs open
  results in learning theory.
- **Proof-of-Training-Data** (Choi, Shavit, Duvenaud, [arXiv:2307.00682](https://arxiv.org/abs/2307.00682))
  uses seed pre-commitment and statistical membership tests.
- **Peigné, Nguyen, Wang** ([arXiv:2606.05433](https://arxiv.org/abs/2606.05433); v3, 2026-10-21,
  retitled "Proposals and challenges for zero-knowledge verification of frontier AI training")
  combine a pre-committed specification, live Merkle commitments, genesis proofs, beacon-selected
  step proofs with bit-exact BF16/FP32 precompiles on a zkVM (RISC Zero as reference), and policy
  claims checked as invariants on proved steps. The backward pass reuse "is a design this paper
  specifies but does not yet demonstrate". They estimate 2–10% overhead at 405B scale. Their
  related work describes earlier zero-knowledge proofs of training steps: VeriLoRA (LoRA
  fine-tuning, one mini-batch, up to OPT-13B), Kaizen (recursively composed gradient-descent
  iterations) and zkDL (CNN training). We read these only through that paper.

### 2.6 Inference verification and model identity

- **Zero-knowledge proofs of inference.** zkLLM ([arXiv:2404.16109](https://arxiv.org/abs/2404.16109)),
  EZKL (Halo2), DeepProve (sumcheck and GKR), zkPyTorch ([ePrint 2025/535](https://eprint.iacr.org/2025/535));
  the costs each project reports are in [`survey-computation.md`](notes/survey-computation.md) §2.
- **FlashProve** (Anthropic Frontier Red Team, [blog, 2026-11-02](https://www.anthropic.com/research/provable-inference),
  [repository](https://github.com/anthropics/FlashProve), "A research artifact: not maintained").
  It proves that a committed integer model, under greedy decoding, produced the output tokens. Its
  Lean theorems bound soundness by about q/2^124 + 2^-101 in the random-oracle model, for the Lean
  verifier and exact match. The C++ verifier and the CUDA prover are "tested against it, not
  themselves proved". Its limits page reports that "of the 96 honest replies scored from each of two
  stock engines none would pass exact match", and that "the provider chooses the model".
- **SASH** (Singapore AI Safety Hub, [blog](https://www.aisafety.sg/blog/zkp-intro),
  [prover](https://github.com/sg-ai-safety-hub/zk-inference-prover)) has a Circle-STARK prover for
  Llama 3.1 8B, about 50–1,000 times the inference cost by its own measurement. With FLI it
  prototyped an FPGA [network certifier](https://www.aisafety.sg/research/network-certifiers-for-inference-verification)
  that fingerprints a cluster's traffic.
- **Recomputation and fingerprints.** TOPLOC ([arXiv:2501.16007](https://arxiv.org/abs/2501.16007))
  and DiFR ([arXiv:2511.20621](https://arxiv.org/abs/2511.20621)) compare a provider's outputs or
  activations with a trusted re-execution, within thresholds. TOPLOC says it is "not capable of
  detecting speculative decoding"; DiFR lists speculative decoding as not evaluated.
- **Tolerance is a channel.** Zamir ([arXiv:2602.15756](https://arxiv.org/abs/2602.15756)) shows that
  layerwise approximate checks admit functionally equivalent networks whose output can be steered
  "arbitrarily (within a prescribed bounded range)" by errors of the permitted size. Separately, the
  Hush-Up attack ([arXiv:2611.01097](https://arxiv.org/abs/2611.01097)) has a malicious worker in
  distributed inference stay inside an empirical bound on benign hardware error while forcing the
  output to end.
- **Commitments do not bind effort or provenance.** Hollow-LLM (S&P 2026,
  [arXiv:2607.28884](https://arxiv.org/abs/2607.28884)) builds weights that keep the declared shape
  while computation collapses. A proof against a commitment says neither that the model was the one
  evaluated nor that it has its declared size. Undetectable backdoors (Goldwasser et al.,
  [arXiv:2204.06974](https://arxiv.org/abs/2204.06974)) mean a commitment says which weights ran, not
  that they are benign.

### 2.7 Logging, sampling and completeness

- Certificate Transparency's Merkle logs ([RFC 9162](https://www.rfc-editor.org/rfc/rfc9162)) prove
  append-only consistency. Because a log can show different views to different clients, the RFC
  says "it is necessary to treat each log as a trusted third party", and leaves gossip, which would
  catch split views, undefined. No log covers events that never reach it.
- Agent-logging systems from 2026 add hash chains, Merkle batching and witness cosigning: Tracekit
  ([arXiv:2609.35659](https://arxiv.org/abs/2609.35659)) and Agent Flight Recorder
  ([arXiv:2609.01931](https://arxiv.org/abs/2609.01931)). Both state the limit: "a signer can sign
  only what reaches it" (Tracekit); the recorder "guarantees integrity of recorded events, not that
  all events reach the recorder" (Agent Flight Recorder).
- Audit sampling with `1-(1-f)^k` detection (Peigné et al., SASH, Plan A) assumes the sample is
  unpredictable to the prover before it commits (VRFs, [RFC 9381](https://www.rfc-editor.org/rfc/rfc9381);
  public beacons such as drand) and that the population is complete.

### 2.8 Integrated programmes and treaty proposals

- **AI 2040, Plan A** ([verification plan](https://ai-2040.com/supplements/verification-plan)). Two
  problems: "verifying that known compute is compliant" and "verifying that unknown compute is
  inconsequential". Datacenters above 10K H100e get an inference-only retrofit: most backend
  networking removed, passive taps on the front-end network copying I/O to a recomputation server,
  workloads in reproducible packets, random recomputation, physical security, side-channel bounds
  and memory wiping. The plan mostly uses sampling statistics, with zero-knowledge proofs listed as
  "currently somewhat speculative". It does "not verify that spare compute isn't used for unapproved
  workloads". Instead it ensures that "the only persisting results ... are verified inference
  outputs". Recomputation-server integrity and SL5 security are assumed.
- **Plan S** is the appendix chapter "Plan S — Shutdown" of the [AI 2040 scenario](https://ai-2040.com/AI-2040.pdf)
  (pp. 86–89): a global halt on frontier training and algorithmic research, with "the vast majority
  of existing AI chips ... tracked, monitored, and verified to not be doing any large training
  runs", and existing datacenters kept for inference. It has no verification supplement of its own.
  For treaty detail it points to MIRI's draft agreement.
- **Amodo Design** ([programme](https://amododesign.com/ai-verification/)) tracks Plan A's build
  status in a [SitRep](https://amododesign.com/ai-verification/plan-a-sitrep/) that grades each
  sub-measure as active, not started or not on track. Recomputation-server security, tap installation
  assurance, integrity of verification reporting, physical audits and side-channel mitigation are
  graded "not on track". On 2026-10-28 Amodo and the Dutch government ran a recomputation experiment
  on government compute ([write-up](https://amododesign.com/dutch-government-ai-verification-experiment/)).
  The rule was "this cluster may only serve Qwen 2.5 7B", and a substituted 1.5B model matched only
  58% of tokens and was flagged. The authors call it an "early step": packets went through a
  prover-controlled switch. Amodo's technical notes also cover a passive optical tap (they find
  health-check timing alone carries about 8 KB of covert data per day, so the tap "will need to be
  'active'"), timed memory-accounting challenges and memory wipes.
- **Lucid Computing** ([site](https://lucidcomputing.ai/), [code](https://github.com/Lucid-Computing))
  publishes, besides the location specification above:
  - Akashi, a "working prototype" that signs and Merkle-logs every reply and audits beacon-selected
    or challenged replies with FlashProve proofs;
  - AIAB, an audit appliance in an SEV-SNP confidential VM on a third-party host ("DRAFT v0.5"),
    which runs a jointly signed audit plan over signed logs and returns a small signed report;
  - a planned 18-month red-teamed retrofit of two 8×H100 servers at a European research institute
    ([post](https://lucidcomputing.substack.com/p/building-an-adversarial-testbed-for)). Its stack
    has an FPGA DC-SCM that "signs power telemetry", CPU and GPU TEEs, a traffic shaper and an
    "Assurance Node" that checks a signed job manifest. Results are to be published "either way,
    negative findings included".

  Lucid's own documents state the limits. AIAB "does not establish datacenter-wide coverage,
  absence of prohibited activity, or the fraction of compute spent on AI research". In Akashi, a
  colluding gateway and provider "can serve and log consistently and suppress audits".
- **MIRI Technical Governance Team.** Scher and Thiergart survey verification mechanisms
  ([arXiv:2506.15867](https://arxiv.org/abs/2506.15867)) and argue that physical access "can often
  substitute" for technology that does not exist yet. The draft treaty
  ([arXiv:2511.10783](https://arxiv.org/abs/2511.10783)) bans training above 10^24 FLOP, consolidates
  clusters above 16 H100-equivalents into declared facilities, and requires continuous on-site
  chip-use verification (Art. VII), with power-off as the fallback. 2026 work includes bit-exact
  inference ([arXiv:2606.00279](https://arxiv.org/abs/2606.00279)) and fingerprinting all cluster I/O
  ([arXiv:2606.10724](https://arxiv.org/abs/2606.10724)).
- **RAND, "Six Layers of Verification"** (Baker et al., [arXiv:2507.15916](https://arxiv.org/abs/2507.15916)):
  on-chip features, off-chip network taps, analog sensors, whistleblowers, interviews and national
  intelligence, used redundantly. Many of these "have yet to be built or stress-tested". Wasil et al.
  ([arXiv:2408.16074](https://arxiv.org/abs/2408.16074)) catalogue ten methods with evasion
  techniques. Ansari's feasibility taxonomy ([arXiv:2604.04712](https://arxiv.org/abs/2604.04712))
  finds that "the mechanisms most needed for treaty verification ... are also the least mature".

### 2.9 Who trusts what

| Mechanism | Answers | Root of trust | What is cryptographic | Assumed | Status (sources' words) |
|---|---|---|---|---|---|
| Offline licensing, Fixed Set (RAND; Petrie) | how much; cluster size | licence issuer, on-chip firmware | licence signatures, counters | no physical tampering | proposal |
| FlexHEG | arbitrary updatable guarantees | guarantee processor, enclosure | attestation, signed rulesets | tamper-proof enclosure | proposal, early prototype |
| Delay-based location (IAPS; Sovereignty Certificates) | where | device key, landmarks | challenge signatures, receipts | key not extractable, honest anchors | prototype reported; draft spec |
| NVIDIA CC + NRAS | genuine GPU, firmware, mode | NVIDIA keys and reference values | attestation, AES-GCM links | physical attacks out of scope | shipping |
| Power or telemetry classifiers | what workload | verifier's probe, or NVML | none | probe intact; honest telemetry | lab measurements |
| Plan A retrofit (Amodo prototypes) | inference only; declared model | taps, recomputation server | little; optional ZK | server integrity, physical security | plan; demos |
| zkML, FlashProve, SASH | which model produced this output | proof system, commitment provenance | proofs (ROM, hash assumptions) | the committed model is the right one; coverage | prototypes |
| Merkle logs, agent recorders | integrity of logged events | log plus witnesses | signatures, Merkle proofs | completeness of what reaches the log | built |
| Treaty texts (MIRI; RAND layers) | compliance overall | inspectors, technical body | mostly unspecified | access, political will | drafts, frameworks |

Two gaps run through this table ([`survey-lucid-plans-treaty.md`](notes/survey-lucid-plans-treaty.md) §5).
First, every built prototype in the integrated programmes (Lucid's, Amodo's, Plan A's) either
trusts the prover's network or proxy or rests on one vendor's TEE, and the authors say so. Second,
none of the mechanisms demonstrates completeness, meaning that no other workload ran.

---

## 3. Where our research bears on this

Our directions, with their state as their own repositories describe it on 2026-11-30. "Proved"
means a Lean theorem whose statement we paraphrase. "Tested" and "measured" mean what they say.

| Direction | Repository | State |
|---|---|---|
| Zero-knowledge proofs of real cryptography | [dsig-v2](https://github.com/emberian/dsig-v2) `crates/dsig-realcrypto`, `lean/Dsig/Emit/` | Descriptors emitted from Lean for SHA-256 (one compression), P-256 ECDSA, ML-DSA-65 (decoded inputs) and AES-128-GCM, each with a soundness theorem that starts from `Sat` of the pinned descriptor. "Verifier accepts ⇒ `Sat`" is proved only for the non-hiding verifier without deferred columns (`piop_sound`). There is no composed zero-knowledge theorem for any shipped protocol. |
| A semantic zkVM and a WebAuthn verifier | [panzk](https://github.com/emberian/panzk) | A verified compiler from Pancake to dsig descriptors (`pan_sound_strong`). An XOR-AND SHA-256 circuit (`sha256_xorand_sound`; its sumchecks are not yet proved). A passkey verifier that is "sound … not zero-knowledge": 3.89 MB and 24.8 s on a 32-core box, of which P-256 is 18.9 s. The end-to-end chain to HOL4 semantics "does not compose" yet. |
| Certificate checking of logics | dsig-v2 `lean/Dsig/Horn/`, `docs/dsigc.md` | Descriptors with `Sat`-to-specification theorems for Datalog derivations, stratified negation, allow/deny policies, Farkas infeasibility, CFG membership, least-fixpoint CTL, ν-CTL invariants (EG, AG) and e-graph equivalence. DFA routing (`compileDfaRoutingDescriptor_sound_and_complete`) keeps the symbols public; panzk's deferral of them to committed bits is tested. |
| Dark computation | [hfhss](https://github.com/emberian/hfhss) | Every ternary matrix product of a 27B model run under encryption to three custodians (all parties in one process, the rest of the model in the clear): 32.8 s per token against 69.7 ms stock. A three-process MPC secure with abort against one malicious custodian, on layer 0 of that model: 48 tokens in 16.2 s semi-honest and 56.2 s with verified gates. Dark-PoUW proves *settlement* soundness (a wrong integer matrix product passes at most a 1/M61^3 fraction of probes), not that useful work was done. LPN-masked delegation keeps a miner honest under decisional LPN. Private LoRA (BGV) has no integrity. No simulation proof composes these. |
| Dark coordination | dsig-v2 `crates/dsig-dark-coord` | A three-custodian sealed batch auction and dispatch, with a Lean clearing specification (`compileClearingR1cs_sound`). The collaborative prover's privacy against an active custodian is open. |
| Verified silicon | hfhss `rtl/`, `paper2/` | A modular-reduction unit, processing element and tile, cosimulated against reference arithmetic (110,661 vectors) with structural checks. A hand-transcribed Lean model; "no mechanical RTL-to-Lean … equivalence"; no timing or area results. |
| A hardware security enclave and a proof-verifier chip | [qsag-chip](https://github.com/emberian/qsag-chip) `hardware/ass2`, `hardware/asic`, `history/dregg180-latch-prototype` | A 5 V GF180 enclave (ASS2-0P5) with a key derived on chip from a ring-oscillator PUF, secrets held only in asynchronous-clear latches, a tamper pin that wipes them, and hash-based one-time signing. An earlier prototype (Dregg-180, now archived) also had a distance-bounding responder (its keying only specified), an NFC presence token, glitch canaries and a clock-monitor area proxy. A WHIR proof-verifier ASIC (QSAG-NI). All of it is simulation, SPICE and formal checks: nothing has been fabricated. |
| A verified in-path recorder | [degg-research](https://github.com/emberian/degg-research) `experiments/chokepoint-step` | A device step function in Lean that persists a hashed leaf before it forwards anything, with rollback-resistant state continuity (`commit_before_forward`, `non_omission`), concretised over BLAKE3 and exported as a C symbol. |
| Accounting checks for a physical envelope | [obend](https://github.com/emberian/obend) `lean/Obend/ClusterGov/PhysicalEnvelope.lean` | Lean checks for a round-trip-time budget fixed by the verifier, sealed-memory spot openings, and an energy residual that bounds uncredited operations, each with its soundness lemma. These are small arithmetic and Merkle statements whose physical premises are hypotheses. |
| Exact recomputation and model identity | [zkml-research](https://github.com/emberian/zkml-research) `docs/EXACT-RECOMPUTE.md`, `research/model_identity_receipt_2026_11_06/`; [minidregg](https://github.com/emberian/minidregg) `Selvage/` | An exact-integer derivative of gpt-oss-20b recomputed bit for bit on four kinds of hardware, with a commit-then-audit protocol run live and a Lean bound on it. A receipt that binds a signed evaluation to the published weights of a 400B-parameter model. A proof of a full forward pass of a 0.8B model. A Lean bound for beacon-sampled audits. |
| A governance device and GPU attestation | [dregg](https://github.com/emberian/dregg) `tee-verify/`, `sel4/`; degg-research `experiments/chokepoint-step/capdl`; [veil-pilot](https://github.com/emberian/veil-pilot); obend `lean/Obend/OS/SmmuDmaConfinement.lean` | An offline verifier for NVIDIA GPU attestation (SPDM reports, signed reference values, OCSP), run against live GPUs. The in-path recorder above booted as a seL4 Microkit component in QEMU, with a Lean check of the boot image's capabilities. A Lean model of IOMMU confinement of device DMA. |
| Receipts for API calls and agent sessions | dregg `calltree/`, `metatheory/Dregg2/Stream/`; degg-research `experiments/inclusion-availability` | A certified tree of HTTPS calls recorded through MPC-TLS against real servers, checked by a Lean executable. Window-by-window policy certificates over live agent logs. Merkle mountain range consistency proofs that turn a fork into transferable evidence. |
| Lean metatheory | panzk `lean/PanZk/HolMeta` | An OpenTheory article checker for HOL4 exports (`checkText_derivable`) with soundness against a model of the recorded definitions. |

§3.3, §3.5, §3.7 and §3.9–3.13 say what the later rows contribute and at what strength. We have no
workload-classification measurements.

The mapping below follows the questions of §1. Each entry gives the component of others' work it
touches, a concrete construction, what is missing to make it real, and a verdict.

### 3.1 Envelopes over signed telemetry (how much, what workload)

*Touches:* Lucid's testbed plan, where an FPGA DC-SCM "signs power telemetry" and an Assurance
Node checks a job manifest against it. FlexHEG's guarantee processor. RAND's licensed compute
budgets. The MIRI/SPAR interconnect limiter, whose prover attests its exported metrics.

*Construction:* a proof that a stream of meter-signed records satisfied a declared predicate. The
target is that the verifier learns the meter's key, the epoch and the predicate and nothing about
the records. §4 builds the soundness half of the smallest version (it does not hide the records): one ES256-signed batch, a predicate compiled from Lean to an
automaton, and the SHA-256, ECDSA and automaton checks on one committed table.

*Gap:*
- **Hiding.** dsig-v2's spine now has a zero-knowledge mode (`crates/dsig-spine/src/zk.rs`,
  `cfb6864`). Its Lean simulator (`Dsig.Crypto.ZkSpine.spine_simulator`) gives honest-verifier zero
  knowledge with ideal commitments, under hypotheses that file lists, and without modelling Fiat–Shamir.
  panzk's XOR-AND SHA-256 has a hiding coprocessor. The P-256 and automaton coprocessors do not yet,
  and the demonstration uses the plain spine. So today's proof must be assumed to reveal the records,
  and until that changes, sending the signed batch itself is cheaper and reveals the same.
- **Upstream soundness links** (§4.3). "Verifier accepts ⇒ `Sat`" for descriptors with deferred
  columns, the opening's soundness, Fiat–Shamir, and a proof of the wiring.
- **Aggregation.** One proof per quarter instead of one per batch. A cumulative budget ("at most
  N joules of training-like intervals") needs arithmetic over all batches, not an automaton. The
  pattern exists in dsig-v2 for a different quantity: `crates/dsig-agg/src/guardrail_envelope.rs`
  (`dabe4f9`) proves per turn, over committed private state, that `spend_total + cost ≤ spend_cap`
  (`guardrailTurn_sound`, `lean/Dsig/Emit/GuardrailTurnSound.lean`, `cfb1cab`). A per-epoch nullifier
  makes a second use of one state reveal its secret, so forks and rollbacks are caught. Applying it
  to metered energy means replacing agent spend with the meter's batches; that is not built.
- **Signature schemes.** Only P-256 (and ML-DSA-65) circuits exist. A meter or attestation report
  signed with another curve needs another descriptor.

*Verdict:* this addresses one problem: what an inspector must be shown. The proof itself does
nothing about the two assumptions every telemetry scheme rests on (§1): that the meter's key cannot
be extracted, and that the meter measures honestly. Our silicon work bears on the first (§3.9); the
second is open. Its value is conditional on hiding landing, and on treaty
partners wanting raw telemetry withheld, which the sources do not establish. Plan A's verification
plan says of its privacy criterion, "We aren't overly worried about this", because it recommends
more transparency anyway. We built it because every piece it needs already existed in our
repositories, not because the surveyed programmes ask for it.

### 3.2 Evaluating a declared rule exactly, over committed data (what workload, who and how)

*Touches:* Lucid's AIAB (a jointly signed audit plan run by a TEE-hosted appliance over signed
logs) and the Assurance Node's formal policy. The workload classifiers of 2.4. Peigné et al.'s
"policy claims as running invariants on every proved step".

*Construction:* our Datalog, policy, DFA, CFG and ν-CTL descriptors give a proof that a
*declared, deterministic* rule was evaluated correctly on committed data. Examples: "no record in
this committed log matches pattern P", "this request was admitted by allow rule r and no deny rule",
"the declared job state machine never entered state *train* (an AG invariant)". This is a second,
independent assurance beside a TEE that runs the same rule. It does not trust the enclave, its
host or its vendor; it does trust our Rust verifier, which is not proved (§3.6).

*Gap:* the data must be committed by something trusted to be complete. The rule must be exact
(a threshold, an automaton, a Datalog program), not a learned classifier. dsig-v2's own audit lists
the NFA absence descriptor as vacuous because its word is unbound (an open P0). The demonstration's
automaton descriptor is an instance of the bound form.

*Verdict:* it helps with "was the agreed rule applied to the agreed data", and not with "is the
rule a good classifier". An ML classifier such as a power-trace model is out of scope unless it is
reduced to an exact circuit. Its accuracy would still be an empirical question. Completeness of the
committed data is untouched.

### 3.3 Exactness instead of tolerance in recomputation (which model)

*Touches:* Plan A's recomputation server, the DiFR experiments, TOPLOC, and MIRI's bit-exact
inference paper. Zamir's result that tolerance is a steering channel. Hollow-LLM's point that a
commitment does not say which model was evaluated.

*What we have:*
- **An exact-integer model, recomputed bit for bit** (zkml-research `docs/EXACT-RECOMPUTE.md`,
  `14afd8ee`; `research/exact_recompute_2026_11_06/`). The audited model, "gptoss-int v0", is built
  from gpt-oss-20b's own MXFP4 integers: every matrix product is an exact integer sum and the
  nonlinearities are pinned tables. Its layer-0 digests are identical on arm64 and x86 CPUs, an
  NVIDIA T4's integer units and a TPU v5e's matrix unit; the float32 runs on the same devices
  diverge. Over all 24 layers (CPU only), its argmax equals a float64 run's at 301 of 302 positions,
  with a largest logit difference of 2.20.
- **Tolerance steers; exactness refuses.** With the tolerance set to that measured 2.20, an abstracted
  logit-tolerance checker accepts every steered transcript, and exact recompute refuses each one. In
  one example, steering function words makes the model add "hydrazine" to an answer about mixing
  bleach and ammonia. This is Zamir's result on real weights.
- **A live audit with a proved bound.** A commit-then-audit run on a build box drew audits from
  drand, with the rate set so that every position fired: nine transcripts, three accepted and six
  alarmed, each recompute a full prefill of about four minutes. It did not exercise a sparse audit
  rate. minidregg's `exact_bound` (`Selvage/AuditExact.lean`, `f4c976135`) bounds the
  expected corrupt rounds before the first alarm by `1/q + n·δ_bind`. It takes as a hypothesis that
  an opened call reports the specification's argmax, and the doc says that leg "is evidence, not
  proof". The generic form is `sequential_bound` (`Selvage/AuditSampling.lean`): against an adaptive
  prover that does not read the current round's beacon, it holds at every finite horizon, and the
  infinite-horizon limit "is not formalized". It bounds detection, not cost.
- **Model identity for published weights** (zkml-research
  `research/model_identity_receipt_2026_11_06/`, `a3d4c8a0`). A full 232 GB stream of a 4-bit Llama
  4 Maverick checkpoint matches its published file hashes and reproduces FlashProve's published
  weight sums byte for byte, signed by the machine that ran the stream. An evaluation signed with a
  demonstration key is bound to them; the model was not evaluated here. The receipt refuses FlashProve's own accepted proof under another
  model id, and Meta's bf16 scores presented for the 4-bit commitment. The step from the files to
  FlashProve's commitment id is still only published, not recomputed. For private weights the
  binding "degrades to the provider's signature".
- **Accumulator exactness on an H100** (zkml-research `06479849`, one paid session). A 0/1
  count-and-parity probe of FP8 (e4m3) products through cuBLASLt was exact at every sampled K up to
  2^20 with fast accumulation off. With it on, the first sampled failure was K = 65,536, in one of
  the two algorithms tried.
- **Probabilistic checks of integer products.** hfhss's settlement check: a wrong product passes at
  most a 1/M61^3 fraction of probe tuples (`settle_integer_gemm_sound`). A recomputation server could
  use it on sampled layers at a fraction of the recompute cost (speculation).

obend's exact-collective lemmas (`ozaki_tree_schedule_invariant`, `ozakiSliceSum_perm`) state that
integer sums do not depend on reduction order. They add nothing beyond using integer arithmetic.

*Gap:* the audited model is an integer derivative, "not the float gpt-oss". The T4 and TPU runs
cover layer 0 only. No bf16 GPU serving stack has been run, and TOPLOC and DiFR were abstracted, not
run. FlashProve's limits page reports that no honest stock-engine reply passed its exact match, so
operators would have to serve the integer model.

*Verdict:* the strongest item we have for "which model". Exact recompute of a pinned integer model
matches across CPUs for the full model and on a T4 and a TPU for layer 0. An abstracted tolerance
checker accepts steered transcripts that exact recompute refuses, which is the channel tolerance
leaves open; TOPLOC and DiFR themselves were not run. It does not address the recomputation
server's own integrity, which Amodo grades "not on track" (§3.7 bears on that).

### 3.4 Multi-party custody of what no single party may see (inspection, evaluation)

*Touches:* Plan A's recomputation server, which, in Amodo's SitRep, "needs to sit within the
prover's data centre, possibly under their physical control" and must be trusted by both sides. Evaluations on secret weights. Plan A Phase 2's mutual compute
declarations.

*Construction (speculation):*
- Run an agreed computation under MPC across custodians nominated by each party and a neutral one.
  Examples are an evaluation suite on secret weights, or a sampled recomputation. hfhss's
  three-process MPC is secure with abort against one malicious custodian and has run layer 0 of a
  27B-parameter ternary model.
- For declarations: each party commits to its compute inventory, and the custodians jointly prove
  aggregate statements ("the declared totals sum to the registry's count", "no party exceeds its
  cap") without revealing the per-site figures. dsig-dark-coord's sealed clearing is the nearest
  pattern we have.

*Gap:*
- **Cost.** Dark-PoUW measured 32.8 s per token on a consumer GPU against 69.7 ms in the clear,
  and verified gates cost 3.5× the semi-honest run.
- **Composition.** No simulation proof composes the per-check bounds over a run.
- **Abort.** Security with abort lets a malicious custodian stall the computation, and a stalled
  inspection has to count as a failed one (fail-closed).
- **Inputs.** The inputs still have to be the real ones: weights bound to a registry commitment,
  telemetry from honest meters.

*Verdict:* relevant only for small, high-sensitivity computations where neither side will hand
data to the other or to a single box, and not for bulk verification. It is a research direction,
not a component anyone could deploy now.

### 3.5 Checking attestation evidence, in the clear and in zero knowledge (where, on what)

*Touches:* NVIDIA CC with NRAS, the CPU TEE quotes inside Sovereignty Certificates, Attestable
Audits, and the GPU-TEE leg of Lucid's Assurance Node.

*What we have:* dregg's `tee-verify` (`src/nvidia.rs`, `src/nvidia_rim.rs` at `d200f0225`,
`src/nvidia_ocsp.rs`) checks NVIDIA GPU attestation offline, without NRAS. It parses an SPDM 1.1
measurement report, checks the certificate chain to a pinned NVIDIA device-identity root, the P-384
report signature and the nonce, and compares every measurement with reference values taken from
NVIDIA's signed driver and VBIOS manifests. It checks revocation by OCSP for all three chains. The
same crate has TDX, SEV-SNP and Nitro verifiers. Its tests use NVIDIA's public GH100 sample and one
sanitised live capture. Two findings are recorded in degg-research
`research/governance-foundations-critique.md`:
- NVIDIA's public sample "cannot pass the composed check at any single instant", because the driver
  manifest's signer expired while NVIDIA's service still serves it.
- In one live run, a confidential-inference service served 61 single-GPU instances, all Blackwell,
  whose reference values the verifier does not yet support, so it would refuse every one. Each chained
  to NVIDIA's root and its report signature verified. On the 5 instances whose key discovery
  returned, the GPU's SPDM nonce was the hash of the fresh nonce and the session's encryption key,
  which is the TDX quote's report data; all 61 nonces were distinct.

*Construction (speculation):* where a quote or report is signed with P-256 ECDSA, our circuit can
prove "a quote with measurement M, signed under a certificate chain to root R, exists". That hides
which machine produced it and the quote's other fields.

*Gap:* the verifier is Rust, not a circuit, and NVIDIA's reports are signed with P-384, for which we
have no descriptor. Blackwell measurements are unsupported. A shared nonce does not stop the relay
TEE.fail describes: a host can pass the same nonce to a GPU on another machine. Most importantly,
the published breaks (TEE.fail, WireTap, Battering RAM) forge *valid* quotes, and a check of a valid
quote, in the clear or in zero knowledge, inherits every weakness of the root of trust.

*Verdict:* the verifier removes NRAS from the trusted path but still trusts NVIDIA's roots and
reference values. The zero-knowledge version would add privacy, not assurance. Neither helps
against the owner with physical custody, which is the governance threat model; §3.9 is our work on
that side.

### 3.6 Proof systems whose executed verifier is the proved one

*Touches:* FlashProve's Lean theorems, which cover the Lean verifier while users run an unproved
C++ one. The same gap appears wherever a soundness theorem is about a model of the verifier.

*What we have:* a discipline, not a solution. In dsig-v2 and panzk the Rust verifier interprets
descriptors emitted from Lean and loaded under a pin. The relation the theorem speaks about is
therefore byte-identical to the one checked; §4's descriptor is loaded that way. The interpreter
itself is not yet proved: "verifier accepts ⇒ `Sat`" is open for most of our descriptors.

*Verdict:* worth stating as a design rule for anyone building governance proofs. It does not
close the gap for us either.

### 3.7 Verified devices in the measurement path (long horizon)

*Touches:* FlexHEG's call for an open, auditable guarantee processor. Lucid's FPGA DC-SCM. SASH's
FPGA network certifier. Amodo and FLI, who are "working on formally verified and open-source network
certifiers".

*What we have:*
- **A recorder's logic, proved.** degg-research `experiments/chokepoint-step` models an in-path
  device as a pure step function over any hash. `commit_before_forward` (`CommitStep.lean`): every
  forwarded item is immediately preceded in the output stream by the persist of a leaf carrying its
  id and digest. `overflow_refuses` and `rollback_halts` cover a full log and a rolled-back counter.
  `AriadneStep.lean` (`248f1cf`) adds state continuity after Strackx and Piessens: `non_omission`
  holds against an adversary who holds every package the device wrote, crashes it anywhere and
  advances its counter. Two weakened variants are shown to omit, by `decide`. `CommitBytes.lean`
  runs the same device on bytes over BLAKE3 and exports it as a C symbol. This is the "meter that
  logs only what passed through it, and cannot be rolled back" half of a monitor.
  veil-pilot's `refines` (`AriadneRefines.lean`, `10fb360`) proves the device a forward simulation of
  a Veil model, for every hash, and shows that the one-increment variant does not refine.
- **The recorder as a seL4 component.** dregg `sel4/chokepoint.system` runs the step function as a
  Microkit protection domain beside a persist domain. Its committed QEMU boot log
  (`sel4/chokepoint-boot-evidence.log`, `228c6a447`) shows four forwards, each after a persist
  acknowledgement, and two refusals. degg-research's `chokepoint_caps` (`experiments/chokepoint-step/capdl`,
  `b98c704`) checks, against the CapDL output of the real image, that only the commit domain maps
  the network device or holds its interrupt, and that only the persist domain writes the log; a
  mutated image fails. It found that Microkit 2.2.0 lets the persist domain wait on the network
  interrupt. Its stated limits: "DMA-capable devices are not modelled", "physical bypass paths are
  not covered", and the Microkit tool and initialiser are trusted. Forwarding in the image is a serial
  line, and the log is in RAM. Nothing has run on real hardware.
- **DMA confinement, as a model.** obend's `dma_burst_preserves_private_pd_frames`
  (`lean/Obend/OS/SmmuDmaConfinement.lean`): under a validated stage-2 IOMMU configuration, any burst
  of device DMA leaves protected frames unchanged, and its reads do not depend on private memory.
  The four-level table walk is proved equal to the specification. It assumes every bus master's
  DMA passes the IOMMU under its true stream id, which rules out peer-to-peer paths such as NVLink.
  It is written for obend's own four-domain layout and is not joined to the device above.
- **An enclave to hold a monitor's key** (qsag-chip ASS2-0P5; §3.9 for its key protection). Its
  firmware is in a mask ROM, its instruction set has a Lean model with a timing-noninterference
  theorem, and a lockstep simulation checks the RTL against the Rust model (§3.9).
- **An independent proof checker in silicon.** qsag-chip's QSAG-NI verifies 258 KB WHIR proofs on
  its own from a command port, in 3.93–3.97 million cycles. It is placed and timed with foundry SRAM
  macros on IHP SG13G2 (92.83 MHz typical) and Sky130, and it rejects all 588 single-bit proof
  mutations in simulation (`hardware/asic`). A device like this could check proofs on site without
  a general-purpose host. It verifies our WHIR format, not the dsig spine's binary-field proofs.
- **Arithmetic datapath.** hfhss's `rtl/` (a modular reducer and a processing element for proof and
  FHE workloads), checked by cosimulation and structural assertions against a hand-transcribed Lean
  model. qsag-chip's `lean/SiliconEquiv.lean` proves its adders and multipliers equal to field
  arithmetic.

*Gap:* no RTL-to-Lean equivalence for any control logic; the recorder runs only in QEMU; the DMA
model is not joined to it; nothing is fabricated; no sensor front end (power shunt, optical tap)
exists in any of these. The recorder is not a line-rate tap: its design note says it "is not a
400 Gb/s packet tap".

*Verdict:* the pieces of a verified monitor exist separately: a proved step function, a QEMU boot
of it on seL4 with a checked capability layout, a DMA-confinement model, an enclave for its key and
a proof checker, the last two pre-silicon. Nobody has put them in one device. Plan A's
tap-installation and recomputation-server items, and the MIRI/SPAR requirement that "every
inter-node link is monitored", need a device in that role; these pieces are not yet that device. It would still need a sensor
whose readings track the activity (§1, assumption 2).

### 3.8 Releasing a key on evidence of violation (witness encryption)

A probe in this repository ([`notes/probe-witness-encryption.md`](notes/probe-witness-encryption.md))
tested Praxis witness encryption ([ePrint 2026/2971](https://eprint.iacr.org/2026/2971)) on our
relations. The idea is a custodian-free escrow: an inspection key encrypted so that anyone holding
evidence of a violation can decrypt it. The probe measured one SHA-256 preimage statement, encrypted
directly to its Boolean quadratic system with no trusted setup: 0.56 GiB of ciphertext and about
53 CPU-minutes to decrypt. Its estimate is that a P-256 signature check is far past the scheme's
size ceiling. The Groth16 route that would fit it reintroduces a trusted setup holder who can
decrypt everything.

The statement "a leaf under a meter-signed SHA-256 Merkle root is a batch outside the envelope" fits
at small depth, at about 7–8 GiB. The probe's verdict is "needs X": a treaty party that wants such
a commitment device, a meter that signs Merkle roots, and acceptance of a non-post-quantum
generic-group assumption. Its own observation is that the use is thin, since whoever holds the
violating batch can usually just show it to the inspector.

The escrow is also built as a library: hfhss `crates/witness-enc` (`src/escrow.rs`, `02a23d4`)
encrypts a fresh per-epoch key to exactly that statement, over this repository's batch format, meter
id and epoch. It is tested at toy parameters; its note says real-parameter measurements are pending.
The meter's signature is checked by whoever encrypts, outside the statement.

**Speculation.** The direction that is not thin is the reverse one: encrypt the operator's
*next-epoch* operating key to a witness that the epoch *complied* (every leaf under the signed root is
inside the envelope). The operator unlocks its own lease locally, and no telemetry leaves the site.
That needs a statement over all leaves rather than one, which no Praxis encoding of ours covers yet.

### 3.9 Key protection and tamper response (the device-key assumption)

*Touches:* the first assumption of §1, a per-device secret the owner cannot extract. CNAS and RAND
name tamper resistance as the main technical challenge. FlexHEG's secure enclosure wipes secrets
on tamper. O'Gara et al. ask for keys generated on the device.

*What we have* (qsag-chip, `hardware/ass2`, a 5 V GF180 enclave sized for a shared-wafer shuttle slot, 1.9 × 2.5 mm):
- **A key generated on the die.** The 256-bit `k_root` is derived with TurboSHAKE256 from four
  BCH(63,36,5)-corrected blocks of a ring-oscillator PUF, and may be written only in the blank
  lifecycle states (`firmware/lifecycle.s`, `c46c133`). Every secret (PUF blocks, `k_root`, derived
  keys, one-time signature chains) lives in 3,136 asynchronous-clear latches and "never" touches the
  SRAM (`PROGRAMMING_GUIDE.md`). The chip exports only a hash of its secret as its identity.
  Lifecycle transitions need the owner's hash-based (WOTS+C) signature, journalled in FRAM.
- **Tamper response.** One active-low pin, `TAMPER_ZEROIZE_N`, clears every secret latch
  asynchronously, with no clock, forces the fault verdict, mutes the host interface and scrubs the
  SRAM on release (`04781eb`). A recorded gate-level run (`gl/logs/turbo_cfgA.log`, `75e202b`) shows
  all 2,560 register-bank secret latches going from 1 to 0 with the clock stopped. That netlist
  predates the 256-bit Vault. The post-route bench asserts the same wipe through the pad cells, but
  its log is not committed.
- **Timing side channels.** `ass2_dit_step_noninterference` (`lean/Ass2DitNoninterference.lean`,
  `bf47e57`): when an instruction's address base, branch condition and control-register source are
  public, one step from two states that agree on public data gives the same program counter, memory
  address, cycle count and next public state. Secret-dependent addresses are outside the theorem. That is timing only, not power or EM. The Lean
  files import modules that are not in that repository, so they cannot be rebuilt from it. At RTL, a
  Z3 relational check finds the completion edge independent of the secrets
  (`lec/lec_timing.log`). A lockstep simulation checks the RTL against the Rust model on 1,028
  programs.
- **Signing.** One-time hash-based (Winternitz, WOTS+C) signatures whose chains are derived inside the sponge from
  `k_root` and never exported, with an FRAM generation counter (`firmware/signing.s`).
- **Explored and archived** (Dregg-180, `history/dregg180-latch-prototype`): glitch canaries, a
  clock-monitor area proxy (not simulated), laser-fault checks on control encoding, and 19 fault
  scenarios, including tamper and glitch, that passed in simulation. Its shield was a chain of
  sixteen buffers that its own notes say "is not a shield"; the top-metal serpentine meant to replace
  it was never drawn. The shield, distance bounding and the NFC token were cut for area. Its SPICE
  study of pad back-powering found a limit that applies to any 5 V part on this process: "a signal
  pin at 5 V lifts the unpowered rail to 4.4–5.3 V", and there is "no on-chip supply monitor".

*Gap:*
- **Nothing is fabricated.** The signed-off GDS passes DRC and LVS but predates the current RTL,
  and its post-route timing is not clean.
- **No entropy claim.** "No silicon min-entropy bound is claimed from auto-routed standard cells."
- **No sensors on ASS2.** No voltage, clock, light or mesh detectors. Tamper response is only as good
  as whatever closes the external switch, and no enclosure is designed.
- **No attestation.** The chip does not sign a statement about its own state or key provenance, so a
  verifier cannot yet check that a key lives in such a chip. Its signature scheme also has no
  descriptor in our proof systems, so §4 could not take its signatures as they stand.
- **No evaluation against a lab attacker** (decapping, probing, fault injection).

*Verdict:* this is a small enclave, not an accelerator. It could hold a meter's, an anchor's or a
recorder's key; it does not protect an H100's. For that role it addresses the key-protection
assumption at design and simulation level: on-die key generation, secrets only in latches that clear
without a clock, a wipe on tamper, and a timing-noninterference proof. Fabrication, entropy
measurement, sensors, an enclosure and an attestation format remain.

### 3.10 Location (where)

*Touches:* IAPS's delay-based location and Lucid's Sovereignty Certificates (2.2), which bound
distance by network round-trip time and authenticate a key, not silicon.

*What we have:*
- **A distance-bounding responder in RTL, with its keying only specified** (Dregg-180, archived;
  `history/dregg180-latch-prototype/rtl/dregg_distance_tdc.sv`, `671cf82`). The RTL has a 64-round
  Hancke–Kuhn rapid-bit responder and a 32-tap Vernier time-to-digital converter, so the chip could
  also act as verifier. In that RTL the response bits are loaded from a host packet
  (`rtl/qsag_wire_engine.sv`), and a distance is accepted once 64 rounds finish within a cycle cap,
  with no check against a keyed string. The architecture note (§6.3) specifies the secure version:
  microcode loads the bits from TurboSHAKE256 of a token key and both nonces, the host cannot load
  them, and the verifier checks every returned bit. That version was never written.
  SPICE across corners (`spice/results/RESULTS.md`) gives a pad-to-pad turnaround of 2.42 ns (fast,
  −40 °C) to 6.16 ns (slow, 125 °C, which misses its 5 ns budget) and a converter step of 73–184 ps.
  Its architecture notes put the spread at "a distance uncertainty of about 0.6 m". The SPICE
  is a corner survey of the pad path, with "no RTL or extracted-layout timing closure". A unit test
  exists; its log is not committed. It was cut from ASS2-0P5 for area (47,600 µm²) and because "its
  two pins cannot be protected by a resistor". The ASS2-0P5 die ties those pads off.
- **Verifier-side checks in Lean** (obend `PhysicalEnvelope.lean`, added `5926d278`).
  `authorityPinnedRtt_sound`: acceptance depends on the measured time and the verifier's pinned
  budget, never on a budget the prover claims. `sealedVramOpening_sound`: an accepted response opens
  pages at offsets derived from the verifier's nonce, against the root sealed before the challenge,
  within that budget. These state what the check does. They are small and assume the timing.
- **A design** (redregg-notes `designs/SILICON-TO-SEMANTICS-ALIGNMENT-2026-11-05.md`, item (n)):
  distance bounding at the physical layer, bound to a non-exportable key and the receipt's epoch.

*Gap:* the keyed responder exists only as a specification, and the timing path is neither
fabricated nor measured. Rapid-bit exchange bounds distance to a
verifier device next to the chip (metres), which suits an inspector's device or a seal, not
continental location. Like network ping, it shows "near", never "not far". It also authenticates the
key, so it rests on §3.9.

*Verdict:* a different scale from the surveyed proposals. Network round-trip time places a key
at the scale of fibre latency (about 100 km per millisecond of round trip); an on-die responder could
place the key's die within metres of an inspector's device. A die that both answers the rapid bits and holds the key in
latches that wipe on tamper is the combination §2.2's key-transplant attack calls for. We have the
tamper wipe in simulation (§3.9), the rapid-bit timing path in archived RTL and SPICE, and the keyed
exchange that would join them only in a specification. None of it is fabricated.

### 3.11 Completeness (no other workload ran)

No proof about recorded data shows that unrecorded work did not happen. What we have bounds
unrecorded work, given a stated coverage premise:

- **Energy.** obend's `energyConservation_bounds_hidden_ops`: if the meter covers the rack, every
  operation costs at least `eMinPerOp`, and the check accepts, then the hidden operations are at
  most `maxResidual / eMinPerOp`, and zero when the permitted residual is below one operation's
  cost. The docstring says "Sensor coverage, stored energy and the minimum energy cost are the stated
  physical premise". `subtracting_eHi_hides_covert_ops` shows why the lower calibration curve must
  be subtracted: subtracting the upper one hides 60 operations in a worked case. No calibration curve
  has been measured.
- **Logging.** The recorder of §3.7 logs everything that passes through it and halts on rollback
  (`commit_before_forward`, `non_omission`). The premise is that all traffic passes through it,
  which is the tap-installation problem Amodo grades "not on track". Inside one box, the seL4
  capability check turns "only the recorder touches the network device" into a checked fact about
  the boot image; DMA and physical bypass are outside it.
- **Sampling.** minidregg's `sequential_bound` (§3.3): if every corrupt round is caught with
  probability at least `q` while no alarm has fired, a prover that does not read the current round's
  beacon expects at most `1/q` corrupt rounds, at every finite horizon. That is the formal version of the `1-(1-f)^k` arguments in 2.7. It is about the population
  that is sampled, so it inherits the coverage premise.
- **Epochs.** The demonstration's public epoch counter, dsig-v2's per-epoch nullifier (§3.1) and
  hfhss's epoch tickets (`crates/dark-pouw/src/epoch_pouw.rs`, `04fca12`; "one epoch of verified
  products buys exactly one draw") force one accounting per epoch and catch double use. They do not
  reach activity the meter never saw.
- **Memory saturation** (speculation). During declared idle windows, the verifier fills most of
  the accelerator memory with filler derived from a public beacon and asks for timed random
  openings. A device that passes cannot hold a large model or run a large job in the same window.
  Amodo's TN-013 (2.8) has prototyped a related check on one H200. obend's sealed-memory check is the
  verifier side of it; we have run nothing on a GPU.

*Verdict:* completeness reduces to coverage premises: the meter covers the rack, all traffic
passes the recorder, the filler fills the memory. For energy and logging we have stated the
reduction in Lean. The premises stay physical, and the energy calibration is unmeasured.

### 3.12 Receipts for API calls and agent sessions (who and how)

*Touches:* Lucid's Akashi (signed, Merkle-logged replies; "a colluding gateway and provider can
serve and log consistently and suppress audits") and AIAB. The agent-logging systems of 2.7, and
Certificate Transparency's split-view problem. Plan A's "integrity of verification reporting".

*What we have:*
- **Certified call trees over MPC-TLS** (dregg `calltree/`, `1d17a877d`). One recorded agent run of
  four HTTPS calls, each through TLSNotary MPC-TLS with a separate notary: a hosted model asks for a
  tool, the tool fetches a public web page through its own attested call, and the model answers.
  The calls form a Merkle tree, and three data-flow edges check that a request carries bytes from an
  earlier attested response. A Lean executable decides acceptance, and the API key is hidden in
  every presentation. `verify_sound` (`metatheory/Dregg2/Lightclient/CallTree.lean`) gives Merkle
  binding with a computable collision extractor; `no_omission` says no child was dropped, added or
  reordered. The recordings and the verification script (`calltree/verify/run.sh`) are committed. Six
  refusals (a dropped child, a reordering, a swapped response, another host, an unlisted host, a
  relabelled local call) are `decide` theorems in `CallTree.lean`. A re-verification from a fresh
  clone is recorded in `calltree/GROUNDING.md` as prose; its log is not committed. Its limits, in its words: "Not completeness against **unrecorded** calls", and "Not the
  notary's honesty". dsig-v2 `crates/dsig-zkstripe` is a zero-knowledge variant of the same shape,
  over plaintext loopback with a trusted notary.
- **Streaming policy certificates** (dregg `metatheory/Dregg2/Stream/`, `metatheory/StreamCheck.lean`).
  A follower checks each window of a live log against an automaton policy and chains the windows
  under a Merkle root (`window_sound`, `anchored_is_genuine`). Büchi acceptance is characterised by
  `buchi_iff_count_unbounded_along`. Runs over 27,775 lines of real agent transcripts caught a real
  policy violation; these are recorded in prose, not committed. "No finite prefix certifies a
  liveness property true."
- **Agent-session receipts.** cv's `hook receipt` hash-chains every tool call of an agent session
  and, in strict mode, refuses a call it cannot log first. dregg `grain-session` adds an Ed25519
  receipt chain and a countersignature by the party renting the agent. Neither has witnesses:
  "**Split view is out of scope.**"
- **Fork evidence.** degg-research `experiments/inclusion-availability` (`39aaca5`): a Merkle
  mountain range with inclusion and prefix-consistency proofs, which turns two conflicting roots into
  a transferable object. "Attribution is the part this model does not provide": holders are not
  public keys.

*Verdict:* for "who and how" this is our most developed work. MPC-TLS call trees remove a gateway
from the trusted path for the content of a sampled call: the bytes are authenticated by the
provider's TLS key under a notary the auditor can run. They do not help against a colluding
provider, which is the TLS server, nor with calls never recorded. Tracekit reports witness
cosigning, and Agent Flight Recorder reports fork detection with on-chain anchoring. Our call trees
and session logs have neither, so a host can still show two auditors two histories. The fork
evidence above is a start, without attribution.

### 3.13 Other work with a narrower bearing

- **Unlearning certificates** (zkml-research `docs/UNLEARNING-CERTIFICATES.md`, `baf3f2e7`; minidregg
  `Assurance/UnlearningExact.lean`). Exact deletion for learners that are sums of per-record
  contributions: after 11 deletions, the statistics and model commitments are byte-identical to a
  fresh run on the remaining records. For SGD, only a Lipschitz bound, which "doing nothing
  satisfies". No surveyed proposal asks for this; it bears on data-provenance claims.
- **An on-site proof checker** (qsag-chip QSAG-NI, §3.7) and **cumulative-cap state chains**
  (dsig-v2, §3.1) are covered above.

### 3.14 What remains open

- **Classifier validity.** Whether a power or telemetry signature separates training from inference
  is empirical (2.4). We have no measurements.
- **Honest measurement.** Nothing of ours makes a sensor report what happened (§1, assumption 2).
- **Attestation in zero knowledge, and Blackwell.** The clear-text GPU verifier exists (§3.5); the
  circuit and Blackwell reference values do not.
- **Key extraction from a fabricated device.** §3.9 is design and simulation; no silicon exists.
- **Witnesses for logs.** No cosigning or gossip, so split views stay possible (§3.12).
- **Frontier-scale inference and training proofs.** zkml-research proves a full forward pass of a
  0.8B model, an integer derivative of Qwen3.5-0.8B-Base, on a 16-token prompt (`125d28b4`): 94.7 s
  to prove on a CPU, 134 ms to verify, a 3.87 MB receipt. Its soundness terms are derived
  one by one, and their composition is "[OPEN]". Zero knowledge across the whole receipt is not
  claimed, and the link from the published weights to the quantized ones is a trusted offline step.
  Frontier-scale proofs are built or designed elsewhere (FlashProve, SASH, zkLLM, DeepProve; Peigné
  et al.'s design). Our training proof (dsig-v2 `chained_training`, K SGD steps on rank-1 adapters,
  136 parameters in its chained test, zero knowledge argued rather than machine-checked) is
  research-scale.

---

## 4. The demonstration: a proof that a signed telemetry batch stayed inside an envelope

### 4.1 The statement

A meter reports one sample per interval: board power and interconnect utilisation, one byte each,
in units of full scale / 255. Once per batch it signs, with ES256 (ECDSA P-256 over SHA-256),

```text
"AKW1" ‖ meter id (u32 LE) ‖ epoch (u64 LE) ‖ power_0 ‖ link_0 ‖ power_1 ‖ link_1 ‖ ...
```

The verifier knows the meter's public key, the meter id, the epoch and the number of samples
`N ≤ 128`. The prover knows the samples and the signature. The relation is:

1. the signature verifies under the key for that message, and
2. the samples are `Within` the envelope: every power is at most 200, and among any five
   consecutive samples at least one has utilisation at most 64. That means no run of more than
   four intervals with heavy interconnect traffic.

The numbers are illustrative. Whether an envelope of this shape separates any real workloads is an
empirical question we have not studied (2.4). The demonstration fixes what a proof about such an
envelope *means*, and shows that the pieces compose.

### 4.2 The construction

- **Lean** ([`lean/Aikwua/Envelope.lean`](lean/Aikwua/Envelope.lean)). `Within p ss` is stated over
  windows of the sample list (`List.IsInfix`) and does not mention any automaton. `envDfa p` is a
  `FinDfa` over bytes with `2 (maxRun + 1) + 1` states (11 for the demonstration's parameters). **`envDfa_accepts_iff`**: the automaton accepts `encode ss` followed
  by any number of zero bytes exactly when `Within p ss`. The proof goes through the run length of
  high samples: a window lemma for lists of flags, an exact characterisation of the automaton's run
  on structured states, and the numbering of states. It holds for all parameters.
- **Lean** ([`lean/Aikwua/EnvelopeDescriptor.lean`](lean/Aikwua/EnvelopeDescriptor.lean)).
  `envDescriptor 8` is dsig-v2's DFA routing descriptor for `envDfa demoParams` over 256 symbols.
  - **`envDescriptor_sound`** composes dsig's `compileDfaRoutingDescriptor_sound_and_complete` with
    `envDfa_accepts_iff`. A satisfying assignment whose public symbols are `encode ss` followed by
    the zeros that fill the 256 rows means `Within demoParams ss`.
  - `envDescriptor_complete` is the converse for the honest witness.
  - `decide` examples show both sides inhabited: one batch with runs of four high samples is inside,
    and batches with a run of five or a power of 201 are outside.

  All three theorems depend on `propext`, `Classical.choice` and `Quot.sound` only: that is what
  `lake env lean Axioms.lean` ([`lean/Axioms.lean`](lean/Axioms.lean)) printed at `27d6ae8`.
- **Artifact.** `lake exe aikwua-emit envelope 8 OUT` writes the descriptor's canonical dCBOR
  (20,468 bytes) and prints its pin. The Rust side loads it under that pin
  ([`crates/aikwua-telemetry/artifacts/`](crates/aikwua-telemetry/artifacts/)).
  [`scripts/dsig_pin_drift.py`](scripts/dsig_pin_drift.py) checks the 23 dsig-v2 Lean files in the
  import closure of the envelope theorem and of the P-256 descriptor's definition. It confirms that
  none differs, except in comments, between the Lean pin (`70d27e9`) and the Rust pin (`a7c2f01`,
  the revision panzk-passkey uses). So the theorems are about the descriptors the Rust code loads.
- **Rust** ([`crates/aikwua-telemetry`](crates/aikwua-telemetry)). It depends on
  [panzk](https://github.com/emberian/panzk) and [dsig-v2](https://github.com/emberian/dsig-v2) at
  pinned revisions and copies no code from either. One committed bit table (dsig's spine) holds a
  glue segment with the header, body, digest and key bits, plus three coprocessors:
  - panzk's XOR-AND SHA-256 call over `header ‖ body` (`sha256_xorand_sound`);
  - dsig's P-256 ECDSA descriptor with the key and digest deferred to the table (`p256Ecdsa_sound`);
  - the envelope descriptor with its symbols deferred to the body bits and fixed to zero after it.

  The wiring fixes the header and key bits to the statement's. It ties the SHA-256 input to the glue
  message and its output to the ECDSA digest, and the automaton's symbols to the glue body. The
  statement (pin, sample count, header, key) is absorbed before the first challenge.

### 4.3 What is proved, what is tested, and which link of the chain this closes

The chain from "the verifier accepts" to "a batch this meter signed is within the envelope" has
these links:

| Link | Status |
|---|---|
| `Sat` of the envelope descriptor on `encode ss` and the zeros that fill its 256 rows ⇒ `Within demoParams ss` | **proved here** (`envDescriptor_sound`) |
| `Sat` of the P-256 descriptor ⇒ the signature the witness carries verifies for the committed digest under the key | proved upstream (`p256Ecdsa_sound` as restated in dsig-v2 `8c02703`; the earlier form, "some signature verifies", holds of every digest and says nothing); that a valid key has order `n` is not proved there |
| `Sat` of the XOR-AND circuit ⇒ the SHA-256 compression | proved upstream (`sha256_xorand_sound`); its two sumchecks are not yet proved |
| deferred public columns (symbols, key, digest) equal the wired table bits | tested upstream and here |
| the wiring between coprocessors | tested here (below), not proved |
| verifier accepts ⇒ `Sat` for each coprocessor, the opening, Fiat–Shamir | open upstream: dsig-v2's `piop_sound` covers only the non-hiding verifier without deferred columns |

From the table, "a batch this meter signed" follows from four things together: the proof system's
knowledge soundness (a witness can be extracted from an accepting prover), `p256Ecdsa_sound` (that
witness holds a valid signature on the digest), ECDSA's unforgeability (only the meter produces
one), and SHA-256's collision resistance (the digest names one message). The first is among the
open links above. The other two are the standard assumptions.

The link this repository closes is the semantic one: what the automaton's descriptor means as a
statement about samples. It composes with dsig's DFA theorem on the same object (the descriptor
`compileDfaRoutingDescriptor (envDfa demoParams) 8 12`, and `dfaPubAssignment` of the same symbol
list), and the Rust code loads exactly those bytes.

**Tests** ([`tests/table.rs`](crates/aikwua-telemetry/tests/table.rs) need no proof and run
anywhere; [`tests/prove.rs`](crates/aikwua-telemetry/tests/prove.rs) prove and are `#[ignore]`d,
for a build box):

- The emitted transition table (run from the descriptor's own `delta` columns) agrees with an
  independent reading of `Within` on 20,000 batches, half of them on the envelope's edges, and on
  the exact boundaries (a run of 4 versus 5, a power of 200 versus 201).
- The wiring refuses tables that carry:
  - a signature over another batch;
  - another meter's key, id or epoch;
  - a message other than the one hashed;
  - an automaton word other than the signed body;
  - non-zero bytes in the automaton's padding.

  The verifier also refuses a statement with the wrong sample count or an off-curve key. Deleting
  the SHA-256 input copies, or the automaton's copy from the body, makes exactly the corresponding
  test fail. We checked this by hand, and the mutations are recorded in the message of commit
  `70877c2`. The repository does not run them.
- Proofs end to end:
  - An honest batch proves and verifies.
  - A batch with a run of five high intervals has no honest proof. A proof of its table is
    refused by the envelope check and accepted by a verifier that drops only that check.
  - A batch with one power over the cap is refused by the envelope check.
  - A signature over another batch, another meter's signature, and a compliant automaton word
    beside a violating signed batch are refused by the wiring.
  - A proof does not verify for another epoch.

**Results.** At `771ad21` on a shared 32-core build box, all 7 proving tests and all 13 table and
unit tests passed (`--include-ignored --test-threads=1`). The seven proofs took 704 s at a load
of about 110. That is a correctness run, not a timing. One proof's prover holds about 9 GB
resident: two at once reached 18.4 GB before another box's out-of-memory guard stopped them.

### 4.4 Cost

Counts first: they are exact, and they are what any timing has to be explained by
(`table_composition_by_coprocessor` in [`tests/table.rs`](crates/aikwua-telemetry/tests/table.rs)).

| Committed bits | N = 16 | N = 128 |
|---|---|---|
| P-256 ECDSA (`ec`, `fin`, `key`) | 8,421,376 | 8,421,376 |
| SHA-256, one 2^15-bit XOR-AND segment per block | 32,768 (1 block) | 163,840 (5 blocks) |
| envelope automaton (256 steps, 4,096-row transition table) | 155,648 | 155,648 |
| glue | 4,096 | 4,096 |
| table (next power of two) | 2^24 | 2^24 |

The signature check is 97% of the committed bits at either size. The envelope, which is the part
that says anything about the samples, is under 2%. The table is 2^24 bits only because P-256 alone
is 2^23 + 2^15 bits: everything else fits in the second half, which is otherwise empty. So the
protocol's cost is essentially independent of `N` across 1–128 samples. Proving and verifying
time should be close to one P-256 verification on the spine. The passkey verifier measured that
at 18.9 s of a 24.8 s proof on the same kind of box.

Two design consequences follow, and the second agrees with the witness-encryption probe (§3.8):

- Batching more samples per signature is nearly free up to the automaton's 256 symbols.
- A meter that signs one SHA-256 Merkle root per window of batches pays the P-256 cost once per
  window. Each batch then costs a Merkle path (a few compressions) plus the automaton.

**Timing: not yet measured.** The timing run (`examples/prove_batch` at N = 16 and N = 128, three
runs each, eight threads, peak RSS) is queued for a quiet build box. On 2026-11-30 every box was
out of free memory for hours. The 704 s correctness run above was at a load of about 110 on 32
threads and is not a timing. Until the run lands, the counts above are the cost statement. For
scale, not as a measurement of this system, panzk's passkey verifier put the same P-256
descriptor at 18.9 s of a 24.8 s proof on a 32-core box.

### 4.5 What is still open

- **Zero knowledge.** The demonstration runs the plain spine. dsig-v2's spine has a hiding mode,
  but the P-256 and automaton coprocessors have no hiding provers yet (§3.1), so a proof must be
  assumed to reveal the samples. For now, sending the signed batch is cheaper and
  reveals the same. This is the gap that decides whether the construction is worth anything (§3.1).
- **Verifier accepts ⇒ `Sat`** for these coprocessors, the opening's soundness, Fiat–Shamir, and
  a proof of the wiring (the table in 4.3).
- **One batch per proof.** Aggregating epochs, and arithmetic predicates such as cumulative
  budgets, are not built here. dsig-v2's spend envelope is the pattern to follow (§3.1).
- **The meter.** The construction assumes the meter's key cannot be extracted, that it measures
  honestly, and that it signs one batch per epoch. These are the assumptions of §1, and nothing
  in this demonstration weakens them. §3.9 describes our enclave design for the first; it signs
  with a hash-based scheme, not ES256, so it could not be this meter without a new descriptor. The test meter is RustCrypto's `p256` signer, independent of the verifier it
  is checked against.

---

## 5. Repository layout and building

```text
notes/                      the survey, one file per slice, every claim cited
lean/Aikwua/Envelope.lean   the envelope, the automaton, envDfa_accepts_iff
lean/Aikwua/EnvelopeDescriptor.lean
                            the dsig descriptor, envDescriptor_sound and _complete
lean/Emit.lean              aikwua-emit: writes or checks the descriptor artifact
lean/Axioms.lean            #print axioms for the three headline theorems
crates/aikwua-telemetry/    the proof system, its tests and a cost example
scripts/dsig_pin_drift.py   checks the Lean and Rust dsig-v2 pins agree on what is used
notes/probe-*.md, probe/    exploratory probes (witness encryption, garbled RAM), each with its
                            own verdict
```

Lean (v4.36.0, dsig-v2 as a Lake dependency; the dependency's import closure is large, so build
it on a machine with room):

```sh
cd lean
lake build Aikwua aikwua-emit
lake env lean Axioms.lean
lake exe aikwua-emit envelope --check 8 ../crates/aikwua-telemetry/artifacts/envelope.dsig.cbor
```

Rust:

```sh
cargo test -p aikwua-telemetry --test table --lib            # no proving; seconds
RUSTFLAGS='-C target-cpu=native' \
  cargo test --release -p aikwua-telemetry --test prove -- --ignored   # proves; a build box
RUSTFLAGS='-C target-cpu=native' \
  cargo run --release -p aikwua-telemetry --example prove_batch 128 3
python3 scripts/dsig_pin_drift.py PATH-TO-DSIG-V2-CHECKOUT
```

`-C target-cpu=native` matters: without it the binary-field multiplication runs in software.

## License

MIT OR Apache-2.0, at your option.

# Survey slice: Lucid Computing, AI 2040 Plan A / Plan S, Amodo Design, treaty-verification research

All sources were fetched on 2026-11-30 unless another date is given. Status words in quotation
marks are the authors' own. Paragraphs headed **Observation (this survey)** are our reading of
the primary text. They are not claims made by the authors.

Each system gets a six-field card:
**Claim** (which question it answers) · **Adversary** · **Trust** (who must trust what) ·
**Crypto vs assumed** · **Built** (code, demos, experiments) · **Weaknesses** (the authors' own
limitations first, then critiques).

---

## 1. Lucid Computing

Lucid describes itself as "the verifiable NeoCloud": "AI compute where every customer can check,
cryptographically, where their workload runs and what runs on it, so nobody has to trust the
operator" (https://lucidcomputing.ai/). It advertises three receipt types: "Where it runs"
("Attested · the machine and its location"), "What is loaded" ("Verified · which model is
running") and "How it is used" ("Policy-bound · checked on every inference"). It describes a loop of
research, then red teaming by "Governments and independent red teams", then product. It also runs
a bare-metal research cluster ("Verifiable Studio": 1×B300, 5×H200, 1×H100, 1×A100, 2×AMD MI355X)
with free access through a "VCF Research Access Program" (https://lucidcomputing.ai/research/cluster).

GitHub org (`gh api orgs/Lucid-Computing/repos`, 2026-11-30): `sovereignty-certificate-specification`,
`akashi`, `aiab-introspection`, `aiab-introspection-enclave`, `aiab-signed-audit-enclave`,
`aiab-tinfoil-staging-config`, `t3-enclave`, `ai-vault`, `ai-infra-field-guide`, `lucebox-hub` and
`KernelBench` (both forks: of cybernetic-physics/lucebox-hub and ScalingIntelligence/KernelBench)
and `.github` (media kit).
`ai-vault` is "A firewall for your AI agent's resource access. Local-first MCP proxy". It is not a
compute-verification tool and we do not cover it further. `t3-enclave` is a "Measured Tinfoil
config for the Pathfinder confidential dev box".

### 1a. Sovereignty Certificates (chip/workload location)

Sources: https://github.com/Lucid-Computing/sovereignty-certificate-specification (README) and
`spec/sovereignty-certificates.md`. The header reads "Status: Draft, Version: 0.1.0, Date:
2025-10-21, Prepared by: Sovereignty Certificates Working Group". The README says "Status:
Draft — This specification is under active development and has not been finalized." Commit
history: initial commit 2025-10-21, "Add initial public draft" 2026-02-09, and no later commits to
the spec as of 2026-11-30. The repo holds only the spec, a licence (CC BY 4.0) and contribution
templates. **No implementation code.**

- **Claim:** "cryptographic credentials that provide verifiable, unforgeable proof of the physical
  location of a computing device, such as a Central Processing Unit (CPU) or Graphics Processing
  Unit (GPU), at a specific point in time" (spec §0.1). The method is "Ping-Based Location
  Verification": signals cannot travel faster than light, so a round-trip time (RTT) to an
  anchor at a known position caps the device's distance from that anchor. The spec is
  structured per the IETF RATS architecture (RFC 9334), with results in EAT format (RFC 9711).
- **Roles (§4.1):** Attester (workload plus sidecar agent in a TEE), Verifier, Anchor Fleet,
  Endorser/Reference Value Provider (publishes a signed Anchor Directory with keys and
  coordinates), Relying Party. Scope §1 maps these roles onto Hardware Manufacturers (Endorsers),
  Cloud Service Providers (Verifiers and Anchor Operators) and Enterprise Consumers (Attesters
  and Relying Parties).
- **Adversary (§8.1):** "a sophisticated attacker whose goal is to obtain a valid Sovereignty
  Certificate for a workload that is either malicious ... or located outside of an authorized
  jurisdiction". The attacker controls the network and may have root on the host OS or
  hypervisor, "explicitly includ[ing] the scenario of an untrusted cloud service provider". "The
  HRoT and the TEE hardware and microcode are considered part of the trusted computing base". The
  threat model "assumes the attacker may have physical access", but "sophisticated physical
  attacks (e.g., bus probing, side-channel analysis) remain a residual risk".
- **Trust:** the hardware root of trust (TPM 2.0, DICE, AMD SEV-SNP, Intel TDX/SGX or Arm CCA,
  §5.1.2) and its vendor; the TEE; the Endorser's anchor directory; anchor operators (a "SHOULD"
  require "geographically diverse set of Anchors operated by multiple independent entities"
  against collusion, §8.3.3); and the Verifier, which signs the result.
- **Crypto vs assumed:** each cycle uses an ephemeral key pair. A hash of the public key and the
  verifier nonce goes into REPORTDATA (TDX) or UserData (SEV-SNP) of the hardware-signed quote
  (§5.3). Anchors sign receipts carrying the probe's arrival time, nonce and anchor ID. The
  envelope is a COSE_Sign1 signed with the ephemeral key. The VAR is short-lived (the Annex B
  example uses a 10-minute expiry, refreshed about every 5 minutes) and fail-closed on expiry
  (§8.4.2). ECDSA P-256 or stronger is recommended, and long-lived keys must be in HSMs (§8.2).
  **Assumed:** the anchors' clock accuracy (§7.1.2), the TEE's integrity, and that the hardware key
  cannot be extracted. Physical tamper-evidence is deferred to "future revisions" (note under §5.1).
  VPN and tunnel detection relies on geometric consistency: an empty intersection of distance
  bounds leads to rejection (§6.3.1.2, §8.3.4).
- **Built:** nothing public. A secondary survey, the Consortium for Verified Computing atlas,
  reports that "As of September 2026 it is still draft 0.1.0 ... with no public implementation or
  measured results" (https://consortiumforverifiedcomputing.org/atlas/lucid-location-certificates).
  Our check of the repo agrees. IEEE Spectrum (2026-11-09) quotes Lucid's CEO describing the
  mechanism (https://spectrum.ieee.org/find-my-ai-chip).
- **Weaknesses (authors):** physical attacks are a residual risk. The tamper-evidence
  requirements, the CoRIM geospatial profile ("[Future/External Ref]", §7.2.2) and HRoT
  implementation details are out of scope.
  **Observation (this survey):**
  - The HRoT examples are all CPU or platform TEEs. The spec has no GPU-specific attestation
    mechanism, although its introduction names GPUs.
  - The location shown is that of the TEE running the sidecar. Binding that location to the
    accelerators that do the work is left to deployment ("Pod Startup and Gating", Annex B).
  - The normative text derives RTTs "from the timestamps in the validated receipts" (§6.3.1.1).
    Receipts carry only the anchor-side arrival time, so the send time must come from the
    Attester's own clock. The Annex B example records "the local time of receipt". The spec does
    not say how that clock is trusted.
  - The Annex B example yields "a radius of 45 meters". This is illustrative, not measured. For
    comparison, IAPS's H100 prototype bound a chip to "within 300 miles of Singapore"
    (https://www.iaps.ai/research/location-verification-for-ai-chips).
  - Published critiques of ping-based location verification generally:
    - It cannot see chips that are offline, in storage or in transit, and a non-response is
      ambiguous (IEEE Spectrum, citing CSET).
    - An attacker with physical access could extract keys and spoof location (same article).
    - CSET's "Tracking AI Chips" (September 2026) lists "Adversarial location obfuscation" and
      offline chips among its limitations
      (https://cset.georgetown.edu/publication/tracking-ai-chips/).

### 1b. Akashi (verified inference via ZK proofs)

Source: https://github.com/Lucid-Computing/akashi. Created 2026-11-20, Apache-2.0, badge "Status:
prototype". README "Status: Working prototype."

- **Claim:** "Verified inference. Every reply is signed and logged. Challenge one, and you get a
  proof of which model produced it that you check on a CPU, without the model weights."
  Scope is "deliberately narrow": one pinned integer conversion of Llama 4 Maverick 17B-128E
  Instruct, "Greedy decoding only", at most 1,024 tokens, and only audited replies are proved.
  "It says nothing about hardware identity, answer quality or how your data is handled."
- **How it works:** an OpenAI-compatible gateway signs a receipt for each reply and appends it to
  an RFC 6962 Merkle log *before* delivery. The receipt also fixes a future public-beacon round.
  Replies are audited either when the holder challenges them or when the beacon selects them
  ("one reply in 20"). The auditor runs FlashProve (Anthropic's zkSNARK prover,
  https://github.com/anthropics/FlashProve, "A research prototype ... Not maintained"; described at
  https://www.anthropic.com/research/provable-inference). The holder verifies offline on a CPU.
- **Adversary (`specs/guarantee.md`):** A1 Provider ("Full control of the engine host ... does not
  know a future beacon value"), A2 Gateway operator (controls log and receipts), A3 Auditor
  (controls prover and verdicts), A4 Client or third party, A5 Network.
- **Trust:** "secure primitives, a live authenticated beacon, trusted descriptor provenance and
  holders or monitors who perform checks" (`docs/spec/06-security.md`).
- **Crypto:** signed receipts, a Merkle log with signed tree heads, the beacon, and zkSNARK
  conformance/deviation proofs. Soundness is stated as "at most about q/2^124 + 2^-101 ... random-oracle
  model" for the Lean verifier. The `cp_verify` binary users run "is tested against it, not
  proved". Weight binding is "proved for a Lean model of the committer, not for `cp_commit`
  itself" (guarantee.md).
- **Built:** code for gateway, engine, log, auditor, prover, verifier, router and red-team
  regressions. Upstream FlashProve figures: proof 18.78 MB average, generation 58.8 s per request,
  CPU verification about 21 s. One recorded run: an 18,771,124-byte proof accepted in 24.123 s on
  a separate CPU (README). The web preview runs on "sample data. No model or prover runs behind it."
- **Weaknesses (authors):** "A colluding gateway operator and provider (A1 + A2) can serve and log
  consistently and suppress audits". This is detectable only by holders and log monitors. "A
  colluding auditor (A3) can withhold verdicts". A `cp_verify` bug "could turn a rejection into an
  acceptance". **Observation (this survey):** the system binds replies to committed weights. It does
  not show where the computation ran or what else the hardware did, so on its own it does not
  answer treaty questions such as "no training happened".

### 1c. AIAB ("Auditor-in-a-Box": TEE-hosted inference introspection)

Sources: https://github.com/Lucid-Computing/aiab-introspection (README, `docs/THREAT_MODEL.md`,
`docs/AIAB_DESIGN_SPEC.md` "Status: DRAFT v0.5"); the companion repos `aiab-introspection-enclave`,
`aiab-signed-audit-enclave` and `aiab-tinfoil-staging-config` (measured Tinfoil configs).

- **Claim:** "Privacy-preserving inference introspection inside a confidential VM. The lab and the
  auditor agree on an audit plan, both sign it, and the box runs exactly that plan over signed logs
  and returns a small signed report." README: "Full requirements are not yet complete." Threat
  model: "attestable measurement of policy-relevant inference received and admitted by this proxy,
  subject to TEE assumptions".
- **Explicit non-claims (THREAT_MODEL):** "This does not establish datacenter-wide coverage, absence
  of prohibited activity, or the fraction of compute spent on AI research. Direct inference access,
  other models/endpoints, and internal agent activity may bypass observation ... the auditor alone
  cannot detect it."
- **Trust:**
  - the measured appliance image, the classifier and its system prompt, and AMD SEV-SNP hardware;
  - Tinfoil as host ("Tinfoil hosts the hardware and remains a party to these assumptions");
  - the model provider ("The model alias does not prove an independently pinned immutable weight
    digest");
  - the UI server, which must serve honest JavaScript.
- **Crypto:** TEE attestation pinned to a Tinfoil release digest and Sigstore subject, and an
  attested TLS channel. The audit plan is signed by both parties (Ed25519 root and signing-key
  certificates baked into `trust.json`), and the report is signed.
- **Built:** a live hosted audit API on Tinfoil. The enclave-config README says v0.1.1 "passed
  hardware/release verification and independently pinned policy verification on 2026-09-19". The
  same README states that "the runtime image is PRIVATE" and the source repo "remains PRIVATE".
  The main repo is now listed publicly in the org, which suggests that README is out of date.
- **Weaknesses (authors):** a "Prototype shortcut" section says the UI server can hold both
  parties' root keys and sign for the lab. In that mode "the two signatures then show only that
  the server approved the version", and "the lab can sign as the auditor". The section lists the
  four steps the real version needs. "No persistence is not proof of memory erasure" (design spec).

### 1d. Lucid Labs posts (Substack) and the European testbed

- "From Assertions to Evidence" (2026-07-28,
  https://lucidcomputing.substack.com/p/from-assertions-to-evidence) is a claim-design framework.
  It states: "We are retrofitting a datacenter in Europe to make it verifiable, specifically for
  claims pertaining to hardware identity and location; whether hardware is being used for training
  or inference; which model is running on it; and whether information has left an approved
  environment." It also frames the technology "as an evidence layer, not a complete governance
  regime".
- "Building an adversarial testbed for AI verification in Europe" (2026-07-29,
  https://lucidcomputing.substack.com/p/building-an-adversarial-testbed-for):
  - **Setting:** a testbed "inside a government-funded research institute". The first
    configuration retrofits "two eight-GPU H100 servers" against three claims: location
    (hardware-anchored identity), use (job manifest checked against telemetry) and loaded model
    (TEE attestation).
  - **Proposed stack:** an FPGA DC-SCM that "boots before the host, verifies component firmware,
    anchors server identity ... and signs power telemetry". CPU and GPU TEEs attest the runtime
    and model. A FlexNIC and traffic shaper commit network telemetry rather than contents. An
    "Assurance Node" cross-checks all of this against a signed "Verifiable Job Manifest".
  - **Red team:** run by the host institute, which "sets the test plan independently". Targets
    include JTAG/SPI-flash substitution, attestation spoofing, power-telemetry fraud, covert-channel
    routing and physical tamper.
  - **Acceptance targets:** "≤10% error against H100 power-to-compute benchmarks", detection of
    unauthorised GPU relocation, and detection of network traffic above thresholds.
  - **Timeline and publication:** 18 months. Results will be published "either way, negative
    findings included".
  - **Status:** this is a plan. No results are published as of 2026-11-30.
- "Forcing memory use in AI inference" (2026-11-18,
  https://lucidcomputing.substack.com/p/forcing-memory-use-in-ai-inference) is "lab notes" from a
  "short single-person research sprint". It proposes seeded rotations of transformer weights so
  that hidden compressibility cannot inflate a memory-exhaustion account. The author notes that
  the neuron-side dimension stays uncovered and "likely requires timed memory challenges".
- "Inference Proofs" (2026-11-25, https://lucidcomputing.ai/blog/introducing-inference-proofs) is
  an open benchmark for proof-of-inference systems
  (https://github.com/ai-verification-observatory/inference-proofs). Fixed 512+512-token greedy
  task; six gates (honest run, altered weight, prompt or reply token rejected, CPU-only
  verification, reference match). Limits in the authors' words: "every run on the site today is
  ours and still awaits independent reproduction"; the checks "test wiring and tamper refusal, not
  cryptographic security"; a proof "does not prove who owns those weights, that the proved reply
  was the one actually served to a user, or that the model is safe".

---

## 2. AI 2040 "Plan A" and "Plan S" (AI Futures Project)

Primary sources: https://ai-2040.com/ (interactive), https://ai-2040.com/AI-2040.pdf (PDF, "THE
AI 2040 SCENARIO · Plan A — The Deal", design by Lightcone Infrastructure), and the summary page
https://ai-2040.com/summary (authors listed: Thomas Larsen, Romeo Dean, Brendan Halstead, Eli
Lifland, Ryan Greenblatt, Daniel Kokotajlo). "Plan A is primarily a recommendation, not a
prediction" (PDF back matter).

### 2a. What "Plan S" is (pinned down)

- In the PDF, "Plan S — Shutdown" is one of the appendix "Alternative Plans" (pp. 86–89). There,
  "The new President seeks a global moratorium on AI development" and "The goal of the deal is to
  grind AI research & development to a halt worldwide. This means that the vast majority of
  existing AI chips are tracked, monitored, and verified to not be doing any large training runs.
  Doing AI research to discover better algorithms is also banned." Existing datacenters stay
  online for inference. "The US and China have human and AI auditors overseeing each other's AI
  projects to make sure they aren't doing any AI R&D."
- For treaty details, Plan S's footnote 2 points to MIRI's draft agreement (arXiv 2511.10783, see
  §4.2 below) and to "A Narrow Path" (https://www.narrowpath.co/).
- "Comparing Possible Plans" (https://ai-2040.com/supplements/comparing-possible-plans) defines it
  as "Plan S: Indefinite halt. A halt on all frontier AI capabilities progress, intended to last at
  least a few years. Different variants of Plan S have different conditions for resumption".
- The /about changelog (entry dated August 5th, https://ai-2040.com/about) describes a later
  split of "Shut it all down" into "Plans S+/S".
- The authors are "sympathetic to Plan S and think that it might be better than Plan A", but they
  recommend Plan A, because "even a well-implemented version of Plan S would plausibly collapse
  within a decade or so into another dangerous race to ASI" (PDF p. 89). The FAQ says the same
  (https://ai-2040.com/supplements/faq).
- **Plan S has no verification supplement of its own.** The AI Safety Tracks verification course
  says so explicitly ("Plan S has no equivalent verification supplement, so you will need to infer
  what a credible verification regime for it would require"). The sentence quoted in the brief
  ("Plan A permits substantial AI activity under a layered verification regime; Plan S calls for a
  much stronger halt on frontier AI development") comes from that course's exercise, not from AI
  2040 itself (https://aisafetytracks.com/tracks/verification/why-verification/building-intuitions).
- **Verification requirements stated for Plan S:**
  - chip tracking and monitoring of "the vast majority of existing AI chips";
  - verification that no large training runs happen;
  - a ban on algorithmic research, overseen by human and AI auditors;
  - "Enforcement doesn't have to be perfect to be good enough".
  The PDF says nothing more specific.

### 2b. Plan A Verification Plan supplement

Source: https://ai-2040.com/supplements/verification-plan (byline "Romeo Dean"). Linked companions:
"Security in Plan A" (https://ai-2040.com/supplements/security-in-plan-a), "Covert AI Projects",
and "Get Involved" (https://ai-2040.com/supplements/verification-plan/get-involved).

- **Framing:** "Today, the verification frontier is not mature. Currently the only way of verifying
  an AI development pause with extremely high assurance between the US and China would probably
  require datacenters to be powered down". The authors also "believe the verification problem is
  inherently defense dominant".
- **Two problems:** (1) "Verifying that known compute is compliant". (2) "Verifying that unknown
  compute is inconsequential". The Covert Projects supplement estimates a median of "about 0.5% of
  the world's AI-relevant compute (80% CI: 0.1% to 1.4%)" as dark compute at deal start.
- **Claim (what is verified):**
  - Phase 1: know how much compute exists and who owns it ("doesn't prioritize knowing where this
    compute is, or what it is being used for").
  - Phase 2: a mutual compute declaration, a supply-chain audit, and an "inference-only retrofit" of
    datacenters above 10K H100e (said to be about 99% of compute). Smaller datacenters get
    "Reporting requirements for anything above an A100 ... Random spot checks."
  - Later: R&D workload verification, splitting "Workload Approval" (rules) from "Workload
    Verification" (declared equals actual).
- **Mechanism (inference-only retrofit):**
  - remove most east-west (backend) networking;
  - fit "simple, passive network taps on the frontend network" that copy all I/O to a
    "recomputation server";
  - force workloads into "discrete and reproducible packets";
  - recompute random samples;
  - add physical security;
  - bound side channels and use "periodic memory wiping (probably through forced memorization)".
  An optional upgrade is "secure network gateways". The plan does "not verify that spare compute
  isn't used for unapproved workloads (because this seems very challenging)". Instead it ensures
  that "the only persisting results ... are verified inference outputs".
- **Crypto vs assumed:** mostly statistical rather than cryptographic. The detection math gives
  P(undetected) = (1−C)^N_fake (Appendix A.2; the authors say it matches Rinberg et al. 2025).
  Verifier-issued random seeds are proposed so the prover cannot game randomness. ZKPs are listed
  as an alternative, "currently somewhat speculative". **Assumed:**
  - recomputation-server integrity ("an extremely important aspect");
  - correct tap installation;
  - physical security;
  - SL5 security, which Security in Plan A calls "viable with extreme effort; this is our low
    confidence best guess. It may turn out to be impossible".
  Trust in the taps rests on simplicity ("essentially a piece of glass splitting optical
  signals"). The recomputation server is "more complicated and thus harder to trust by default".
- **Adversary:** the other state party (US vs China), including state-directed covert projects and
  "internal rogue compute uses" by operators.
- **Metrics:** "assurance curve" (coverage × confidence), execution difficulty, preparation, privacy,
  economic cost, scope. Human methods (whistleblowers, embedded auditors) are explicitly "not ...
  load-bearing".
- **Built:** nothing by AIFP itself. The supplement is a plan and a scenario. Build status is
  tracked externally by Amodo's SitRep (§3).
- **Weaknesses (authors):**
  - Research titration "is therefore a weaker part of the plan that we are worried about".
  - Compression attacks beyond 2–4× may be detectable, but cheap quantization "might go
    undetected" (Security in Plan A, fn. 6).
  - The authors are "not confident in the modelling" of datacenter-size concentration.

---

## 3. Amodo Design

Programme page: https://amododesign.com/ai-verification/. Its stated goal is "to make it inevitable
that verification mechanisms are built". "Underway now" lists verification primitives (taps,
memory wipes, side-channel and power analysis), "Whole-system pilots" (tap plus recomputation), and
"The Side Channel Cloud", a 32-GPU instrumented cluster open to researchers (https://sidechannel.cloud/).
GitHub (`gh api users/Amodo-Design/repos`):
- `Inference-Recomputation-Prototype` (DiFR; releases v0.1.0 and v0.2.0, 2026-09-25);
- `Memory-Accounting` and `Memory-Accounting-PoC` (2026-11-24);
- `PoSE-Memory-Wiping` ("GPU-accelerated Proof of Secure Erasure (PoSE-DB) for NVMe disks");
- `FlashProve` (a fork of `anthropics/FlashProve`);
- `LVHEM_EXPLAINER`;
- hardware tooling (`PSRR-Injector-Board`, `WireViz`, `flexheg_rpicam-apps`).

### 3a. Plan A Verification SitRep

- **Version 1:** "Plan A Verification SitRep", Amodo Design Team, dated 30 June 2026
  (https://amododesign.com/notes/2026-06-30-plan-a-verification-sitrep/). It grades each Plan A
  inference-only sub-measure as "Active effort" (5), "Not started" (5) or "Not on track" (6).
- **Current version:** an undated page fetched 2026-11-30
  (https://amododesign.com/ai-verification/plan-a-sitrep/) shows 4 / 6 / 7. It adds "Not on track:
  Path from the storage bank to the inference units" and re-grades memory wipes as "Uncertain".
  Legend: "Active effort: ... You should not rely on any of the points happening successfully yet";
  "Not on track: There is not yet an active R&D effort and we are concerned that it is a research
  problem that won't be easily solved".
- **Active effort:** passive optical TAPs (shown at 400G; "we haven't seen demos at 800 and
  1600G"), recomputation capture, workarounds for inference reproducibility (DiFR), and
  recomputation algorithms (TOPLOC, DiFR).
- **Not started:** new TAP types, a reproducible inference stack, network reproducibility ("could
  be hard"), frontier recomputation algorithms, and recomputation red-teaming.
- **Not on track:** recomputation-server security (it "needs to sit within the prover's data
  centre"), TAP installation assurance ("10s-100s of thousands of cables"), integrity of
  verification reporting ("has not been explored"), physical security and audits ("little work on
  exactly how one inspects compute"), side-channel mitigation, and side-channel wardens.
- **Observation (this survey):** Lucid's testbed post explicitly positions itself against these
  "not on track" items (§1d).

### 3b. Prototypes (technical notes)

- **Stage 1** (2026-06-29, https://amododesign.com/notes/2026-06-29-inference-verification-prototype/):
  - **Setup:** DiFR (Karvonen et al., arXiv 2511.20621) on an HPE Cray XD670 with 8×H100, prover
    on GPUs 0–3 and verifier on 4–7. The verifier recomputes logits and compares "logit
    difference" against a static threshold.
  - **Gaps the authors list:** the seed is set by the prover; DiFR works only with vLLM's
    Gumbel-max sampling; outputs are briefly visible before verification fails; the static
    threshold needs per-model calibration; "This demo ignores completeness".
- **Scaling** (2026-09-02): an asynchronous ledger-based architecture on Kubernetes. Asynchronous
  mode "relaxes the verification claim ... The system now detects cheating, rather than blocking it".
- **Network TAP** (2026-09-15, https://amododesign.com/notes/2026-09-15-network-tap-inference-verification/):
  - **Setup:** a passive optical TAP on the prover's single link. A traffic whitelist covers ARP,
    health checks every 30 s ±5 s and similar.
  - **Result:** "We successfully verified 800 inference requests, sent at a concurrency of 32,
    whilst flooding the tapped link with 1 Gbps of irrelevant traffic."
  - **Covert channels:** health-check timing alone allows "~23.25 bits per health check ... ~8.37
    KB per day", and NTP timestamp fractions are "a long-established covert channel".
  - **Conclusion:** the TAP "will need to be 'active'" and therefore "mutually trusted".
- **Memory accounting** (TN-013, 2026-11-24, https://amododesign.com/notes/2026-11-24-memory-accounting/):
  - **Method:** timed hash-chain challenges (128 links of 1 MiB matmul-and-hash) on one H200 NVL,
    with incompressible encoding of the declared HBM contents and pseudorandom filler for "empty"
    memory.
  - **Projected result:** "With 10 million challenges ... detects a prover that does not hold 1%
    of the declared data, with a false positive rate and a false negative rate of at most 1 in
    1,000,000,000."
  - **Limits stated:** scratch memory holds decoded plaintext; GPU cache vs HBM cannot be
    distinguished; 34 spare bits per 1,024-bit row (4.39 GiB) are usable by the prover; the
    prover's mean wait is "not yet" tested.
- **Memory wipes** (TN-012, 2026-10-02): extends wiping to the BlueField-3 DPU and BMC ("the DPU can
  be wiped in under 2 hours").

### 3c. Dutch government experiment (2026-10-28)

Source: https://amododesign.com/dutch-government-ai-verification-experiment/ (Amodo Design Team, 6
November 2026). Press: NRC, 5 November 2026 (linked from that page; we did not open the NRC
article).

- **Claim tested:** "this cluster may only serve Qwen 2.5 7B". This was taken as standing for both
  inference-not-training and approved-model-only.
- **Roles:** the Dutch government was the prover. Amodo was the verifier and installed "an
  inference verification (recomputation) processor" in a government test lab in The Hague,
  "Under the supervision of the SSC-ICT".
- **Result:** the prover also served an "illegal" Qwen 2.5 1.5B. A response claimed as 7B but
  served by 1.5B matched "only ... 58% of its tokens, so it is flagged as a fail; responses from the
  approved model match 100%."
- **Trust (authors):** "the packets were forwarded using a prover-controlled network switch. In
  future instantiations, this system will use a mutually trusted network certifier". Next steps:
  ZKP-based verification ("Amodo already has an early demo") and "formally verified and open-source
  network certifiers" (Amodo and FLI). The authors describe it as an "early step" that "showed the
  principles", with "a lot more work to do to make this both mutually trustable and adversarially
  robust".
- **Context:** the page says Dutch PM Rob Jetten presented a "research agenda for AI Compute
  Verification" at a UN General Assembly event in September 2026, and excerpts "Research Priorities
  for AI Compute Verification". We could not locate that document itself. The Dutch cabinet's AI
  letter of 6 November 2026 (https://open.overheid.nl/documenten/71d01478-bff7-4fc9-bbed-c72d350d0211/file)
  mentions developing "verificatiemechanismen" with middle powers, but we found no description of
  the experiment in it.
- **Observation (this survey):** the adversary model was cooperative (prover-controlled
  forwarding). The experiment showed that recomputation can detect model substitution. It did not
  show completeness or tamper-resistance, and the authors do not claim it did.

---

## 4. Treaty-verification research (policy and research groups)

### 4.1 MIRI TGT: Scher & Thiergart, "Mechanisms to Verify International Agreements About AI Development"

arXiv 2506.15867 (v1 2025-06-18). The PDF title page is dated "November 2024", and the MIRI TGT
listing gives 2024-11-27 (https://techgov.intelligence.org/research).

- **Claim:** an overview of verification for three illustrative goals: "locating AI compute",
  "verifying that some known compute is not being used for a large training run", and "verifying the
  authenticity of model evaluations". It includes rough feasibility and R&D timelines.
- **Adversary:** "attempts to subvert verification regimes are coming from well-resourced state
  actors".
- **Approach:**
  - Location: "Low-tech physical inspections" or on-chip remote location attestation via response
    times. "the main security issue is protecting a chip's private key".
  - The authors favour tracking chips over detecting secret datacenters.
  - Distributed training "poses significant issues for compute exclusion" (e.g., 5,000-chip
    sites).
- **Key stance:** "increased access (e.g., physical inspections of data centers) can often
  substitute for these technical approaches."

### 4.2 MIRI TGT draft treaty: Scher, Abecassis, Barnett, Abeyta, "An International Agreement to Prevent the Premature Creation of Artificial Superintelligence"

arXiv 2511.10783 (v1 2025-11-13, v3 current). The paper says it was "presented at the Second
IASEAI Conference (IASEAI'26)". AI 2040's Plan S cites it as the treaty model.

- **Claim:**
  - Training above the "Strict Threshold" (10^24 FLOP) is banned. Runs above the "Monitored
    Threshold" (10^22 FLOP) need approval by US and PRC inspectors physically present.
  - Clusters above 16 H100-equivalents must be consolidated into declared facilities (Art. V).
  - Chip production is monitored (Art. VI).
  - Art. VII "Chip Use Verification": "continuous on-site verification", with inspectors,
    tamper-proof cameras, power, thermal and network measurement, on-chip mechanisms "including
    ... remote deactivation", workload declaration, and "Rerunning of declared workloads".
  - Art. VII.3: if assurance is insufficient, "AI hardware must be powered off".
  - Restricted research and its verification (Arts. VIII–IX); challenge inspections (Art. X).
- **Trust:** a Coalition Technical Body (CTB) and inspectors. The text is explicitly
  precedent-driven (INF, START I, IAEA, CWC).
- **Weaknesses (authors):** "there does not yet exist the political will". Advances in capabilities
  or methods "could hurt its efficacy". It "risks leaking sensitive information due to
  verification" and "creates some pathways for authoritarian risk".

### 4.3 MIRI TGT, 2026

- **Naci Cankaya, "A System Overview for Near-Term, Low-Trust AI Compute Verification"**
  (working paper, 2026-06-23,
  https://techgov.intelligence.org/research/a-system-overview-for-near-term-low-trust-ai-compute-verification;
  PDF https://intelligence.org/wp-content/uploads/2026/06/A-system-overview-for-near-term-low-trust-AI-compute-verification.pdf).
  It uses "network taps and recomputation ... via unilaterally trusted compute provided by both
  the prover and verifier, with the results cross-checked". We read the abstract only.
- **Aaron Scher, "Verifying Restrictions on Frontier AI Research"** (arXiv 2606.28694, 2026-06-27;
  ICML 2026 TAIG workshop per the MIRI page).
- **"Bit-Exact AI Inference Verification Without Performance Tradeoffs"** (arXiv 2606.00279, MIRI
  TGT listing 2026-06-05). It argues that apparent GPU non-determinism "is a consequence of rounding
  decisions that can be precisely predicted and reproduced". Attack vectors it names: "steganography,
  unreported modification of inference software, and covert computation via unreported batch
  elements". This bears directly on the reproducibility items Amodo grades "Not started".
- **Cankaya, Kryś, Ng, Marks, Krückel, "Fingerprinting All AI Cluster I/O Without Mutually Trusted
  Processors"** (arXiv 2606.10724, 2026-06-09). Taps hash all I/O on wires that leave the cluster,
  and the auditor later challenges preimages for a privacy-preserving facility to check. A "Secure
  Gateway Device" erases analogue, timing and steganographic channels. Cankaya's research note
  estimates north-south taps at "< 0.01% of the monitored data center upfront"
  (https://nacicankaya.substack.com/p/research-note-the-fundamentals-and).

### 4.4 RAND: Baker, Kulp, Marks, Brundage, Heim, "Verifying International Agreements on AI: Six Layers of Verification"

arXiv 2507.15916 (v1 2025-07-21); RAND working paper WR-A4077-1
(https://www.rand.org/pubs/working_papers/WRA4077-1.html). This is the "Baker" report the brief
asked about. It exists.

- **Claim:** "states could eventually verify compliance by using six largely independent
  verification approaches with substantial redundancy". The six layers are: (1) on-chip security
  features; (2) off-chip network taps ("e.g. 'FlexHEGs'"); (3) off-chip analog sensors (e.g., power);
  (4) whistleblower programs; (5) personnel interviews; (6) national intelligence. Scope is
  development and deployment "that uses thousands of high-end AI chips".
- **Weaknesses (authors' table):**
  - On-chip features "Pos[e] unsolved technical problems and severe security challenges (e.g.,
    untrusted suppliers)".
  - Taps pose "technical, logistical, and security challenges. Strongest versions need redesigned
    chip-adjacent hardware".
  - Analog sensors pose "unsolved technical problems".
  - The layers "require guardrails to protect against abuse and power concentration, and many of
    these technologies have yet to be built or stress-tested."

### 4.5 Wasil, Reed, Miller, Barnett, "Verification methods for international AI agreements"

arXiv 2408.16074 (2024-08-28). It covers 10 methods in three classes: national technical means,
access-dependent methods and hardware-dependent methods. Targets are unauthorized training and
unauthorized datacenters. For each method it gives precedents and "possible evasion techniques".
The companion paper on dual-use agreement case studies is arXiv 2409.02779.

### 4.6 Ansari, "Hardware-Level Governance of AI Compute: A Feasibility Taxonomy" (arXiv 2604.04712)

University of Chester, v1 2026-04-06.

- **Taxonomy:** 20 mechanisms (M1–M7 monitoring, V1–V6 verification, E1–E7 enforcement) on a
  four-point scale tied to technology readiness levels (TRL).
- **Main finding:** "the mechanisms most needed for treaty verification, including on-chip compute
  metering, cryptographic proof-of-training, and hardware-embedded enforcement, are also the least
  mature".
- **Location tracking (M6):** "near-term (for software-based delay methods); requires R&D (for
  hardware-integrated solutions with strong tamper resistance)".
- **Recommended standard:** tamper-evident "IAEA"-style assurance rather than tamper-proofing.
- **Observation (this survey):** it is a single-author synthesis of the secondary literature. We
  found no new experiments in it.

### 4.7 Other groups (location verification, on-chip mechanisms, auditing)

- **IAPS:** Brass & Aarne, "Location Verification for AI Chips" (2024 report, May 2025 brief,
  https://www.iaps.ai/research/location-verification-for-ai-chips). The brief reports "A
  rudimentary version of location verification of Nvidia H100 chips has already been successfully
  prototyped" (ping-location.info), bounding a chip to "within 300 miles of Singapore". It says
  vendor implementation "could likely be completed within six months". Limits it states: chips in
  transit or storage "could not verify their location".
- **CSET:** "Tracking AI Chips" (September 2026, https://cset.georgetown.edu/publication/tracking-ai-chips/).
  Its cost model finds PLV "more cost-effective than physical inspections". It recommends a
  "flexible location verification approach" at first and lists adversarial obfuscation and
  offline chips as limits.
- **CNAS:** Aarne, Fist, Withers, "Secure, Governable Chips" (2024,
  https://www.cnas.org/publications/reports/secure-governable-chips). On-chip governance mechanisms
  built around a hardened security module and operating licences. "Existing technologies need to
  be hardened before they can be relied upon in adversarial settings". We read only the summary
  page.
- **Oxford AIGI:** Harack et al., "Verification for International AI Governance" (July 2025,
  https://aigi.ox.ac.uk/wp-content/uploads/2025/07/Verification_for_International_AI_Governance.pdf).
  "many AI agreements could be implemented verifiably today". We read the summary only (via
  search snippet and Lucid's citation).
- **AVERI:** "Frontier AI Auditing" (January 2026, https://www.averi.org/ourwork/frontier-ai-auditing).
  Four AI Assurance Levels. Lucid quotes AAL-4 as "treaty-grade" (§1d). This is an auditing
  framework, not compute verification.
- **Other 2026 arXiv:**
  - Koopmanschap & Barten, "How to Catch a GPU" (2607.22619) is a control-regime taxonomy that
    finds that "more focus is placed on preventing escape from the control regime" than on
    acquisition and detection.
  - Li Gan, "Agreements Have a Clock" (2611.04272) is a game-theoretic model.
  - Kimpson, "Verifying Declared AI Workloads from GPU Supply Current" (2611.29982) uses a Rogowski
    coil and 23.4 h of current data. A one-class model "flags at least 99.9% of windows of
    prohibited training, including training hidden by the five evasion strategies". This is a
    measured analog-sensor result relevant to Baker layer 3.
- **SPAR:** Fall 2026 project "Verification Evidence for Compute Governance: What Inspection Regimes
  Actually Detect" (https://sparai.org/projects/f26/reczlfToH8JjTEb9f/). Its premise: "Compute
  governance proposals assume detection probabilities that nobody has estimated". It plans a
  safeguards (IAEA) comparison. The Spring 2026 project "Interconnect limits for verification of AI
  agreements" (https://sparai.org/projects/sp26/recJICFvw2II7VNmh/) covers the "Networking
  Equipment Interconnect Limits" mechanism. Both are projects with fellows; we found no outputs yet.
- **AI Safety Tracks:** an intermediate verification course in five modules
  (https://aisafetytracks.com/tracks/verification). It assigns MIRI's draft treaty and AI 2040 as
  readings. It is a curriculum, not a proposal.
- **GovAI:** we found no 2025–26 GovAI paper specifically on compute treaty verification in this
  pass. Lennart Heim, a frequent GovAI author, is a co-author of the RAND six-layers paper under a
  RAND affiliation.

---

## 5. Cross-cutting comparison (short)

| System | Question answered | Root of trust | What is cryptographic | Status (own words / evidence) |
|---|---|---|---|---|
| Lucid Sovereignty Certs | where (radius around anchors) | CPU TEE/TPM vendor, anchors, Endorser | quote binding, signed receipts, signed VAR | "Draft" 0.1.0; no code |
| Lucid Akashi | which model produced this reply | FlashProve soundness, beacon, log monitors | receipts, Merkle log, zkSNARK | "Working prototype", 1 model |
| Lucid AIAB | what admitted inference said (classified) | SEV-SNP + Tinfoil host, measured image | attestation, dual-signed plans, signed reports | DRAFT v0.5; live prototype |
| AI 2040 Plan A | inference-only, then declared-workload match | taps (simple), recomputation server (hard), physical security | little: seeds, optional ZK; mostly sampling statistics | plan / scenario |
| Amodo prototypes | model served equals declared; memory holds declared data | prover-controlled forwarding (Dutch test); verifier server | hashes in memory challenges; none in DiFR | demos on 1 server; open code |
| MIRI treaty Art. VII | no training above thresholds; no restricted research | inspectors, CTB, cameras, on-chip mechanisms | unspecified | draft treaty text |
| RAND six layers | compliance with redundancy | per layer; layers 4–6 personnel | on-chip attestation, logging | framework; "yet to be built" |

**Observation (this survey):**
- Every built artifact here assumes that the prover's network or proxy is honest, or else
  relies on a single vendor's TEE. The authors say so themselves (Amodo: "prover-controlled
  network switch"; Lucid AIAB: "Direct inference access ... may bypass observation").
- None demonstrates *completeness*, meaning that no other workload ran. That is the property Plan
  A's "only persisting results are verified inference outputs" requires, and Amodo grades its
  supporting items "Not on track".

---

## Open questions / could not verify

- **Sovereignty Certificates:**
  - How is the Attester's send-time clock trusted?
  - How are the TEE's location and the accelerators' location bound together?
  - What are the "Quality Attribute Scenarios" the threat model cites (§8, reference 5)?
  - Who are the working group members (none are named)?
  - Is there any implementation? The atlas says none as of September 2026, and we found none.
- **Lucid's European testbed:** the host institute is not named in the post, and no red-team
  results are published yet. "Validation cluster" at lucidcomputing.ai/validation-cluster served
  only navigation text to our fetch, and /overview returned almost nothing (likely client-rendered).
- **AIAB:** the enclave README says the source repo is private, but the repo now appears public. We
  did not reconcile this, and we did not run the code.
- **AI 2040:**
  - The publication and version dates of the Verification Plan supplement are not shown in the
    fetched text. A third-party repo (github.com/AnonRish/ai-2040-verification) dates it "July
    2026"; we did not confirm this.
  - We did not read the "Explaining Plan A (and S and...)" essay, which is client-rendered and
    returned 16 words. Plan S+ is mentioned only in the changelog.
- **Amodo:**
  - We could not find the Dutch "Research Priorities for AI Compute Verification" document. We did
    not open the NRC article or the TIME (2026-08-16) and 80,000 Hours (2026-10-23) pieces.
  - The current SitRep page has no visible date.
  - We did not read the source of `Inference-Recomputation-Prototype` or `Memory-Accounting`. Our
    descriptions come from the technical notes.
- **Not opened beyond abstract or summary:** Cankaya MIRI working paper (PDF), Scher 2606.28694,
  2606.00279, 2607.22619, 2611.04272, CNAS report body, Oxford AIGI report body, AVERI paper.
- **GovAI:** no dedicated 2025–26 compute treaty-verification output identified. This may be a gap
  in our search.

## Papers to archive

- https://arxiv.org/pdf/2506.15867 (Scher & Thiergart, Mechanisms to Verify International Agreements About AI Development)
- https://arxiv.org/pdf/2511.10783 (Scher, Abecassis, Barnett, Abeyta, International Agreement to Prevent Premature ASI)
- https://arxiv.org/pdf/2507.15916 (Baker et al., Six Layers of Verification)
- https://arxiv.org/pdf/2408.16074 (Wasil et al., Verification methods for international AI agreements)
- https://arxiv.org/pdf/2604.04712 (Ansari, Hardware-Level Governance feasibility taxonomy)
- https://arxiv.org/pdf/2606.10724 (Cankaya et al., Fingerprinting All AI Cluster I/O)
- https://arxiv.org/pdf/2606.00279 (Bit-Exact AI Inference Verification)
- https://arxiv.org/pdf/2606.28694 (Scher, Verifying Restrictions on Frontier AI Research)
- https://arxiv.org/pdf/2607.22619 (Koopmanschap & Barten, How to Catch a GPU)
- https://arxiv.org/pdf/2611.29982 (Kimpson, Verifying Declared AI Workloads from GPU Supply Current)
- https://arxiv.org/pdf/2611.04272 (Gan, Agreements Have a Clock)
- https://arxiv.org/pdf/2511.20621 (Karvonen et al., DiFR)
- https://arxiv.org/pdf/2501.16007 (Ong et al., TOPLOC)
- https://intelligence.org/wp-content/uploads/2026/06/A-system-overview-for-near-term-low-trust-AI-compute-verification.pdf
- https://aigi.ox.ac.uk/wp-content/uploads/2025/07/Verification_for_International_AI_Governance.pdf
- https://cset.georgetown.edu/wp-content/uploads/CSET-Tracking-AI-Chips.pdf
- https://ai-2040.com/AI-2040.pdf (versioned PDF of the scenario, including the Plan S chapter)

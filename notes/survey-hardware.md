# Survey notes: hardware mechanisms for verifying AI datacenter activity

Slice: hardware-enabled governance mechanisms (HEMs), chip location verification, GPU and
confidential-computing (CC) attestation and its known attacks, and compute accounting / workload
classification. All sources were opened on 2026-11-30 unless marked otherwise. arXiv IDs were checked
against the arXiv API (title and authors match). Where we could not open a source, we say so and do not
describe its content.

Conventions used below:
- **Verifies**: the claim a verifier ends up believing.
- **Threat model**: who the adversary is (operator / chip owner, state, insider, vendor).
- **Trust**: who must trust what.
- **Crypto vs assumed**: what rests on cryptography and what rests on tamper resistance, inspection, or
  honest firmware.
- **Status**: built / deployed / prototyped / proposed.
- **Weaknesses**: stated by the authors, then from published attacks.
- Text marked *(our analysis)* is our inference, not a claim made by the cited source.

---

## 0. Cross-cutting picture

Every mechanism in this slice comes down to two assumptions:

1. **A per-chip secret key that the chip owner cannot extract or misuse** (an attestation / identity key,
   a license-verification key, or a guarantee-processor key). Remote attestation, location pings, signed
   usage logs, and offline licenses all rely on it. RFC 9334 says so in general terms: if the Attester or
   the key-provisioning process is compromised, "attackers can forge Evidence"
   (RFC 9334 §12.1, Jan 2023, https://www.rfc-editor.org/rfc/rfc9334.txt).
2. **The measurement path is honest**: the firmware or guarantee processor reports what the chip actually
   did, and the reported quantity (FLOP, clock cycles, bandwidth, power) actually tracks the activity the
   rule is about.

Commercial CC products put **sophisticated physical attacks out of scope** (NVIDIA whitepaper
WP-12554-001 v1.3, Aug 2025; Intel and AMD statements quoted by the TEE.fail, WireTap and Battering RAM
authors, 2025). A datacenter-verification setting is the case where the adversary *is* the party with
physical custody. The authors of the governance proposals know this. CNAS (Aarne, Fist, Withers 2024),
RAND (Kulp et al. 2024), Petrie (2024), O'Gara et al. (2025) and FlexHEG (Petrie, Aarne et al. 2025) all
name tamper resistance as the main open problem. The 2025 memory-interposer attacks are concrete
evidence of the gap on the CPU side.

---

## 1. Hardware-enabled governance mechanisms (HEMs)

### 1.1 CNAS, "Secure, Governable Chips" (Aarne, Fist, Withers, Jan 8 2024)

Source: https://www.cnas.org/publications/reports/secure-governable-chips
(PDF: https://s3.us-east-1.amazonaws.com/files.cnas.org/documents/CNAS-Report-Tech-Secure-Chips-Jan-24-finalb.pdf).
The report was published by **CNAS** (Center for a New American Security), not IAPS, although it is
sometimes cited alongside IAPS work; Onni Aarne is listed as a consultant on the report.

- **Verifies / enforces**: two mechanism families. (a) "Verification": the chip's user makes claims a
  third party can check, e.g. "quantity of computation or the dataset used in a particular training run",
  enabled by a TEE. (b) "Operating licenses": a dedicated security module "links the functioning of the
  chip to a periodically renewed license key from the manufacturer (or a regulator)". The report also
  covers location verification by landmark round-trip time (RTT). The example architecture is a hardened
  security module that blocks operation unless firmware/software is valid and up to date, plus an
  up-to-date chip-specific license where one applies.
- **Threat model**: three contexts. *Minimally adversarial* (attackers "do not spend much on attacks, and
  are very averse to being discovered"), *covertly adversarial* (substantial resources, but want to avoid
  being caught), *openly adversarial* (very significant resources, indifferent to discovery). The
  adversary is the chip owner/user, possibly state-backed.
- **Trust**: the license issuer (manufacturer or regulator) and the chip vendor's security module; for
  adversarial contexts, also inspections ("some form of inspections to ensure these chips are not
  tampered with, where required") and an ownership-tracking registry.
- **Crypto vs assumed**: license signatures and attestation are cryptographic. Key secrecy and correct
  enforcement rest on the security module resisting physical attack. The report says commercial versions
  "are not typically designed to defend against a well-resourced attacker with physical access."
- **Status**: proposal. It notes many building blocks already exist (H100 security module and "NVIDIA
  Confidential Computing"; Intel/IBM commercial hardware licensing). It estimates adequate hardware
  security could take "as little as 18 months of involved technical effort (and up to 4 years)". It
  recommends a NIST-led interagency working group and "advance export market commitments".
- **Weaknesses (authors)**: tamper-evidence, then tamper-proofing, is "the primary technical challenge".
  The H100 "may not support all of the mechanisms required ... even with appropriate firmware updates".
  The report says security modules must not become "back doors" and argues for privacy-preserving
  verification over monitoring.

### 1.2 RAND, "Hardware-Enabled Governance Mechanisms" (Kulp, Gonzales, Smith, Heim, Puri, Vermeer, Winkelman; WR-A3056-1, published Jan 18 2024)

Source: https://www.rand.org/pubs/working_papers/WRA3056-1.html (PDF:
https://www.rand.org/content/dam/rand/pubs/working_papers/WRA3000/WRA3056-1/RAND_WRA3056-1.pdf).
It was written as a response to BIS's Oct 17 2023 Interim Final Rule request for comment.

- **Verifies / enforces**: two HEMs.
  - **Offline Licensing**: renewable licenses that authorize use of certain hardware features. Example:
    a license grants a compute budget (e.g. 10^18 operations) to a GPU identified by serial number. Once
    the budget is spent, the GPU refuses the operation or "fall[s] back to 1 percent of its full
    computational performance". Licenses are authenticated messages that need "neither a network
    connection ... nor any messages to be sent by the GPU". The paper makes no recommendation on who
    issues licenses.
  - **Fixed Set**: prevents aggregation into large clusters by limiting high-bandwidth communication to
    a preauthorized pod (tentatively fewer than 65 GPUs) and capping bandwidth outside the pod. It is
    aimed partly at consumer GPUs.
- **Threat model**: adversaries with physical possession of chips (states, smugglers). There is a
  chapter on physical attack vectors (noninvasive incl. side-channel analysis, semi-invasive, fully
  invasive) and threat-actor return-on-investment.
- **Trust**: the license issuer; the GPU vendor's on-chip enforcement logic; layered anti-tamper
  measures.
- **Crypto vs assumed**: license authentication is cryptographic. Correct metering and enforcement
  assume protected circuitry is intact. The authors say anti-tamper measures "would not be
  insurmountable for a determined and well-resourced adversary" but can raise cost and leave evidence.
- **Status**: proposal.
- **Weaknesses (authors)**: HEMs "rely on protected circuitry that must be fully functional on the chip
  and therefore could be circumvented or tampered with". They add cost and lead time. For Fixed Set,
  communication-efficient / decentralized training could undercut bandwidth caps (they mention limits
  "possibly to a rate as low as 1 GB/s", which may hurt hosted inference). The mechanism "hinges on the
  ability to restrict high-bandwidth communication to selected, verified devices". Summary: HEMs are
  "not yet a surefire solution" and "may never be secure enough to completely substitute for all current
  compute export controls".
- Follow-up: RAND workshop proceedings CF-A3056-1 (April 2024 workshop with 13 experts),
  https://www.rand.org/pubs/conf_proceedings/CFA3056-1.html. *Not opened; seen only as a search result.*

### 1.3 Petrie, "Near-Term Enforcement of AI Chip Export Controls Using A Firmware-Based Design for Offline Licensing" (arXiv:2404.18308, Apr 2024)

Source: https://arxiv.org/abs/2404.18308

- **Verifies / enforces**: the chip runs only while it holds an unused regulator license. The usage
  metric is **clock cycles** (the example license enables 10^15 cycles for one chip), chosen because
  every chip counts them and several clocks can be cross-checked for tampering.
- **Requirements**: firmware verification, firmware rollback protection, and secure non-volatile memory.
  The paper says public documentation (H100 NVL product brief: CEC secure boot with "code
  authentication, rollback protection and key revocation") suggests the H100 already has these.
- **Threat model**: chip owners trying to reuse licenses, roll back firmware, tamper with clock signals,
  or hoard licenses.
- **Crypto vs assumed**: license signatures and the monotonic counters are cryptographic or
  hardware-ratchet based. Accurate cycle counting assumes no physical tampering.
- **Status**: design. The paper estimates deployment "within a year" on existing chips via firmware.
- **Weaknesses (author)**: "Without additional hardware modifications, the system is susceptible to
  physical hardware attacks", which "might require expensive equipment and could be difficult to reliably
  apply to thousands of AI chips." Replay of old licenses is a risk if non-volatile memory can be
  restored, and the number of counter bits limits how many licenses one device can receive.

### 1.4 FlexHEG report series (2025)

- Part I: Petrie, Aarne, Ammann, Dalrymple, "Flexible Hardware-Enabled Guarantees for AI Compute",
  arXiv:2506.15093 (Jun 18 2025), https://arxiv.org/abs/2506.15093
- Part II: Petrie, Aarne, "Technical Options for Flexible Hardware-Enabled Guarantees",
  arXiv:2506.03409 (v3), https://arxiv.org/abs/2506.03409
- Part III: Aarne, Petrie, "International Security Applications of Flexible Hardware-Enabled
  Guarantees", arXiv:2506.15100, https://arxiv.org/abs/2506.15100
- Project site https://www.flexheg.com/ (JavaScript-only page; we got no content beyond the title).

- **Verifies / enforces**: arbitrary, updatable "guarantees" about accelerator use. Examples are FLOP
  used in training, privacy-preserving model evaluations, controlled deployment, compute limits, and
  automated safety-protocol enforcement. Two components: (1) an auditable, ideally open-source
  **Guarantee Processor** that monitors accelerator use and encrypts/authenticates outputs; (2) a
  **Secure Enclosure** around chip, memory and guarantee processor. On tampering, the enclosure wipes
  secrets and can optionally disable the chip. Part II focuses on an **"Interlock"** design that gives
  the guarantee processor direct access to the accelerator's data paths, "without requiring trust in the
  accelerator's internal" components.
- **Governance models (Part III)**: *verification-based* agreements (transparent compliance
  monitoring) and *ruleset-based* agreements (devices enforce multilaterally agreed rules; rule updates
  are signed by "some key states, or some large majority of all participating states"). Guarantee
  processors may be required to install updates every ~3 months or block the chip. "Baseline rulesets"
  apply if a license or ruleset expires.
- **Threat model**: robust "even from state-level adversaries"; the chip owner is untrusted; designed
  for parties who mutually distrust each other, including states. Tamper response is "fully
  self-contained ... to ensure there is no way to remotely trigger" it.
- **Trust**: open-source, auditable designs; a secured supply chain for enclosures and guarantee
  processors; whoever holds update/ruleset keys (from the chip owner up to "a quorum of states").
- **Crypto vs assumed**: attestation, encrypted receipts and signed updates are cryptographic. Everything
  depends on the enclosure being tamper-proof and on the guarantee-processor firmware being correct.
  Part I says the ruleset vision "requires tremendous trust that the mechanisms for doing so, as well as
  the update mechanism and the device's physical tamper protections, are all essentially flawless."
- **Status**: proposal plus early R&D. Part II mentions "an existing FlexHEG prototype" that uses
  high-resolution power measurement, and retrofit options (guarantee processor in a spare PCIe slot,
  third-party DMA to HBM). Part II estimates 3.7–7.9 years for integrated hardware to displace prior
  compute; retrofits could be faster. Recommended research directions: open-source guarantee-processor IP
  (extending OpenTitan / Caliptra; encouraging NVIDIA to open-source its GPU System Processor),
  protocols built on existing CC attestation, tamper-evidence for deployed accelerators (seals,
  cameras).
- **Weaknesses (authors, Part I)**: technically ambitious, with years of lead time. It can only govern
  the compute-intensive frontier. On-chip verification cannot see intent ("misuse ... depend[s] on what
  is done with the result of some computation"). Restricting future updates would need a formal language
  and a non-updatable bottom layer. Ruleset enforcement could be seen as violating sovereignty. The
  authors recommend complementing FlexHEG with inspections, whistleblowers, national technical means and
  intelligence.

### 1.5 O'Gara, Kulp, Hodgkins, Petrie, Immler, Aysu, Basu, Bhasin, Picek, Srivastava, "Hardware-Enabled Mechanisms for Verifying Responsible AI Development" (arXiv:2505.03742, 2025)

Source: https://arxiv.org/abs/2505.03742. Workshop-based list of open questions; several co-authors are
hardware-security researchers.

- Lists verifiable properties (compute quantity, cluster configuration, location) and policy enforcement.
- On location: TEEs could sign unique ping messages so a landmark can measure RTT (citing Brass and
  Aarne 2024). The private key "is stored only in the TEE", and the public key should sit in a registry
  tied to an ownership record. For strongest security the key pair should be **generated on-device**.
- Stated limit: current TEE physical security "is not designed to address threats from untrusted
  hardware operators or inspection-free operation". Tamper-proofing research is "essential".
- Open question raised: how much chip state the secure processor needs (performance counters only, or
  VRAM introspection) for workload classification. More access means more attack surface and more
  confidentiality risk.

### 1.6 Shavit, "What does it take to catch a Chinchilla?" (arXiv:2303.11341, Mar 2023)

Source: https://arxiv.org/abs/2303.11341. An early detailed design that later HEM work builds on.

- **Verifies**: that no actor used large quantities of specialized ML chips for a rule-violating
  training run. It does this without revealing models, data or hyperparameters.
- **Mechanism**: (1) on-chip firmware occasionally saves (hashes of) weight snapshots; (2) the prover
  keeps enough training-run information to prove, Proof-of-Learning style, how snapshotted weights were
  produced; (3) supply-chain monitoring so no one can amass untracked chips. Verifiers sample chips for
  **physical inspection**, which checks serial numbers and on-chip logs and looks for signs of tampering.
- **Crypto vs assumed**: hashing and firmware authentication/attestation are cryptographic. The design
  relies on inspection to detect physical tampering ("most hardware attacks require physically damaging
  the chip in ways that would be nearly-impossible to hide"), on tamper-evident packaging, and on an
  unsolved Proof-of-Learning variant.
- **Status**: proposal / research agenda.
- **Weaknesses (author)**: it depends on large-scale training staying necessary for frontier capability.
  It covers only data-center accelerators. Hundreds of thousands of chips already sold lack the needed
  features and "may not be retrofittable nor even locatable", which sets a floor on the smallest
  detectable run.

### 1.7 Policy track: US Chip Security Act (119th Congress)

- **S.1705**, "Chip Security Act", introduced May 8 2025 by Sen. Cotton, referred to Senate Banking.
  Text: https://www.govinfo.gov/content/pkg/BILLS-119s1705is/html/BILLS-119s1705is.htm (opened).
  Congress.gov pages blocked our fetcher. Kagi-indexed text of
  https://www.congress.gov/bill/119th-congress/senate-bill/1705/text matches the govinfo text.
  - Within 180 days of enactment, Commerce "shall require any covered integrated circuit product to be
    outfitted with chip security mechanisms that implement location verification, using techniques that
    are feasible and appropriate on such date of enactment" before export, reexport, or in-country
    transfer. "Covered" means ECCN 3A090, 3A001.z, 4A090, 4A003.z and successors.
  - Exporters must report credible information of diversion, of relocation, or of "tampering or an
    attempt at tampering, including efforts to disable, spoof, manipulate, mislead or circumvent location
    verification mechanisms".
  - Within 1 year, Commerce with DoD assesses "secondary" mechanisms. If found appropriate, these are
    required within 2 years after the assessment.
  - Commerce may "maintain a record of covered integrated circuit products and include in the record
    the location and current end-user of each such product". This is effectively a **chip registry**.
- **H.R.3447**: House companion. The PDF is listed at
  https://www.congress.gov/119/bills/hr3447/BILLS-119hr3447ih.pdf (*not opened*; congress.gov blocked).
- **Status as of late Nov 2026**: Americans for Responsible Innovation (Jul 14 2026,
  https://ari.us/senate-ndaa-takes-major-step-to-strengthen-ai-chip-export-controls/) reported that the
  Senate FY27 NDAA manager's amendment includes the Chip Security Act together with the AI OVERWATCH Act
  and the MATCH Act. RealClearDefense (Nov 19 2026,
  https://www.realcleardefense.com/military-technology/articles/megaspeed-proves-congress-must-act-on-chip-security-2026-11-19)
  says Commerce "has not (yet) required location verification" and cites "SA 6683 (Chip Security Act)".
  The Hill (Nov 29 2026, https://thehill.com/homenews/house/6243925-trump-nvidia-ai-policy-clash/)
  says "The Senate has yet to pass the NDAA." **Not enacted as of these sources.** A reported 42-0 House
  Foreign Affairs Committee vote on Mar 26 2026 appears in search snippets only (*not verified*).

---

## 2. Location verification for chips

### 2.1 Brass and Aarne, "Location Verification for AI Chips" (IAPS, 2024; issue brief by Brass, May 2025)

Sources: https://www.iaps.ai/research/location-verification-for-ai-chips (issue brief, opened); full
report PDF https://www.iaps.ai/s/LocationVerificationforAIChips.pdf (opened; the squarespace asset
timestamp suggests June 2024).

- **Verifies**: an upper bound on the distance between a chip and a trusted landmark server. The chip
  signs a challenge with a per-chip key. The RTT, at most the speed of light in fiber, bounds distance.
  Example from the brief: a 1 ms response bounds the chip to 93 miles from the landmark. The goal is the
  "Anti-Smuggling Geolocation Problem": show a chip is *not* in a restricted region, which is easier
  than locating it exactly.
- **Threat model**: chip owners/smugglers trying to hide diversion. The report reuses CNAS's minimal /
  covert / open adversary categories.
- **Trust**: the chip's hardware root of trust (key secrecy); landmark operators ("the chip maker or a
  neutral U.S. entity ... under BIS-defined standards, with regular audits and spot physical
  inspections"); a chip registry linking keys to owners.
- **Crypto vs assumed**: challenge-response authentication is cryptographic. The distance bound is
  physics: a signal cannot arrive *earlier* than light allows. Everything else is assumed. The asset
  must keep its key secret ("the typical security assumptions that are relevant to all
  remote-attestation"), and landmarks must be honest and uncompromised.
- **Status**: proposal. The brief says "A rudimentary version of location verification of Nvidia H100
  chips has already been successfully prototyped", with a demo at ping-location.info (*that site did not
  respond to us*). It estimates a firmware update under $1M and 100–500 landmarks at about $25k each
  per year. It suggests integrating Caliptra.
- **Weaknesses (authors)**: an attack table. *Increasing delays* widens the uncertainty region, citing
  Gill et al. 2010: moves of up to 1,000 km with a 74% chance of avoiding detection. *Decreasing delays*
  needs dark fiber or faster links than the landmark model assumes. *Selective delay manipulation*
  needs knowledge of landmark locations. *Malicious landmark take-over* is especially risky if landmarks
  sit in adversary regions. Spoofing to a nearby location (e.g. Kaliningrad vs Gdansk, ~100 km) is easy;
  spoofing far away is hard. Chips in transit or storage cannot be verified. GPS is rejected as trivially
  spoofable. The FAQ says this is not geofencing and not a backdoor because the owner initiates it.

### 2.2 NVIDIA's position and opt-in fleet software (2025)

- NVIDIA blog, "No Backdoors. No Kill Switches. No Spyware." (Aug 5 2025,
  https://blogs.nvidia.com/blog/no-backdoors-no-kill-switches-no-spyware/). It states "NVIDIA GPUs do
  not and should not have kill switches and backdoors" and compares hardware kill switches to the
  Clipper Chip. It distinguishes user-controlled "optional software features" from hardware backdoors.
- NVIDIA blog, "Opt-In NVIDIA Software Enables Data Center Fleet Management" (Dec 10 2025,
  https://blogs.nvidia.com/blog/optional-data-center-fleet-management-software/). It describes an
  opt-in, customer-installed agent (to be open-sourced) that streams node-level telemetry to an NGC
  portal, with dashboards "globally or by compute zones — groups of nodes enrolled in the same physical or
  cloud locations". The software "cannot modify GPU configurations"; it is "read-only telemetry".
  "NVIDIA GPUs do not have hardware tracking technology, kill switches and backdoors." **The blog does
  not itself describe a latency-based location method.**
- CNBC (Dec 11 2025,
  https://www.cnbc.com/2025/12/11/nvidias-new-software-could-help-trace-where-its-ai-chips-end-up.html)
  calls it software "that could provide location verification". It quotes NVIDIA: "There is no kill
  switch ... It is read-only telemetry sent to NVIDIA". It notes the blog screenshot shows IP address
  and location. L. Olejnik (KCL) is quoted that the blog did not specify whether location "uses customer
  input, network data, cloud provider metadata, or other methods."
- Reuters (Dec 10 2025, "EXCLUSIVE: Nvidia builds location verification tech that could help fight chip
  smuggling",
  https://www.reuters.com/business/nvidia-builds-location-verification-tech-that-could-help-fight-chip-smuggling-2025-12-10/).
  *We could not open this article.* A search snippet says it involves confidential-computing
  capabilities and server-communication delay. Treat that detail as unverified until the article is
  read.
- *(our analysis)* The opt-in, owner-installed design fits the owner-cooperative "minimally adversarial"
  setting. It does not by itself give guarantees against an owner who declines to run it or who controls
  the network path.

### 2.3 Attacks and limitations specific to location verification

- **Key extraction / key transplant.** The distance bound authenticates the *key*, not the silicon. If
  the key is extracted, it can be placed in a device near a landmark while the chip runs elsewhere.
  O'Gara et al. (2505.03742) stress on-device key generation and TEE-only storage for this reason.
  Tee & Happel, "GPU Fingerprinting for Location Verification" (arXiv:2605.01930, May 2026,
  https://arxiv.org/abs/2605.01930), argue keys "can potentially be extracted by adversaries with
  physical access". They cite FIB and laser-scanning-microscope attacks, and NVIDIA's whitepaper scope
  exclusion (WP-12554-001 pp. 14–15). They propose hardware fingerprints (PUF-like timing variation)
  instead of keys and report "up to 100% re-identification accuracy in small-scale tests"
  (proof of concept only).
- **Relay.** *(our analysis)* A relay cannot make a distant chip appear *closer*: it only adds delay.
  Two relay problems remain. (a) The chip answering the ping need not be the chip doing the regulated
  work; location attests the key holder, not the workload. (b) Attestation evidence that is not bound to
  a specific host can be borrowed. TEE.fail (below) shows a concrete case: NVIDIA GPU attestation
  reports are "not bound to the identity of a specific CVM", so an attacker with an extracted CPU
  attestation key could "relay an attestation report from a spot GPU on another remote" machine.
- **Network-path manipulation.** Covered by IAPS (delay inflation, dark fiber, selective delay, landmark
  compromise). Any delay-based verifier needs landmarks very close to the claimed location.
- **Coverage gaps.** Chips in transit or storage (IAPS). An owner can simply never answer; Chip Security
  Act reporting duties and export-license terms are the intended backstop.

---

## 3. GPU and confidential-computing attestation

### 3.1 NVIDIA Hopper / Blackwell Confidential Computing

Primary sources:
- NVIDIA, "NVIDIA Secure AI with Blackwell and Hopper GPUs", whitepaper WP-12554-001 v1.3 (Aug 14 2025;
  v1.0 Jul 2023), https://docs.nvidia.com/nvidia-secure-ai-with-blackwell-and-hopper-gpus-whitepaper.pdf
- NVIDIA CC docs: CVM threat model
  https://docs.nvidia.com/confidential-computing/virtual-machines/v1.0.0/threat-model.md; Confidential
  Bare Metal threat model
  https://docs.nvidia.com/confidential-computing/bare-metal/v1.0.0/threat-model.md; supported platforms
  https://docs.nvidia.com/confidential-computing/virtual-machines/v1.0.0/supported-platforms.md;
  overview https://docs.nvidia.com/confidential-computing/overview.md
- Blackwell architecture page
  https://www.nvidia.com/en-us/data-center/technologies/blackwell-architecture/

What it is:
- **Purpose**: protect a tenant's (model owner's) code, weights and data *from the infrastructure
  operator and host software*. It does not prove workload properties to a third-party regulator.
  NVIDIA's use cases are model-asset protection, sensitive-data processing, and "sovereign AI".
- **Mechanism**: GPU identity key fused on die and verified by an on-die root of trust; secure boot of
  NVIDIA-signed firmware. 256-bit AES-GCM on GPU ingress/egress, with rolling IVs for replay protection
  (whitepaper pp. 15–16). On Hopper, CPU↔GPU traffic goes through encrypted **bounce buffers** in
  shared memory. On Blackwell, it can alternatively use **TDISP/IDE** (PCIe TEE Device Interface
  Security Protocol / Integrity and Data Encryption) when the CPU, any PCIe switch, firmware and driver
  support it. NVIDIA calls Blackwell "the first TEE-I/O capable GPU in the industry" with "inline
  protection over NVIDIA NVLink". The GPU must be paired with a CPU TEE: **Intel TDX** (Emerald Rapids,
  Granite Rapids) or **AMD SEV-SNP** (Milan, Genoa, Turin).
- **Modes** (whitepaper p. 13; CVM docs): single-GPU CC (Hopper, Blackwell). Hopper **Protected PCIe
  (PPCIe)** for 8-GPU HGX, where "data traffic between GPUs over NVLINK remains unencrypted". Blackwell
  multi-GPU CC with NVLink encrypted (up to 8 GPUs). Supported Blackwell list (v1.0.0 docs): RTX PRO
  6000 and B200. **B300 and GB300 are not listed** in the CVM supported-platforms page we opened.
  Confidential Bare Metal docs describe a Grace Blackwell baseline.
- **In CC-On mode**: BMC/management paths are reduced to "anonymous card health-only" data, JTAG is
  disabled, and performance counters are blocked unless the CC-DevTools mode is used (whitepaper p. 17;
  CVM threat model).
- **Threat model (whitepaper p. 14)**: in scope: software attacks, "basic physical attacks", software
  rollback, cryptographic attacks, data rollback/replay. **Out of scope: "sophisticated physical
  attacks" and denial of service.** CVM docs: "Invasive package probing and fault injection are outside
  this GPU threat model. CPU side-channel coverage follows the CPU vendor's model."
- **Trust (CVM docs table)**: tenant trusts the CPU vendor (TDX module / SEV-SNP firmware), NVIDIA (GPU
  hardware, root of trust, signed firmware, guest driver, reference values), and the verifier /
  key-release operators. The host, hypervisor and cloud operator are outside the boundary, but
  "availability remains dependent on the operator."
- **What CC mode does NOT protect (NVIDIA's own list)**:
  - vulnerable or malicious approved code ("Attestation does not establish that approved code is free
    of vulnerabilities");
  - availability;
  - invasive physical attacks and timing/cache/power side channels ("Filtering telemetry does not
    remove every side channel");
  - network/storage/RDMA paths;
  - Hopper PPCIe NVLink traffic;
  - MIG/MPS/GPUDirect RDMA (unsupported in CC);
  - end-user data from the model owner (Bare Metal mode);
  - on Grace Blackwell bare metal, C2C/CLink links are unencrypted and hardware PCIe IDE is
    unavailable.
  - Within GPU memory, "hardware access controls protect plaintext data; GPU memory encryption is not
    the protection mechanism". HBM contents are plaintext to anyone who can probe them physically.
- **Status**: shipping product (Hopper since 2023; Blackwell).
- *(our analysis)* For governance, CC gives (i) a vendor-rooted device identity and (ii) attestation of
  firmware/mode. Both are useful building blocks (CNAS, IAPS and FlexHEG Part II all propose building on
  them). But the threat model protects a *tenant against the operator*. Governance needs to protect a
  *verifier against the operator-owner*, who has physical custody, and physical attacks are exactly what
  is out of scope.

### 3.2 NVIDIA attestation services: NRAS, RIM, OCSP, nvtrust

- NVIDIA Attestation Suite = **NRAS** (Remote Attestation Service), **RIM Service** (Reference
  Integrity Manifests), **NVIDIA OCSP Service** (https://docs.nvidia.com/attestation/index.html).
- NRAS (https://docs.nvidia.com/attestation/cloud-services/latest/nras/nras_introduction.html)
  validates GPU evidence against reference values and issues signed **EAT** (Entity Attestation Token)
  results. It says it is deployed "in a secure, attested enclave in the cloud". Privacy notice: NVIDIA
  collects IP addresses and the GPU's unique identity and device certificates.
- **nvtrust** (https://github.com/NVIDIA/nvtrust, Apache-2.0, last push 2026-11-16): guest tools
  (Python Attestation SDK and Local GPU Verifier, now **deprecated** in favour of a C++ SDK and CLI),
  PPCIe verifier, and host tools for setting CC modes. GPU and NVSwitch attestation are supported, local
  or remote.
- **SPDM**: NVIDIA's bare-metal threat model says GPU RPC authenticated encryption "uses keys derived
  through Security Protocol and Data Model (SPDM)". (DMTF DSP0274 spec page: *not opened*; dmtf.org
  blocked our fetcher.)
- **Trust** *(our analysis)*: with remote NRAS, the relying party trusts NVIDIA's service plus NVIDIA's
  certificate chain and RIMs. With local verification, it still trusts NVIDIA's root certificates and
  reference values. In both cases the vendor is a trusted party. That matters for treaty settings where
  one party is headquartered in the same state as the vendor.
- **Mapping to IETF RATS (RFC 9334)**: the GPU is the Attester, NRAS or a local verifier is the
  Verifier, NVIDIA is Endorser and Reference Value Provider (certificates, RIMs), and the
  key-broker / tenant is the Relying Party. RFC 9334 defines "passport" and "background-check" topologies
  (§5.1–5.2) and, in §12.1, ties assurance to protection of the attester and of key provisioning.
- Independent analysis: Gu, Valdez, Ahmed, Stephen, Le, Jamjoom (IBM Research), "Blueprint, Bootstrap,
  and Bridge: A Security Look at NVIDIA GPU Confidential Computing", arXiv:2507.02770 (Jul 2025),
  https://arxiv.org/abs/2507.02770. They reconstruct the proprietary GPU-CC architecture. Findings,
  disclosed to NVIDIA PSIRT: only RPC command/status payloads are encrypted, and "most RPC metadata items
  in the staging buffers remain in plaintext". Timing channels leak CPU–GSP transfer sizes. There are
  unprotected GPFIFO/GPPUT/semaphores in the SEC2 channel and unprotected scrubber completion signals.
  The CUDA runtime is closed source. Their summary: residual leaks "can enable inference of computational
  behavior and in some cases even manipulation of operations, creating a partial loss of integrity."
- Performance: Zhu et al., arXiv:2409.03992 (Sep 2024), report H100 CC overhead for LLM inference
  "below 7%" for typical queries, dominated by PCIe bounce-buffer transfers.

### 3.3 CPU-side partners and their published breaks

All three are physical memory-bus attacks. In each case the vendors consider physical DRAM attacks out
of scope.

- **WireTap** (Seto, Duran, Amer, Chuang, van Schaik, Genkin, Garman; ACM CCS 2025;
  https://wiretap.fail/). A passive DDR4 interposer built for under $1,000 including the logic analyzer.
  Intel's memory encryption on SGX servers is deterministic. The attack recovered an SGX Quoting Enclave
  ECDSA attestation key "from a machine in fully trusted status" and forged quotes that pass Intel DCAP
  verification. Intel considers it "outside the threat model, as SGX offers no protections against
  physical attacks."
- **Battering RAM** (De Meulemeester, Oswald, Verbauwhede, Van Bulck; KU Leuven / Birmingham / Durham;
  https://batteringram.eu/; public Sep 30 2025). An active DDR4 interposer for under $50 that behaves
  normally at boot (passing BadRAM-era alias checks) and then introduces dynamic memory aliases at
  runtime. This allows corruption/replay of encrypted memory and breaks Intel SGX and AMD SEV-SNP
  attestation on fully patched systems. It needs "only brief one-time physical access" (rogue staff,
  technicians, "coercive local law enforcement", supply chain). Intel and AMD acknowledged it but said
  "physical attacks on DRAM are out of scope". The authors say defending would need "a fundamental
  redesign of memory encryption itself."
- **TEE.fail** (Chuang, Seto, Berrios, van Schaik, Garman, Genkin; IEEE S&P 2026; https://tee.fail/).
  A passive DDR5 interposer (under $1,000; a portable briefcase version exists). It extracts keys from
  **Intel TDX** and **AMD SEV-SNP with Ciphertext Hiding**, including Intel PCE attestation keys, and
  forges TDX quotes that verify at "UpToDate". **GPU consequence**: CVMs are the trust anchor for NVIDIA
  CC, and GPU attestation reports are "not bound to the identity of a specific CVM". So attackers can
  "borrow" GPU attestations from remote GPUs and run workloads "without any TEE protections" while
  appearing protected. Intel and AMD: interposers are out of scope; no firmware fix; mitigation is
  physical security. TEE.fail: "there are no mitigations from the Nvidia CC side".
- **Earlier SEV history**: Buhren, Jacob, Krachenfels, Seifert, "One Glitch to Rule Them All",
  arXiv:2108.04575 (Aug 2021). Voltage glitching of the AMD Secure Processor on Zen 1–3 allows custom
  SEV firmware, VM memory decryption, and **extraction of endorsement keys** to fake attestation reports.
- **Survey**: Wang & Oswald, "Confidential Computing on Heterogeneous CPU-GPU Systems: Survey and Future
  Directions", arXiv:2408.11601 (2024), covering GPU TEE designs and the GPU/TEE attack surface.

*(our analysis)* For verification by a party that does not control the datacenter: (1) attestation keys
on current CPU TEEs can be extracted with cheap, brief physical access. (2) A GPU attestation chain that
relies on the CPU TEE inherits that weakness. (3) A forged-but-valid quote cannot be told apart from a
real one by a remote verifier. So current CC attestation is evidence against *remote software*
adversaries, not against an owner with a screwdriver, unless backed by physical-security measures such as
seals, cameras, inspection or escorted access.

---

## 4. Compute accounting and workload classification

### 4.1 Physical side channels: Gargiulo & Kulp, "Workload Identification with Physical Side Channels for AI Governance" (arXiv:2609.00309, v1 Aug 31 2026, v2 Nov 14 2026)

Source: https://arxiv.org/abs/2609.00309 (exists; title matches). Authors' affiliations: Pivotal
Research; Intelligence Security Laboratories. Hardware was provided by Amodo Design.

- **Verifies**: the *class* of workload (training / inference / non-AI) on one GPU, from its power draw,
  "without the operator's cooperation". It is framed against NVML telemetry, "which can be spoofed or
  replayed".
- **Setup**: a verifier-owned Rogowski current probe on the auxiliary power supply of a **single NVIDIA
  H200 NVL**. 930 genuine 5-second traces at 10 MHz: 17 open-weight LLMs and 25 non-AI workloads.
- **Results**: 97% accuracy, macro-F1 0.955 on held-out models. The signal is mostly below ~20 kHz.
  Training is recognizable mainly through the optimizer update. Adversarial phase: 4 evasion strategies,
  680 traces. A hardened detector catches training ≥99% of the time for 3 of 4 strategies. **Diluted
  LoRA** is caught 48–88% of the time, rising to ≥98% with a "rescue rule".
- **Threat model**: the operator controls the GPU and can reshape the training program. The verifier
  owns the probe and must keep it physically intact.
- **Crypto vs assumed**: nothing cryptographic. It assumes the probe is installed and untampered and sees
  all power to the device.
- **Status**: laboratory measurement.
- **Weaknesses (authors)**: one device and architecture, generalization "remains to be established"; a
  limited evasion set ("not intended to provide a comprehensive evaluation against adversarial
  behaviour"); LoRA-style evasion is hardest.

### 4.2 On-chip telemetry: Rahman & Tajdari, "Detecting Hidden ML Training With Zero-Overhead Telemetry" (arXiv:2606.19262, Jun 2026; TAIGR workshop at ICML 2026)

Source: https://arxiv.org/abs/2606.19262. Uses NVML telemetry only, across 9 GPU models from 4
generations. 5 rounds of monitor-vs-evader iteration with 20 evasion families. 98.2% binary accuracy
for training detection overall, but only **43–87%** against the hardest adversarially disguised
workloads. *(our analysis)* Telemetry is software-reported, so in an adversarial setting it needs an
attested measurement path (CC mode blocks performance counters; see §3.1).

### 4.3 Interconnect / bandwidth limits (training vs inference)

- Origin: RAND "Fixed Set" (Kulp et al. 2024, §1.2).
- Scher & Thiergart, "Mechanisms to Verify International Agreements About AI Development",
  arXiv:2506.15867 (Jun 2025; MIRI TGT), https://arxiv.org/abs/2506.15867. Proposes interconnect
  bandwidth limits, e.g. "128 chips with high bandwidth interconnect to each other but very low external
  bandwidth, enough for inference tokens but not training gradients". It also covers inference-only
  chips, workload classification from high-level chip data, and FlexHEG-based classification. Its main
  point is that increased access (e.g. physical inspections of data centers) "can often substitute" for
  technical approaches that do not yet exist.
- MIRI TGT / SPAR, "De-risking Interconnect Limits for AI Verification" (Sarbakysh, Moskvin, supervised
  by Scher; Jul 30 2026),
  https://techgov.intelligence.org/blog/de-risking-interconnect-limits-for-ai-verification. An
  end-to-end prototype on GPUs with compliant and adversarial workloads, including **DiLoCo**. They
  find multimodal inference uses less communication than training. The mechanism "withstands basic
  subversion attempts, including ... DiLoCo". Stated downsides: the limiter may be bypassed via side
  channels (including physical ones); it does not prevent small training inside a cluster; it needs
  topology-specific deployment; their monitor exports at seconds resolution, about 3 orders of magnitude
  coarser than the hardware counters. The prover attests the exported metrics, on trust ("Minimal")
  or with a TPM or TEE ("Stronger"), and "the attestation must cover two core claims": the agent
  accounts for all inter-node links, and the metrics are untampered. The post also mentions concurrent DPU-based tray-level bandwidth limiting by Amodo (2026)
  and network-tap prototypes (Ulyssean 2025, Amodo 2026); *not opened by us*.
- *(our analysis)* The main long-run threat is algorithmic. Communication-efficient training (RAND
  already flags decentralized training) shrinks the gap between training and inference bandwidth.

### 4.4 Inference-only hardware and retrofits

- "Working Group on AI Pause Feasibility", *The Feasibility of a Hardwired Pause of Frontier AI
  Training* (released Oct 9 2026; https://hardwired-pause.ai/, a JavaScript page whose body we did not
  get; summary from Berkeley News,
  https://news.berkeley.edu/2026/10/09/a-global-hardwired-pause-of-frontier-ai-training-is-feasible-says-new-report/).
  26 researchers (incl. Eichengreen, Russell, Holliday, Fithian) and a ~200-page report. Proposal: halt
  production of training chips, phase out the pre-pause stock, and replace it with **inference-only
  chips** "not practical for training new frontier AI models — even if stolen or seized — due to
  constraints hardwired into the chips". Other verification covers the residual training-capable chips
  during transition. *We have not read the report itself.* The specific hardwired constraints and their
  security analysis are unverified by us.
- Amodo Design, "AI 2040 Plan A — Verification SITREP" (https://amododesign.com/ai-verification/plan-a-sitrep/).
  It grades the inference-only **retrofit** work that the AI Futures Project's "Plan A" assumes:
  passive optical taps on front-end networks (exist at 400G; 800/1600G undemonstrated), recomputation
  servers, a storage-to-inference path with data diodes (no work seen), and more. Self-tally: "Active
  effort 4 / Not started 6 / Not on track 7". This is a practitioner status page, not peer-reviewed.
- MIRI TGT, Scher, Abecassis, Barnett, Abeyta, "An International Agreement to Prevent the Premature
  Creation of Artificial Superintelligence", arXiv:2511.10783 (Nov 2025): FLOP thresholds verified
  through chip tracking and chip-use verification.

### 4.5 Reporting thresholds and registries (law and policy)

- **US EO 14110** (Oct 30 2023; 88 FR 75191,
  https://www.govinfo.gov/content/pkg/FR-2023-11-01/html/2023-24283.htm), §4.2(b) interim technical
  conditions: report any model trained with ">10^26 integer or floating-point operations" (10^23 for
  primarily biological sequence data). Also report any cluster "physically co-located in a single
  datacenter, transitively connected by data center networking of over 100 Gbit/s", with theoretical
  maximum ≥10^20 OP/s for AI training.
- **Revoked** by **EO 14148** (Jan 20 2025; 90 FR 8237,
  https://www.govinfo.gov/content/pkg/FR-2025-01-28/html/2025-01901.htm), which lists "Executive Order
  14110 of October 30, 2023" among rescinded orders.
- **EU AI Act** (Regulation (EU) 2024/1689). Art. 51(2): a GPAI model "shall be presumed to have high
  impact capabilities" when cumulative training compute "is greater than 10^25" FLOP; the Commission may
  amend thresholds by delegated act (Art. 51(3)). Art. 52(1): providers must notify the Commission
  "within two weeks" after the requirement is met or known to be met. (Unofficial consolidated text:
  https://artificialintelligenceact.eu/article/51/, https://artificialintelligenceact.eu/article/52/;
  the EUR-Lex official text was not opened.)
- *(our analysis)* Both thresholds are self-reported by developers. None of the hardware mechanisms
  above is legally required to measure them today. Shavit (2023), CNAS (2024) and FlexHEG Part I name
  "how many FLOP were used" as an early target for hardware-backed verification.
- **Chip registries**: proposed in Shavit (2023, supply-chain monitoring), CNAS (2024, ownership
  tracking), IAPS (2024, "centralized chip registry"), O'Gara et al. (2025, public-key registry), and
  written into S.1705 §4(c)(2) as a Commerce record of location and end-user.

---

## 5. Summary table

| Mechanism | Verifies | Adversary | Root of trust | Physical assumption | Status |
|---|---|---|---|---|---|
| Offline licensing (RAND; Petrie) | chip used ≤ licensed budget | chip owner / state | license issuer + on-chip firmware | no physical tamper with counters/firmware | proposal; firmware design |
| Fixed Set / interconnect limits (RAND; Scher & Thiergart; MIRI-SPAR) | no large-scale training across pods | operator | hardware or network config + attested telemetry | links cannot be bypassed; inspections | proposal; lab prototype (2026) |
| CNAS security module + operating license | firmware current, license valid, verifiable claims | min / covert / open adversary | vendor security module | tamper-evident → tamper-proof | proposal |
| FlexHEG | arbitrary updatable guarantees | state-level | open guarantee processor + enclosure | tamper-proof enclosure | proposal; early prototype (power) |
| Delay-based location (IAPS) | chip within X km of landmark | smuggler / owner | per-chip key + honest landmarks | key not extractable | proposal; rudimentary H100 demo (reported) |
| NVIDIA fleet software | telemetry / zones (owner-reported) | none (owner opt-in) | NVIDIA service | n/a | announced Dec 2025 |
| NVIDIA CC + NRAS | genuine GPU, firmware, CC mode | host software / cloud operator | NVIDIA fused key, NVIDIA certs and RIMs | sophisticated physical attacks out of scope | shipping |
| Power side channel (Gargiulo & Kulp) | workload class on one GPU | operator reshaping workload | verifier-owned probe | probe intact | lab (1 GPU) |
| NVML telemetry classifier (Rahman & Tajdari) | hidden training | operator disguising workloads | NVML (software) | honest telemetry path | lab (9 GPU models) |
| Inference-only chips (hardwired-pause WG) | chips cannot train | state | hardware design + supply chain | hardwired limits robust | proposal |

---

## Papers to archive

- https://arxiv.org/abs/2506.15093 (FlexHEG Part I)
- https://arxiv.org/abs/2506.03409 (FlexHEG Part II, v3)
- https://arxiv.org/abs/2506.15100 (FlexHEG Part III)
- https://www.rand.org/content/dam/rand/pubs/working_papers/WRA3000/WRA3056-1/RAND_WRA3056-1.pdf (RAND HEMs, WR-A3056-1)
- https://s3.us-east-1.amazonaws.com/files.cnas.org/documents/CNAS-Report-Tech-Secure-Chips-Jan-24-finalb.pdf (CNAS Secure, Governable Chips)
- https://www.iaps.ai/s/LocationVerificationforAIChips.pdf (IAPS location verification, full report)
- https://arxiv.org/abs/2404.18308 (Petrie, firmware offline licensing)
- https://arxiv.org/abs/2505.03742 (O'Gara et al., HEMs workshop)
- https://arxiv.org/abs/2303.11341 (Shavit, catch a Chinchilla)
- https://arxiv.org/abs/2506.15867 (Scher & Thiergart, verification mechanisms)
- https://arxiv.org/abs/2605.01930 (Tee & Happel, GPU fingerprinting for location verification)
- https://arxiv.org/abs/2609.00309 (Gargiulo & Kulp, physical side channels, v2)
- https://arxiv.org/abs/2606.19262 (Rahman & Tajdari, NVML telemetry)
- https://arxiv.org/abs/2507.02770 (Gu et al., security look at NVIDIA GPU-CC)
- https://arxiv.org/abs/2408.11601 (Wang & Oswald, CPU-GPU CC survey)
- https://arxiv.org/abs/2108.04575 (One Glitch to Rule Them All)
- https://arxiv.org/abs/2409.03992 (H100 CC performance)
- https://docs.nvidia.com/nvidia-secure-ai-with-blackwell-and-hopper-gpus-whitepaper.pdf (WP-12554-001 v1.3)
- https://docs.nvidia.com/confidential-computing/virtual-machines/v1.0.0/threat-model.md and https://docs.nvidia.com/confidential-computing/bare-metal/v1.0.0/threat-model.md (snapshot; versioned docs)
- https://tee.fail/ (paper link on site), https://wiretap.fail/, https://batteringram.eu/
- https://www.rfc-editor.org/rfc/rfc9334.txt
- https://www.govinfo.gov/content/pkg/BILLS-119s1705is/html/BILLS-119s1705is.htm (S.1705 as introduced)
- https://techgov.intelligence.org/blog/de-risking-interconnect-limits-for-ai-verification
- https://arxiv.org/abs/2511.10783 (MIRI international agreement)

## Open questions / could not verify

- **Reuters, Dec 10 2025** (NVIDIA location verification): not opened. The latency and
  confidential-computing details are known only from a search snippet. NVIDIA's own blog does not
  describe the location method.
- **ping-location.info** H100 prototype: the site did not respond. The prototype claim rests only on
  the IAPS brief.
- **RAND CF-A3056-1** workshop proceedings, the **FlexHEG website**, the **hardwired-pause report**
  body, and the **DMTF SPDM** page: not opened (blocked or JavaScript-only).
- **H.R.3447** text and the reported **42-0 HFAC markup (Mar 26 2026)**: not verified. Whether the FY27
  NDAA conference keeps the Chip Security Act is unresolved as of Nov 29 2026 (The Hill). Check before
  publishing.
- **B300 / GB300 CC support**: not in the CVM supported-platforms page we read. Rubin is mentioned on
  NVIDIA's CC product page. Whether B300 has TEE-I/O or production CC support is unverified.
- **Does TEE.fail-style borrowing affect Blackwell TDISP/IDE deployments** (where the device is bound
  to the TDI via TDISP)? Neither TEE.fail nor NVIDIA's docs address this directly.
- **HBM physical probing**: NVIDIA says GPU memory relies on access control, not encryption. We found
  no published HBM interposer attack on H100/B200. Its feasibility is an open question, not a known
  result.
- **GPU attestation key extraction**: no published extraction of an NVIDIA GPU identity key was found.
  Tee & Happel argue it is plausible with FIB / laser tools, but cite no demonstration on NVIDIA parts.
- **Generality of power-side-channel classification** beyond one H200 NVL, and at the server/rack level
  with many GPUs on shared power rails: untested per the authors.
- **NVIDIA GSP and Peregrine/Falcon security processors**: IAPS and FlexHEG treat them as candidate
  guarantee processors. Their public documentation is thin and we did not find an independent security
  evaluation beyond Gu et al. (2507.02770).

# Survey slice: verifying the computation itself

Scope: proofs about training runs, proofs and checks of inference, model identity and provenance,
and tamper-evident logging of AI usage. All sources were opened on 2026-11-30 unless stated otherwise.
arXiv IDs were checked against `export.arxiv.org/abs/<id>`. ePrint IDs were checked against
`eprint.iacr.org/<id>`. Numbers are each group's own reported numbers, under their own conditions.
This file does not rank one system against another.

For each entry: (1) what it verifies; (2) threat model; (3) who trusts what; (4) cryptographic vs
assumed; (5) built/released vs proposed, with costs as reported; (6) known weaknesses and attacks.

---

## 1. Proof-of-learning and training-run verification

### 1.1 Proof-of-Learning (Jia et al., IEEE S&P 2021)

Source: arXiv:2103.05633, "Proof-of-Learning: Definitions and Practice", Jia, Yaghini,
Choquette-Choo, Dullerud, Thudi, Chandrasekaran, Papernot. v1 9 Mar 2021, "To appear in the 42nd
IEEE Symposium on Security and Privacy". https://arxiv.org/abs/2103.05633

1. Verifies that a party "has expended the compute require[d] to obtain a set of model parameters
   correctly" by SGD (abstract). It was motivated by model ownership disputes and by Byzantine
   workers in distributed training.
2. Threat model: an adversary who wants to "illegitimately manufacture" a proof, e.g. for a stolen
   model. The abstract claims such an adversary "needs to perform *at least* as much work" as
   gradient descent.
3. The verifier trusts that re-executing logged training segments within a tolerance shows honest
   work. The prover logs checkpoints and data points.
4. It is not cryptographic. The follow-up paper by the same group says the PoL authors "forego
   cryptographic approaches and trade rigorous security guarantees for scalability"
   (arXiv:2208.03567 abstract). Security rests on an empirical claim about the cost of spoofing.
5. A mechanism and an empirical evaluation were published. The abstract reports robustness "to
   variance induced by the hardware (ML accelerators) and software stacks".
6. Attacks: see 1.2 and 1.3.

### 1.2 "Adversarial Examples" for Proof-of-Learning (Zhang et al., IEEE S&P 2022)

Source: arXiv:2108.09454, Zhang, Liu, Ding, Wu, Wang, Ren. Comments: "To appear in the 43rd IEEE
Symposium on Security and Privacy". https://arxiv.org/abs/2108.09454

- Attack: "in a similar way as optimizing an adversarial example, we could make an
  arbitrarily-chosen data point 'generate' a given model". This yields intermediate models with
  matching data points "with significantly less cost" than honest proof generation (abstract).

### 1.3 "Proof-of-Learning is Currently More Broken Than You Think" (Fang et al., EuroS&P 2023)

Source: arXiv:2208.03567, Fang, Jia, Thudi, Yaghini, Choquette-Choo, Dullerud, Chandrasekaran,
Papernot. v1 6 Aug 2022, v2 17 Apr 2023. "Published in IEEE EuroS&P 2023".
https://arxiv.org/abs/2208.03567

- The paper says earlier spoofing strategies were "either unreproducible or target weakened
  instantiations of PoL". It introduces spoofing strategies that are "reproduced across different
  configurations of the PoL verification" at "a fraction of the cost of previous spoofing
  strategies".
- Theory: realizing the assumptions needed for robust verification "reduces to open problems in
  learning theory". The authors conclude that "one cannot develop a provably robust PoL
  verification mechanism without further understanding of optimization in deep learning"
  (abstract). Several of its authors also wrote the original PoL paper.

### 1.4 Shavit, "What does it take to catch a Chinchilla?" (2023)

Source: arXiv:2303.11341, Yonadav Shavit, "What does it take to catch a Chinchilla? Verifying Rules
on Large-Scale Neural Network Training via Compute Monitoring". v1 20 Mar 2023, v2 30 May 2023.
https://arxiv.org/abs/2303.11341

1. Verifies that "no actor uses large quantities of specialized ML chips to execute a training run
   in violation of agreed rules". The setting is domestic enforcement and international agreements.
2. Threat model: governments verifying compliance by firms or other states. The design also aims to
   maintain "the privacy and confidentiality of ML practitioners' models, data, and
   hyperparameters".
3. Trust is split across three interventions: (1) on-chip firmware that "occasionally save[s]
   snapshots of the neural network weights stored in device memory"; (2) saved information "to
   prove to inspectors the details of the training run" behind those weights; (3) chip
   supply-chain monitoring so that no actor can amass "un-tracked chips".
4. The paper is a framework. It "decomposes the ML training rule verification problem into a series
   of narrow technical challenges, including a new variant of the Proof-of-Learning problem"
   (abstract). Firmware integrity and the supply chain are assumptions or open problems, not
   cryptographic guarantees.
5. Proposal only. Nothing is built at scale.
6. It depends on PoL-style verification, which 1.2 and 1.3 show is not yet robust against
   adversaries.

### 1.5 Proof-of-Training-Data (Choi, Shavit, Duvenaud, 2023)

Source: arXiv:2307.00682, "Tools for Verifying Neural Models' Training Data". v1 2 Jul 2023.
https://arxiv.org/abs/2307.00682

1. Defines "Proof-of-Training-Data": "any protocol that allows a model trainer to convince a
   Verifier of the training data that produced a set of model weights", including "the amount and
   kind of data and compute".
2. and 3. The adversary is the model trainer. The verifier receives training metadata.
4. Two mechanisms: "a method for the model-trainer to verifiably pre-commit to a random seed used
   in training", and "a method that exploits models' tendency to temporarily overfit to training
   data" to detect whether a data point was included. The second is statistical, not
   cryptographic.
5. Experiments: the procedures "can catch a wide variety of attacks, including all known attacks
   from the Proof-of-Learning literature" (abstract).
6. Detection is empirical. No soundness proof against an adaptive trainer is claimed in the
   abstract.

### 1.6 Peigné, Nguyen, Wang: zero-knowledge verification of frontier AI training (2026)

Source: arXiv:2606.05433, Pierre Peigné, Ky Nguyen, Paul Wang. **The title changed between
versions:** v1 (3 Jun 2026) and v2 (22 Aug 2026) are titled "Zero knowledge verification for
frontier AI training is possible". v3 (21 Oct 2026) is titled "Proposals and challenges for
zero-knowledge verification of frontier AI training". v3 comment: "71 pages, 2 figures". Text below
is from v3. https://arxiv.org/abs/2606.05433 , https://arxiv.org/html/2606.05433v3

1. Verifies that a dense pre-training run follows a "pre-committed specification", and enforces
   policy claims "as running invariants on every proved step". There are "genesis proofs" for
   initialisation and "in-training step proofs" for selected steps (v3 abstract).
2. The adversary is the trainer. The auditor uses sampling, with "detection-probability formulas"
   built on `1-(1-f)^k` (v3 HTML). The paper notes that "weight smuggling could reuse or merge
   weights trained elsewhere without charging that work to the current run". It argues that
   "regimes with global training budgets are more robust than regimes with per-run FLOP caps"
   (abstract).
3. The auditor sees only `H(arch_spec)` because the architecture spec is a private input. The
   end-to-end trust base "includes the anchor placement, key-custody, determinism, and availability
   assumptions stated in Appendix I" (v3 HTML, section on the proof layer). Inter-node network
   observations anchor the commitments.
4. Cryptographic layer: a zkVM on a "hint-and-verify" model. Precompiles "encode IEEE 754 BF16/FP32
   semantics directly over the proof system's field", so proofs check "bit-exact conformance to the
   declared BF16/FP32 floating-point semantics rather than a fixed-point approximation". Eight
   precompiles cover a training step, and the MAC chain is about 98% of the cost. Sampling, not
   full coverage, gives most of the claimed reduction of "roughly five orders of magnitude versus
   full re-execution". The paper explains why Freivalds' algorithm "does not directly apply" to
   floats, because floating-point addition is non-associative. "We use RISC Zero as our reference
   implementation; the architecture is not coupled to this choice" (v3 HTML footnote).
5. Mostly design. Reusing native-FP primitives for the backward pass "is a design this paper
   specifies but does not yet demonstrate (OP-B.2)". Reported estimate (Table 2, Llama 3.1 405B
   scale, on a "$100M round working assumption"): determinism 1.6–8.2%, Merkle computation about
   0.5–1.5%, weight storage under 0.1%, total (FSDP) about 2–10%. "The determinism range is
   measured on the cited 7B FSDP benchmark, while the Merkle range is estimated."
6. The authors list weaknesses themselves: weight smuggling, what sampling does not cover, the
   requirement for determinism, and a catalogue of open problems "for external contributors".
   No third-party attack paper was found.

### 1.7 Other 2025–2026 training-verification work found (abstracts only)

- PoTS, "Proof-of-Training-Steps for Backdoor Detection in Large Language Models", arXiv:2510.15106
  (16 Oct 2025). An auditor confirms that a developer "followed the declared training recipe".
  The method uses LM-head sensitivity, and verification is "3x faster than a training step".
  The method is statistical. https://arxiv.org/abs/2510.15106
- PoLO, "Proof-of-Learning and Proof-of-Ownership at Once with Chained Watermarking",
  arXiv:2505.12296 (18 May 2025). Reported numbers: "Forging PoLO demands 1.1–4× more resources
  than honest proof generation". https://arxiv.org/abs/2505.12296
- "Verifiable Fine-Tuning for LLMs: Zero-Knowledge Training Proofs Bound to Data Provenance and
  Policy", arXiv:2510.16830 (19 Oct 2025). It describes circuits for AdamW and recursive
  aggregation. https://arxiv.org/abs/2510.16830
- SASH's blog (Sep 2026) proposes the converse for treaty use: random-sample *inference* proofs
  on a facility, so that unauthorised training cannot produce valid proofs. See 2.7.

---

## 2. Inference verification

### 2.1 zkLLM (Sun, Li, Zhang; ACM CCS 2024)

Source: arXiv:2404.16109, "zkLLM: Zero Knowledge Proofs for Large Language Models", v1 24 Apr 2024.
Comment: "Accepted to ACM CCS 2024". Code: https://github.com/jvhs0706/zkllm-ccs2024 (MIT, created
2024-04-07). https://arxiv.org/abs/2404.16109

1. Correctness of a whole LLM inference against private weights.
2. and 3. The prover is the model owner, whose parameters are intellectual property. The
   verifier sees only the proof.
4. A ZK proof with `tlookup`, "a parallelized lookup argument designed for non-arithmetic tensor
   operations", and `zkAttn` for attention (abstract). The underlying commitment scheme and its
   assumptions were not checked here.
5. Built, with a CUDA implementation. Reported: for 13B-parameter LLMs, a proof "for the entire
   inference process in under 15 minutes", proof size "less than 200 kB".
6. Hollow-LLM (3.3) targets "proprietary-weight zkLLM inference deployments, consistent with
   zkLLM" (arXiv:2607.28884 HTML, threat-model section).

### 2.2 EZKL

Source: https://github.com/zkonduit/ezkl (created 2022-07-05; last push 2026-02-20), README.

- An "engine for doing inference for deep learning models and other computational graphs in a
  zk-snark". It takes ONNX graphs. "In the backend we use ... Halo2 as a proof system."
- The README notes that "outputs in python and ezkl may differ slightly" because operations are
  quantized.
- Audit: "v21.0.0 has been audited by Trail of Bits"
  (https://github.com/trailofbits/publications/blob/master/reviews/2025-03-zkonduit-ezkl-securityreview.pdf,
  linked from the README; the report itself was not opened).

### 2.3 Modulus Labs, "The Cost of Intelligence"

Source: ePrint 2026/1063, "The Cost of Intelligence: Proving Machine Learning Inference with
Zero-Knowledge", Cao, Cosby, Ganesh, Shen, Shorr, Wilson. The ePrint entry is dated 2026, and the
PDF is labelled v1.2. An earlier Medium post with this title is dated Jan 30, 2023.
https://eprint.iacr.org/2026/1063

- A benchmark of six proof systems (Groth16, Gemini, Winterfell via Cairo/Giza, Halo2, Plonky2,
  zkCNN) on MLPs from about 500k to 18M parameters and 10 to 500 layers. It measures prover time
  and memory, "and do[es] not take into account pre-processing or witness generation" (PDF §3).
  It does not cover a governance protocol.

### 2.4 Lagrange DeepProve

Sources: https://github.com/Lagrange-Labs/deep-prove (created 2024-11-07; README); blog
"DeepProve-1" (Aug 18, 2025) https://lagrange.dev/blog/deepprove-1 ;
https://lagrange.dev/engineering-updates/inside-deepprove-proving-an-llm-end-to-end

- Proves forward passes "using sumchecks and logup GKR". It reuses sumcheck/GKR code from
  scroll-tech/ceno (README).
- README models: GPT-2, Gemma 3, Llama 2, proven "from token embeddings through to next-token
  argmax". The README's single-machine table (24-core / 504 GB CPU server) reports GPT-2 at 512
  tokens: 7.6 min to prove, 1.3 s to verify, 10.7 MiB proof. Gemma 3 at 512 tokens: 19 min,
  4.3 s, 27 MiB. Accuracy is reported as "≥99.6% cosine similarity to the floating-point baseline
  at 12-bit quantization (GPT-2)". The engineering post reports GPT-2 at 174 tokens/min on one
  machine and 1,855 with 16 workers.
- The README calls DeepProve a "zero-knowledge proof system". Whether its proofs hide the weights
  was not established from the pages read.

### 2.5 zkPyTorch (Polyhedra)

Source: ePrint 2025/535, "zkPyTorch: A Hierarchical Optimized Compiler for Zero-Knowledge Machine
Learning", Xie, Lu, Fang, Wang, Zhang, Jia, Song, Zhang. https://eprint.iacr.org/2025/535

- A compiler from PyTorch to the Expander ZKP engine. It uses ZKP-friendly quantization for small
  fields such as M61. Reported: VGG-16 at "2.2 seconds per CIFAR-10 image" and "150 seconds per
  token for Llama-3 inference" (abstract).

### 2.6 FlashProve (Anthropic Frontier Red Team, Nov 2026)

Sources:
- Blog: "Progress on provable inference for large language models", published Nov 2, 2026, Team:
  Frontier Red Team. Authors listed: Roy Rinberg, Alex Allain (Anthropic); Alessandro Chiesa (EPFL,
  StarkWare), Miranda Christ (MIT, RESI), Rahul Dalal (Anthropic STEM Fellows Program, Succinct),
  Giacomo Fenzi (EPFL), Ben Mayer (Anthropic Fellows Program, MIT), Guy Weissenberg (EPFL).
  https://www.anthropic.com/research/provable-inference
- Repo: https://github.com/anthropics/FlashProve , Apache-2.0, created 2026-10-30. There is a single
  commit, `9e2bdd8` "Initial public release (FlashProve 0.16.0-rc.26)", and the README says
  "Version 0.16.0 · A research artifact: not maintained, not accepting contributions". Files read:
  README.md, lean/THEOREM.md, guide/known-limits.md, guide/how-it-works.md, guide/performance.md,
  docs/protocol.md, PUBLISHED-WORKS.md.
- Technical report (PDF, 3.18 MB, resolves): https://www.anthropic.com/document/flashprove-technical-report
  (**not read for this note**).

The repository is public and the release is attributed to the Frontier Red Team.

1. Verifies that "the committed model produces these output tokens when evaluated" (blog). More
   precisely, the claim is about an *integer model* (quantized, fixed-point) under greedy decoding.
   Under exact match, each checked token is "the committed integer model's top choice at its
   position" (guide/how-it-works.md). A second "clipped-gap" policy is the expected serving use,
   and its accept (`WITHIN LIMITS`) "says much less than `YES`" (same page).
2. Threat model: a provider (committer and prover) who may cheat. The blog's motivating uses
   include pacing ("a provider might be required to devote its hardware to inference"), model
   substitution by routers, internal security against a substituted model, and regulators
   enforcing approved models.
3. The client must trust "the commitment ID, the expected policy and its numbers, the tokenizer and
   chat template, and `cp_verify` itself". The ID should come "from a party you trust, never from
   the server you check" (guide/how-it-works.md, README). "The provider chooses the model. A yes
   does not say whose weights they are ... A provider can commit to any model it likes, a small or
   degenerate one included", and a scale file can "switch off model blocks, up to all of them"
   (guide/known-limits.md). Weight hiding depends on "thirteen duties" of the provider.
4. Cryptographic vs assumed:
   - The construction is an IOP compiled with hash functions. It uses "code proximity tests with
     linear constraints and lookup arguments" (blog). PUBLISHED-WORKS.md cites STIR (ePrint
     2024/390), WHIR (ePrint 2024/1586), zero-knowledge sumcheck, and GKR-based logarithmic-derivative
     lookups (Papini–Haböck, ePrint 2023/1284).
   - The Lean theorems (lean/THEOREM.md): `sound` bounds acceptance of tokens "that are not the
     model's" by "about q/2^124 + 2^-101" after q hash queries. `soundAndBinding` gives about
     q/2^124 + 2^-100. `completeOnCanServe` gives at most 2^-40 rejection. `zeroKnowledgeOnCanServe`
     gives at most 2^-154 "within 2^64 hash queries and 688,127 replies". The other two are
     `refusedHandsOutNoProof` and `repliesFit`.
   - All are "in the random-oracle model, for exact-match claims". The three theorems about
     acceptance "draw the hash function at random", so they are not statements about BLAKE2b
     itself. The proofs "rest on Lean's three standard axioms alone and on no conjecture on
     error-correcting codes". The theorems are about the Lean verifier, not the C++ verifier
     (`cp_verify`) users run by default, nor the CUDA prover: "The C++ verifier and the CUDA prover
     are written to follow the same protocol and are tested against it, not themselves proved."
     A second kernel (nanoda) accepted `sound`, `repliesFit` and `refusedHandsOutNoProof`.
   - The C++ programs' printed "128.00 bits" is "their own accounting, not a theorem". It counts
     up to 32 bits of proof of work "by assumption (96.23 without)", rests on two cited results "not
     re-derived" and on "a technical report that is not public and not refereed"
     (guide/known-limits.md). Under the clipped-gap policy, "Lean proves only that the reply meets
     that policy".
5. Built and released: a prover (CUDA, one H100), the C++ verifier, the Lean verifier and the Lean
   proofs. Reported on Llama 4 Maverick (400B MoE, a third party's public 4-bit conversion), one
   H100 80 GB, 24 CPU threads (guide/performance.md):
   - Prefill tokens/s: 17.41 at batch 1, 76.34 at batch 8, 111.23 at batch 24, 123.31 at batch 64.
   - Proof size 18.78 MB on average. One-time client download 6.24 MB. Provider storage 2.15 GB.
   - `cp_verify` takes about 21 s on one thread and up to 3.53 GB.
   - Committing takes about 39 min. One leaf table serves 688,127 batches "by calculation". The
     blog says the commitment is "good for about 16 million requests".
   - Cost: "93.0 times slower" than stock vLLM prefill at the highest load tried, and "71.4 times
     slower" than vLLM prefill of 24 requests at once. The blog rounds this to "~70-95x the GPU
     time".
   - The integer model's top token "differs from the 16-bit model's at 6.81%† of positions"
     (Python implementation, not the released programs).
6. Weaknesses, as stated by the project itself (guide/known-limits.md):
   - Exact match is what is proved, but "of the 96 honest replies scored from each of two stock
     engines none would pass exact match". Under clipped gap, "28 of 32 replies with one token
     swapped for the model's second choice met limits fitted to honest replies". The project
     "recommends no limits: if you cannot assess them, accept only exact match".
   - Proofs are malleable. "Altered stored tables can verify" (observed on small configurations,
     test builds). There has been "no independent security audit".
   - "AI systems, under human direction, wrote nearly all of the software, the Lean proofs and the
     documentation, and ran the tests reported here."
   - The tests against lying proofs are narrow: 57 at full size, none accepted. Two Fiat–Shamir
     attack papers "have not been examined against this protocol". These are ePrint 2025/118, "How
     to Prove False Statements: Practical Attacks on Fiat-Shamir" (Khovratovich, Rothblum,
     Soukhanov), and ePrint 2026/1838, "How to prove more false statements: Fiat–Shamir limitations
     on (generated) R1CS" (Fenzi et al.). Both IDs resolve to these titles.
   - Hollow-LLM (3.3) analyzes the gap that the "provider chooses the model" note describes.
     FlashProve's docs say the same thing in their own terms. No paper was found that evaluates
     the attack against FlashProve specifically.
   - The blog says the RSP prototype goal ("by September 30, 2026") "was met through a separate
     but related project, which signs our inference traffic and recomputes inference on a trusted
     server". FlashProve is a different method.

Third-party follow-ups appeared within weeks. GitHub search "FlashProve" lists more than 20
repositories (2026-11-30). One example is arXiv:2611.33741, "FlashProve-Next: Verifiable Inference
for Production LLM APIs" (Liang Song). It claims proofs "without modifying native serving
(bf16/fp8/mxfp4, random sampling ...)", "28 Lean 4 modules (696 declarations, zero sorry, standard
axioms only)", and that it proves Qwen3-0.6B ExtSeed-153 "in 450.2 s GPU". Its soundness levels are
`ε ≤ 2^-40` and `ε ≤ 2^-20` in two modes (abstract). These are its own claims and were not checked.
https://arxiv.org/abs/2611.33741

### 2.7 SASH (Singapore AI Safety Hub): Stwo-based prover and network certifier

Sources: blog "The Math Behind Pacing the Frontier", September 2026,
https://www.aisafety.sg/blog/zkp-intro ; repo https://github.com/sg-ai-safety-hub/zk-inference-prover
(Apache-2.0, created 2026-09-26, "ZK Inference Prover Measurement Prototype"); "Network Certifiers
for Inference Verification - Technical Overview",
https://www.aisafety.sg/research/network-certifiers-for-inference-verification

1. Prover: "a STARK prover for the decode step of a quantized transformer". It builds on "the
   vendored Circle STARK library" (`nitroo/`, whose README names the upstream). The blog describes
   "an open-source prover for Llama 3.1 8B" that proves "a given answer came from that exact model,
   without revealing the model weights". The repo's `docs/statement.md` lists binding edges and
   `--unsound-skip-<name>` flags (residual-stream, layer-boundary, kv-boundary, argmax, embedding).
   A run with a skip "is a control, never a result".
   - It is sometimes described as Stwo-based. The repo itself says only "Circle STARK library".
     A search snippet from a third-party page (inferenceproofs.ai) mentions "stwo" and a
     conjectured assumption, but that page was not opened. Treat "Stwo" as likely, not confirmed.
2. Treaty use (blog): one side asks for proofs of "a random sample of the datacenter's
   computations". An initial inspection provides "completeness: confidence that no compute is
   happening outside the system being monitored", and the ZKP provides "correctness".
3. ZKPs "place trust in ... a small set of cryptographic assumptions ... [and] the software". The
   blog compares this with TEEs ("easily compromised by an adversary with in-person access") and
   with recomputation (which needs "a mutually trusted third party").
4. A STARK: hash-based, transparent. The soundness assumptions (e.g. a proximity conjecture) were
   not confirmed from the pages read.
5. Reported (blog): a conversation takes "about an hour and a half to prove on a single GPU ...
   roughly 50–1,000 times the cost of the inference, depending on the length of the prompt". The
   blog projects 10–350x after optimisation. Checking a proof "takes two minutes on a normal
   computer". The sampling example: 1 in 10,000 requests, 1% non-compliance, "63% chance of
   detection in one day and over 99.9% within a week". The blog also says "We'll be publishing it
   soon" about a faster prover. Measurements live in a companion repository `zk-results`, which was
   not opened.
6. Network certifier: built with FLI. An FPGA (PolarFire MPF-300TS) fingerprints all traffic in
   and out of a GPU cluster. Consistency is proved with Ligero on a sample, plus "sub-sampling –
   proving a subset of the layers". It depends on the certifier seeing all traffic.

### 2.8 Petrie and Mühlhäuser: bounding unexplained information exfiltration

Source: "Verifying AI Compute by Bounding Unexplained Information Exfiltration", ICML 2026 Workshop
on Technical AI Governance Research (TAIGR), https://icml.cc/virtual/2026/78565 ; PDF
https://openreview.net/pdf?id=qtgG5HZSsk (PDF not read).

- Prover nodes are isolated behind "a verifier interlock, which records cryptographic commitments
  of the encrypted traffic". The verifier challenges the prover to show that "a randomly selected
  output is well-predicted by a policy-compliant computation". "The better a compliant computation
  can predict each output token, the less bandwidth remains for exfiltrating results from
  undeclared workloads."
- Three recomputation options: inside a verifier enclosure, inside a prover enclosure, or ZKPs.
  Status: "sketch a plan to prototype" (abstract).
- SASH's network-certifier page says its analysis "relies on the techniques described in VerInf
  and" this paper. No public VerInf paper was found (see open questions).

### 2.9 Recompute-based and fingerprint checks

**TOPLOC** (Prime Intellect). arXiv:2501.16007, "TOPLOC: A Locality Sensitive Hashing Scheme for
Trustless Verifiable Inference", Ong et al. v1 27 Jan 2025, v2 30 May 2025. Code:
https://github.com/PrimeIntellect-ai/toploc (MIT).
- Hashes top-k intermediate activations with a polynomial encoding: "258 bytes of storage per 32 new
  tokens" vs 262 KB raw for Llama 3.1-8B-Instruct. It detected model, prompt and precision
  modifications "with 100% accuracy ... in our empirical evaluations". Validation is "significantly
  faster than the original inference" (abstract). The comparison checks exponent and mantissa
  differences against thresholds (v2 HTML).
- Trust: the validator has the weights and re-runs prefill.
- Stated limits (§6, v2 HTML): it is "not capable of detecting speculative decoding". It is open to
  "unstable prompt mining" by consumers. Spoofing last-layer activations "may be a possible attack
  vector" for under-trained models. Detecting "minor prompt tweaks or slight gradient updates" is
  "significantly harder".

**DiFR**. arXiv:2511.20621, "DiFR: Inference Verification Despite Nondeterminism", Karvonen,
Reuter, Rinberg, Marks, Garriga-Alonso, Warr. v1 25 Nov 2025. Code: github.com/adamkarvonen/difr
(linked in the paper).
- Token-DiFR compares generated tokens with a trusted reference "conditioned on the same random
  seed". The provider has "minimal room to deviate", at "zero additional cost to the provider".
  Reported: detects 4-bit quantization "with AUC > 0.999 within 300 output tokens".
  Activation-DiFR uses random orthogonal projections and reaches AUC > 0.999 "using just 2 output
  tokens", with 25–75% lower communication than existing methods. It is integrated with vLLM.
- The verifier trusts a reference implementation and the shared seed. Cross-entropy baselines "can
  be defeated by a simple attack where the adversary tunes the temperature". Speculative decoding
  was not evaluated (v1 HTML, Limitations).

**Other sampled or lightweight approaches** (abstracts only):
- SVIP, arXiv:2410.22307. A proxy task trained on returned hidden states. Reported FNR under 5% and
  FPR under 3%.
- Anchuri, Campanelli, Gennaro et al., arXiv:2603.19025 (SaTML 2026). Merkle commitments to the
  execution trace with sampled path openings. It "trades soundness for efficiency", "from the order
  of minutes to the order of milliseconds".
- TAO, arXiv:2510.16028. Tolerance-aware optimistic verification that combines "sound per-operator
  IEEE-754 worst-case bounds" with empirical percentile profiles, a Merkle-anchored dispute game,
  and a deployment on the Holesky testnet.
- Pal et al., arXiv:2602.17223. Verified inference "at marginal extra cost" from privacy-preserving
  inference.
- Cai, Shi, Zhao, Song, arXiv:2504.04715. Argues that "software-only methods are fundamentally
  unreliable" for auditing model substitution and proposes TEEs.

### 2.10 Soundness of tolerance-based float comparison

- **Zamir**, arXiv:2602.15756, "A Note on Non-Composability of Layerwise Approximate Verification for
  Neural Inference" (Or Zamir). "For any neural network, we can construct a functionally equivalent
  network for which adversarially chosen approximation-magnitude errors in individual layer
  computations suffice to steer the final output arbitrarily (within a prescribed bounded range)"
  (abstract). The search snippet of Theorem 1 is titled "Universal steering under layerwise
  δ-checks". It concerns *layerwise* δ-checks;
  how it applies to a given scheme depends on that scheme's checks.
- **Hush-Up**, arXiv:2611.01097, Shi et al. A malicious worker in distributed inference calibrates
  "an empirical bound of benign hardware errors" and optimizes a perturbation within it to force
  EOS. "Existing defenses often fail to detect the sabotage entirely or falsely attribute the
  amplified downstream anomalies to honest workers" (abstract).
- Related older result: arXiv:2003.03021, "Exploiting Verified Neural Networks via Floating Point
  Numerical Error" (title seen in search results only, abstract not opened).
- Peigné et al. (1.6) avoid tolerance by proving bit-exact BF16/FP32 semantics. FlashProve (2.6)
  proves an integer model exactly, but its expected-use clipped-gap policy is itself a tolerance.
  FlashProve-Next's abstract claims "local per-operator rounding contracts". In search results the
  same paper is quoted saying "Certified tolerance is the route to a theorem" (snippet; the sentence
  was not checked in the full text).
- Older but relevant: Goldwasser, Kim, Vaikuntanathan, Zamir, arXiv:2204.06974, "Planting
  Undetectable Backdoors in Machine Learning Models". With signature-based backdoors, "given
  black-box access to the original model and the backdoored version, it is computationally
  infeasible to find even a single input where they differ" (abstract). For verification, this
  means a weight commitment shows *which* weights ran, not that those weights are benign.

---

## 3. Model identity and provenance

### 3.1 Weight commitments in ZK systems

- FlashProve: the commitment ID is "a hash, in 64 hex digits, of the configuration, the Merkle root
  and shape of the first weight table, a masked encoding of the weights, and the out-of-domain (OOD)
  seeds and answers" (guide/how-it-works.md). It binds to weights, but "a new commitment has a new
  ID, and no proof links the two" (guide/known-limits.md).
- Peigné et al.: the auditor sees `H(arch_spec)` and live Merkle commitments to intermediate
  tensors (1.6).
- FlashProve-Next claims "a non-depleting Reed-Solomon weight commitment model_id" (abstract,
  unchecked).

### 3.2 Model hashing in TEEs

- **Attestable Audits**, arXiv:2506.23706, Schnabl, Hugenroth, Marino, Beresford (comment: "ICML
  2024 Workshop TAIG" as printed on arXiv; the paper is v1 2025). Benchmarks run inside TEEs and
  results are attested to a public registry. "The TEE will verify that the hash of the model matches
  with the value from the attestations and abort if that is not the case", and attestations are
  "published to a transparency log" (v1 HTML). There is a prototype on Llama-3.1. The trust root
  is the TEE vendor's signing key.
- Imamura, arXiv:2610.04480 (HASP 2026). With a proprietary artifact, a verifier "can only confirm
  that something with a given measurement is running inside the TEE—not that the program behaves as
  expected". The paper chains attestable build and attestable audit.
- Cai et al. (arXiv:2504.04715) report that TEEs give "provable cryptographic guarantees of model
  integrity with only a modest performance overhead". The SASH blog notes that TEEs "can be easily
  compromised by an adversary with in-person access", and that governments "may be unwilling to
  rely on a foreign manufacturer's attestation".

### 3.3 Hollow or substituted models: the Hollow-LLM attack

Source: arXiv:2607.28884, "Hollow-LLM Attack: Computationally Trivial Weights in Zero-Knowledge
Verification of LLM Inference", Chen Gong, Beijie Liu, Mengyuan Li. v1 30 Jul 2026. Comment:
"Accepted to the 2026 IEEE Symposium on Security and Privacy (S&P 2026)". The ID resolves to this
title. https://arxiv.org/abs/2607.28884

- ZK inference "does not bind the effort expended to produce the output". A provider "retains the
  declared architecture and parameter count but embeds ghost weights whose algebraic structure
  collapses effective computation" (abstract). There are "two training-free algebraic constructions
  ... [that] insert effectively identity layers and ... inflate embedding dimensions while confining
  activations to a low-dimensional subspace" (v1 HTML, contributions).
- Scope exclusions include "defenses that alter the circuit to measure work or introduce orthogonal
  trust anchors (e.g., TEEs with attestation)".
- Countermeasures discussed: proving structural properties such as non-zero matrices, which is
  "insufficient"; behavioral challenge audits that "raise the adversary's cost, but ... cannot offer
  a fundamental security guarantee"; and TEEs.
- Governance relevance: a proof of correct inference against a commitment shows neither that the
  committed model is the *evaluated* model nor that it has its declared size. Commitments have to be
  tied to an evaluation or registry event (3.4).

### 3.4 Model registries and signing

- Sigstore model-transparency (https://github.com/sigstore/model-transparency, created 2023-08-23,
  active 2026-11-30): "verifiable claims about the integrity and provenance of the resulting
  models", with model signing via CLI and API (README).
- Attestable Audits publishes attestations, including quantized-from-full model hash links
  `A_{M→M_q}`, to a transparency log (3.2).

---

## 4. Agent and API usage logging

### 4.1 Transparency-log foundations

- RFC 6962, "Certificate Transparency" (June 2013), and RFC 9162, "Certificate Transparency Version
  2.0". https://www.rfc-editor.org/rfc/rfc9162 . Merkle trees prove that "any particular instance of
  the log is a superset of any particular previous instance". However, "the log auditing mechanisms
  described in this document can be circumvented by a misbehaving log that shows different,
  inconsistent views of itself to different clients. Therefore, it is necessary to treat each log
  as a trusted third party" (§1). Detecting append-only violations relies on "gossip", which "is an
  active area of research and not defined here" (§11.3).
- Crosby and Wallach, "Efficient Data Structures for Tamper-Evident Logging", USENIX Security 2009.
  https://www.usenix.org/conference/usenixsecurity09/technical-sessions/presentation/efficient-data-structures-tamper-evident
  (the page title was confirmed; the paper was not reread).
- **Completeness limit:** a log proves consistency only for entries it receives. An operator can omit
  an event before signing or logging it. RFC 9162 handles this for certificates through SCTs that
  clients hold and later check for inclusion. An AI-usage log needs an analogue: a receipt held by a
  party other than the logger, a network tap (SASH certifier, 2.7; Petrie interlock, 2.8), or a
  signer the agent cannot bypass (Tracekit, below). Tracekit says the same thing directly: "a signer
  can sign only what reaches it" (arXiv:2609.35659 v1, §1). Agent Flight Recorder lists completeness
  as "an explicit non-goal": the recorder "guarantees integrity of recorded events, not that all events
  reach the recorder" (arXiv:2609.01931).

### 4.2 Agent logging systems (2026, abstracts)

- **Tracekit**, arXiv:2609.35659 (28 Sep 2026), MIT, v1.4.1. Ed25519 records over RFC 8785
  canonical JSON, "in a per-run hash chain inside an RFC 6962 Merkle tree", and "C2SP signed notes
  that independent witnesses can cosign". Reported: "A signed log alone detects 6 of 8 tamper
  classes ... and a witness catches the other two". Policy rules stop "570 of 570 harmful calls ...
  but 211 of 420 (50.2%) written blind to them". It captures several layers and records
  disagreements "as signed records, never as silence".
- **Agent Flight Recorder**, arXiv:2609.01931 (1 Sep 2026). Hash chaining, Merkle batching, and
  on-chain anchoring of 32-byte epoch roots. Reported cost: "~48 μs median per-event latency and 512
  bytes per event". It detects "edit, delete, reorder, and fork tampering at 100%" on synthetic
  workloads.
- Notarized Agents (arXiv:2606.04193, seen in search results; abstract not opened) uses
  receiver-attested receipts in an append-only Merkle log with witness cosigning. Receiver
  attestation is one answer to the completeness problem.

### 4.3 Verifiable random selection of audits

- VRFs: RFC 9381, "Verifiable Random Functions (VRFs)". https://www.rfc-editor.org/rfc/rfc9381
- Public beacons: NIST "Interoperable Randomness Beacons" (https://csrc.nist.gov/projects/interoperable-randomness-beacons ,
  page title confirmed); drand, "a distributed randomness beacon daemon" (https://docs.drand.love/about/).
- In the proposals: Peigné et al. treat "public randomness beacons" as "a separate audit-selection
  choice" (1.6). SASH and Petrie choose random samples (2.7, 2.8). FlashProve's proofs are produced
  after the fact on requests the client builds (2.6). Its blog's pacing use has the regulator "ask
  the provider for certificates covering the inference requests served in a given period".
- The sampling formula `1-(1-f)^k` (Peigné; SASH's 63%/99.9% example) assumes the sample is
  unpredictable to the prover *before it commits*, and that the population sampled is complete. The
  second assumption is the completeness problem in 4.1.

---

## 5. Cross-cutting observations

These summarize statements in the sources. They are not rankings.

- What each kind of proof binds:
  - ZK inference proofs bind outputs to a commitment.
  - Commitments bind to weights.
  - Neither binds to an evaluated or declared-size model (Hollow-LLM; FlashProve "provider chooses
    the model").
  - Neither binds to completeness of coverage (logs, taps, inspections).
- Exactness vs tolerance: proofs over integer surrogates or bit-exact FP are exact but differ from
  served outputs (FlashProve: no honest engine reply passed exact match out of 96 from each of two
  engines). Tolerance-based checks match production noise, but Zamir and Hush-Up show that
  tolerance can be exploited adversarially.
- Formal proofs versus code: FlashProve's Lean results are about the Lean verifier in the ROM. The
  C++ verifier and the CUDA prover are tested, not proved, and printed bit counts are not theorems.
- Training verification at frontier scale remains proposal-level (Shavit; Peigné et al. specify but
  do not demonstrate the backward pass). Heuristic PoL has published spoofing attacks, and its
  authors argue a provable version needs open learning-theory results.

---

## Papers to archive

- https://arxiv.org/abs/2103.05633 (Jia et al., Proof-of-Learning)
- https://arxiv.org/abs/2108.09454 (Zhang et al., adversarial examples for PoL)
- https://arxiv.org/abs/2208.03567 (Fang et al., PoL more broken; v2)
- https://arxiv.org/abs/2303.11341 (Shavit, Chinchilla; v2)
- https://arxiv.org/abs/2307.00682 (Choi, Shavit, Duvenaud, training data)
- https://arxiv.org/abs/2606.05433v3 (Peigné, Nguyen, Wang; also archive v1 because of the title change)
- https://arxiv.org/abs/2404.16109 (zkLLM)
- https://eprint.iacr.org/2025/535 (zkPyTorch)
- https://eprint.iacr.org/2026/1063 (The Cost of Intelligence)
- https://www.anthropic.com/research/provable-inference (FlashProve blog, Nov 2, 2026)
- https://www.anthropic.com/document/flashprove-technical-report (FlashProve technical report PDF)
- https://github.com/anthropics/FlashProve/blob/9e2bdd8/paper/paper.pdf (protocol paper at the release commit)
- https://github.com/anthropics/FlashProve/blob/9e2bdd8/guide/known-limits.md and lean/THEOREM.md
- https://arxiv.org/abs/2611.33741 (FlashProve-Next)
- https://www.aisafety.sg/blog/zkp-intro (SASH, Sep 2026)
- https://openreview.net/pdf?id=qtgG5HZSsk (Petrie and Mühlhäuser)
- https://arxiv.org/abs/2501.16007v2 (TOPLOC)
- https://arxiv.org/abs/2511.20621 (DiFR)
- https://arxiv.org/abs/2602.15756 (Zamir, non-composability)
- https://arxiv.org/abs/2611.01097 (Hush-Up)
- https://arxiv.org/abs/2510.16028 (TAO)
- https://arxiv.org/abs/2603.19025 (Anchuri et al., lightweight proofs)
- https://arxiv.org/abs/2607.28884 (Hollow-LLM, S&P 2026)
- https://arxiv.org/abs/2204.06974 (undetectable backdoors)
- https://arxiv.org/abs/2506.23706 (Attestable Audits)
- https://arxiv.org/abs/2504.04715 (Auditing model substitution)
- https://eprint.iacr.org/2025/118 and https://eprint.iacr.org/2026/1838 (Fiat–Shamir attacks)
- https://www.rfc-editor.org/rfc/rfc9162 (CT v2)
- https://arxiv.org/abs/2609.35659 (Tracekit)

---

## Open questions / could not verify

- **VerInf**: FlashProve's README thanks "James Petrie for VerInf", and SASH cites "VerInf". No
  public VerInf paper was found (one search). Its content is not stated here.
- **SASH and Stwo**: the repo names a vendored "Circle STARK library" (`nitroo/`). Upstream Stwo was
  not confirmed by reading `nitroo/README.md`. The STARK's soundness assumptions (e.g. a proximity
  conjecture) were not established.
- **FlashProve technical report** (anthropic.com PDF) and `paper/paper.pdf` were not read. The repo
  says part of the paper argument behind the printed bit counts is in "a technical report that is
  not public and not refereed". Whether that is the same document as the blog's linked report was
  not determined.
- FlashProve's Lean statements were read in the project's own prose (lean/THEOREM.md), not in the
  Lean source or STATEMENTS.html, and were not built here (no heavy runs on this machine).
- Whether the Fiat–Shamir attacks (ePrint 2025/118, 2026/1838) apply to any system here: neither
  the projects nor this note examined it.
- zkLLM's commitment scheme and assumptions, DeepProve's ZK/hiding status and polynomial commitment,
  and EZKL's commitment choice (KZG vs IPA) were not checked from primary text.
- The EZKL Trail of Bits audit report and the zkLLM and Hollow-LLM measured cost-reduction numbers
  were not read in detail.
- PDFs not read: Shavit 2023, Choi et al. 2023, and Jia et al. 2021 (abstracts only). Claims above
  are limited to the abstracts.
- arXiv:2003.03021 and arXiv:2606.04193 were seen only as search-result titles. Their abstracts were
  not opened.
- Zamir 2602.15756's theorem was quoted from a search snippet of the paper body. Only the abstract
  was opened directly.
- No independent replication or attack was found against TOPLOC, DiFR, or FlashProve beyond the
  general results in 2.10 and 3.3, and the projects' own limits pages.
- Peigné et al.'s v1→v3 changes beyond the title were not diffed.

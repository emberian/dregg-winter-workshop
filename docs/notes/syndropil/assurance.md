# What can a proof at release guarantee?

**A fixed, admitted job can have one valid answer even when the worker is untrusted.** That removes the worker's discretion over *which token IDs a successful response contains*. It leaves open whether a response arrives, what else an observer learns and who has a copy of the model. A block proof checked after streaming gives retrospective evidence. A promise about everything already released requires verification before those bytes become visible.

## The ideal service

Register an authenticated release with an owner, a binding commitment to canonical weights W, and a versioned program P. P covers input encoding, preprocessing, graph, arithmetic and exceptional cases, decoder, tie order, stopping, and output encoding. Registration establishes whose release this is. A proof relative to a pin supplied solely by the worker gives no assurance that the client got the requested release.

An admitted job J fixes that release, a request identifier, the input x, the initial state s₀ or a previously certified continuation, and the coin sequence or its unambiguous derivation. They can be bound privately. For each draw use the prescribed coins rᵢ, condition on the actual preceding decisions, and compute

    (yᵢ, sᵢ₊₁, stopᵢ) = Step(P, W, x, sᵢ, y₍<ᵢ₎, rᵢ).

Release just the canonical encoding of the authorized projection of this run, including its required length and termination. A terminal job can forget its state. A resumable job also binds the next state, position and pending input to the next request. The state commitment itself can be randomized. A unique opening value need not have unique commitment bytes. If the contract permits abort, record it separately from successful answers.

With fixed coins and a deterministic total reference, two correct runs agree on the start. Induction gives the same next decision, successor and stopping event, hence the same successful payload. The useful security goal against an efficient worker is

    Pr[accept(public(J), payload, proof) and payload ≠ AuthorizedRun(J)] ≤ ε.

The probability includes the real enrollment and proof experiments. It requires the checked relation to imply this reference result, a sound verifier on the exact parsed statement, and a link to **the enrolled values**. With a computationally binding, compressing hash, a proof of mere existence of *some* opening can be too weak. Another opening might mathematically exist. One sufficient route is knowledge soundness that lets a reduction holding the original opening extract a conflicting one from a successful false claim. Statistical binding or a direct proof of security relative to enrollment can give other routes. Apply the same reasoning to committed inputs and carried state. A random algebraic audit also needs the audited claims bound before its unpredictable challenge. Sampling coins and audit challenges have different jobs.

This permits an approximate solver with a rigorous [decision certificate](../equilibrium-gap.md) for the specified reference. It does not imply unique witness bytes, exact logits, a particular solver trace, or physical execution. In the [64-layer Bonsai experiment](../trajectory.md), one changed cache left all six suffix IDs unchanged while 1,489,911 logit words differed. A full cache change left five decisions unchanged and changed the sixth. [BonsaiContinuation.adequate_iff](../../../hfhss/lean/Hfhss/BonsaiContinuation.lean) states when a label can replace a shared state for every prefix. All same-label states must admit identical continuation observations. That theorem concerns possible observations. A probabilistic continuation also needs matching laws where the contract calls for them.

## Who learns what?

| Observer | Closed weights with ordinary clear computation | Additional requirement for confidential prompts |
|---|---|---|
| Client | Own input, authenticated release, answer and any client-visible receipt | Only the intended recipient learns the clear answer if it too is private |
| Provider and prover | W, x, intermediate states, answers and witness | The provider's joint view must be simulatable from W and agreed leakage, without x or unauthorized outputs |
| Independent verifier | Public job fields, release pin, statement outputs and proof | Bind the exact submitted input and recipient output via commitments or ciphertexts. Public plaintext prompts or answers are disclosures |
| Machine operator | Anyone with plaintext access to provider memory is within that trust boundary | State which execution components see clear values, who controls them, and which observers may collude |

A verifier can be internal. If receipts stay internal, clients rely on the release service to enforce the check. If clients verify independently, count the receipt in their observations. In either case specify visible metadata, including lengths, scheduling, failures and retries. A proof that hides x from an auditor gives no protection from a provider that processed x in clear. For a single provider, encrypted evaluation is one candidate for input protection. A two-sided claim also needs model privacy for what the client receives and a binding link between encrypted evaluation and the specified plaintext semantics.

**Transcript privacy.** For an honest prover, require simulation of the *joint* extra transcript across adaptive jobs given the observer's inputs, authorized answers and declared leakage. Include registration artifacts or justify their hiding separately. Disclosing a stable release identifier permits linkage. Scores, routes, refinements and intermediate openings enlarge the interface. [The small readout test](../sealed-decision.md) distinguished all 256 members of one synthetic family by 72 authorized winner queries alone. Perfectly private proofs would leave that observation unchanged.

**What if the worker itself is compromised?** [Ordinary zero knowledge](https://crypto.stanford.edu/cs355/23sp/lec9.pdf#page=2) models a prescribed prover interacting with a verifier. Soundness constrains what even a dishonest prover can get accepted. Neither theorem says every implementation producing an accepted proof gives the same distribution of externally visible bytes. For a fixed job, even a service with only one successful payload can have two observable outcomes if abort is possible. To claim no additional disclosure, show that the complete externally observable behavior is simulatable from the permitted interface under the stated compromise model. Answer uniqueness proves one part of that obligation.

## What a VRF and seL4 add

A VRF with the required uniqueness property fixes one output for a fixed key and input. Its pseudorandomness guarantee has separate assumptions about key generation, knowledge of the secret and disclosure of the target proof. See [RFC 9381 §§3 and 7.1](https://www.rfc-editor.org/rfc/rfc9381.html#section-3). Fix the key, request label, draw index and retry semantics independently of the worker's choices. A committed seed alone proves no sampling law. Even with unique coins, the distribution conditional on delivery may differ from the intended law. For a fair binary draw, returning only outcomes equal to one gives a conditional probability of one. Correctness for each delivered draw still holds. The [finite Gumbel test](../certified-sample.md) checked the prescribed sampler on recorded prefixes. It did not test delivery fairness.

[seL4's proofs](https://sel4.systems/Verification/proofs.html) establish properties of particular kernel configurations and initialized domains. [Their assumptions](https://sel4.systems/Verification/assumptions.html) include hardware, boot and DMA behavior, and the confidentiality model excludes timing. A theorem about relational composition in Lean supplies no refinement proof for a deployed parser, verifier, accelerator, I/O path or release policy. The custody claim must account for all plaintext holders across preparation, execution, recovery and retirement, including copies outside the inference machine.

[RAND's 2024 SL5 definition](https://www.rand.org/content/dam/rand/pubs/research_reports/RRA2800/RRA2849-1/RAND_RRA2849-1.pdf#page=32) asks whether the whole system can plausibly withstand most highest-priority operations by the most capable state actors. Its [illustrative benchmark, Table 6.5](https://www.rand.org/content/dam/rand/pubs/research_reports/RRA2800/RRA2849-1/RAND_RRA2849-1.pdf#page=41), spans personnel, physical custody, supply chain, operations and assurance. The authors described production SL5 as an open engineering challenge in that report. An inference receipt supplies no SL5 assessment.

## What has actually run?

* [Open 27B replay](../trajectory-replay.md) checked 64 greedy decisions from 256 answer bytes in 16.04 s, versus 24.82 s for packed sequential execution. The verifier held the weights and recomputed all layers. Packing added 6,287,392,768 bytes. No private receipt was involved.
* [Hidden signed Walsh computation](../lossless-proof.md) checked 32 decisions in one noninteractive receipt. Direct absolute value cost 135,195 proof bytes, 144.76 ms to issue after preparation and 145.69 ms to verify. The prover held the model and public start. The verifier reconstructed the graph. This was a different, tiny integer machine.

For a closed 27B block, private witness retention, extra weight passes, proof bytes, rounds, peak memory and time to first verified release remain unmeasured here. A useful next test uses two synthetic releases whose winners agree on every reachable state while their logits differ, as in the readout test. Hold the authorized observations fixed apart from the declared pins. Compare every additional public field and the distribution of receipt lengths, delays and aborts over repeated jobs. A systematic difference demands an explanation or a broader leakage policy. Passing this test would support further investigation, without establishing simulation or custody.

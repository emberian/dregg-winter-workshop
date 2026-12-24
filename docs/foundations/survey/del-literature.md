# Survey lane `del-literature`: dynamic epistemic logic as the logic of cryptographic and distributed systems

Lane question: what does the research literature already know about DEL (and its neighbours) as
the logic of cryptographic and distributed systems, which of its constructs already appear in
ember's repos (even implicitly), which constructs are the right ones for "a DEL of a cryptographic
world computer", what is known to be impossible, and what is open.

Section 1 is adapted to a **literature inventory** (1A), followed by the **cross-repo construct
locations** (1B). The other lanes read the repos in depth; 1B only locates the constructs.

Papers saved this session to `~/paperbin/` (PDF + `pdftotext -layout` .txt):
`2018-goubault-ledent-rajsbaum-simplicial-complex-model-dynamic-epistemic-logic`,
`2020-vanditmarsch-goubault-ledent-rajsbaum-knowledge-and-simplicial-complexes`,
`2021-goubault-ledent-rajsbaum-simplicial-model-kb4n-agents-that-may-die`,
`2023-goubault-kniazev-ledent-rajsbaum-semi-simplicial-set-models-distributed-knowledge`,
`2023-goubault-kniazev-ledent-rajsbaum-simplicial-models-epistemic-logic-faulty-agents`,
`2025-goubault-flores-kniazev-ledent-categorical-logical-framework-iterated-protocols`,
`2026-goubault-ledent-rajsbaum-distributed-knowledge-in-simplicial-models`,
`2017-halpern-pass-knowledge-based-analysis-blockchain-protocol`,
`2017-brunnler-flumini-studer-logic-of-blockchain-updates`,
`2009-halpern-pass-raman-epistemic-characterization-zero-knowledge`,
`2021-logic-of-interactive-proofs-justification-2109.00775` (Lehnherr–Ognjanović–Studer),
`2012-kramer-logic-of-interactive-proofs-knowledge-transfer`,
`2024-costa-toward-dynamic-epistemic-verification-zero-knowledge`,
`2007-cohen-dam-complete-axiomatization-knowledge-and-cryptography`,
`2007-dechesne-wang-dynamic-epistemic-verification-security-protocols`,
`cwi-24250-towards-model-checking-cryptographic-protocols-dynamic-epistemic-logic` (Gattinger–van Eijck),
`2006-halpern-pucella-modeling-adversaries-logic-security-protocol-analysis`,
`2005-halpern-pucella-probabilistic-algorithmic-knowledge`,
`2003-oneill-halpern-secrecy-in-multiagent-systems`,
`2012-balliu-dam-leguernic-epistemic-temporal-logic-information-flow`,
`1998-baltag-moss-solecki-logic-public-announcements-common-knowledge-private-suspicions`,
`1989-plaza-logics-of-public-communications` (2007 Synthese reprint),
`1990-burrows-abadi-needham-logic-of-authentication`,
`2001-artemov-explicit-provability-constructive-semantics`,
`2017-artemov-epistemic-modeling-with-justifications`,
`2011-bucheli-kuznets-studer-partial-realization-dynamic-justification-logic`,
`2016-moses-knowledge-of-preconditions-principle`,
`2013-gonczarowski-moses-timely-common-knowledge`,
`2019-kuznets-prosperi-schmid-fruzsa-causality-epistemic-byzantine`,
`2019-williams-peterson-decentralized-common-knowledge-oracles`,
`2008-french-vanditmarsch-undecidability-arbitrary-public-announcement-logic`,
`2023-galimullin-kuijer-apal-common-knowledge-sigma11-hard`,
`2026-topos-theoretic-interpretation-blockchain-sheaves-consensus-2606.19519`.
Already in paperbin and used: `halpern-moses1990-knowledge-common-knowledge-distributed-environment`,
`artemov2008-logic-of-justification`, `2007-askarov-sabelfeld-gradual-release`,
`gurevich-neeman2008-dkal-...`, `garg-bauer-bowers-pfenning-reiter2006-linear-logic-authorization-knowledge`,
`gammie-vandermeyden2004-mck-model-checking-knowledge`, `gratzer2021-multimodal-dependent-type-theory`.

**Reading depth (honest).** Definitions and main theorem statements read (in the .txt) for:
Goubault–Ledent–Rajsbaum 2018, Goubault–Ledent–Rajsbaum 2026, Halpern–Pass–Raman 2009,
Lehnherr–Ognjanović–Studer (nearly whole paper), Halpern–Pass 2017, Brünnler–Flumini–Studer 2017
(intro, model, update clause), Artemov 2008 (J0, constant specifications, Correspondence/Realization
Theorem), Halpern–Moses 1990 (all theorem statements), Moses 2016 (KoP principle and theorem list),
Cohen–Dam 2007 (introduction and definitions list), Costa–Perini Brogi 2024 (first half: protocol, SPEC,
operational semantics; not the DEL proofs). Abstract plus theorem list only: Baltag–Moss–Solecki 1998,
Plaza, GKLR 2023 (both), GFKL 2025, Galimullin–Kuijer 2023, French–van Ditmarsch 2008, Kramer 2012,
Kuznets et al. 2019, Bucheli–Kuznets–Studer 2011, Halpern–Pucella (both), O'Neill–Halpern, Balliu et al.,
Askarov–Sabelfeld (abstract and the knowledge-set definition), Gattinger–van Eijck, Dechesne–Wang,
Williams–Peterson, DKAL, Garg et al. The 2026 topos/blockchain preprint was skimmed: it is a position
paper with no theorems. **Not retrieved this session; cited from prior knowledge and marked [I]:**
Fagin–Halpern–Moses–Vardi *Reasoning About Knowledge* (book), van Ditmarsch–van der Hoek–Kooi *DEL*
(book), Herlihy–Kozlov–Rajsbaum *Distributed Computing Through Combinatorial Topology* (book),
Halpern–Moses–Tuttle 1988 (ACM abstract only), Renne 2011 "Public communication in justification
logic", Baltag–Renne–Smets 2014, Artemov 2006 "Justified common knowledge", Yavorskaya's multi-agent LP,
Galimullin–Kuijer AiML 2024 "Varieties of distributed knowledge" (cited by ember's `CommonSecret.lean`).

---

## 1A. Literature inventory

### 1A.1 Public announcements and action models (the "D" in DEL)

- **Plaza 1989** (`1989-plaza-...`): PAL over S5ₘ; announcement = restriction of the Kripke model to
  the worlds where the announced formula holds. Results: completeness, decidability, and
  *interpretability* of the announcement logic in the static logic (Thm 2.5 "On interpretability of
  LK⁺ₘ in LKₘ", via reduction axioms, Prop 2.3). Without common knowledge, announcements add no
  expressive power.
- **Baltag–Moss–Solecki 1998** (`1998-baltag-moss-...`): action models ("action structures") with
  preconditions, the product update M ⊗ A, and modalities [α] in the object language. Abstract:
  "a sound and complete logical system ... and we study its expressive power". §4: L([α]) is no more
  expressive than modal logic; §5.1: "L([α], □*) is More Expressive than Modal Logic with □*";
  Theorem 5.10 (Completeness) "For all φ, ⊢ φ iff ⊨ φ. Moreover, this relation is decidable."
  Private announcements, announcements with suspicious outsiders, and secure group announcements are
  all instances of one construction. This is the general form of "a semi-private event".
- **[I] van Ditmarsch–van der Hoek–Kooi (book, 2007)**: the standard reference. It includes Moore
  sentences and *unsuccessful updates* (announcing p ∧ ¬K_a p makes it false). This matters for
  "announce that a secret is still secret".
- **Undecidability once you quantify over announcements.** French–van Ditmarsch 2008: "the
  satisfiability problem for arbitrary public announcement logic (APAL) is co-RE complete, via a
  tiling argument." Galimullin–Kuijer 2023: "the satisfiability problem of APALC on S5-models ... is
  Σ¹₁-hard. This implies that neither the validities nor the satisfiable formulas of APALC are
  recursively enumerable. Which, in turn, implies that APALC is not finitely axiomatisable."

### 1A.2 Common knowledge, coordinated attack, knowledge-based programs

- **Halpern–Moses 1990** (`halpern-moses1990-...`). Prop 4: "Any correct protocol for the coordinated
  attack problem has the property that whenever the generals attack, it is common knowledge that
  they are attacking." Theorem 5: "Let R be a system in which communication is not guaranteed ...
  |G| ≥ 2 ... such that no messages are received in r⁻ up to time t. Then for all formulas φ it is
  the case that (I, r, t) ⊨ C_G φ iff (I, r⁻, t) ⊨ C_G φ." Theorem 7: the same for unbounded delivery
  times. Theorem 8: "Let R be a system with temporal imprecision ... Then for all runs r ∈ R, times t,
  and formulas φ it is the case that (I, r, t) ⊨ C_G φ iff (I, r, 0) ⊨ C_G φ." (CK cannot be gained
  in practical systems.) The weakenings: ε-common knowledge C^ε, eventual common knowledge C^◇,
  timestamped C^T. Theorem 12: "(a) if it is guaranteed that all clocks show identical times, then at
  time T on any processor's clock, C^T_G φ ≡ C_G φ. (b) ... within ε ... C^T_G φ ⊃ C^ε_G φ. (c) if ...
  each local clock reads T at some time, then C^T_G φ ⊃ C^◇_G φ." Theorems 9 and 11 extend
  unattainability to C^ε and C^◇ when communication is unreliable or unbounded.
- **Moses 2016, Knowledge of Preconditions** (`2016-moses-...`): "If φ is a necessary condition for
  does_i(α) then K_i φ is a necessary condition for does_i(α)". Theorem 3.1 (the KoP Theorem) is
  stated for "conscious actions". Theorem 4.3 (C-K of Preconditions): simultaneous actions need common
  knowledge of their preconditions. Corollary 4.4: "C_G ψ_go is a necessary condition for all fire_i
  actions in the Firing Squad problem." Theorem 5.3 (Ordering and Nested Knowledge). This principle
  is why a world computer needs proofs at all: a contract that acts on φ must *know* φ.
- **Gonczarowski–Moses 2013, Timely common knowledge**: the epistemic state that explicit bounds on
  relative action times require. It generalizes CK, ε-CK and eventual CK.
- **[I] FHMV, *Reasoning About Knowledge***: the runs-and-systems model, interpreted systems, and
  *knowledge-based programs* ("if K_i φ do α") with their implementation theory.

### 1A.3 Epistemic logic for security protocols

- **BAN 1990** (`1990-burrows-abadi-needham-...`; not reread). This is a belief logic ("P believes
  X", "P sees X", "P said X", "fresh(X)", "P controls X") with an idealization step. The standard
  critiques [I]: it does not treat secrecy, protocol idealization is informal, and it has no
  semantics. Abadi–Tuttle 1991 supplies a possible-worlds semantics. Cohen–Dam 2007 embeds BAN and
  SVO.
- **Cohen–Dam 2007, complete axiomatization of knowledge and cryptography** (`2007-cohen-dam-...`).
  This paper names the core obstacle. In standard Kripke semantics agents are "cryptographically
  omniscient, i.e., know all equalities: t = t′ → □_A t = t′ (1) ... For example,
  x = decrypt(y, z) → ...". Their fix is a counterpart semantics: indistinguishability is taken up to
  *permutations of the term domain* (Def 3, s ∼_ρ s′). Theorem 1: "s ≈ s′, if and only if, ∃ρ : s ∼_ρ s′"
  (static equivalence = permutation-indistinguishability). Theorem 4: "⊢ F ⇔ ⊨ F". They get the
  epistemic characterization "A deduces x ↔ ∃y. □_A y = h(x)". This is the symbolic-world answer to
  "knows the ciphertext but not the plaintext".
- **Halpern–Pucella 2005/2006, algorithmic knowledge.** Knowledge is what the agent's algorithm
  outputs. Adversary capabilities are restrictions on algorithms (Dolev–Yao is one algorithm), and
  randomized knowledge algorithms give *evidence* rather than knowledge.
- **O'Neill–Halpern 2003, secrecy**: "one agent maintains secrecy with respect to another if the second
  agent cannot rule out any possibilities for the behavior or state of the first agent." They show
  that nondeducibility and several noninterference definitions are special cases.
- **Declassification as knowledge change.** Askarov–Sabelfeld 2007 (gradual release) model attacker
  knowledge as the set of initial memories consistent with the low observations. "The essence of
  gradual release is that this knowledge must remain constant between releases." Balliu–Dam–Le Guernic
  2011 use epistemic *temporal* logic to capture noninterference and declassification.
- **DEL applied to crypto protocols.** Dechesne–Wang 2007 (DEL verification of security protocols:
  "[α]φ: in any possible run, φ holds right after α"). Gattinger–van Eijck (*Epistemic Crypto Logic*:
  register models that efficiently encode large Kripke models of numbers, with Diffie–Hellman
  formalized). Costa–Perini Brogi 2024 (SPEC, a protocol language with an action-model semantics;
  they prove ZK, PoK and non-repudiation *as epistemic formulas* for one toy protocol, BKP, in a
  symbolic setting).

### 1A.4 Zero knowledge and proofs as epistemic objects

- **[I] Halpern–Moses–Tuttle 1988** (STOC; abstract read via ACM): defines *practical knowledge*.
  The abstract states that "the prover does not leak any knowledge of any fact (other than the fact
  being proven)", and extends the result to "knowledge of how to compute". The term for this is
  *knowledge security*.
- **Halpern–Pass–Raman 2009** (`2009-halpern-pass-raman-...`). It opens: "Since both probability and
  the computational power of the prover and verifier play crucial roles in the definition of zero
  knowledge, it is clear that the standard notion of knowledge (truth in all possible worlds) will
  not suffice." They introduce G^{M,m*,λ}_v R: "the verifier can generate a y satisfying R using M with
  probability λ at time m*". Def 3 (relation hiding): for every poly-time R and M there exist M′, ε
  (ε(V*,·) negligible) such that "R ⊨ at time 0 (s ∈ R_L(x) ∧ G^{M,m*,λ}_v R ⇒ G^{M′,0,λ−ε}_v R)".
  **Theorem 1: "The interactive proof system (P, V) for L is computational zero knowledge iff the
  system P × V^pp is relation hiding for L."** Theorem 2 gives concurrent ZK. Def 5 (witness
  convincing): "R ⊨ at time 0 pr^λ_p(◇accepts) ⇒ G^{M,0,λ−ε}_p R⁺_L". **Theorem 3: "(P, V) for L is a
  proof of knowledge iff the system P^pp × V is witness convincing for L."** ZK and PoK are both
  *knowledge-how* (ability to generate) statements, quantified over algorithms, with negligible slack.
- **Lehnherr–Ognjanović–Studer 2021/23, IPJ** (`2021-logic-of-interactive-proofs-justification-2109.00775`).
  A probabilistic two-agent *justification* logic. It has the S4 modalities □_P and □_V, the terms
  `t ::= c | x | t·t | t+t | !t | fⁿt`, LP axioms (j) `s:_a(A→B) → (t:_a A → s·t:_a B)`, (j+), (jt), (j4)
  `t:_a A → !t:_a t:_a A`, and (jyb) `t:_a A → □_a A`, plus approximate probabilities P≈r over the Hardy
  field Q[ε]. Interaction axioms: (c) `t:_P α → P≥1−1/nᵏ(fⁿ_t :_V □_P α)`,
  (s) `¬(t:_P α) → P≤1/nᵏ(fⁿ_t :_V □_P α)`, (cω) `t:_P α → P≈1(f^ω_t :_V □_P α)`. Def 20 (*evidentially
  zero-knowledge*): "for all inputs x belonging to L, the probability of the verifier knowing the
  prover's evidence for x belonging to L is negligible", i.e. `t:_P α → P≤1/nᵏ(fⁿ_t :_V t:_P α)`. Their
  conclusion: "IPJ cannot model the original definition because we cannot compare justification terms
  ... The essence of a zero knowledge proof of a proposition α is that the verifier knows that the
  prover knows α, but the verifier does not know the prover's justification for α ... **the verifier
  has explicit knowledge of the implicit knowledge of the prover.**" They cite Yavorskaya's
  verification operator `t:_P α → !_VP t :_V t:_P α` as the NP (non-ZK) case.
- **Kramer 2012–13** (abstract): a "Logic of Interactive Proofs" built as an interactive analogue of
  the Gödel–McKinsey–Tarski–Artemov embedding. Proofs "effectuate a transfer of propositional
  knowledge ... via the transmission of certain individual knowledge" (knowledge-transfer reading).

### 1A.5 Justification logic (proofs as explicit terms `t : φ`)

- **Artemov 2001, 2008** (`2001-artemov-...`, `artemov2008-...`). J0: "A2. Application Axiom
  s:(F → G) → (t:F → (s · t):G), A3. Monotonicity Axiom s:F → (s + t):F, s:F → (t + s):F." Constant
  specifications CS give "logical awareness" (Thm 3.3, Internalization for axiomatically appropriate
  CS). **Theorem 8.1 (Consolidated Correspondence Theorem)**: J ↝ K, JT ↝ T, J4 ↝ K4, LP ↝ S4,
  J45 ↝ K45, JD45 ↝ KD45, JT45 ↝ S5. "The core of Theorem 8.1 is the Realization Theorem: One can
  recover justification terms for all modal operators in valid principles of epistemic modal logics
  ... negative occurrences of the modality are realized by (distinct) free variables, and the positive
  occurrences by justification polynomials." Artemov presents justification logic as an escape from
  logical omniscience: the size of a justification term tracks the cost of knowing. Artemov 2001: LP is
  arithmetically complete, and S4 is realized in LP (the BHK semantics of provability).
- **Dynamic justification logic.** Bucheli–Kuznets–Studer 2011 (OPAL, "term operators to reflect public
  announcements on the level of justifications"). They prove only a **partial** realization theorem
  for Gerbrandy–Groeneveld PAL. [I] Renne 2011 (public communication in JL) and Baltag–Renne–Smets 2014
  (justified belief, explicit knowledge, conclusive evidence) also belong here.
- Neighbouring authorization logics with a "knows/says" modality: DKAL (distributed knowledge
  authorization language) and Garg–Bauer–Bowers–Pfenning–Reiter 2006 (a modal enrichment of *linear*
  logic for consumable authorizations, with cut elimination). Garg et al. is the bridge between the
  frame's structural-rule ladder and its knowledge modalities.

### 1A.6 DEL and epistemic logic for blockchains and consensus (2017–2026)

- **Halpern–Pass 2017** (`2017-halpern-pass-...`). Definitions: T-consistency, Δ-weak growth,
  T-Δ-acceptability. Proposition 3.1: "If a run satisfies T-consistency and Δ-weak-growth, then it is
  T-Δ-acceptable." "There is no known blockchain protocol that is T-Δ-acceptable" deterministically.
  Indexical honest set H; B^S_i φ := K_i(i ∈ S ⇒ φ). **Theorem 5.2: "The following are equivalent:
  (a) P is T-Δ-acceptable in context γ; ... (d) for all ledgers X, I ∈ H ∧ T-prefix(X, L) ⇒
  C^{Δ□}_H (T-prefix(X, L)) is valid in I_{P,γ}."** Consequence: "T-consistency does not suffice to get
  Δ-□ common knowledge; we really do need Δ-weak growth." **Theorem 6.3** is the probabilistic version
  (T-Δ-ε-acceptable iff ... `init(Pr(acc) ≥ 1−ε) ∧ [I ∈ H ∧ T-prefix(X, L) ∧ acc ⇒ C^{Δ□,acc}_H(...)]`).
  This is the precise statement of "finality manufactures an approximation of CK".
- **Brünnler–Flumini–Studer 2017, BCL** (`2017-brunnler-...`). A DEL whose update operators [i, A]
  are "receiving new blocks". A model is (I, BC, PU, v) with PU the *provisional updates* (out-of-order
  blocks). It is sound and complete via *conditional* reduction axioms, and updates are total ("unlike
  traditional public announcements, blockchain updates cannot lead to an inconsistent state"). "BCL is
  the first dynamic epistemic logic that features provisional updates of this kind." It is
  propositional and single-agent: "in LB we cannot express higher-order knowledge".
- Williams–Peterson 2019: incentive mechanisms that put *common-knowledge a-posteriori truths* on chain
  (oracles), framed with repeated games rather than modal logic.
- Kuznets–Prosperi–Schmid–Fruzsa 2019 give the first epistemic analysis of causality with Byzantine
  agents. The "multipede" is the communication structure "necessary for verifying preconditions for
  actions" (KoP under Byzantine faults). Follow-ups cover repair and recovery (2024) and "brain in a
  vat": agents cannot know they are correct.
- Hernández–Sánchez-Soto 2026 (arXiv 2606.19519): topos/sheaf thesis for blockchains ("liveness cover"
  sieves). It contains no theorems.

### 1A.7 Simplicial and topological epistemics

- **Goubault–Ledent–Rajsbaum 2018** (`2018-goubault-ledent-rajsbaum-...`). Theorem 1: "S_A and K_A are
  equivalent categories" (pure chromatic simplicial complexes ≃ proper Kripke frames). Theorem 2 extends
  this to models. Corollary 1: "The axiom system S5n + Loc is sound and complete w.r.t. the class of
  simplicial models." Definition 1: "M, X ⊨ K_a φ iff for all Y ∈ F(C), a ∈ χ(X ∩ Y) implies M, Y ⊨ φ".
  **Theorem 3 (knowledge gain)**: "a morphism f : M → M′ ... φ a formula which does not contain
  negations except, possibly, in front of atomic propositions. Then, M′, f(X) ⊨ φ implies M, X ⊨ φ"
  (morphisms only lose knowledge; it extends to C_B). Proposition 3: simplicial product update
  agrees with the Kripke product update. Definition 2: "A task T is solvable in A if there exists a
  morphism δ : I[A] → I[T] such that π_I ∘ δ = π_I". **A protocol is an action model, a task is an
  action model, and solvability is a morphism.** Theorem 4: "The binary consensus task is not solvable
  by IS." Theorem 5: "The 2-set agreement task is not solvable by IS."
- Extensions: van Ditmarsch–Goubault–Ledent–Rajsbaum 2020 (overview); KB4ₙ "agents that may die"
  (2021); impure complexes for faulty agents (GKLR 2023, arXiv 2311.01351); **semi-simplicial sets
  for distributed knowledge** (GKLR 2023, arXiv 2303.14976: "a group of agents may distinguish two
  worlds, even though each individual agent in the group is unable to distinguish them", which is the
  geometric counterpart of pseudo-models). Goubault–Flores–Kniazev–Ledent 2025: the protocol complex
  is the Yoneda extension of a one-round "protocol functor", with a free algebra for multi-round
  protocols.
- **Goubault–Ledent–Rajsbaum 2026** (arXiv 2602.06945): **common distributed knowledge CD_α φ, with
  α ∈ P(P(Ag)) a set of groups** ("K_a φ ⇔ CD_{{a}} φ, C_A φ ⇔ CD_{{a}|a∈A} φ, D_A φ ⇔ CD_{A} φ").
  Common knowledge relates to consensus, and distributed knowledge to *majority consensus*. When a
  task is unsolvable they exhibit a "logical obstruction, a formula that should always be known
  according to the task specification, but which the players cannot know." **α is exactly a quorum
  system**; this paper studies only α = all pairs.
- [I] Herlihy–Kozlov–Rajsbaum (book): the Asynchronous Computability Theorem; FLP and set-agreement
  impossibility as topological obstructions. Sheaf-theoretic task characterization (Felber–Flores-
  Galeana 2025, already in paperbin) and Abramsky–Brandenburger contextuality are the sheaf side.

### 1A.8 Modal type theories that internalize knowledge

- Justification logic is the proof-theoretic internalization: LP terms are the proof terms. Artemov–
  Bonelli's intensional λ-calculus [I] makes `t:φ` a type former.
- Multimodal dependent type theory (Gratzer 2021, in paperbin, not reread). A mode theory with one
  modality per agent or level fits information-flow and "who may know" as modalities. DCC
  (dependency core calculus) and its "says" monads are the security instance [I].
- Constructive type-theoretic epistemics: Primiero 2008 *Information and Knowledge: A Constructive
  Type-theoretical Approach*; Primiero–Taddeo, a modal type theory for trusted communications (PDF not
  retrievable) [I, abstract-level].
- Mechanizations of DEL exist in Coq and Isabelle (PAL completeness in Isabelle, *J. Logic Comput.*
  2024; dynamic bisimulation in Coq 2021). I found none in Lean.

---

## 1B. Cross-repo construct locations (locating only; other lanes read deeply)

The grep covered `obend/lean`, `breadstuffs/metatheory`, `breadstuffs/docs`, `minidregg`,
`dregg-winter-workshop/{dsig-v2/lean, panzk/lean, docs}`. The vocabulary splits cleanly:
`Kripke`, `epistem*`, `distributed knowledge`, `common knowledge`, `indistinguishab*` and `sheaf` are
common, while `justification logic`/`Artemov`, `public announcement`, `action model` (every hit is
"interaction model"/"transaction model") and `knowledge-based program` have **zero** real hits.

| Construct | Where (file:line) | Status |
|---|---|---|
| S5 / Kripke frame with indistinguishability, faulty set | `breadstuffs/metatheory/Metatheory/EpistemicConsensus.lean:68` `structure Frame` (`Indist`, `indist_refl`, `Alive`, `Faulty`; cites GKLR arXiv 2311.01351); ported to `minidregg/Theory/EpistemicConsensus.lean:68` and to `obend/lean/Obend/Consensus/Epistemic.lean` (S5 laws `knows_truth`/`knows_pos_introspection`/`knows_neg_introspection` at :624–634) | theorems; only reflexivity is used in breadstuffs |
| `K_i`, `D_B` | `EpistemicConsensus.lean:98` `Knows i φ w := ∀ w', F.Indist i w' w → φ w'`; `:106` `DistKnows B φ w := ∀ w', (∀ i, B i → F.Indist i w' w) → φ w'` | definitions + theorems |
| "verified ⇒ known by all" | `EpistemicConsensus.lean:122` `verified X w₀ := fun _ => Discharged X.stmt w₀` (a **constant** proposition); `:159` `honest_distributed_knows_discharged ... := fun _ _ => hd` | world-independent, so the knowledge is trivial; the content is in `Verifiable` |
| quorum ⇒ consistent knowledge | `obend/lean/Obend/Consensus/Epistemic.lean:723` `epistemic_quorum_pooled_knowledge`, `:755` `epistemic_quorum_agreement` (two 2f+1 quorums in 3f+1) | theorems; this is the CD_α-over-quorums shape (1A.7) without the name |
| threshold distributed knowledge ("common secret") | `breadstuffs/metatheory/Metatheory/CommonSecret.lean:101` `DistKnowsGeK B φ := TF.ReachesThreshold B ∧ TF.base.DistKnows B φ TF.base.actual`; `:134` `subThreshold_secret_blind`; `:221` `threshold_jump`; doc `breadstuffs/docs/deos/COMMON-SECRET-EPISTEMICS.md` | theorems over a toy XOR frame (`:251`) |
| **justification terms (constructive K)** | `breadstuffs/metatheory/Dregg2/Authority/Epistemic.lean:102` `Knows pocket a φ := ∃ w : W, pocket a w ∧ Discharged φ w`; `:121` `inductive Pooled` (`seed`/`mix`, the closure under a combine, analogous to JL `+`/`·`); `:147` `DistributedKnows`; `:155` `ThresholdKnows`; thesis doc `breadstuffs/metatheory/CONSTRUCTIVE-KNOWLEDGE.md` §0 "capability = constructive knowledge = a verifiable witness" | theorems; **justification logic implemented but never named** |
| common knowledge via finality | `Dregg2/Authority/Epistemic.lean:168` `structure FinalityFloor` (`finalized_visible : ∀ d w, Finalized d w → ∀ a, visible a w`), `:181` `CommonAt floor d φ := ∃ w, floor.Finalized d w ∧ Discharged φ w`, `:650` `certFloor` with `visible := fun _ cert => CertValid cert`, `:660` `finality_is_common`; prose `breadstuffs/docs/THE-FEDERATION-KNOWS.md §4` ("a ledger ... is a common-knowledge prosthesis") | theorems; see §3 for the gap against Halpern–Moses |
| knowledge-based guards (knowledge-based programs) | `Dregg2/Authority/Epistemic.lean:966` `inductive EpistemicAtom` (`knownBy`, `distributedAmong`, `commonAt`, `privateTo`), `:978` `EpistemicAtom.cost` (free / quorumLatency / finalityLatency); `:948`–`950`: "NOT installed here — `Exec.Program` is untouched" | design + denotation, not installed |
| ZK as epistemic position | `breadstuffs/metatheory/Metatheory/ConstructiveKnowledge.lean:212` `verifier_learns_only_acceptance : D.acceptancePos < D.contentPos := lt_of_le_of_ne ...` (an order-theoretic consequence of the `Disclosure` parameter; the indistinguishability is an explicit OPEN note at :231ff); `Metatheory/EpistemicDial.lean:63` `inductive Dial`, `:182` `leak_mono`, `:199` `accepts_invariant_under_dial` | sketch-level: the real ZK content is a parameter |
| observational indistinguishability (genuine) | `Dregg2/Authority/SelectiveDisclosure.lean:191` `presentation_hides_undisclosed` (`observerView p = observerView p'` under equal masks, predicate views and disclosed slots), `:212` `disclosed_slot_is_revealed` (teeth), `:270` `multishow_unlinkable` | theorems about a view function: this is O'Neill–Halpern secrecy in shape |
| agreement = distributed knowledge; fork = obstruction | `minidregg/Kernel/HyperedgeKnowledge.lean:121` `agreement_is_distributed_knowledge`, `:93` `fork_has_no_distributed_apex`; `breadstuffs/metatheory/Dregg2/Apps/SheafHyperedge.lean:144`; `Dregg2/Apps/EpistemicSheaf.lean` (H⁰ = consensus, H¹ = fork, "sheaf of verifiers") | theorems over finite frames; the sheaf language is mostly prose |
| declassification events | `minidregg/Theory/PrivateComputationDeclaration.lean:29` `DisclosureIntent ... | declassify (authority)`, `:35` `DisclosureEffect ... | declassify (authority) (release)` | typed events with authority, **no epistemic update semantics** |
| KoP-shaped necessity ("what must be common") | `dregg-winter-workshop/panzk/lean/PanZk/Layerless/NecessityLaws.lean:16` "Tier 2: irreducible common knowledge"; `:107` `nf_exclusivity_not_iconfluent`, `:124` `live_local_rule_double_spends`, `:144` `no_local_deadline_decider`, `:272` `modality_placement_classification` | theorems; this is Moses KoP + CALM, unnamed |
| Kripke frames + modal μ-calculus with E_G, C_G, with a certificate checker | `dregg-winter-workshop/dsig-v2/lean/Dsig/Kripke/ModalFixpoint.lean:57` `structure KripkeFrame`; `:770` `commonKnowledge_iff_reachable : evalModal M env (.common G φ) w = true ↔ ∀ v, PlusGroupReach M G w v → evalModal M env φ v = true`; `verifyKripkeCert_sound ... (hAcc : verifyKripkeCert M φ rootWorld proof challenges = true) : rootWorld < M.numWorlds ∧ evalModal M emptyVarEnv φ rootWorld = true`; `verifyKripkeCert_complete`; a descriptor of `□`/`◇` alone is `Dsig/Emit/Generators.lean` `compileKripkeBoxDiamondDescriptor`; also `Dsig/Kripke/AtlAndTropical.lean` (ATL games), `ParityProgress.lean` | **engineering**: certificates, read whole, *of* epistemic model-checking facts (frame public or `WideAnchor`-committed) |
| proof-of-a-proof (hidden justification term) | `dregg-winter-workshop/panzk/lean/PanZk/ZkLean/SlabEmit.lean:545` `zkLeanSlabCircuit_sat_implies_hasType ... : ∃ pf, HasType ⟨env, []⟩ [] pf (decodedGoalTy sh pubIo)`; `PanZk/ZkHol/*` (the zkHOL checker: "A proof witness for the zero-knowledge HOL checker is a flat arena") | engineering; this is literally IPJ's "explicit knowledge of implicit knowledge" (□φ shown, t hidden) |
| simplicial / sheaf (non-epistemic) | `obend/lean/Obend/Slot/SupportSheaf.lean` (footprint sheaf, delta-lens), `Obend/Geometry/CochainAndGauge.lean` | not epistemic; listed so the synthesis does not conflate them |

---

## 2. Map onto the frame

**K_a (transferable proof).** [R] The literature gives three non-equivalent precise readings:
(i) possible-worlds K (HM, FHMV), which is cryptographically omniscient (Cohen–Dam eq. (1)); (ii)
knowledge-how / ability to generate (HMT 1988, HPR 2009 Thm 1 and 3); (iii) explicit evidence `t:_a φ`
(Artemov; IPJ). The frame's "K φ without K w" is, *verbatim*, IPJ's conclusion: "the verifier has
explicit knowledge of the implicit knowledge of the prover" (`fⁿ_t :_V □_P α` holds, `fⁿ_t :_V t:_P α`
is negligible). [R] Ember's `Knows pocket a φ := ∃ w, pocket a w ∧ Discharged φ w` is reading (iii)
with possession made explicit (a per-agent evidence set, as in Fitting/IPJ evidence functions `E^w_a`).
[I] What is missing in the repos is reading (ii): `verifier_learns_only_acceptance` stands in for HPR's
relation hiding with an order-theoretic parameter.

**C φ (finality).** [R] HM90 Thms 5/7/8 make exact CK unattainable. Halpern–Pass Thm 5.2/6.3 give the
*right* replacement for chains: Δ-□ common knowledge among the indexical honest set H, with
probability ≥ 1−ε. [R] Ember's `CommonAt` collapses the E^k tower onto one shared finalized witness.
That move has a name in the literature: [I] Artemov's *justified common knowledge* (a single
justification term that is common evidence). But `certFloor` sets `visible := fun _ cert => CertValid cert`,
so "visible to a" means "valid", with no delivery and no time. [I] `CommonAt` is therefore *common
justifiability*: a transferable justification exists that every agent *could* check. That is
HM's C^◇ at best, and only after delivery. This is the place where the frame's "approximate" is
absorbed silently.

**D_G (thresholds/MPC).** [R] Semantically D_G is intersection of relations, and geometrically a shared
face in semi-simplicial sets (GKLR 2023). CD_α (GLR 2026), with α a family of groups, is the natural
modality for **quorum systems**. [R] Ember has all three readings separately: intersection (`DistKnows`),
constructive pooling (`Pooled`, `ThresholdKnows`), and a threshold grade (`DistKnowsGeK`). Obend's
`epistemic_quorum_agreement` is a CD_α-over-Byzantine-quorums fact without the operator.

**Restricted knowledge / declassification.** [R] Secrecy is "cannot rule out" (O'Neill–Halpern).
Declassification is "knowledge constant between releases" (Askarov–Sabelfeld), equivalently an
epistemic-temporal formula (Balliu et al.). [R] Ember has typed `declassify` *events*
(PrivateComputationDeclaration) and a genuine view-indistinguishability theorem
(`presentation_hides_undisclosed`), but no semantics connecting the event to a change in anyone's
knowledge.

**Knowledge at a time.** [R] The literature offers HM's C^T, timely CK, and Halpern–Pass's Δ.
I found no epistemic logic of time-locks/VDFs. [R] In ember's repos the "time" of `CommonAt` is a
wave depth `d`, and panzk's `no_local_deadline_decider` is the KoP shape for deadlines.

**DEL dynamics.** [R] The literature has general action models (BMS 1998), blockchain updates (BCL),
protocols-as-action-models (GLR 2018), and ZK protocols as action models (Costa–Perini Brogi).
[R] Ember's repos have **no dynamics at all**: every epistemic construct is a static frame or a static
evidence predicate. There is no product update, no "before vs after the proof", and nothing like the
GLR knowledge-gain theorem.

**Structural-rule ladder.** [R] Garg et al. 2006 (linear logic + knowledge/affirmation modalities, cut
elimination) is the existing bridge between §2 and §1 of the frame. [I] JL's `+` (sum) is weakening
and `!` is contraction-like (copy the proof as evidence about itself). A linear justification logic,
where evidence is consumed, is where "double spend = contraction" meets "proof = evidence".

**Depth summary.** Literature: theorems everywhere, but each piece is small, mostly propositional, and
none combines ZK + consensus + thresholds + time. Repos: definitions and theorems of static modalities
(research level, ported three times), two engineered artifacts with real epistemic content
(dsig's modal-μ PIOP compiler, which is emitted, and panzk's ZK proof-of-typing), and guards that are
designed but not installed.

---

## 3. Fits and starts

- **The same S5/DistKnows/verified module, ported three times**: breadstuffs `Metatheory/EpistemicConsensus.lean`
  became `minidregg/Theory/EpistemicConsensus.lean` ("ATLAS §3 inventory item 5, ported from breadstuffs")
  and then `obend/.../Consensus/Epistemic.lean` ("Mathlib-free port"). Each port keeps the
  world-independent `verified` trick and adds no dynamics. This is a recurring idea carried forward,
  not deepened.
- **Justification logic, reinvented without the name.** `Knows := ∃ w, pocket a w ∧ Discharged φ w`
  (`Pocket` = evidence possession; `Pooled` = closure under combination; `CommonAt` = a shared term;
  `privateTo` = non-transferable evidence). The realizability/BHK framing in `CONSTRUCTIVE-KNOWLEDGE.md`
  is Artemov 2001's framing. Nothing cites Artemov, Fitting, Renne or Studer (grep: zero hits).
- **Sheaf language, partially cashed.** `EpistemicSheaf.lean` states consensus as H⁰ and fork as H¹ in
  prose and proves finite gluing and non-gluing. The simplicial epistemic semantics it cites (GKLR) is
  carried only as a `Faulty`/`Alive` predicate on a Kripke frame; the comment says the vertex-colouring
  vacuity of dead agents is *not* reproduced ("here we keep the honest reflexive core").
- **ZK as a disclosure order.** `ConstructiveKnowledge.lean:212` proves `acceptancePos < contentPos`
  from `≤` and `≠` fields of a parameter. The cryptographic content is an OPEN note. The literature
  statement it stands in for is HPR Thm 1 (relation hiding). [I] Ember's own bar ("vacuous theorems
  build green") applies here.
- **Contradictions with the frame** (from the literature):
  1. "A ZK proof is a public announcement that reveals only its truth." In PAL an announcement of φ is
     truthful, public and *about φ*. A ZK proof announces `∃t. t:_P φ` (that P has a justification),
     to an audience fixed by **transferability**. An *interactive* ZK transcript is simulatable, so it
     is not evidence to third parties (deniability). That makes it a *private* announcement to V that
     cannot seed E_G, let alone C_G. Only NIZK is a public announcement. Ember's `privateTo`/DV
     separation (THE-FEDERATION-KNOWS §4, §7) already encodes this, and the frame should adopt it.
  2. "Consensus manufactures an approximation of C". This is right, but the repos' `CommonAt` is stated
     as exact. The literature's precise target is Halpern–Pass's indexical, probabilistic Δ-□ CK.
  3. The frame lists K, C, D, restricted and timed knowledge as modalities of one kind. HPR and HMT show
     that ZK and PoK are **knowledge-how** (generation ability under resource bounds), not
     knowledge-that. That is a different modality, and the frame lacks it.

---

## 4. Gaps

**Predicted by the frame, absent from the repos:**
- Action models / product update (any DEL dynamics). There is not one instance; all grep hits are
  false positives.
- Probability and negligible functions inside epistemic modalities (HPR, IPJ, Halpern–Pass all need them).
- Computational indistinguishability as the accessibility relation. [I] It is *not* an equivalence
  relation in the S5 sense: transitivity survives only polynomially many hybrid hops with additive ε.
  So the modal logic of computational knowledge is not S5, and the literature (HPR) avoids the issue
  by switching to a generate operator.
- Time-indexed knowledge (C^T, timely CK). There is no epistemics of time-locks/VDFs/commit–reveal,
  although `commit.?reveal` appears in ~120 files as mechanism.
- Simplicial semantics actually used, and CD_α for Byzantine quorum systems.
- Installed knowledge-based guards (`EpistemicAtom` is designed, not wired).

**What the frame is missing (the literature has it):**
- **Knowledge of Preconditions** (Moses): the reason a world computer needs proofs. "If φ is necessary
  for α then K_i φ is necessary for α", and for simultaneous actions C_G φ (Thm 4.3). PanZk's
  `NecessityLaws` is this theorem family, unnamed.
- **Cryptographic omniscience** (Cohen–Dam): the obstacle any Kripke-style crypto epistemics hits first.
  The fixes are counterpart/permutation semantics, algorithmic knowledge, or justification terms.
- **Indexical honest sets** (Halpern–Pass; Kuznets et al.): agents do not know whether they are in the
  honest set ("brain in a vat"), so CK is among "the honest", via B^H_i φ = K_i(i ∈ H ⇒ φ).
- **Transferability/deniability** as a modality axis distinct from secrecy.
- **Knowing-how vs knowing-that** (PoK vs ZK).
- **Limits of quantifying over announcements**: APAL is undecidable and APALC is Σ¹₁-hard, so "no future
  proof ever reveals s" is not a finitely axiomatizable property in general.

**Open problems (no answer found in the literature):**
1. One logic with action models whose events are cryptographic (prove, share, finalize, release) and
   whose accessibility is computational/simulation-based. Costa–Perini Brogi is symbolic and has one
   toy protocol. HPR is static (no update operators). IPJ is two-agent with no update.
2. A full realization theorem from DEL (action models) into dynamic justification logic. Only partial
   realization is known for PAL (Bucheli–Kuznets–Studer 2011).
3. Simplicial or semi-simplicial models for *Byzantine* (not crash) agents, combined with CD_α over
   quorum systems. GLR 2026 handles α = pairs only; Byzantine epistemics (Kuznets et al.) are
   runs-and-systems, not simplicial.
4. An epistemic characterization of composable (UC) security, analogous to HPR for ZK. I found none.
5. Knowledge-at-a-time for VDF/time-lock/witness-encryption release. I found nothing epistemic.
6. A DEL library in Lean. The Coq/Isabelle mechanizations exist; dsig has model-checking *certificates*
   for modal μ-calculus but no update logic.

---

## 5. The three most important things

1. **The right constructs already exist in three separate literatures; the open target is their
   combination.** (a) *Simplicial DEL* (Goubault–Ledent–Rajsbaum 2018 and later) for the distributed
   side: protocols are action models, tasks are action models, solvability is a morphism
   `δ : I[A] → I[T]`, morphisms only lose knowledge (Thm 3), semi-simplicial sets give distributed
   knowledge, and CD_α with α a family of groups is the native modality for quorum systems.
   (b) *Multi-agent justification logic* (Artemov LP/J0 with the Correspondence/Realization Theorem;
   Yavorskaya's `!_VP`; Lehnherr–Ognjanović–Studer's IPJ) for proofs as explicit evidence `t:_a φ`.
   There, ZK is exactly "the verifier has explicit knowledge of the implicit knowledge of the prover".
   (c) *Computational knowledge* (Halpern–Pass–Raman: ZK ⇔ relation hiding, PoK ⇔ witness convincing;
   Cohen–Dam permutation semantics; Halpern–Pucella algorithmic knowledge) for the cryptographic side.
   Pieces of a "DEL of a blockchain" exist (Brünnler–Flumini–Studer BCL 2017; Halpern–Pass 2017;
   Costa–Perini Brogi 2024 for ZK), but each is small and propositional, and nobody has joined
   (a)+(b)+(c). The frame's hypothesis holds for the synthesis, not for the parts.
2. **What is known to be impossible or unexpressible.** Exact common knowledge is unattainable with
   unreliable or unbounded communication or temporal imprecision (HM90 Thms 5, 7, 8). What chains
   achieve is Δ-□ common knowledge among an *indexical* honest set, with probability ≥ 1−ε, and only
   with Δ-weak growth on top of T-consistency (Halpern–Pass Thms 5.2, 6.3). Plain Kripke knowledge is
   cryptographically omniscient (Cohen–Dam: `t = t′ → □_A t = t′`). Possible-worlds knowledge cannot
   characterize ZK (HPR), and pure justification logic captures only "evidential ZK", because it
   cannot compare terms (IPJ). Quantifying over announcements is undecidable (APAL, co-RE complete) and
   not r.e. with common knowledge (APALC, Σ¹₁-hard). Consensus and 2-set agreement are unsolvable as
   logical obstructions (GLR Thms 4–5). The frame should add Moses's Knowledge of Preconditions
   (acting on φ requires knowing φ, and simultaneous action requires C φ) as the reason proofs and
   finality are needed at all.
3. **Ember's repos already implement a static, constructive justification-style epistemics, and none
   of the dynamics.** The pieces: `Knows pocket a φ := ∃ w, pocket a w ∧ Discharged φ w`, `Pooled`,
   `ThresholdKnows`, `CommonAt` over a `FinalityFloor`, and cost-graded `EpistemicAtom` guards
   (`breadstuffs/metatheory/Dregg2/Authority/Epistemic.lean:102–181, 966–978`), with the S5/DistKnows
   module ported to minidregg and obend. Two engineered artifacts carry real epistemic content:
   `dsig-v2/lean/Dsig/Kripke/ModalFixpoint.lean` (`verifyKripkeCert_sound`/`_complete`,
   certificates for modal μ-calculus with E_G/C_G, which the checker reads whole) and
   `panzk/lean/PanZk/ZkLean/SlabEmit.lean:545` (a ZK proof that `∃ pf, HasType ... pf goal`: □φ shown,
   the term hidden). The concrete gaps a synthesis must close: no action models or product update
   anywhere; no probability; no computational indistinguishability (the ZK law at
   `ConstructiveKnowledge.lean:212` is order-theoretic with the cryptography left OPEN); no time on
   knowledge. Also, `CommonAt` absorbs Halpern–Moses by setting `visible := CertValid`, so it is
   *common justifiability* (≈ HM's eventual C^◇, or justified common knowledge), not common knowledge
   at a time. The guard atoms are not installed (`Epistemic.lean:950`).

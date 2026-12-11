# Open worlds: hold a vertex, not the complex

2026-12-11, notes from a conversation with ember. The question: how to state distributed,
cryptographic, mobile computing "openly" (parties, code and data come and go; nobody holds the
global object) and faithfully to how cryptography and machines actually behave.

Tags: **[lit]** a published result (those marked ✓ were re-checked against the source or its
abstract today; the rest are from memory), **[found]** read in ember's repos by the survey lanes
(`survey/`), **[mine]** an inference of this note, to be tested.

## 1. Semi-simplicial types fail for the same reason

Defining the type of semi-simplicial types inside plain HoTT is still open ✓ (arXiv 2610.29585,
Oct 2026, says so). The attempts all try to *construct the whole infinitely coherent tower*.
The approaches that work stop doing that:

- **Displayed type theory** ✓ (Kolomatskaia–Shulman, arXiv 2311.18781): a coinductive definition,
  `codata SST where Z : SST → Type; S : (A : SST) → Z A → SSTᵈ A`. In their words: a type of
  points and, for each point, a displayed semi-simplicial type over the whole, "mimicking how
  simplices are generated through repeated cones". You are given a vertex and what lies over it.
- **Synthetic shapes**: make the interval or the simplices primitive and never build the tower
  (Riehl–Shulman simplicial type theory; cubical type theories; directed univalence ✓,
  Gratzer–Weinberger–Buchholtz, arXiv 2407.09146). **Two-level type theory** indexes from a
  strict outer level (obend has `Core/Cubical2LTT.lean` [found]).

**[mine]** This is the type-theoretic shadow of "nobody holds the complex": the workable
definitions are observational (a point and its cone), which is exactly what a node has (its
local state and its star).

## 2. Presentations that are local by construction

- **Event structures** [lit] (Winskel): events, a causality order, a conflict relation. A
  *configuration* is a conflict-free, causally closed set. Nobody needs the whole structure to
  hold a configuration.
- **Coherence spaces** [lit] (Girard): a set of tokens with a binary compatibility relation; the
  points are its cliques. A simplicial complex determined by pairwise compatibility (a flag
  complex) is the same data. This is the standard semantics of linear logic. Thresholds need an
  n-ary consistency predicate instead of a binary relation (general event structures have one).
- **Cryptographic realization** [mine, from standard parts]: events are content-addressed and
  signed; causality is hash inclusion; conflict is *decidable from the events themselves*
  (two events by one author neither of which cites the other; two events consuming one resource).
  A local state is a down-closed set of events. Shapiro's blocklace is this shape.
- **The epistemic complex** (Goubault–Ledent–Rajsbaum ✓) then has vertices (agent, view) and a
  simplex for every jointly consistent family of views. It is implicit in the compatibility test.
  Its knowledge operator is quantification along the view projections, which is obend's
  `forallAlong` [found].

## 3. Candidate laws

1. **Negative knowledge is the expensive thing.** Positive facts are monotone under growth of a
   view and transfer by evidence. Absence ("not spent before", "nothing else was accepted",
   "nothing is withheld") cannot be read off a partial view of an open world; it needs a
   completeness certificate, i.e. a closed boundary. CALM ✓ (Hellerstein–Alvaro): coordination
   is needed exactly for non-monotone programs. **[mine]** So consensus and finality manufacture
   *closed-world facts*; that is a sharper statement than "approximate common knowledge".
   Instances [found]: obend's `Lsafe` completeness tokens, nullifier and sorted-gap
   non-membership in sheetpan, degg-research's cutoff seal (`seal_survives_stable`).
2. **Exchange is a filled square; conflict is a hole.** In directed topology of concurrency
   [lit] (Pratt's higher-dimensional automata; Fajstrup–Goubault–Raussen) two independent events
   span a filled square, executions differing by such squares are directed-homotopic, and mutual
   exclusion leaves a hole. The classes of executions are the outcomes someone must choose among.
   No conflicts, one class, no consensus (a CRDT is literally conflict-free). This is the
   structural-rule ladder and CALM, drawn as a space.
3. **Forgetting is collapse that keeps the interface.** **[mine, conjecture]** A past with no
   unresolved conflict can be replaced by a commitment to it, provided the boundary others are
   attached to (their receipts) is preserved. A checkpoint is that collapse; recursion/IVC is its
   computational form; obend's `forget_refused_when_needed` and "cannot forget what an observer
   holds a receipt for" [found] are the side condition.
4. **Mobility is the link graph surviving a change of place.** Milner's bigraphs [lit] separate
   *place* (where a thing is) from *link* (what it is connected to). Ordinary names (addresses,
   paths, table offsets) are place-relative, so moving breaks them. **[mine]** Self-certifying
   names (hashes, keys) make links place-independent; that is what cryptography contributes to
   mobile computing. The same issue appears inside our proofs: pointer links are table offsets,
   and cross-proof reads need stable `(table, local)` names (`dsig-v2/notes/state-across-proofs.md`).
   Scope extrusion in the π-calculus = a capability introduction = a release event.
5. **Open membership.** A fixed agent set is a closed-world assumption. Models where agents are
   names that can be fresh or absent: presheaf models of the π-calculus (Cattani–Stark–Winskel,
   in `~/paperbin`), nominal sets [lit]; impure simplicial complexes where agents may be dead ✓
   (Goubault–Ledent–Rajsbaum 2021; van Ditmarsch–Kuznets 2021). **[mine]** A Byzantine agent is
   one whose views do not glue; evidence of equivocation is a transferable justification term
   for "not honest".

## 4. Cryptography and machines as they are

- **ε is a distance, not an equivalence.** The hybrid argument is the triangle inequality, so
  indistinguishability lives in a Lawvere-metric (quantale-enriched) setting [lit: Lawvere 1973;
  quantitative algebras, Mardare–Panangaden–Plotkin; the application is **[mine]**]. Leakage
  budgets already have a type theory of this kind: metric linear types for differential privacy
  (Reed–Pierce, "Distance makes the types grow stronger") [lit].
- **Statements are reductions.** A keyless hash always has collisions, so "no adversary exists"
  is false; what is true is an explicit reduction ✓ (Rogaway, "Formalizing Human Ignorance",
  ePrint 2006/281). obend's `digest256_binds_or_collides` ("equal, or here is a collision among
  these preimages") is that form [found].
- **Feasibility is a structural rule.** Graded modalities descend from Bounded Linear Logic
  (Girard–Scedrov–Scott 1992), introduced to characterize polynomial time by bounding
  contraction; light and soft linear logic continue the line [lit]. So the bounded observer and
  the structural-rule ladder are one subject.
- **Composable computational security is already an open-systems theory**: constructive
  cryptography (Maurer–Renner), state-separating proofs (Brzuska et al. 2018, in `~/paperbin`;
  SSProve), and process calculi whose terms are polynomial-time by typing
  (Mitchell–Ramanathan–Scedrov–Teague; IPDL) [lit, from memory].
- **Located and mobile code has a type theory**: Lambda 5 ✓ (Murphy–Crary–Harper–Pfenning 2004):
  worlds of intuitionistic S5 are network nodes, `□` is mobile code, `◇` is a remote address.
  Contextual modal type theory (Nanevski–Pfenning–Pientka) types code that is open in a context.
  **[mine]** obend's `Intention` (a pinned selection with a support footprint that can go stale)
  reads as a contextual type whose context is checked against a moving world.
- **No global time or state.** Knowledge is a function of one's causal past (Lamport 1978).

## 5. What one would hold

A node holds: a down-set of evidence-carrying events; a decidable compatibility test; feasible
tests with budgets; and, for negative facts, completeness certificates issued by whoever closed
that part of the world. Everything global (the complex, the execution space, finality) is derived
and never materialized.

## 6. To check before building on this

- Whether "finality = closed-world fact" and "checkpoint = interface-preserving collapse" are
  already stated in the literature (event structures with pruning; directed homotopy of
  checkpointed systems).
- Whether binary conflict suffices for our systems or thresholds force n-ary consistency.
- How obend's `FiberGrowth` theorems read as the growth lemmas of such a structure.
- A graded judgment that carries feasibility, leakage and ε together is a design question, not a
  known result.

## 7. Contexts are the open world (added after reading `~/dev/displayed-self`)

`~/dev/displayed-self` is ember's Lean development (about 58k lines, Dec 2026) of a polarized
quantitative core `λ_GDS` over grades `{0, 1, ω}` with displayed algebras, polynomial
derivatives, mixin telescopes, a graded heap machine and fully-in-place reuse. Read here: its
README and seven module headers, not the proofs; nothing was built. [found]

**Two senses of "display".** displayed-self proves, for strictly positive descriptions,
induction-recursion and finitary induction-induction, that initiality is equivalent to unique
sections of every displayed algebra (`initiality_iff_unique_displayed_sections`, after
Awodey–Gambino–Sojakova) [found]. A displayed algebra is the unary-parametricity image of an
algebra. Kolomatskaia–Shulman's dTT makes that image an *operation on types* (`Aᵈ`), guarded by
modalities, and allows *coinductive* types whose destructors land in it; that is the step that
defines semi-simplicial types ✓. displayed-self has the inductive half, M-types
(`Functorial/Coind.lean`) and parametricity as a meta-theorem; it has no internal display.
**[mine]** Whether display can be added to a graded core (what is the display of a linear type?)
is open as far as this note knows.

**A view is a cone-closed sub-telescope.** `Mixin/Telescope.lean` has stratified object
telescopes with *obligation-cone framing*: overriding an entry leaves untouched every proof whose
dependency cone is disjoint from it [found]. **[mine]** Read a telescope ordered by dependency as
an event structure without conflict: an entry is an event, its dependency cone is its causal
past, a cone-closed sub-telescope is a configuration, and inclusions of these are *thinnings*.
Then the standard lemmas of type theory are the open-world laws of section 3:
- weakening (a judgment survives context extension) = positive knowledge is monotone;
- strengthening (a variable can be dropped only if nothing left mentions it) = the forgetting
  law (`forget_refused_when_needed` in obend);
- a support footprint (obend `Slot`/`Intention`) = a dependency cone, and staleness = the cone
  moved;
- context extension = allocation or arrival (the "creation event" of `survey/SYNTHESIS.md`).

**Structural rules choose the shape category.** [lit, from memory unless marked] The category of
contexts of a type theory is the free monoidal category on one object carrying the structural
rules it admits, and those free categories are the classical shape categories:

| rules admitted | category of contexts | presheaves on it |
|---|---|---|
| none, ordered | discrete (ℕ) | graded/ordered-linear (Lambek) |
| exchange | finite sets and bijections | species; linear binding (Tanaka) |
| weakening, ordered | finite ordinals and monotone injections = thinnings = the **semi-simplex category** | semi-simplicial objects |
| weakening + exchange | finite sets and injections | nominal sets (the Schanuel topos); affine binding |
| weakening + contraction, ordered | the (augmented) simplex category, the "walking monoid" (Mac Lane) | simplicial objects |
| all three | finite sets and all functions | cartesian binding (Fiore–Plotkin–Turi) |

Faces are weakening, degeneracies are contraction, symmetries are exchange. Fox's theorem: a
symmetric monoidal category is cartesian exactly when every object carries a natural commutative
comonoid (copy and delete). Segal's machines are the homotopy-coherent version: Δ-shaped
diagrams with the Segal condition are E₁ (associative) monoids, Γ-shaped (finite pointed sets)
are E∞ (commutative). **[mine]** So "structural rules give rise to higher algebra" has an exact
form: the rules pick the indexing category, and the indexing category is the operad level. A
semi-simplicial type is a type family over *ordered affine* contexts of unbounded length, which
is why constructing all of them internally needs infinitely many coherences.

**[mine]** Causal views sit between rows: exchange holds only for independent events
(Mazurkiewicz traces: partially commutative monoids), contraction of a signed event is
equivocation, weakening is not having seen something. The shape category for an open
cryptographic world is then "finite posets of events and down-closed embeddings", a
partial-order version of the semi-simplex category. Whether that category has been studied under
another name is to be checked.

**Derivatives, operationally.** `FIP/DerivativeFIP.lean`: `derivGIBranch_arity` and
`frame_arity` say a zipper frame is exactly as wide as the constructor cell it suspends, for
every description and across erased indices [found]. The one-hole context is conserved in
space, which is the in-memory counterpart of "an opening is the structure with a hole".

## 8. Probes this suggests (2026-12-11)

None of these is a result. Each names what would show it wrong.

**P1. Protocols as typed terms, then search.** A transcript is a telescope: prover messages and
challenges, each challenge a hash of its dependency cone. Three typing disciplines fall out of the
frame:
- *Challenges are guarded.* A Schwartz–Zippel or special-soundness step may use challenge `r` on a
  polynomial only if all its coefficients lie in `r`'s cone. The coin-order attack on
  `PointerLinkCo` (`Dsig.Piop.PointerLinkSound.rust_order_attack`) is then a type error.
- *Claims are relevant resources* (contraction allowed, weakening not). Batching by a random
  linear combination is contraction; dropping a claim is the forbidden weakening. An accumulator is
  an open context of undischarged claims, folding is cut without cut elimination, the decider is
  the closing substitution, lag-one settlement leaves exactly one hole per proof.
- *Soundness error is a grade that adds* (section 4: ε is a distance).
This week's wins were rewrites with side conditions: bus → lookup (admit contraction and
weakening), dense → per-block (restrict to support), index + row sides fused (parallel
composition sharing variables), claim batching (contraction), lag-one (defer a cut), small-value
zerocheck (change representation, same messages). With protocols as typed terms and those as
rewrite rules with cost grades, alternatives can be searched (equality saturation) instead of
found one paper at a time. Substrate: ArkLib's compositional oracle reductions with round-by-round
soundness ✓ (blueprint, Sept 2026; `dsig-v2/lean-arklib`). A Kagi search found no type discipline
for challenge ordering; that is weak evidence of absence.
*Wrong if:* no type system rejects the unsound coin order without also rejecting protocols we
know sound (e.g. ones that legitimately reuse a challenge), or compositional soundness needs
side conditions too global to type.

**P2. Binding from the world instead of from the proof.** The opening is 80–93% of our proof
bytes. A data-availability layer already publishes a tensor/Reed–Solomon encoding that samplers
query; that encoding can serve as the polynomial commitment ✓ (Evans–Angeris, "The Accidental
Computer", ePrint 2025/918; ZODA; FRIDA, Crypto 2024, DAS from FRI). **[mine]** For us: a
cross-proof pointer link whose target is a *published* table needs no deferred opening from a
prover; whoever keeps the table available answers its openings. Deferred openings
(`state-across-proofs.md`) and availability (ingredient 5) are one mechanism, and the in-circuit
hashing that binds public inputs at the edge disappears for data that is published anyway.
*Wrong if:* the DA encoding and BinPcs cannot share a code and field without losing either the
sampling guarantee or our binary-field arithmetic, or the bytes published exceed the bytes saved
for the workloads that matter.

**P3. Soundness distributed over bounded observers.** If codewords are published, the query phase
need not be in the proof: each verifier samples a few positions itself (real interaction, nothing
to grind), local soundness is weak, and one detection is a transferable refutation. System
soundness is then a statement about the population of samplers. minidregg's optimistic-regime
theorems give the exact obligations (`∃ i, Honest i ∧ Knows i`, `Actuated`) [found].
*Wrong if:* targeted deception of a single verifier matters for the application (the known
weakness of availability sampling), or too few samplers exist.

**P4. One annotation, two costs.** A language with a monotone core and *declared closures*:
monotone rules (joins, lookups, attenuation) need no coordination and compile to lookup
arguments; every non-monotone step (negation, aggregation, spend) names the closure it relies on
(a seal, a finalized prefix, a completeness certificate) and compiles to a permutation,
sortedness or non-membership argument plus a finality dependency. The same marker gives the
coordination cost and the proof cost. Seeds ✓: Dedalus and Bloom (Datalog in time and space,
with non-monotonic "points of order"), authorization logics with `says`
(Abadi–Burrows–Lampson–Plotkin, in `~/paperbin`), Biscuit tokens (Datalog, attenuation by
appending blocks), ZKSQL. In ember's repos [found]: minidregg `Pred/CoordinationDial`, obend
`Lsafe` tokens, degg-research's cutoff seal.
*Wrong if:* real programs put closures everywhere, so the annotation separates nothing.

## 9. The "source of truth" primitive, restated (2026-12-11)

Prompted by a remark of Andras Gerlits: the world needs a distributed, temporally consistent
"source of truth" primitive, and most of the infrastructure stack would go if it existed.

- **What the stack is for.** **[mine]** Cache TTLs, delivery guarantees on queues, idempotency
  keys, locks with fencing tokens, sagas, change-data-capture, reconciliation jobs: each lets a
  process act on a belief about what others have seen or done. Acting on a fact requires knowing
  it (Knowledge of Preconditions, `survey/SYNTHESIS.md`), and most of these manufacture a
  *negative* fact: nothing newer exists, this was not processed before, nobody else holds it. So
  the stack is ad hoc epistemics, and by law 1 its irreducible part is closure.
- **"Temporally consistent."** [lit] A consistent cut (Chandy–Lamport) is a set of events closed
  under happened-before, which is a configuration (section 2). So the phrase can only mean: every
  answer is read at one configuration and names it. It cannot mean a shared present
  (Halpern–Moses).
- **"Source of truth."** **[mine]** A place-noun (law 4). What can exist is a gluing condition
  with certificates: each holder has a local section and evidence that it extends to the others'.
- **The primitive, as five verbs.** **[mine]**
  `read(name, cut)` returns a value with evidence against the cut;
  `absent(name, cut)` returns evidence of non-membership;
  `closed(region, cut)` returns a certificate naming who closed it, under what assumption, at
  what ε;
  `extends(cut, cut')` returns evidence, or else a transferable proof of a fork;
  `append(event)` cites its dependencies, and a non-monotone event names the closure it relies on
  (P4).
- **What goes.** Trust in every intermediary: caches, replicas and queues become untrusted movers
  of `(value, evidence)`. Reconciliation between holders of evidence against comparable cuts.
  Idempotency machinery (spent-ness is `absent` with a certificate). A narrow instance is
  deployed [lit]: transparency logs (Certificate Transparency, the Go checksum database) give
  `read` and `extends` (inclusion and consistency proofs) and make mirrors untrusted; verifiable
  maps (CONIKS) add `absent`.
- **What stays.** The price of closure: a latency floor, with optimistic action below it as
  `¬¬upheld` plus carried obligations. Facts that originate outside the system (evidence with
  trust rungs: who says). Confidentiality: one shared truth is at odds with need-to-know, so the
  usable form is evidence about what one holds without showing it, and release as an event.
- **Cost is the gate.** **[mine]** The primitive is viable when evidence is cheap per transition
  and per read. That is what `dsig-v2/notes/floor.md` and `state-across-proofs.md` measure: a
  cross-proof read of a prior committed table is `read`, and P2 has the published encoding answer
  it.
- **To read.** Burgess–Gerlits, "Continuous Integration of Data Histories into Consistent
  Namespaces" (arXiv 2204.00470; abstract only read here): data stay where they were collected
  and index pointers assign coordinates to consistent slices. Whether their slices are
  configurations, and what plays the part of `closed`.

*Wrong if:* by weight the stack exists mostly for other reasons (performance isolation,
organizational boundaries); then the primitive removes the reconciliation layer and little else.

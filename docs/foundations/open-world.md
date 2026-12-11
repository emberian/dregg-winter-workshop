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

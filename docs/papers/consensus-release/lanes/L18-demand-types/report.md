# L18: demand types, product-mix auctions, and commit-once confidential clearing

L18 lane, 21 December 2026. Research lane. Nothing here is implemented in a protocol or proved in a proof assistant.

Tags. [READ source, place] = I read it there myself. [RAN] = I ran it; scripts and outputs are in `scripts/` next to this file. [INFERRED] = my own reasoning or arithmetic. An [INFERRED] claim that rests on a paper I did not open says "from memory".

Names. K = number of goods (the dimension of the price vector). T = number of price ticks per good. A *dot* is a product-mix bid (b_1, …, b_K; ±1). B&K = Baldwin and Klemperer, Econometrica 2019. T–Y = Tran and Yu. BGKL = Baldwin, Goldberg, Klemperer, Lock, "Solving strong-substitutes product-mix auctions". BKL = Baldwin, Klemperer, Lock, "Implementing Walrasian equilibrium: the languages of product-mix auctions" (2026 draft). "The paper" = ember's dark-coordination preprint v0.3.0. DUAL = `dragons-clutch/archive/gen1/docs/research/DUAL_IS_THE_MEASURE.md`. Route M = the masked-sum release of L13 §2.4.

## 0. Answers in brief

**Cold question.** "For which policy classes can an owner commit once, go offline, and still be guaranteed an equilibrium allocation, and what exactly does the confidential clearing reveal beyond the price?"

*Which classes.*

1. **Divisible goods: every concave piecewise-linear valuation.** No demand-type condition is needed. In bid form this is any valid bid collection of the substitutes product-mix language [READ BKL §5.3: "Competitive equilibrium always exists in a substitutes PMA with divisible goods"; Prop. F.2].
2. **Indivisible unit lots: concave valuations that all belong to one unimodular demand type, fixed by the venue at founding.** This is exact at the level of classes. Equilibrium exists for every finite set of concave valuations of type D and every relevant supply if and only if D is unimodular [READ B&K Thm 4.3, Cor. 4.4].
   - The main instance is strong substitutes. It has a complete and unique bidding language of positive and negative dots [READ BKL Thm 3.1, Cor. 3.2].
   - Its unimodular changes of basis are also guaranteed, for example claims on consecutive intervals [READ B&K §3.2, Prop. 4.7].
3. **Not guaranteed:** any non-concave policy (all-or-none lots, minimum fill, start-up cost), and any mixture whose demand-change vectors have a determinant of 2 or more. Section 2 lists which dClutch and energy order types fall on which side [RAN `unimod.py`].

"Guaranteed" also needs three things fixed at founding: the type, a rule that picks one equilibrium price, and a tie rule. For strong substitutes the lowest equilibrium price vector exists and is unique [READ Murota Thm 8.3; BKL fn 30], so the price rule needs no discretion.

*What the clearing reveals beyond the price.* It depends on the design, and the first answer is a negative one.

- **Releasing the aggregate indirect utility on the full tick grid reveals the whole book without names.** The signed dot count at b equals the (K+1)-th mixed difference of the aggregate at b − (1, …, 1). I checked this for K = 1 to 4 with positive and negative dots [RAN `pma_experiment.py`]; section 3.1 gives the two-line proof [INFERRED]. So design (a) of the brief is an anonymous bulletin board of all bids. On a coarser grid it reveals bump-weighted dot counts [RAN `coarse_grid.py`].
- **A proof-carrying clearing can reveal the price vector and nothing else to the public.** For books of positive dots the equilibrium relation is one argmax check per dot plus one conservation sum, and it is exact [RAN `cert_check.py`]. Each owner then learns its own bundle.
- **What no design removes.** The lowest equilibrium price is itself K equalities, each met by some committed dot [RAN `price_support.py`, positive-dot books]. Ties need a joint allocation step, because a price does not determine fills [READ Hsu et al. abstract; RAN]. Each owner still infers from its own fill [READ paper §3.2, §4.2].

**Does "a K-dimensional price needs owners online" fall?** I could not find that sentence in `dragons-clutch` (I grepped the whole tree; the closest text is `SIMPLEX_AUCTION.md` §4 and §11 and DUAL §6.3). Taking it as the root's reading:

- **It falls as a statement about information.** A committed valuation, or a dot list, answers every price vector in advance. That is the design reason for the product-mix auction: a single sealed round replaces a multi-round auction [READ Klemperer 2018 §1]. Ausubel's auction is the online version of the same computation: "The auctioneer announces a vector of current prices, bidders report quantities demanded at these prices" [READ Ausubel 2006 abstract].
- **It survives as a statement about cost under linear release.** In one dimension the committed function is T numbers and Route M sums them. In K dimensions the function is T^K numbers, and the compact description (the dots) enters the aggregate non-linearly. Table in §3.1.
- **Unimodularity is not what removes the need to be online.** It removes the possibility that no equilibrium exists. Concavity matters more for energy: unit commitment breaks concavity, which no demand type repairs [READ B&K §4.1: individual concavity is necessary].

**Corrections to the root's sketch.** Section 1.6 has the full list. The two that change designs: dots are tropical *linear factors*, not monomials; and the Lyapunov minimiser always exists, so an argmin release cannot by itself tell anyone that an equilibrium exists.

**Recommendation.** [INFERRED]
1. Use the dot language as the order type. Restrict v1 to positive dots: every multiset of them is valid, and the certificate is local.
2. Do not build design (a) beyond K = 1. Build the certificate (design d) on the existing dClutch verifier shape, and find the price with the existing three-party clearing (design b).
3. For dClutch, the basket language that keeps integral equilibria is "single Eggs, the complete set, and interval baskets" [RAN]. Weighted baskets, arbitrary event baskets and either-or bids across outcomes do not [RAN].

---

## 1. The theory, from the sources

### 1.1 Valuations, the locus of indifference prices, demand types

- **Setting.** An agent has a valuation u : A → R on a finite set A ⊂ Z^n of bundles. Coordinates may be negative, so sellers and traders are agents too. Utility is quasilinear: the agent maximises u(x) − p·x. Prices may be negative [READ B&K §2.1].
- **Demand set.** D_u(p) = argmax_{x ∈ A} {u(x) − p·x} [READ B&K §2.2].
- **Locus of indifference prices (LIP).** L_u = {p : |D_u(p)| > 1}. "This set is known as a 'tropical hypersurface' in the mathematics literature" [READ B&K Def. 2.1].
- **Facets and weights.** The LIP is a union of (n−1)-dimensional facets that separate unique-demand regions. Crossing a facet F changes demand by w_u(F) times the primitive integer vector normal to F [READ B&K Def. 2.2, 2.3, Prop. 2.4].
- **Equivalence.** A weighted rational polyhedral complex is the LIP of some valuation if and only if it is balanced. A balanced one determines a unique concave valuation once one demand set and one value are fixed [READ B&K Thm 2.14, citing Mikhalkin].
- **Concavity.** u is concave if A contains every integer point of its convex hull and u agrees with its concave majorant on A. Equivalent: every demand set is discrete-convex [READ B&K Def. 2.10, Lemma 2.11].
- **A valuation and its concave majorant have the same LIP** [READ B&K Lemma 2.12]. A bundle that is never demanded is invisible in price space. Section 2.1 uses this.
- **Demand type.** Let D ⊂ Z^n be a set of non-zero primitive integer vectors closed under negation. "The demand type defined by D comprises valuations u such that every facet of L_u has normal vector in D" [READ B&K Def. 3.1]. A valuation belongs to every type that contains its facet normals.
- **Named types** [READ B&K Def. 3.5, 3.7, 3.9; Prop. 3.6, 3.8, 3.10]:
  - ordinary substitutes: vectors with at most one positive and at most one negative entry;
  - ordinary complements: vectors whose non-zero entries share a sign;
  - strong substitutes: vectors with at most one +1, at most one −1, and no other non-zero entry. A valuation is strong substitutes iff it is concave and of this type. Strong substitutes equals M♮-concavity [READ B&K fn 16; BGKL §2.1 citing Shioura–Tamura Thm 4.1].
- **Aggregation.** The aggregate LIP is the union of the individual LIPs, and facet weights add. A set of valuations is of type D iff every aggregate of them is [READ B&K Lemma 3.13, Cor. 3.14]. In quantity space the aggregate valuation is max{Σ u_j(x_j) : Σ x_j = y}, which "is the tropical product of the tropical polynomials that are the individual valuations" [READ B&K fn 20].
- **Repackaging.** A unimodular matrix G turns type D into type G⁻¹D and preserves equilibrium existence [READ B&K Prop. 3.11, 4.7]. Two changes of basis of strong substitutes are named:
  - "consecutive games": the vectors are sums of consecutive unit vectors, for goods "which have a natural fixed order, and for which any contiguous collection of goods may be considered as complements";
  - generalised gross substitutes and complements: two groups, substitutes inside a group, 1:1 complements across [READ B&K §3.2].

### 1.2 The Unimodularity Theorem

- **Equilibrium.** A price p and bundles x^j ∈ D_{u^j}(p) with Σ x^j equal to the supply [READ B&K Def. 4.1]. The *relevant* supplies are the integer bundles in the convex hull of the aggregate domain.
- **Unimodular.** "A set of vectors in Z^n is unimodular if every linearly independent subset can be extended to a basis for R^n, of integer vectors, with determinant ±1" [READ B&K Def. 4.2]. If D spans R^n this is: every n of them have determinant 0 or ±1 [READ B&K Cor. 4.5].
- **Theorem 4.3.** "An equilibrium exists for every pair of concave valuations of demand type D, for all relevant supply bundles, iff D is unimodular." Corollary 4.4 extends it to every finite set [READ].
- **What the two directions mean.**
  - Sufficiency: at any price, the aggregate demand set contains every integer point of its hull. T–Y give the key lemma: for lattice polytopes with edge directions in a unimodular D, taking integer points commutes with Minkowski sum [READ T–Y Lemma 4.3].
  - Necessity is a worst case over the class. Given a non-unimodular independent subset, one builds agents whose domains are two bundles each, and the aggregate parallelepiped has an interior integer point that nobody demands [READ B&K Lemma 4.16 and the necessity proof]. A particular book of a non-unimodular type may still have an equilibrium; the Intersection Count Theorem tests particular pairs [READ B&K Thm 5.1].
- **Individual concavity is necessary and, with indivisible goods, not sufficient** [READ B&K §4.1].
- **Substitutes are not what equilibrium needs.** "Every demand type for which an equilibrium is guaranteed … is a unimodular basis change of a demand type which contains only complements valuations" [READ B&K Prop. 6.2]. B&K give a pure-complements 4 × 9 type that is not a basis change of any substitutes type [READ §6.1]. The strong-substitutes vectors are a *maximal* unimodular set, so one valuation outside that type can be met by strong-substitutes valuations that break equilibrium [READ §6.2].
- **Size of a failure.** When the vectors are not unimodular, the number of missing bundles in a parallelepiped is one less than the determinant, and B&K "expect these determinants should give bounds on the extent to which supply constraints need to be relaxed to achieve equilibrium" [READ B&K fn 21]. That is an expectation, not a theorem.
- **Prior form.** Danilov, Koshevoy and Murota (2001) have the sufficiency direction; B&K and T–Y both say so [READ B&K §4.3; T–Y §1].
- **The hotel example.** u_s = max(40x_1, 30x_2) and u_c = min(50x_1, 50x_2). At (30, 20) the aggregate demand is {(1,0), (0,1), (2,1), (1,2)}, and (1,1) is never demanded [READ B&K §4.2.1]. Reproduced: no equilibrium price on integer or half-integer prices in [0,120]² at supply (1,1); 496 integer equilibrium prices once the complement value is raised to 100 [RAN `unimod.py`].

### 1.3 The tropical reading, and what a dot is

- **Tropical polynomial of a valuation.** f_u(x) = ⊕_{a∈A} u(a) ⊙ x^a = max_a {u(a) + a·x}. With x = −p this is the indirect utility. Its tropical hypersurface, negated, is the LIP. The regular subdivision it induces on A is the set of demand sets [READ T–Y §3, eq. 3].
- **Aggregation is tropical multiplication.** f_U = f_{u^1} ⊙ … ⊙ f_{u^J}, the hypersurface of the product is the union, and "competitive equilibrium exists at a point a ∈ Z^n if and only if it is a marked point in Δ_U" [READ T–Y Lemma 3.1].
- **Integer-programming form.** Equilibrium at a* exists iff a certain linear programme has an integral optimum. The classical unimodularity theorem of integer programming then gives the hard direction [READ T–Y Thm 5.1, Cor. 5.4, Prop. 5.5].
- **In T–Y the monomials are bundles.** T–Y define a product-mix auction as agents handing in valuations u_j : A_j → R [READ T–Y §2]. They do not use dots.
- **A dot** is (b_1, …, b_K; w) with w = ±1. With a notional reject good 0 and b_0 = p_0 = 0, the dot demands the goods in argmax_{i ∈ {0..K}} (b_i − p_i). A positive dot is a unit-demand bidder with values b [READ BGKL §1, §2.2].
- **Indirect utility of a bid list.** f_B(p) = Σ_{b∈B} w(b) · max_{i∈{0..K}} (b_i − p_i) [READ BGKL eq. 3]. Each summand is a tropical *linear* form. So a bid list is a factorisation of the owner's tropical polynomial into linear factors, and a negative dot is a tropical division. Lin and Tran study exactly "factorization and rational factorization" of such polynomials [READ Lin–Tran abstract only; BKL fn 9 says it gives the same decomposition in the strong-substitutes case].
- **Aggregating bid lists is concatenation.** If each list is valid, so is the union [READ BGKL §2.5].

### 1.4 The bidding languages

- **Validity.** A list is *valid* if f_B is convex. Equivalent: at every price and every pair of goods i, i′, the weights of the dots marginal on both sum to at least 0. Equivalent: some strong-substitutes valuation has f_B and D_B as its indirect utility and demand [READ BGKL Thm 1].
- **Positive dots are always valid.** "the bids automatically express 'strong substitutes' preferences" [READ BGKL fn 2].
- **Negative dots are needed for the generic case.** A demand generated by positive dots only makes at least one of the three M♮ inequalities an equality [READ BGKL §1, Example 2]. I reproduced Example 2: the four dots {(2,4;+1), (4,2;+1), (4,4;−1), (6,6;+1)} have the stated valuation as conjugate on the whole 0..8 grid [RAN].
- **Completeness and uniqueness.** "For any concave substitutes valuation v, there exists a unique bid collection B such that D_B = D_v", and for strong substitutes all its bids are strong-substitutes bids [READ BKL Thm 3.1, Cor. 3.2]. The general substitutes bid is a triple (values; trade-offs; multiplicity) [READ BKL §2.2].
- **Checking validity** of a list with negative dots is coNP-complete in general. It is polynomial when the number of goods or the number of negative dots is bounded [READ BGKL Thm 2, 3].
- **Sellers and the auctioneer use the same language.** A supply schedule is a fixed supply plus buy-back bids [READ BKL §2.3, §5.2].
- **In use.** Klemperer designed the auction for the Bank of England after the September 2007 Northern Rock run; the Bank "now uses it regularly", as its Indexed Long-Term Repo auction, with interest rates as prices and collateral classes as goods [READ Klemperer 2018 pp. 1–4; BKL §5.4]. I did not find the date of the first auction in what I read, so "since 2008" in the sketch is unverified. Implementations so far used positive bids only [READ BGKL §1]. Klemperer lists "selling close-substitutes 'types' of energy" as an application, and Lock worked on a product-mix platform for renewable-energy tax credits [READ Klemperer 2018 p. 2; BKL fn 18].
- **Incentives.** The auction is not strategy-proof. Bidders report "approximately truthfully" if none is a large share of the market [READ BKL §1].

### 1.5 How equilibrium is computed, and its complexity

- **The Lyapunov function.** L(p) = p·S + Σ_i V_i(p), with V_i the indirect utilities. It "is convex", its subgradient at p is the excess supply, and for discrete goods under the substitutes condition "the minimizers of L(·) correspond to Walrasian equilibrium price vectors" [READ Ausubel 2006 eq. 10, §VII, proof of Lemma 3; his Propositions 1–5 are in a companion paper I did not read].
- **Discrete convex analysis version.** For monotone, integer-valued, M♮-concave valuations:
  - p ∈ Z^n_+ is an equilibrium price iff it minimises L [READ Murota Thm 8.1];
  - each V_j and L are L♮-convex [READ Thm 8.2];
  - the equilibrium prices form a bounded L♮-convex set, so the least and the greatest exist and are unique [READ Thm 8.3];
  - an integer equilibrium price exists [READ Murota §8.2 and fn 42].
- **Local optimality is global.** For L♮-convex g, p minimises g iff g(p) ≤ g(p + χ_Y) and g(p) ≤ g(p − χ_Z) for all subsets Y, Z of the goods [READ Murota Thm 7.14]. That is 2(2^K − 1) neighbours. Each side is a submodular set-function minimisation, so it is polynomial in K [READ Murota §7.3].
- **Steepest ascent is exact.** Starting below the least equilibrium price, repeatedly add the minimal minimiser X of L(p + χ_X). The number of price updates "is exactly equal to ‖p*_min − p°‖_∞" [READ Murota Thm 8.4].
- **With bid lists.** g_t(p) = f_B(p) + t·p is evaluated in O(K|B|). Long steps bound the iterations by K|B|. Total price-finding time is O(K²|B|² log M + K|B|·T(K)), where M bounds bid entries and T(K) is one submodular minimisation [READ BGKL §3, Thm 5].
- **Allocation is the harder problem.** "bidders cannot simply be allocated an arbitrary bundle they demand at the market-clearing price". BGKL's algorithm runs in O(K²|J|(α(K)·K|B| + T(K))) for |J| bidders [READ BGKL §2.5, Thm 4, Thm 19].
- **Positive bids are a linear programme.** For divisible goods the product-mix auction with positive bids is one LP with a demand row per bid and a supply row per good; "the shadow prices on the LP's supply constraints are corresponding equilibrium prices". For indivisible strong substitutes it is a minimum-cost network flow [READ BKL §5.3, Cor. F.4, F.5]. The Bank "uses a simple linear programme" [READ Klemperer 2018 fn 3].
- **Aggregate demand is enough for prices.** With only an oracle returning aggregate demand at a queried price, equilibrium prices are found in Õ(K) queries for gross substitutes and Õ(K²) in general when an equilibrium exists; "the number of buyers plays no role"; no allocation can be computed in that model [READ Paes Leme–Wong abstract and §1.1].
- **Without structure it is hard.** Deciding existence of equilibrium at a given supply contains subset-sum [READ T–Y §5.3].
- **Prices do not allocate.** "the minimal equilibrium prices necessarily induce indifferences"; with arbitrary tie-breaking over-demand can be Ω(n); under a genericity condition it is at most 1 per good [READ Hsu–Morgenstern–Rogers–Roth–Vohra abstract and §1]. Prices at which every agent's demand is unique and clears exist iff the equilibrium allocation is unique [READ Paes Leme–Wong §1.2].

### 1.6 The root's sketch, claim by claim

| Claim | Verdict |
|---|---|
| A valuation defines a tropical hypersurface in price space; facet normals are integer demand-change vectors; the set of such vectors is the demand type | Correct. One refinement: a demand type is a set D chosen in advance, and a valuation "is of type D" when its normals lie in D [READ B&K Def. 3.1]. |
| Equilibrium exists for all valuations of a type iff the vector set is unimodular | Correct for *concave* valuations and *relevant* supplies. "Unimodular" is the extension-to-a-basis property, not only n × n minors [READ B&K Def. 4.2, Thm 4.3]. |
| Dots are monomials of a tropical polynomial (Tran–Yu) | Not accurate. In T–Y the monomials are bundles and the coefficients are their values. A dot is a tropical linear factor; a bid list is a product of them [READ T–Y eq. 3; BGKL eq. 3]. |
| The Bank of England has used it since 2008 | Designed 2007–8 and in regular use [READ]. First-auction date not found in what I read. |
| Equilibrium prices minimise Σ indirect utilities + p·supply | Correct under substitutes [READ Ausubel; Murota Thm 8.1]. Outside that, the minimiser still exists but need not be an equilibrium price. In the hotel example at supply (1,1) the unique integer minimiser is (30, 20) with value 60, the best integer welfare is 50, and (1,1) is in the hull of aggregate demand there but not in it [READ B&K Lemma 2.19; RAN `extra_checks.py`]. |
| This is linear in the committed functions, so a masked sum can reveal the aggregate on a grid | Correct, and the integer tick grid suffices when bids are integers [READ Murota fn 42]. But it is linear in the *tables*, not in the dots. |
| Catch: T^K grid points | Correct. Table in §3.1. |
| Catch: the aggregate leaks more than the price | Correct, and it can be said exactly: the full-grid aggregate is the anonymised net bid list [RAN]. |
| Catch: ties and payments need more | Correct [READ BGKL §4; Hsu et al.; RAN]. |
| Catch: unimodular types exclude some complementarities | Half right. They admit pure-complement types and exclude most *mixtures* of substitution and complementarity [READ B&K Prop. 6.2; hotel example]. |

---

## 2. Mapping to ember's paper and to dClutch

### 2.1 Where the tropical structure already is in the paper

- **Composition is a tropical product.** The paper's linked cost F_{A∘B}(u,v) = min_h {F_A(u,h) + F_B(−h,v)} [READ paper eq. 2] is a min-plus convolution. The aggregate valuation max{Σ u_j(a_j) : Σ a_j = a} is the same operation in max-plus [READ T–Y eq. 2]. Under the Legendre transform it becomes a plain sum of indirect utilities [READ T–Y Lemma 3.1]. That sum is why a linear release can compute a clearing at all. [INFERRED link]
- **The paper's "price summaries" failure is B&K Lemma 2.12.** The paper's two suppliers (idle or ship two kits for two; the second can also ship one kit for two) "have identical maximizing choices at every price. Only the second can satisfy a compulsory single-kit request" [READ paper §2.2]. In B&K's terms the second supplier's extra bundle is never demanded, so both have the same LIP and the same indirect utility [READ B&K Lemma 2.12]. Anything committed in price space (dots, tables of indirect utility) has already taken the concave majorant. A policy class that must honour compulsory bundle requests is strictly richer than any Walrasian class. [INFERRED link]
- **The paper's two-call example is outside the theory.** A one-time seller and a reversible provider have the same one-call cost curve (0, 4, 9) and differ on the second call [READ paper §2.2]. Demand types describe one batch. Persistence needs time-indexed goods (§2.4 below).
- **Theorem 2 and the Unimodularity Theorem exchange different quantifiers.**
  - Theorem 2: under a full product of type sets, one plan x serves every profile: ∀p ∃x becomes ∃x ∀p [READ paper Thm 2]. The plan carries no information about the profile.
  - Unimodularity: for every profile an equilibrium exists, and it depends on the profile. It is a ∀∃ statement that stays ∀∃. The price is information about the profile by construction.
  - So demand types do not extend the common-settlement class. They give the next class out: policies whose joint outcome must depend on private data, but always exists and is certified by K numbers. [INFERRED]
- **A lattice gives the canonical choice in both.** Proposition 1 has a greatest permitted plan because permitted plans are closed under coordinatewise maximum [READ paper Prop. 1]. Strong-substitutes equilibrium prices are closed under the L♮ operations, so a least price exists [READ Murota Thm 8.3]. In both, the selection rule needs no discretion. This answers, for strong-substitutes books, DUAL's open question about which point of the dual face the score selects [READ DUAL §5.3, §11 item 5]: the least price is a defensible frozen choice. [INFERRED]
- **"Rectangular" has an analogue in the dot language.** [INFERRED analogy, not an identity]
  - Positive dots form a free language: any multiset is a valid policy, with no condition linking two dots. The equilibrium check is then local per dot and exact [RAN `cert_check.py`: per-dot argmax choices generate exactly the owner's demand set at every grid price, 600 random lists].
  - One negative dot creates a joint validity condition, coNP-complete in general [READ BGKL Thm 2], and the per-dot check becomes unsound: for BGKL's Example 2 it accepts bundles outside the demand set at 13 of 81 prices [RAN; BGKL p. 10 states the (4,4) case].
  - This has the same shape as "one bit shared by two actions breaks the result" [READ paper §3.2].

### 2.2 Policy classes as demand types

| Policy class | Source | Demand-change vectors | Unimodular | Commit once and leave? |
|---|---|---|---|---|
| LP list of non-decreasing marginal prices for one asset | [READ paper §5.1] | ±e_1 (one good against money) | yes; with one good "all agents have unimodular demand type" [READ T–Y §5.3] | Yes. This is the one-dimensional curve. State between calls is "one evolving integer" [READ paper §5.1]. |
| Standing asks, providers, bids on a 256-tick grid | [READ paper §7.1] | ±e_1 | yes | Yes for the price. The fill needs "the full tie key … at the boundary" [READ paper §7.1]. |
| dClutch single-Egg limit orders plus complete-set split and merge | [READ `SIMPLEX_AUCTION.md` §3; DUAL §2] | e_1..e_n and (1,…,1) | yes for n = 2..6 [RAN]; agrees with DUAL's total-unimodularity argument [READ DUAL §6.2] | Yes. DUAL's "lapse" is a different thing: the equilibrium price exists but lies outside the box [0,S]^n [READ DUAL §6.1]. B&K allow negative prices [READ B&K §2.1]. |
| dClutch proportional baskets with integer coefficients | [READ `SIMPLEX_AUCTION.md` §3] | the basket vector divided by its gcd | no; DUAL's (1,2,0), (0,1,2) give determinant 3 with the all-ones column [READ DUAL §6.3] and 4 with e_1 [RAN] | No class guarantee. Any coefficient of 2 or more already fails against the unit vectors. |
| Interval baskets: one of each Egg in a consecutive range (digital range claims) | not in the repo; proposed here | sums of consecutive unit vectors | yes for n = 3..6 with all single Eggs and the complete set [RAN]; this is B&K's "consecutive games" type [READ B&K §3.2] | Yes. In cumulative coordinates (claims paying 1 if the outcome is at most k) these are exactly the strong-substitutes vectors, a maximal unimodular set [READ B&K §6.2; INFERRED change of basis]. |
| Arbitrary 0/1 event baskets | | all 0/1 vectors | no; determinant 3 at n = 4, 5 at n = 5 [RAN] | No. |
| Either-or bids across outcomes (a dot over Eggs) together with complete-set conversion | | e_i − e_j with (1,…,1) | no; determinant n [RAN n = 2, 3, 4] | No. For n = 2 this is the hotel example: "YES or NO, whichever is cheaper" is the substitute, the mint is the complement. Without mint and merge the dots alone are strong substitutes. |
| Call-spread ramp such as (0,1,2) | | not 0/1 | no; determinant 2 [RAN] | No. |
| All-or-none, minimum fill | [READ DUAL §8 item 2] | — | not concave | Outside the theorem. DUAL already localises the gap there to mask selection. |
| Ordered stacks of conditional transfers with monotone acceptance | [READ paper §3.1] | not a price mechanism | — | Yes, by Theorem 2, and with no price revealed. |

This answers a question dClutch already asks: "Which restricted basket language yields total unimodularity and integral fills?" [READ `SIMPLEX_AUCTION.md` §11]. Answer for an ordered partition: single Eggs, the complete set, and interval baskets. The list is maximal in the sense that the strong-substitutes set is maximal [INFERRED from B&K §6.2; other maximal unimodular sets containing the single Eggs may exist].

The same condition governs DUAL's tick-grid question. DUAL conjectures that portfolio columns can push the optimal dual off the grid [READ DUAL §6.3, Conjecture 6.3]. Unimodularity of the column set is the condition under which both the primal fills and the dual prices are integral [READ T–Y Cor. 5.4]. So "which baskets keep prices on the grid" and "which baskets keep fills integral" are one question with the answer above. [INFERRED]

### 2.3 What stays unavoidable

1. **The price is information.** At the least equilibrium price, every good with a positive price is tied to "reject" through a chain of dots that are indifferent between two goods: 300 of 300 instances at K = 2 and 150 of 150 at K = 3 [RAN `price_support.py`, positive-dot books]. So p* is K equalities of the form p_i = b_i or p_i − p_j = b_i − b_j, each satisfied by a committed dot. In one dimension this is "the marginal order trades exactly at its limit" [READ DUAL §5.2].
2. **Ties.** In every random instance at least one agent was indifferent at the least price. When each agent picked independently from its demand set, the market cleared in 18% of choice profiles on average at K = 2 and 10% at K = 3. Only 82 of 300 and 35 of 150 instances had any integer equilibrium price with unique demands [RAN `pma_experiment.py`; small books, see §4]. Allocation is a joint computation over the marginal dots. In one dimension it is one rationing number per price. In K dimensions it is a flow between goods [READ BGKL §4; BKL Cor. F.5].
3. **What an owner infers from its own fill** [READ paper §3.2, §4.2, §4.3]. Nothing in this lane changes those bounds. A K-good fill reports more per batch than a one-good fill.
4. **A fresh decision cannot be precommitted** [READ paper §10.3]. A dot list is the first interface (an irrevocable conditional instruction).
5. **Non-concave and non-unimodular policies** have no class guarantee. Options there: a funded house that absorbs a bounded residual (B&K's fn 21 expectation, and BKL's "outcome close to a pseudo-equilibrium … a change in the auctioneer's supply" [READ BKL §5.3]); or a lapse, which is itself a signal.
6. **Compulsory bundle requests** are invisible to any price-space commitment (§2.1).

### 2.4 The energy dream, in these terms

Goods are (node, period) pairs. I tested which unit-lot order families are unimodular [RAN `unimod.py`, small sizes only]:

| Order family | 2 nodes × 2 periods | 2 × 3 | 3 × 2 |
|---|---|---|---|
| unit lots + lossless transport + lossless storage | unimodular | unimodular | unimodular |
| unit lots + consecutive-period blocks at a node, no network | unimodular | unimodular | unimodular |
| unit lots + blocks + storage | no (det 4) | no (det 9) | no (det 8) |
| unit lots + blocks + transport | unimodular | no (det 2) | unimodular |

Reading: [INFERRED]
- Transport, storage and convex generation or consumption in unit lots are all strong substitutes on node-period goods. Equilibrium with integral nodal prices is guaranteed, and owners can commit dots and leave.
- A consecutive-period block is a complement across time. It coexists with nothing that substitutes across time (storage), and with a network only for two periods. This is the hotel example again.
- For energy the binding property is concavity, not unimodularity. Megawatts are close to divisible, and for divisible goods concavity alone gives equilibrium (§0 item 1). Minimum output, start-up cost and all-or-none blocks are non-concave. The workshop's own dispatch note already records that "a feasible dispatch can have a strictly positive duality gap" and that two demand histories can have "no first dispatch that works for both" [READ `docs/notes/private-dispatch.md`; paper §4.5].
- DC power flow with loop flows is not a transport model: the feasible injections are not generated by e_a − e_b moves. It is still convex, so divisible equilibrium exists; the integrality guarantee is lost. [INFERRED, from memory of DC-OPF; I read no power-systems source.]

So demand types give the energy case a bidding language and an integrality test. They do not give uniform prices for unit commitment.

---

## 3. Confidential clearing designs

Common setting. Owners commit dot lists before the batch closes and leave. A set of n operators or custodians holds shares. The batch root finalises through release-on-consensus as in L13. For each design: what is revealed, what it costs, whom it trusts.

### 3.1 (a) Masked-sum release of the aggregate on a grid, then a public argmin

**Protocol.** Each owner expands its list into the table F_j[p] = f_{B_j}(p) for p ∈ {0..T}^K, publishes it masked, and Shamir-shares the mask to the operators' slot keys. Operators add the shares they hold and release the sums [READ L13 §2.4 route M]. Anyone reconstructs G[p] = Σ_j F_j[p] + t·p and takes the componentwise-least minimiser.

**What it reveals: the entire book, without owner names.** Let μ_B = Σ_b w(b)·δ_b be the signed dot measure and D the difference operator Δ_{e_1}⋯Δ_{e_K}·Δ_{(1,…,1)}, where Δ_v h(p) = h(p+v) − h(p). Then

    (D f_B)(p) = μ_B(p + (1,…,1)).

- Checked on random lists with positive and negative dots for K = 1, 2, 3, 4: the response to one dot is a single +1, responses add, and the dots are recovered exactly [RAN `pma_experiment.py`, last block].
- Proof sketch [INFERRED]. For one dot at 0, max(0, −p_1, …, −p_K) = Σ_{s≥1} (1 − Π_i 1[p_i > −s]). Applying Δ_{e_1}⋯Δ_{e_K} leaves −Σ_{s≥1} δ_{−s·1}, a row of point masses down the diagonal. The last difference along (1,…,1) telescopes that row to one point. Linearity does the rest.
- For K = 1 this is the second difference, the butterfly. DUAL makes the same observation about hat claims and Breeden–Litzenberger [READ DUAL §7.3].
- It agrees with BKL's uniqueness theorem: a valuation determines its bid collection, so the aggregate determines the union of all collections up to cancellation of opposite dots at the same point [READ BKL Thm 3.1; INFERRED application to the aggregate].
- On a grid of stride s the same operator returns bump-weighted dot counts. The bumps are non-negative, supported on (2s−1)^K-box neighbourhoods (7 points for K = 2, s = 2), and their translates sum to a constant [RAN `coarse_grid.py`]. For K = 1 the bump is the degree-1 hat. So a coarse release publishes the hat-basis moments of the book, the same kind of object dClutch publishes as a price vector at degree 1 [READ DUAL §7.2; INFERRED parallel].

**Cost.** [RAN arithmetic in `price_support.py`, using L13's sizes: 32-bit entries, n = 100, one 1,088 B ML-KEM ciphertext per operator]

| K | T | grid T^K | order, table form | order per dot, tensor form | release per operator |
|---|---|---|---|---|---|
| 1 | 256 | 256 | 211 kB | 211 kB | 1.0 kB |
| 2 | 64 | 4,096 | 1.75 MB | 160 kB | 16 kB |
| 2 | 256 | 65,536 | 26.3 MB | 314 kB | 262 kB |
| 3 | 32 | 32,768 | 13.2 MB | 147 kB | 131 kB |
| 3 | 256 | 16.8 M | 6.7 GB | 416 kB | 67 MB |
| 4 | 32 | 1.05 M | 420 MB | 160 kB | 4.2 MB |

The K = 1 row matches L13's 214 kB to within its framing bytes.

**Tensor form (a2).** [INFERRED; standard degree-K multiplication of Shamir shares, not designed in detail] Per dot the owner shares K one-hot vectors of length T. Each operator multiplies its shares locally to get a share of the dot's indicator on the grid, sums over dots, adds a sharing of zero, and releases. Reconstruction needs K·t + 1 shares, so the privacy threshold drops to below n/K before any allowance for errors. It reveals the same thing. The paper already reports the one-dimensional case of this factoring and its limit: "This cheaper path computed a histogram. It had discarded the data needed to rank ties, carry positions and issue payments" [READ paper §9].

**Trust.** Any t operators can open every individual order, because they hold each owner's mask shares; L13 puts t at f for error-corrected release, "34 of 100 learn an order" [READ L13 §2.4]. A dishonest owner can submit a table that is not the indirect utility of any valid list; proving otherwise is a statement of size T^K [INFERRED]. L13 leaves verifiable sharing and input validity open [READ L13 §2.4].

**Verdict.** Fine for K = 1, where L13 already proposed it. For K ≥ 2 it costs exponentially more and discloses the anonymised book. If that disclosure is acceptable, any anonymous broadcast of the dots discloses the same at |B|·(K+1) numbers. [INFERRED]

**Path variant (a3).** Release G only on the star of the current price (2^{K+1} − 1 points), move by the steepest-descent set, repeat. By Murota Thm 7.14 the stopping test is exact, and by Thm 7.16 the number of moves equals the distance from the start to the answer, so the count of releases adds nothing to p*. It reveals, for each visited price, the aggregate demand on each subset of goods [INFERRED from the meaning of g(p+χ_S) − g(p)]. Paes Leme and Wong need Õ(K) such answers with a cutting-plane method [READ abstract]. The queries must be fixed by the protocol; a proposer who may choose them can map the book. The order size does not improve: owners must still pre-share the whole table, or operators must evaluate dots at the queried price, which is K comparisons per dot and is no longer a linear release.

### 3.2 (b) A small MPC for the argmin

**Protocol.** Dots are shared among custodians (K + 1 numbers each). Two ways to find p*: [INFERRED]
- Grid: custodians compute shares of G on the grid locally (convolution with a public kernel is linear), then run a tournament of T^K − 1 secure comparisons.
- Descent: at most T rounds, each evaluating 2^K − 1 neighbours, each needing K comparisons per dot. Round count is public and equals the price move.

Ties and fills are computed inside the same MPC and delivered to owners.

**What it reveals.** p*, and what the allocation step opens (in the existing one-dimensional system: tick, volume, and each owner's padded fill [READ memory note on `dsig-dark-coord`; I did not re-read the code]).

**Cost.** Not measured. The paper's deferred run used 29.89 MB of online traffic for a fixture needing 208,656 terminal comparisons [READ paper §7.1], about 143 B per comparison if all traffic is charged to them. On that rough rate a K = 2, T = 256 tournament (65,535 comparisons) is about 9 MB, and K = 3, T = 256 is out of reach by the grid route. [INFERRED, order of magnitude only]

**Trust.** The custodians. In the paper's three-role setting "any two can reconstruct the input" [READ paper §7.3]. Integrity rests on them too unless combined with (d).

### 3.3 (c) Committed dots with a proof of the declared type

What an admission proof has to show: [INFERRED unless tagged]
- each coordinate lies on the grid;
- the dot is funded: a positive dot can pay at most max_i b_i; a sell is funded in goods. The paper's control applies: "a correctly signed message contributed two lots instead of one" [READ paper §9];
- the list is valid.
  - Positive dots: nothing to prove. Every multiset is strong substitutes [READ BGKL fn 2].
  - With negative dots: coNP-complete in general, polynomial for bounded K or a bounded number of negative dots [READ BGKL Thm 2, 3].
  - A valuation committed as a table: M♮-concavity is a set of local inequalities on second differences [READ Murota Thm 4.3], so about |A|·K² linear inequalities over committed values.
  - Another unimodular type: commit dots in the transformed coordinates G⁻¹ [READ B&K Prop. 3.11].

**What the proof buys.** Existence becomes unconditional, so the clearing never fails for a reason that depends on private data. The certificate of (d) then always exists. That removes one channel: no "this batch lapsed" signal.

**Reveals.** The number of dots unless padded, and the timing. **Trust.** None for the type; the proof is public.

### 3.4 (d) Check the price instead of computing it

**The relation.** Given commitments to all dots, a price p and supply t, an equilibrium is:
- for each dot, a chosen good c ∈ {0..K} with b_c − p_c = max_i (b_i − p_i), where good 0 is "reject";
- Σ over dots of w·e_c = t.

For positive dots this is sound and complete: per-dot argmax choices generate exactly each owner's demand set [RAN `cert_check.py`]. With negative dots it is complete and not sound [RAN], so the check must be stated per owner.

**This is dClutch's verifier with either-or columns.** DUAL shows the relation's stages are the anatomy of an LP optimality certificate: eligibility is the dual-constraint trichotomy, the strict-underfill refusal is complementary slackness, conservation is primal feasibility, and an accepted candidate is a zero-gap optimum with its price as the dual [READ DUAL §4.4, §5.1, §5.2]. The product-mix LP for positive bids is the same kind of LP with one demand row per dot [READ BKL §5.3]. So "strict, marginal, ineligible" carries over per dot: strict on one good means filled there, tied means free among the tied goods, ineligible means rejected. [INFERRED]

**Least-price rule.** p is the least minimiser iff, in addition, g(p − χ_S) > g(p) for every non-empty S. This follows from Murota Thm 7.15 applied inside the minimiser set [INFERRED from READ], and it held for all 3,814 minimisers of 300 random books [RAN `extra_checks.py`]. It adds 2^K − 1 strict inequalities on aggregate counts.

**Confidential version.** The witness (the choices c) is private. The parties holding the openings produce a zero-knowledge proof; the paper's stack already has a collaborative prover over replicated shares [READ paper §7.3]. In an exchange economy, where sellers are dots too, the supply is 0 and conservation is a public identity on homomorphic commitments. The public then sees p and a proof. Each owner's bundle is sealed to the owner (L13 item 3).

**What it reveals.** The price vector; to each owner, its bundle; the §2.3 residue.

**Cost.** |B|·K comparisons and K sums in the relation. For scale only: the paper's 64-slot proofs are about 338 kB and take 17 to 20 s to compute and prove [READ paper Table 4]; that is a different relation and I make no scaling claim.

**Trust.** Soundness is public. The price finder needs no trust: any p that verifies is an equilibrium, which is dClutch's rule that no solver "has authority to set it unilaterally" [READ `SIMPLEX_AUCTION.md` §2]. Privacy rests on whoever holds the openings, as in (b).

**Why demand types matter here.** The type guarantees that a certificate exists (§3.3); L♮-convexity makes the greedy search exact and the stopping test local; the lattice gives a selection rule with no discretion. None of these holds for dClutch's general baskets, which is why that venue says "best valid submitted candidate" [READ root `AGENTS.md` of dragons-clutch].

### 3.5 Other routes

- **House cover for non-unimodular types.** Clear the divisible relaxation, which always has an equilibrium, and let a funded house take the integer residual. B&K expect the residual to be bounded by determinants [READ fn 21]; BKL's software already does a version of this [READ BKL §5.3]. This is ember's "funded cover" lever [READ memory note `dreggfi-design-stance`]. No bound is proved. [INFERRED]
- **Function secret sharing for a dot.** A compact key from which operators locally derive additive shares of ℓ_b(p) at any public p would make the path variant (a3) linear again with small orders. In one dimension ℓ_b is a comparison followed by a subtraction. In K dimensions it is a product of K comparisons. I know of no construction sized for this and did not search. [INFERRED, from memory of the FSS literature]
- **A multi-good LP as a committed potential.** The K-good analogue of the paper's "one evolving integer" is a committed concave valuation whose state between calls is its current bundle, K integers. Payments along a price path are path-independent for quasilinear demand [READ Ausubel 2006 App. A, citing Krishna–Maenner]. The paper's LP is paid its own marginal prices, not the uniform price, so this needs its own analysis. [INFERRED]

### 3.6 Summary

| Design | Public learns beyond p* | Order size | Works for | Trust for privacy |
|---|---|---|---|---|
| (a) full grid | the anonymised signed bid list, exactly | n·(1,088 + 4T^K) B | K = 1; coarse K = 2 | t of n operators read each order |
| (a2) tensor grid | same | n·(1,088 + 4KT) B per dot | K ≤ 3 at T ≤ 64 | below n/K |
| (a3) path | aggregate demand at each visited price | as (a) | as (a) | as (a) |
| (b) MPC argmin | nothing, if only p* is opened | K + 1 shares per dot | K = 2 by grid; larger K by descent, unmeasured | the custodians |
| (c) type proof | dot count, timing | commitments + proof | any | none for the type |
| (d) certificate | nothing | as (b), plus a proof per batch | any K; exact per dot for positive dots | the holders of the openings; integrity is public |

---

## 4. Experiments

All scripts are standard-library Python, run as `python3 -I <script>`, seed 18. Outputs are the `.out` files beside them.

**`pma_experiment.py`.** Random books: 3 bidders with 1 to 3 positive dots each (1 or 2 at K = 3), half the K = 2 books also get a shifted copy of BGKL's Example 2 with its negative dot, plus an auctioneer who buys back at 0. Supply is a random feasible bundle. Each bidder's valuation is computed by brute force from its dots; equilibrium prices by brute force over the grid.

| Check | K = 2, T = 10 (300 books) | K = 3, T = 7 (150 books) |
|---|---|---|
| dot-list indirect utility equals the conjugate of the brute-force valuation at every grid price | 300/300 | 150/150 |
| an equilibrium price exists | 300/300 | 150/150 |
| minimisers of the Lyapunov function = brute-force equilibrium prices | 300/300 | 150/150 |
| componentwise least and greatest minimisers are minimisers | 300/300 | 150/150 |
| welfare by brute force over allocations = minimum of the Lyapunov function | 300/300 | 150/150 |
| a grid point passes the 2(2^K − 1)-neighbour test iff it is a global minimiser | 300/300 | 150/150 |
| ascent from 0 reaches the least price in exactly ‖p_min‖_∞ steps | 300/300 | 150/150 |
| grid points; evaluations used by ascent (mean, max); certificate evaluations | 121; 19.3, 30; 7 | 512; 34.3, 49; 15 |
| books with a tie at the least price | 300/300 | 150/150 |
| share of independent tie-break profiles that clear (mean, min) | 0.179, 0.005 | 0.098, 0.004 |
| books with some integer equilibrium price where all demands are unique | 82/300 | 35/150 |

So the theory of §1.5 holds on these instances, including books with a negative dot. The "grid size needed" is the path, not the grid: at most T(2^K − 1) evaluations by brute-force ascent (768 at K = 2, T = 256; 1,792 at K = 3, T = 256) against T^K, and 2^{K+1} − 1 to check a proposed price [RAN arithmetic].

Limits. The books are tiny and dense with ties, partly because the auctioneer's zero dots tie whenever a price is 0. The tie percentages describe this generator, not a market. Negative dots appear only through one gadget.

**`unimod.py`.** Exact determinants of every n-subset for the vector sets in §2.2 and §2.4, B&K's named examples (all agree with the paper), and the hotel example.

**`cert_check.py`.** The per-dot certificate: exact for positive dots (600 lists, every grid price), unsound with one negative dot (13 of 81 prices for BGKL's Example 2).

**`price_support.py`.** The tie graph at the least price (§2.3 item 1) and the size table of §3.1.

**`coarse_grid.py`.** The stride-s response bumps (§3.1).

**`extra_checks.py`.** The hotel example's Lyapunov minimum against its best integer welfare (60 against 50), and the least-price test of §3.4.

---

## 5. Open problems

1. **A linear, compact encoding of a dot.** Is there a sharing of a dot from which operators derive shares of its indirect utility at a public price without interaction and without a table of size T^K? This decides whether any K ≥ 2 clearing can stay on Route M. (§3.5.)
2. **Validity proofs for lists with negative dots** at fixed small K, sized for a wallet. BGKL give a polynomial algorithm for bounded K; I did not read Appendix D.
3. **Owner-level certificate with negative dots.** The per-dot check is unsound there. BGKL's perturbation argument suggests a witness (a tie-breaking direction per owner); I did not work it out.
4. **Tie allocation as a confidential computation.** BGKL's algorithm perturbs and projects bids adaptively. A data-oblivious version, or a canonical rule simple enough to prove (the analogue of dClutch's largest-remainder pro rata on the marginal set), is not designed. For positive dots it is a flow problem.
5. **A bound for house cover** under a non-unimodular type, in lots, as a function of the determinants (B&K fn 21).
6. **Multi-batch semantics.** Standing dots across calls, reversible providers, and deferred allocation in K goods. The paper's deferral results are one-dimensional.
7. **What p* reveals over many batches.** One batch gives K equalities. A participant who can place and inspect orders learns more, as in the paper's constant-product example [READ paper §4.1]. No bound here.
8. **Energy.** Whether any useful ramp or block product fits a unimodular type together with a network beyond two periods; and whether convex-hull-style pricing of non-concave units has a certificate of the same local form. I read no power-market source.
9. **Price box.** dClutch restricts prices to the simplex box and lapses otherwise. Which books of the unimodular basket language have their least equilibrium price inside the box?
10. **Lean.** DUAL's open item 1 (instantiating the certificate soundness theorems at the clearing matrix) would extend to dot columns unchanged in shape. Not attempted.

## 6. What I did not read

- **B&K 2019:** §5.3–5.5 in detail (lattice indices, the Subgroup Indices Theorem and its proof), all appendices, and the supplement. §6.3 only skimmed.
- **T–Y:** §6 (Oda conjecture, Theorem 6.4) beyond its statement in the introduction; the proof details of Lemma 5.2.
- **BGKL:** §4.2–4.5 (the allocation algorithm's procedures and proofs), Appendices B–D (validity proofs, the long-step analysis, the coNP-completeness reduction and the polynomial validity algorithm).
- **BKL 2026:** §3.1–3.3 and Appendices A, C–E, G (the proof of the representation theorem), §5.4–5.6 beyond the first page of §5.4, §6. I have the July 2024 draft too and did not compare them.
- **Klemperer 2018:** §2–5 and Appendix I beyond the search hits; Appendix II (Iceland).
- **Ausubel 2006:** §II–VI (the dynamic auction, payments, incentive results) beyond the abstract; Appendix B; the companion paper (Ausubel 2005) with Propositions 1–5.
- **Murota 2022 survey:** §2–6 beyond Theorems 4.3 and 6.1; §7.1–7.2 beyond the statements used; §9–12. I did not read Murota's 2003 book, which is the source of Thm 7.14.
- **Paes Leme–Wong:** everything after §1.2. **Hsu et al.:** everything after §1. **Lin–Tran:** abstract and first page only.
- **Obtained and not read:** Baldwin–Edhan–Jagadeesan–Klemperer–Teytelboym (arXiv 2006.16939, income effects); Finster–Goldberg–Lock (arXiv 2310.03692, budgets).
- **Not obtained:** Danilov–Koshevoy–Murota 2001; Milgrom–Strulovici 2009; Shioura–Tamura 2015; Goldberg–Lock–Marmolejo-Cossío (learning strong-substitutes demand by queries, which bears on how large a dot list can get); Baldwin–Bichler–Fichtl–Klemperer 2022; Baldwin–Klemperer 2021 technical note; Klemperer 2010.
- **ember's repos:** in `dragons-clutch` I read the root `README.md` and `AGENTS.md`, `archive/gen1/docs/SIMPLEX_AUCTION.md` and DUAL in full, and grepped the rest; I did not read `dclutch/README.md`, `GOAL.md`, `ARCHITECTURE.md`, the batch-relation design, or any Rust. In `dwwn-dreggfi` I read the README and the directory listing only. In `dregg-winter-workshop` I read L13 §0–2.4 and `docs/notes/private-dispatch.md`; I did not read `dark_dispatch.rs`, `optcert/`, `dark-ladder.md`, `market-arithmetic.md` or any `dsig-dark-coord` code, so every statement about the existing three-party clearing comes from the paper or the memory note.
- **Searches:** three Kagi queries (`search/s1.txt`–`s3.txt`). The third looked for prior work on privacy-preserving product-mix or Walrasian clearing and returned one relevant-looking title, Wallrabenstein and Clifton, "Privacy preserving tâtonnement" (FC 2014), which I did not open. I did not search further, so I make no novelty claim for anything in §3.

## Files

- Report: `<scratch>`
- Scripts and outputs: `<scratch>` (`pma_experiment.py`, `unimod.py`, `cert_check.py`, `price_support.py`, `coarse_grid.py`, `extra_checks.py`, each with a `.out`)
- Downloads (untrusted): `<scratch>`
- Search results: `<scratch>`
- Added to `~/paperbin/` (PDF and `.txt` each):
  - `2019-baldwin-klemperer-demand-types-existence-equilibrium-indivisibilities-econometrica`
  - `2017-tran-yu-product-mix-auctions-tropical-geometry-1505.05737`
  - `2023-baldwin-goldberg-klemperer-lock-solving-strong-substitutes-product-mix-auctions-1909.07313`
  - `2026-baldwin-klemperer-lock-implementing-walrasian-equilibrium-languages-product-mix-auctions`
  - `2018-klemperer-product-mix-auctions-nuffield-2018-w07`
  - `2006-ausubel-efficient-dynamic-auction-heterogeneous-commodities-aer`
  - `2022-murota-discrete-convex-analysis-tool-economics-game-theory-2212.03598`
  - `2016-paes-leme-wong-computing-walrasian-equilibria-1511.04032`
  - `2016-hsu-morgenstern-rogers-roth-vohra-do-prices-coordinate-markets-1511.00925`
  - `2019-lin-tran-linear-rational-factorization-tropical-polynomials-1707.03332`
  - `2020-baldwin-edhan-jagadeesan-klemperer-teytelboym-equilibrium-existence-duality-2006.16939`
  - `2023-finster-goldberg-lock-competitive-revenue-optimal-pricing-budgets-2310.03692`
- Disk: free space on the data volume read 224 GiB at the start and 219 GiB after the downloads. This lane wrote about 35 MB.

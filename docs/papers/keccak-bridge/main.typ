#set document(title: "Checkpointed Keccak GKR and a cross-characteristic opening for bits")
#set page(paper: "us-letter", margin: (x: 0.9in, y: 0.84in),
  header: context if counter(page).get().first() > 1 {
    text(size: 8pt, fill: rgb("#356369"))[WINTER WORKSHOP #h(1fr) BINARY ARITHMETIC  /  TECHNICAL REPORT]
  },
  footer: context [#text(size: 8pt)[15 DECEMBER 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]])
#set text(size: 11pt, lang: "en")
#set par(justify: true, leading: 0.58em)
#set heading(numbering: "1.1")
#show heading: set text(fill: rgb("#164951"))
#let eq = math.op("eq")
#let lift = math.op("lift")
#let tbl(..args) = table(stroke: (x,y) => (bottom: 0.45pt + rgb("#bbcece")), inset: 5pt,
  fill: (_,y) => if y == 0 {rgb("#e7f0f0")}, ..args)
#text(size: 9pt, fill: rgb("#356369"))[WINTER WORKSHOP  /  TECHNICAL REPORT]
#v(6pt)
#text(size: 23pt, weight: "bold", fill: rgb("#164951"))[Checkpointed Keccak GKR and a cross-characteristic opening for bits]
#v(6pt)
*Abstract.* A mixed batch of 24- and 12-round Keccak permutations can share six layers of a binary-field interactive proof. A concrete implementation spends 342 extension elements on the core reduction for up to 64 ports. Its terminal authentication problem involves both a multilinear evaluation of bits and a linear query on masks stored in those same bits. We derive two odd-characteristic predicates for this joint opening. Direct parity uses 6,080 private carry bits. An integer polynomial lift uses 31,684 auxiliary bits but preserves a sum of two separable queries at the verifier's evaluation point. We prove conditional interactive error bounds, explain the leakage constraint motivating a scalar interface, and separate implemented checks from the proposed commitment protocol.

= Mixed permutations in a common trace
Let $K = FF_2 [X] / (f)$ and $E = K[Y] / (g)$ with
$ f = X^64 + X^4 + X^3 + X + 1, quad g = Y^5 + Y^2 + 1. $
We use the implementation's polynomial bases, so a word has 64 bits and an element of $E$ occupies five words. For a Boolean address $a$, write $eq(r,a)$ for the product of $r_i$ on its one bits and $1-r_i$ elsewhere. A table's multilinear extension is its sum against these weights.

The 1,600-bit permutation has 25 lanes. In a round, the linear map $L = pi ∘ rho ∘ theta$ transforms the input to $u$. Each output bit before the round constant is $u_j + (1+u_(j_1))u_(j_2)$, where the subscripts advance one and two columns in the same row #raw("[1]"). Thus a linear transpose and a quadratic gate suffice for a layer of the Goldwasser–Kalai–Rothblum reduction #raw("[2]"). This use of a binary extension is related to binary-tower sumcheck and commitment work #raw("[3, 4]"). The odd-field opening below changes characteristic, so ordinary extension-field linearity alone cannot justify it.

The implementation calls its four-segment mode *Quarter*. Segment $s$ applies constants $6s$ through $6s+5$, indexed from zero. A full port uses three intermediate states. A short port starts in segment two and uses one intermediate state. Every internal boundary is a single array of host addresses reused by both adjacent segments. Consequently, correctness of all active segment transitions implies correctness of each port by composition. Short ports' first two segments and unused port positions each use a fresh zero input and its known six-round image. Chaining those padding images would define a different statement.
#pagebreak()
= A six-layer reduction
For $2^m$ port positions, index the extended instance table by $y$ with $m+2$ bits, using the high two for the segment. Pad the position domain to $2^11$ with zeros. At one layer the target is a linear form on the output array $A'$,
$ C = sum_(y,j) eq(r,y) w_j A'_(y,j). $
Initially the position weights are equality weights. Subtract the known linear form on the round constants, using the appropriate segment weight. Let $T_0,T_1,T_2$ be multilinear extensions of the linear image and its two column shifts, with the shifts applied on the Boolean table before interpolation. The remaining summand is
$ eq(r,y) w(j) (T_0(y,j) + (1+T_1(y,j)) T_2(y,j)). $
Here $w(j)$ interpolates the position weights. This expression must agree with the desired gate only on Boolean addresses.

*Instance rounds.* Factor out the equality weight of the current variable. For residual quadratic $q(t) = c_0+c_1 t+c_2 t^2$ the round claim is $(1-r_i)q(0)+r_i q(1)$. Hence $c_0=C+r_i(c_1+c_2)$ in characteristic two. Send the two free coefficients, then continue with $q$ evaluated at a fresh point. This eliminates one variable without dividing by an equality weight.

*Position rounds.* The summand is cubic in each position variable. Its endpoint sum fixes $c_1=C+c_2+c_3$, leaving three coefficients. After eleven rounds send the three gate inputs at the final point. Check the gate with the verifier's interpolated weight. Batch the inputs with coefficients $1,beta,beta^2$ for a fresh $beta$. Pull their position weights back by the inverse shifts, add with these coefficients and apply $L^⊤$. The dot-product identity $⟨ v,L A ⟩ = ⟨ L^⊤ v,A ⟩$ gives exactly the next layer's claim. A false triplet agrees with the true one after batching on at most two challenges. A conservative degree bound for the direct layer is $(3(m+2)+33+2)/abs(E)$ under independent uniform challenges and exact gate checks. This counts only layer reduction errors.

*Cost.* Each of six layers sends $2(m+2)+33+3$ elements. A final quadratic reduction over positions sends 22 more. Four top and four bottom evaluations give $6(2(m+2)+36)+30=342$ elements at $m=6$, or 13,680 bytes before framing. The direct mode omits the packed mode's 47-coefficient product polynomial. Two twelve-round direct segments at this same capacity would use $12(14+36)+22+4=626$ elements. The difference buys more checkpoints, each costing 25 trace words before address sharing.

For a single host, sum the eight boundary queries with transcript weights, correcting for known padding. Scatter the coefficients onto host addresses and add all contributions to repeated addresses. A degree-two sumcheck of this public array times host bits gives a single host evaluation. The measured layout has 19 variables here, hence 38 coefficients and one terminal value. These costs exclude hiding and authentication.
#pagebreak()
= The two scalar claims
A depth-16 spend layout contains $860+42 dot 117+6 dot 67=6176$ trace words. Its hidden channels reserve independent extension slots for transmitted values and three more slots per hidden product. The counts below follow the channel shapes, with pairs and triples counting rounds #raw("[5]").
#align(center, tbl(columns: (auto,auto,auto,auto,auto,auto),
  [Channel],[Pairs],[Triples],[Other sends],[Products],[Slots],
  [Word operations],[19],[18],[4],[1],[99],
  [Wiring],[19],[0],[2],[0],[40],
  [Keccak with gather],[78],[66],[27],[6],[399],
  [Claim batch],[20],[0],[0],[0],[40],
  [*Total*],[136],[84],[33],[7],[578]))
The bank costs $578 dot 5 = 2890$ words. A scalar-only experiment adds 64 random words for a total of 9,130 active words, addressed within a 16,384-word cube. The public layout fixes inactive words to zero. This assumption matters for the carry widths.

Let $x_(j i)$ be bit $i$ of physical word $j$. Write $A_j$ and $B_i$ for equality weights on word and lane addresses at the terminal point. Slot $s$ stores five words at addresses $J(s,l)$ for $0 <= l < 5$. For public bank coefficients $c_s$ the two scalar targets are
$ P = sum_(j,i) x_(j i) A_j B_i, quad V = sum_(s,l,i) x_(J(s,l) i) c_s Y^l X^i. $
Fix both claims and their queries before a uniform $mu in E$. Define $D_j = mu sum_(s,l : J(s,l)=j) c_s Y^l$. Then $S=P+mu V$ has bit coefficients $A_j B_i + D_j X^i$. A false pair produces the correct mixed scalar for at most one $mu$, by the root bound for a nonzero affine polynomial.

== Why the row scalar is easier
In a separate experiment, $sigma = lambda^⊤ F w$ for a matrix of $K$-words and extension weights. Each word contributes its product with one field coefficient. For each limb, taking bit 63 after multiplication by $X^k$ for $0 <= k < 64$ gives an invertible family of tests. Test $k$ sees bit $63-k$ with coefficient one, plus only higher bits, so descending substitution recovers the limb. For a multiplier $a in K$, reversing its bits and XORing that reversal with copies shifted left by 60, 61 and 63 gives the mask for bit 63 of the product. Indeed only unreduced degrees 63, 123, 124 and 126 contribute under $f$.

This shortcut would require the successive bit weights of each word to be multiples by $X$ of the preceding ones. At lane point zero, $B_0=1$ and $B_1=0$, already contradicting that condition for a nonzero word weight. The terminal bit query needs its own derivation.
#pagebreak()
= Direct parity with private carries
For each word, expand the 64 mixed coefficients in the binary basis of $E$. Transpose the resulting columns to obtain 320 masks of 64 bits each. Write $M_(h j i)$ for their bits, $b_h$ for the bits of the claimed $S$, and $n_h$ for the integer count of selected ones. For each $0 <= h < 320$ enforce
$ n_h = sum_(j,i) M_(h j i) x_(j i) = b_h + 2 k_h, quad 0 <= k_h < 2^19. $
*Exactness.* The left side modulo two is coordinate $h$ of the true scalar by binary linearity. With 584,320 active bits the honest half-count fits in 19 bits. Even a dishonest right side is at most 1,048,575. In an odd field of characteristic above that bound equality implies integer equality. Conversely, correct bits admit $k_h = floor(n_h/2)$. The full dense cube could have 1,048,576 ones and would need a wider bound without a sparsity argument.

*Batching.* Let $p=2287828610704211969$ and $H=FF_(p^5)$. Bind the 6,080 private carry bits after the masks are fixed. For uniform $eta in H$, impose the sum of residuals weighted by $eta^h$. Any wrong coordinate leaves a nonzero polynomial of degree at most 319. There are at most 319 accepting points, so the conditional error is at most $319/p^5$. The Lean development #raw("[6]") proves this count and the integer reduction for supplied Boolean masks of length at most 933,888. The construction of those masks from the Rust verifier sits outside that theorem.

== What the verifier must compute
After batching, each data bit has weight $sum_h eta^h M_(h j i)$ in $H$. Materializing the dense binary masks costs $320 dot 584320 / 8 = 23372800$ bytes before forming field weights. Streaming can save memory. The coefficient extraction and reduction modulo two still intervene between the equality weights and the odd-field query. A succinct commitment to an ordinary multilinear evaluation does not automatically open this functional.

The next construction retains the product structure by delaying the reductions modulo $f$, $g$ and two. There is no unital field embedding from $E$ into $H$, since the image of $1+1=0$ would equal two. Instead, use canonical coefficient lifts into $ZZ[X,Y]$ and certify membership in the ideal generated by $2,f,g$. The quotient witnesses account for polynomial reductions. Private carries account for the change of characteristic.

*Order of messages.* Both approaches require a binding commitment to Boolean data and to its address map before the queries are derived. Bind the claimed scalars before mixing them. Commit privately to every auxiliary witness before the final random evaluation. Disclosing the counts or the unmasked evaluation of the carry polynomial can convey information beyond $P$ and $V$.
#pagebreak()
= A separable integer lift
Write $lift(a)$ for the unique representative of $a in E$ with binary coefficients and degrees below 64 and 5. For the row scalar, a lift of the raw product is $sum_(i,j) lift(lambda_i) lift(F_(i j)) lift(w_j)$. Its word factor uses no $Y$ but raises the possible $X$ degree to 189. For the bit table, use a different polynomial. Compute $D_j$ in $E$ before lifting. Set
$ R = sum_(j,i) x_(j i) (lift(A_j) lift(B_i) + lift(D_j) X^i) - lift(S). $
*Proposition.* For the active layout above, the mixed scalar is correct if and only if there exist binary polynomials $U,W$ and a signed integer polynomial $C$ satisfying
$ R = f U + g W + 2C $
with the following rectangular supports, counting degrees from zero.
#align(center, tbl(columns: (auto,auto,auto,auto),
  [Witness],[Dimensions],[Bits per coefficient],[Total bits],
  [$U$],[$63 times 9$],[1],[567],
  [$W$],[$64 times 4$],[1],[256],
  [$C$],[$127 times 9$],[27],[30,861]))
*Proof.* Reducing the identity modulo $(2,f,g)$ gives the scalar equality. Conversely, $R$ has bidegree at most $(126,8)$. Work first modulo two. Divide in $X$ by monic $f$, obtaining quotient $U$ and remainder with $X$ degree below 64. Divide that remainder in $Y$ by monic $g$ to obtain $W$. The final remainder is zero by correctness and uniqueness of the field representation. Both quotients have the displayed supports. Lift them coefficientwise to bits. Each coefficient of $R-f U-g W$ is even.

For a fixed output monomial, at most 320 pairs of terms in a product of two canonical lifts contribute, since choosing the first monomial determines the other. A shifted lift contributes at most one. Thus coefficients of $R$ lie between $-1$ and $321 dot 584320$. Subtracting $f U+g W$ lowers any coefficient by at most eight. Halving gives $-4 <= C_(i j) <= 321 dot 584320 / 2$. Thus $C_(i j)+4$ fits in 27 unsigned bits. #h(1fr) $square$

*Random evaluation.* Use the offset encoding just derived. Even for dishonest digits the absolute coefficient of the residual is at most $321 dot 584320 + 9 + 2^28 < p$. A false identity therefore stays nonzero in $H[X,Y]$. After binding witnesses, evaluate at independent uniform $a,b in H$. A false identity passes with probability at most $134/p^5$ by total degree. Explicitly, a nonzero leading coefficient in $X$ vanishes at at most eight choices of $b$, then there are at most 126 roots in $a$. Drawing from the prime subfield alone gives only $134/p$. Independent repetitions or a large extension are essential for stronger bounds.
#pagebreak()
= What the lift buys
At $(a,b)$ denote evaluation of a canonical lift by a bar. The coefficient of the data table in the final check is
$ Q_(j i) = overline(A)_j overline(B)_i + overline(D)_j a^i. $
This matrix has rank at most two over $H$ because it is a sum of two outer products. Verifier preprocessing can evaluate one vector per word and one per lane instead of generating a dense matrix of bit masks. Computing the word vectors still costs work linear in the address space with a straightforward implementation. Nor is a lifted equality table generally an equality table over $H$. A useful commitment must support these particular separable weights, including the public scatter of bank terms. The identity is a proposed arithmetic reduction. No opening-size claim follows from matrix rank alone.

The lifted relation needs 31,684 auxiliary bits versus 6,080 for parity. Both exclude commitment randomness, proof of Booleanity, and messages of the private linear argument. Each conditional bound adds at most $1/2^320$ for scalar mixing when the data and both claims are fixed as stipulated. Neither bound includes GKR, commitment failure, Fiat–Shamir conversion or hiding.

== A fixed-coin privacy check
The regression #raw("[5]") places 40 batch slots in words 0 through 199, then 64 independent words. The first 56 of these controls fit with the pads in an aligned block of 256 words. At the tested point the map from control bits to $P$ has binary rank 320. A right inverse first cancels a trace change in $P$. In the first 14 bit folds the batch weights vanish throughout the block, so changes there do not alter clear pairs. At fold 14 the block contributes one value to the remaining cube. Its coefficient in $P$ is nonzero by full rank. Any block change preserving $P$ therefore preserves this folded value and all subsequent pairs. One may correct the batch pads for clear differences and cancel their effect on $P$ a second time.

This argument concerns a synthetic hidden claim and fixed coins. The test checks the bank equation and exercises a changed bank bit. A complete simulation would have to match the earlier coprocessor messages and their bank queries, bound rank failure on random points and hide the commitment transcript. The old protocol also released 64 extension lanes. A linear map from 64 free base words has base-field rank at most 64 against 320 lane coordinates. Scalar compensation gives no general simulation for those extra messages.

== Experimental decision
Compare both predicates with the same active positions and transcript order. Charge data and auxiliary commitments, private range checks, proof bytes, verifier construction of the dual weights, and all openings. Test false claims, shifted bank addresses and malformed carry encodings. For a 54,000-byte target and a fixed 21,672-byte circuit component #raw("[7]"), the entire replacement opening has 32,328 bytes available. Auxiliary witness bits are private input and cannot be counted as wire bytes. A decision between the predicates requires a concrete private prover and verifier.
#pagebreak()
= Evidence and references
*Alternative split.* The equality query need not split at a word boundary. Split the native 20-bit address into two ten-bit halves. Replace $lift(A_j) lift(B_i)$ with the product of the corresponding high and low equality lifts. For a bank bit use $lift(mu c_s) X^i Y^l$ in the second summand. This requires at most $1024+1024+578=2626$ distinct query lifts. Both monomial bounds and the carry proof survive because multiplying by $Y^l$ only shifts degrees by at most four. The two terms now use different address partitions, so the rank-two statement of §6 applies to the original split only. A commitment backend must price that distinction.

The base implementation is Winter Workshop revision
#raw("1f4edab204f80df95a3d98cf49e6254ee02c9ad3"). The accompanying #raw("no_y_masks/bivariate.rs") regression extends that revision. It instantiates the ten plus ten split on 571 occupied blocks, requiring 2,173 lifts including the bank. It checks the integer residual and the dense and factored weights at fixed points on a synthetic replay and a changed bank bit. The Lean results cover the direct parity route. The composed hiding argument remains open.

== Reproduction guide
In #raw("dsig-v2/crates/dsig-keccak-gkr/src"), inspect #raw("proof.rs") for mode tag 5 and element counts, #raw("prover.rs") for segment constants, and #raw("layer.rs") for coefficient reconstruction and gate batching. In #raw("dsig-v2/crates/dsig-slab/src"), #raw("keccak_in_place.rs") defines port reuse, padding, and shared gathering. The following scoped commands select the relevant regressions from the repository root on a configured Rust build host.
#set text(size: 10pt)
```sh
export DSIG_THREADS=2
cargo test --offline --locked -j2 -p dsig-keccak-gkr \
  quarter_mixed_checkpoint_boundaries
cargo test --offline --locked -j2 -p dsig-slab \
  quarter_binds_eight_boundaries_on_a_tiled_host
cargo test --offline --locked -j2 -p dsig-slab --test no_y_masks
python3 -B dreggference/scripts/separable_masks.py
```
#set text(size: 11pt)
The first two tests cover mixed boundaries and their use in a host. The third exercises fixed-coin scalar compensation and 320 count identities. The script independently enumerates bank consumption. For the Lean statements, build the imported modules and run #raw("lake env lean Dsig/Crypto/CarryExact.lean") from #raw("dsig-v2/lean"). The relevant declarations are #raw("exact_iff"), #raw("complete"), #raw("late_batch") and #raw("full_draw").

== Bibliography
#let refitem(n, body) = block(above: 7pt, below: 7pt)[#grid(columns: (2em,1fr), [#raw("[" + str(n) + "]")], body)]
#refitem(1)[G. Bertoni, J. Daemen, M. Peeters, G. Van Assche and R. Van Keer. _Keccak implementation overview._ Version 3.2, 29 May 2012, §1.1.]
#refitem(2)[S. Goldwasser, Y. T. Kalai and G. N. Rothblum. _Delegating Computation: Interactive Proofs for Muggles._ STOC, 2008.]
#refitem(3)[B. E. Diamond and J. Posen. _Polylogarithmic Proofs for Multilinears over Binary Towers._ IACR ePrint #link("https://eprint.iacr.org/2024/504")[2024/504].]
#refitem(4)[Q. Dao and J. Thaler. _Constraint-Packing and the Sum-Check Protocol over Binary Tower Fields._ IACR ePrint #link("https://eprint.iacr.org/2024/1038")[2024/1038].]
#refitem(5)[Winter Workshop. #raw("docs/notes/separable-masks.md"), #raw("row-parity.md") and #raw("no-y-masks.md") in the same directory. See also #raw("dsig-slab/tests/no_y_masks.rs") under #raw("dsig-v2/crates").]
#refitem(6)[Winter Workshop. #raw("Dsig/Crypto/CarryExact.lean") and #raw("OuterWrap.lean") in the same directory under #raw("dsig-v2/lean").]
#refitem(7)[Winter Workshop. #raw("docs/notes/quarter-stages.md"). Opening budgets and fixed circuit cost for the depth-16 workload.]

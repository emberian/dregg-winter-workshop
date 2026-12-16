#let title = "Hankel challenges for cooperative degree enforcement"
#let author = "Ember Arlynx"
#set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 15, hour: 12, minute: 0, second: 0),
  keywords: ("SmallWood", "Hankel matrices", "interactive proofs", "Lean 4", "Freivalds"))
#let ink = rgb("#142e41")
#let teal = rgb("#166753")
#let muted = rgb("#49606a")
#let accent = rgb("#aa4125")
#let hair = rgb("#b6caca")
#let mono(s) = text(font: "DejaVu Sans Mono", size: 8.2pt, fill: muted, s)
#let band(s) = block(width: 100%, fill: rgb("#edf5f2"), stroke: (left: 2pt+teal), inset: (x: 11pt, y: 8pt), s)
#let head(s) = block(above: 13pt, below: 6pt)[#text(size: 15pt, weight: "bold", fill: teal, s)]
#let section(num,s) = block(above: 0pt, below: 12pt)[#text(size: 21pt, weight: "bold", fill: ink)[#text(fill: accent)[#num] #h(4pt)#s]]
#let tab(..args) = table(stroke: (x,y) => (bottom: .4pt + hair),
  fill: (x,y) => if y==0 {rgb("#e6efef")}, inset: (x: 6pt,y: 5pt), ..args)
#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 23mm),
  header: [
    #mono("DREGG    /    CRYPTOGRAPHY") #h(1fr) #mono("TECHNICAL NOTE    /    DEC 2026")
    #v(-4pt)
    #line(length: 100%, stroke: .55pt + hair)
  ],
  footer: [
    #line(length: 100%, stroke: .55pt + hair)
    #v(-4pt)
    #mono("HANKEL CHALLENGES     /     v0.1.0") #h(1fr) #context mono(counter(page).display("1 / 1", both: true))
  ])
#set text(font: "Libertinus Serif", size: 11.65pt, fill: ink, lang: "en")
#set par(leading: .67em, spacing: .89em, justify: true)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.9pt, fill: teal)
#show link: set text(fill: teal)
#show math.equation.where(block:true): set block(above: 8pt, below: 8pt)
#let paperref(id) = text(fill: teal, weight: "bold")[#id]

#text(size: 29pt, weight: "bold", fill: ink)[Hankel challenges for\ cooperative degree enforcement]
#v(3pt)
#text(size: 14pt, fill: teal)[An interactive reduction for SmallWood+ with bounded retries]
#v(6pt)
#text(size: 12pt, weight: "bold")[#author] #h(1fr) #mono("15 DECEMBER 2026     /     PREPRINT")
#v(7pt)

*Abstract.* A degree-enforcing commitment asks a verifier to multiply a random matrix by many opened columns. We specialize the challenge-distribution bound of SmallWood to a Hankel matrix and use a second Hankel matrix to check a helper's answers. Lean 4 verifies a finite counting argument for both error events, including adaptive retries. In a worked example over $FF_(2^16)$, 22 tables can share a challenge within a $2^(-128)$ budget for these two events. Changing the multiplication algorithm changes the incentive to delegate. At the same dimensions, the reduction in receiver multiplications falls from 46.3% to 1.44% against a faster direct algorithm. In the latter comparison, delegation still saves 55.6% of receiver XORs and costs 41,888 extra bytes. We show how to adjust the parameters when the opening query itself consumes part of the error budget.

#head[The question]
Suppose a wallet asks another machine to process only the columns its proof already opens. Why believe the answer? Checking every multiplication repeats the work. Checking only the sum lets two errors cancel. We study the middle ground in which a helper fixes its full answer before the verifier draws a short random projection. The verifier can then check many tables at once. An incorrect answer need not reveal which participant supplied it, so recovery requires access to the original opened columns.

#band[
  *Scope.* The theorems start with fixed tables and independent uniform field words. They cover degree consistency and verification of one claimed matrix product. They do not establish security of a noninteractive argument, confidentiality of the openings, or any blockchain fee.
]

#head[Two draws, two commitments to data]
#grid(columns: (1fr,1fr),gutter: 17pt,
  [#text(fill: accent,weight:"bold")[01   /   Fix the tables]\
  Each participant fixes its evaluations and masks. A common challenge tests polynomial degree across all of them.],
  [#text(fill: accent,weight:"bold")[02   /   Fix the answers]\
  The helper sees that challenge and fixes its answers. A fresh projection tests the answers together.])
#v(3pt)
The first draw permits correlated outputs. The second draw permits an adaptive helper. Neither permits choosing the object being tested after its own challenge.

#head[What the result changes]
In the example, adding one field word to each challenge length lets the verifier charge 65,536 times as many full groups to the two-event bound. For computational savings, however, the first question should be how efficiently the receiver can multiply locally.

#pagebreak()
#section[1][Why one random vector is enough]
Let $F$ be a finite field with $Q$ elements. For positive $h,n$, draw $s$ uniformly from $F^(h+n-1)$ and put $H(s)_(i j) = s_(i+j)$, indexing from zero. Reversing the input columns gives the Toeplitz convention. A uniformly random dense matrix would require $h n$ independent field elements.

*Lemma 1 (exact fibers).* For every fixed $u in F^n$ with $u != 0$ and every $y in F^h$, exactly $Q^(n-1)$ seeds satisfy $H(s) u = y$. The probability is $Q^(-h)$.

*Proof.* Let $j$ be the least index with $u_j != 0$. Fix all seed entries outside $j, dots, j+h-1$. In decreasing order of row $i$, solve
$ s_(i+j) = u_j^(-1) ( y_i - sum_(k>j) s_(i+k) u_k ). $
All entries on the right are fixed or already solved. Every setting of the other $n-1$ entries has exactly one completion. The Lean proof #raw("fiber") counts these completions by induction, treating each leading zero as one free seed coordinate. #h(1fr) $square$

#align(center, image("hankel.svg", width: 99%, alt: "A three by four Hankel matrix. For input zero, u, v, w with u nonzero, solve for d, c, b in reverse order."))
#text(size: 10pt,fill:muted)[*Figure 1.* A seed $(a,b,c,d,e,f)$ acting on $(0,u,v,w)$ with $u != 0$. The equations shown on the right are set equal to the three prescribed outputs.]

#head[Uniform for each input, correlated across inputs]
For a two-by-two binary matrix, the images of the two standard basis vectors are $(a,b)$ and $(b,c)$. Each is uniform. Their pair has eight possible values, versus sixteen for a dense matrix. Consequently we will take a union bound across tables and use one fixed nonzero error row for the helper test. Neither step needs joint independence.

#head[Position in the literature]
SmallWood #paperref("[1]") already permits a general challenge distribution. Its degree argument charges the largest probability of hitting a prescribed output on a nonzero input. SmallWood+ #paperref("[2]") uses a uniform dense matrix in its degree-enforcing commitment scheme (DECS). CAPSS #paperref("[3]") describes power-based batching. The Toeplitz property itself is classical #paperref("[4, 5]"). We specialize these results to the extraction step of #paperref("[2]") and compose it with a projected check and an adaptive retry bound.

#pagebreak()
#section[2][Degree consistency after the draw]
Fix $N$ distinct points. For each point $x$, the pre-challenge table supplies $P(x) in F^n$ and $M(x) in F^h$. These values may be arbitrary. The intended response consists of $h$ polynomials of degree at most $d$ satisfying
$ R(x) = M(x) + H(s) P(x). $
To interpret this model in the extraction argument of #paperref("[2]"), distinguish three sets. The distinctions matter even in an honest implementation.

#tab(columns: (62pt,1fr),
  [*Set*],[*Role in the reduction*],
  [$J$],[Positions with extracted leaf data fixed before the first challenge. For a partial table one can fill the missing positions arbitrarily before drawing and then restrict attention to $J$.],
  [$E_("op")$],[All positions in $J$ consistent with one extracted degree-bounded response. This set may depend on $s$.],
  [$E$],[The points actually opened. Proving $E subset.eq E_("op")$ requires authenticating the openings and checking the reconstructed response against its commitment.])

*Theorem 2 (one table).* The probability that there exists a subset on which all masked response coordinates fit degree $d$, but some coordinate of $P$ does not, is at most
$ binom(N,d+2) Q^(-h). $

*Proof.* Any failed fit on distinct points already fails on $d+2$ of them. Interpolate through the first $d+1$ values. If every remaining value agreed, that polynomial would fit the entire set. With fewer than $d+2$ points interpolation always succeeds.

Fix one candidate subset, in domain order. Write $L(f)$ for the last value minus its prediction from the first $d+1$ values. Lagrange interpolation makes $L$ linear. It vanishes precisely on data fitting degree $d$. Apply $L$ coordinatewise, obtaining $u=L(P)$ and $a=L(M)$. Failure of the input fit gives $u != 0$. A degree-bounded response forces $H(s)u = -a$. Lemma 1 bounds this event by $Q^(-h)$. Union over the subsets includes all choices made after seeing the challenge. #h(1fr) $square$

#band[*Why openability matters.* With $d=63$, any 28 opened points admit a degree-63 fit. The reduction concerns all openable points. In this example the verifier uses 36 additional completion values together with the 28 reconstructed responses to recover a polynomial and check its hash.]

For $m$ tables fixed together before the same draw, the first error term is at most $m binom(N,d+2) Q^(-h)$. Taking a union permits choosing the affected participant after the draw. In Lean, #raw("witness_subset") handles the reduction to $d+2$ points, #raw("residual_dot") moves interpolation through the matrix product, and #raw("extraction_bound") counts the resulting event. The extraction step assumes the pre-challenge table is fixed. Establishing that hypothesis from hash queries is a separate obligation.

#pagebreak()
#section[3][Let a helper compute the product]
Concatenate the opened columns in a fixed order. Write $P in F^(n times q)$ and $M in F^(h times q)$ for the resulting matrices, where $q$ counts columns across the group. They are already part of the original opening. A helper supplies $Y in F^(h times q)$, claiming $Y = M + H P$. The helper can choose its answer after seeing $H$.

Freeze the complete job. Draw $q+b-1$ new independent uniform words to form a $b times q$ Hankel matrix $B$. A Freivalds-style check #paperref("[6]") tests
$ (Y - M) B^top = H (P B^top). $
The verifier computes $H$ on $b$ projected columns instead of on all $q$. Every participant can check the same public job. The helper needs only the opened data and the first challenge. The projection check uses a fresh seed even if two jobs have the same dimensions.

*Theorem 3 (helper).* A correct answer always passes. For any fixed wrong answer, the acceptance probability over the second draw is at most $Q^(-b)$.

*Proof.* Linearity gives completeness. For soundness, choose a nonzero row $e$ of $Y-M-H P$ before sampling $B$. Acceptance implies $B e^top = 0$. Apply Lemma 1. A single nonzero error row makes the bound tight. The rows of $B$ overlap, so treating them as independent random vectors would give an invalid proof. #h(1fr) $square$

#head[The order is part of the theorem]
For $q>b$ each known projection has a nonzero kernel. A helper allowed to see $B$ before choosing its answer can put a kernel vector in a single error row. In a binary test with $q=3$ and $b=2$, every fixed nonzero error passes exactly four of the sixteen possible seeds. The union of those passing sets covers all sixteen seeds. The test program copies mutable buffers before requesting the second draw.

#band[*Receiver obligation.* Bind the actual first matrix, participant identifiers, dimensions, ordered indices, statement digests, authenticated values and answers before the second draw. Reconstruct and check the response hash with those same answers. The Lean theorem tests the job it is given. It cannot establish that an external caller supplied the right job.]

#head[Why add another challenge?]
The original verifier computes every response value at an opened point. Supplying those values lets a helper do that work. A fixed sum of the answers could hide two opposite errors, but a fresh projection charges one error term for the entire product. An existing Lean formalization of Freivalds uses independent vectors #paperref("[8]"). Here a single Hankel seed supplies correlated rows.

The extra draw changes the prove phase in Fig. 4 of #paperref("[2]"). A security argument for that phase must now charge a verifier challenge. The original proof's vacuous prove-phase challenge condition no longer applies.

#pagebreak()
#section[4][A budget for adaptive retries]
Let $D = binom(N,d+2) Q^(-h)$ and $A = Q^(-b)$. The two errors are a failed fit on a set of openable points and a wrong fixed product passing projection. In one attempt on $m$ snapshots, the probability of either event is at most $m D + A$. Condition on the first draw and the helper's answer before applying Theorem 3. No independence of the two events is required.

*Theorem 4 (adaptive attempts).* A strategy may retain all previous draws. In each attempt it chooses a list of tables before the first draw and a job before the second. Suppose the number of attempts is bounded by $r$ and at most $T$ snapshots are charged along each execution path. With fresh independent tapes per attempt,
$ Pr["either failure in any attempt"] <= T D + r A. $

*Proof.* Induct on remaining attempts. If the strategy spends $m$ snapshots now, its next state's credit is at most $T-m$ for every outcome. The current attempt contributes at most $m D+A$. For each branch the induction hypothesis contributes at most $(T-m)D+(r-1)A$. Sum over branches. Aborted attempts count, and unused draws may be sampled and ignored. #h(1fr) $square$

#head[Concrete parameters]
Use $F = FF_2 [X] slash (X^16 + X^12 + X^3 + X + 1)$, $N=2048$, $d=63$, $n=219$, and $q=616$. At $h=34$, one table costs approximately $2^(-132.4984)$ in the degree bound. The two policies below both satisfy $T D+r A <= 2^(-128)$. Lean checks the integer inequalities after clearing denominators.

#align(center,tab(columns:(auto,auto,auto,auto,auto),align:(left,right,right,right,right),
  [*Policy*],[*$h$ / $b$*],[*Draw lengths*],[*Total $T$*],[*Max. $r$*],
  [Original],[34 / 9],[252 / 624],[22],[22],
  [Expanded],[35 / 10],[253 / 625],[1,441,792],[65,536]))
#v(2pt)
Adding one row on each axis divides each per-event bound by 65,536. The original policy permits 22 tables in total across attempts. The expanded policy allows 22 tables on each of 65,536 attempts. These are illustrative allocations of the two-event budget.

#band[*Limits of the number.* For one group of 22, the bound uses 97.34% of $2^(-128)$. A separate illustrative query term $binom(99,28) slash binom(2048,28)$ is about $2^(-128.21)$ on its own. Adding even that term would exceed the allowance. Neither policy certifies 128-bit security for the entire argument.]

#head[Allowing for the opening query]
For packing width 36 and $t$ queries, take $d=35+t$ and recompute $D$. If a nonzero discrepancy has at most $71+t$ roots fixed before a uniform $t$-subset is drawn, the chance of missing it is at most $L_t=binom(71+t,t) slash binom(2048,t)$. Charge this once per snapshot. For 22 tables per attempt, the three-term screen is $r (22(D+L_t)+A)$. At $(t,h,b)=(30,35,9)$ and $r=1$ it gives $2^(-132.05)$. At $(34,37,10)$ and $r=65536$ it gives $2^(-130.70)$. Lean checks these sampling counts and inequalities. The root cap is a hypothesis. This screen omits the remaining protocol errors.

#pagebreak()
#section[5][How much work moves off the verifier?]
Consider 22 tables with 28 opened columns each. Our illustrative linear commitment packs 7,296 field elements into rows of width 36. This gives 203 data rows after padding and 16 additional mask rows, distinct from the 34 degree-test masks. We compare two algorithms for the same matrix, counting field products and word XORs separately.

*Recursive split.* A square Hankel block has identical off-diagonal blocks. Over characteristic two compute $W = B (x+y)$ once, then return $W+(A+B)x$ and $W+(C+B)y$ for the block rows $(A,B)$ and $(B,C)$ #paperref("[7]"). Peel odd edges and partition rectangles into squares. This costs 2,370 products per column for $H$, versus 7,446 for a direct dense loop.

*Binary Chinese remaindering (CRT).* Identify vectors with polynomials in ascending coefficient order. Then $u^top H(s) x = ⟨s, u(X)x(X)⟩$. Reduce both factors modulo coprime binary polynomials of total degree at least $n+h-1$, multiply in each residue, and reconstruct over $FF_2$. The identity extends to $F$ even if factors split there. Transpose the map in $u$ to get $H(s)x$. The full-width schedule needs 791 products per column. Its parity maps require more XORs.

#align(center,image("costs.svg",width:100%,alt:"Counts for 22 tables. Under recursive multiplication the helper saves 46.3 percent of products. Under Chinese remaindering it saves 1.44 percent of products and 55.6 percent of XORs."))
#text(size:10pt, fill:muted)[*Figure 2.* Receiver work includes seed preparation once per matrix. Each panel has its own linear scale. Counts exclude the common mask XORs, hashes, memory traffic and helper work.]

#head[An algorithm-dependent trade]
The helper sends $2 h q$ additional bytes, or 41,888 in this example. Against direct CRT it saves 7,027 products and 4,992,074 XORs. At these strip widths, if a product, XOR and extra byte cost $p,x,t$ in common units, the arithmetic savings justify the bytes only when
$ 41888 t < 7027 p + 4992074 x. $
The helper still computes the original answers. Smaller strips trade products for XORs, so this comparison is specific to the two schedules shown.

#head[Changing the parameters can reverse the result]
For the revised single-attempt example in Section 4, the CRT counts are 524,040 direct and 516,162 assisted products. The revised retry example costs 600,644 direct and 601,182 assisted products. Delegation now adds 538 products while removing 6,373,697 XORs per full group. It also adds 55,352 bytes. The measured quantities are operation counts. Runtime, verification fees and privacy require separate experiments.

#pagebreak()
#section[6][Reproduction and limits]
Run #raw("python3 check.py") in the extracted archive. The program checks a self-contained set of 19 Lean modules using the pinned Lean 4.37.0-rc2 toolchain. The seven SmallWood modules check theorem dependencies against the standard Lean axiom list. The executable experiments use only Python's standard library.

#tab(columns:(1fr,1.5fr),
  [*Module suffix*],[*What to inspect*],
  [#raw("Field") and #raw("Hankel")],[Irreducibility certificates and #raw("fiber").],
  [#raw("Degree") and #raw("Extract")],[Interpolation, #raw("extraction_bound") and #raw("team_extraction").],
  [#raw("Team")],[#raw("honest_pass"), #raw("helper_bound") and the timing counterexample.],
  [#raw("Retries")],[#raw("adaptive"), #raw("original") and #raw("expanded").],
  [#raw("Sampling")],[Subset counting and three-term arithmetic.])

The harness compares 46 Lean field outputs with both direct and recursive Python products. For each CRT schedule, a bitset test checks every coefficient of the binary bilinear map. Randomized tests compare the resulting maps on field elements. These tests supplement the proofs. Lean does not establish a refinement of either complete multiplication program.

*Operational boundary.* An honest helper's answers can be recomputed from the public openings. A failed group check alone cannot assign blame. Permit direct verification of each original opening if the helper disappears. Before opening, the shared challenge requires coordination. A participant who abandons a session must retain a separate way to prove alone with fresh masks. No theorem here guarantees liveness or hiding. Deriving challenges from short seeds or a Fiat–Shamir transcript needs a separate analysis.

*Research assistance.* AI tools assisted with drafting, proof development, experimental code and review. The archive separates the kernel-checked claims from the executable comparisons.

#head[References]
#set text(size:10pt)
#set par(leading:.43em,spacing:.67em,justify:false)
#let ref(n,body) = grid(columns:(19pt,1fr),paperref("["+str(n)+"]"),body)
#ref(1)[T. Feneuil and M. Rivain. _SmallWood: Hash-Based Polynomial Commitments and Zero-Knowledge Arguments for Relatively Small Instances._ §3, Thm. 1. #link("https://eprint.iacr.org/2025/1085")[ePrint 2025/1085].]
#ref(2)[T. Feneuil, K. Provin and M. Rivain. _Sum-Checking SmallWood: Smaller Hash-Based Zero-Knowledge Arguments._ Fig. 4, §4.3 and App. D.1. #link("https://eprint.iacr.org/2026/2880")[ePrint 2026/2880].]
#ref(3)[T. Feneuil and M. Rivain. _CAPSS: A Framework for SNARK-Friendly Post-Quantum Signatures._ TCHES 2026(4), p. 743. #link("https://doi.org/10.46586/tches.v2026.i4.731-758")[doi:10.46586/tches.v2026.i4.731-758].]
#ref(4)[M. Brehm, Y. Ishai and N. Resch. _Fast Bounded-Independence Functions and Their Duals._ Def. 11. #link("https://doi.org/10.4230/LIPIcs.ITC.2026.8")[ITC 2026, article 8].]
#ref(5)[Y. Maeda and R. Kondo. _Concatenated Codes with One Inner Code._ Example 3.2. #link("https://arxiv.org/abs/2611.16179")[arXiv:2611.16179].]
#ref(6)[R. Freivalds. _Fast Probabilistic Algorithms._ MFCS 1979, pp. 57–69. #link("https://doi.org/10.1007/3-540-09526-8_5")[doi:10.1007/3-540-09526-8_5].]
#ref(7)[H. Fan and M. A. Hasan. _Alternative to the Karatsuba Algorithm for Software Implementation of GF(2ⁿ) Multiplication._ §II.A. #link("https://cacr.uwaterloo.ca/techreports/2006/cacr2006-13.pdf")[Waterloo CACR 2006-13].]
#ref(8)[CSLib contributors. _Freivalds’ algorithm._ #link("https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/Freivalds.html")[CslibFrontier.Algorithms.Lean.Freivalds].]

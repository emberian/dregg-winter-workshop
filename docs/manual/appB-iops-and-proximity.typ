#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of sumcheck, proximity testing, and lookup IOPs <app-iops-proximity>

A verifier can check a sum over $2^(20)$ entries with twenty rounds and one evaluation at a random point. Where does the answer at that last point come from? What does the verifier learn along the way? This appendix follows the sum through polynomial commitments, memory lookups and transcript challenges. We use small fields for the arithmetic and the earlier browser payment of #link(<ch-browser>)[Chapter 19] for a concrete example of what a proof can reveal.

== Multilinear extensions and the sumcheck protocol <appB-sumcheck>

Suppose a prover holds a table of $N = 2^m$ field elements $f : {0, 1}^m -> FF$—for example, the values of a circuit witness column or a `RwTwistPage` memory array. To check algebraic relations over $f$ without reading all $2^m$ entries, we lift $f$ from the Boolean hypercube ${0, 1}^m$ to a polynomial over the entire space $FF^m$.

A polynomial is *multilinear* if its individual degree in every variable $X_i$ is at most `1` (no $X_i^2$ terms, though cross-terms such as $X_1 X_2$ are allowed). Every function $f : {0, 1}^m -> FF$ has a *unique* multilinear extension (MLE) $tilde(f) in FF[X_1, ..., X_m]$ given by Lagrange interpolation over the hypercube:
$ tilde(f)(X_1, ..., X_m) = sum_(w in {0, 1}^m) f(w) dot tilde("eq")(X, w), quad "where" quad tilde("eq")(X, w) = product_(i=1)^m (w_i X_i + (1 - w_i)(1 - X_i)). $
Check that $tilde("eq")(w, w) = 1$ and $tilde("eq")(x, w) = 0$ for every other Boolean point $x in {0, 1}^m$, so $tilde(f)(x) = f(x)$ on every corner of the cube. Why does lifting to $FF^m$ give cryptographic power? By the *Schwartz–Zippel lemma*, two distinct polynomials of total degree at most $d$ over a finite field $FF$ can agree on at most a $d / abs(FF)$ fraction of points in $FF^m$. If $abs(FF) >= 2^(320)$ and $d <= 10^6$, two such distinct polynomials fixed before *one* uniform draw $bold(r) in FF^m$ agree there with probability below $2^(-300)$.

=== The sumcheck protocol (`LFKN92`)

Dot products, matrix multiplication and gate checks such as $a(x) b(x) - c(x) = 0$ can all be reduced to verifying a hypercube sum
$ H = sum_(x_1 in {0, 1}) sum_(x_2 in {0, 1}) ... sum_(x_m in {0, 1}) f(x_1, ..., x_m) $
where $f$ is an $m$-variate polynomial of individual degree at most $d$ in each variable. Direct summation uses $2^m$ evaluations of $f$. The *Sumcheck protocol* (`[LFKN92]`) replaces all $2^m$ evaluations with $m$ tiny interactive rounds plus *one* final query to $f(r_1, ..., r_m)$:

In round $i$ (holding previously chosen verifier challenges $r_1, ..., r_(i-1)$), the prover sums out the remaining variables $x_(i+1), ..., x_m$ and sends the univariate polynomial of degree $<= d$:
$ g_i (X_i) = sum_(x_(i+1), ..., x_m in {0, 1}) f(r_1, ..., r_(i-1), X_i, x_(i+1), ..., x_m). $
The verifier checks two lightweight conditions: $"deg"(g_i) <= d$, and $g_i (0) + g_i (1)$ equals the previous round's claimed target ($H$ in round 1, or $g_(i-1) (r_(i-1))$ in round $i > 1$). The verifier then samples a fresh uniform challenge $r_i <- FF$ and sends it to the prover. After round $m$, the verifier makes a single oracle query for $f(r_1, ..., r_m)$ (answered later by a polynomial commitment scheme) and checks $g_m (r_m) == f(r_1, ..., r_m)$.

By induction and Schwartz–Zippel, if the initial claim $H^*$ is false and passes the first consistency check, then $g_1^* (X_1)$ must differ from the true $g_1 (X_1)$ (otherwise $g_1^* (0) + g_1^* (1) = H != H^*$), so $g_1^* (r_1) = g_1 (r_1)$ happens with probability at most $d / abs(FF)$. Repeating across all $m$ rounds bounds total soundness error by $m d / abs(FF)$.

#example-box([Complete pen-and-paper 2-variable sumcheck over $FF_(17)$])[
  Work over the prime field $FF_(17)$ (arithmetic modulo `17`) with the multilinear polynomial
  $ f(x_1, x_2) = 3 x_1 + 5 x_1 x_2 + 6 x_2. $
  First evaluate $f$ on all four corners of ${0, 1}^2$:
  $ f(0, 0) = 0, quad f(0, 1) = 6, quad f(1, 0) = 3, quad f(1, 1) = 3 + 5 + 6 = 14. $
  The true hypercube sum is $H = 0 + 6 + 3 + 14 = 23 equiv 6 mod 17$. Now run both rounds (@fig-appB-sumcheck):
  1. *Round 1 (prover -> verifier):* Prover sums out $x_2$:
     $ g_1 (X_1) = f(X_1, 0) + f(X_1, 1) = (3 X_1) + (3 X_1 + 5 X_1 + 6) = 11 X_1 + 6 mod 17. $
     *Verifier check:* $"deg"(g_1) = 1 <= 1$, and $g_1 (0) + g_1 (1) = 6 + (11 + 6) = 6 + 0 = 6 equiv H mod 17$. Pass!
  2. *Challenge 1:* Verifier picks $r_1 = 4$ and updates the running target to
     $ g_1 (4) = 11 dot 4 + 6 = 50 equiv 16 mod 17. $
  3. *Round 2 (prover -> verifier):* Prover fixes $x_1 = 4$:
     $ g_2 (X_2) = f(4, X_2) = 3(4) + 5(4) X_2 + 6 X_2 = 12 + 26 X_2 equiv 12 + 9 X_2 mod 17. $
     *Verifier check:* $"deg"(g_2) = 1 <= 1$, and $g_2 (0) + g_2 (1) = 12 + (12 + 9) = 33 equiv 16 = g_1 (4) mod 17$. Pass!
  4. *Challenge 2 & final oracle check:* Verifier picks $r_2 = 7$, computes $g_2 (7) = 12 + 9 dot 7 = 75 equiv 7 mod 17$, and queries the oracle at $(4, 7)$:
     $ f(4, 7) = 3(4) + 5(4)(7) + 6(7) = 12 + 140 + 42 = 194 = 11 dot 17 + 7 equiv 7 mod 17. $
     Both sides equal `7`, so the verifier accepts!

  *What if a cheating prover claims $H^* = 7$ instead of $6$?* To pass round 1's consistency check $g_1^* (0) + g_1^* (1) = 7$, the cheater must alter $g_1$, say sending $g_1^* (X_1) = 12 X_1 + 6$ ($g_1^* (0) + g_1^* (1) = 6 + 18 equiv 7$). When the verifier chooses $r_1 = 4$, the cheater's target becomes $g_1^* (4) = 54 equiv 3 mod 17$, whereas the true sum at $x_1 = 4$ is $16 mod 17$! The two degree-1 lines $12 X_1 + 6$ and $11 X_1 + 6$ cross at only one point ($X_1 = 0$), so the first draw had a $1/17$ chance of hiding the change. With the false target `3` for round 2, the chance of passing the final oracle check is at most $1/17$.
]

#figure(
  sequence-ladder(
    (
      ("Prover P", "f(x1, x2) over F_17", rgb("#eef4fa")),
      ("Verifier V", "Checks deg & sums", rgb("#f3f7ee")),
      ("Oracle / PCS", "Answers f(r1, r2)", rgb("#fdf8f2")),
    ),
    (
      ("msg", 0, 1, "Claim H = 6 (true sum 23 mod 17)", "f(x1,x2) = 3x1 + 5x1x2 + 6x2"),
      ("msg", 0, 1, "Round 1: g1(X1) = 11 X1 + 6", "V checks g1(0) + g1(1) = 6 + 0 = 6 (ok)"),
      ("msg", 1, 0, "Challenge r1 = 4", "New target: g1(4) = 50 = 16 mod 17"),
      ("msg", 0, 1, "Round 2: g2(X2) = 12 + 9 X2", "V checks g2(0) + g2(1) = 12 + 4 = 16 (ok)"),
      ("msg", 1, 2, "Query f(r1 = 4, r2 = 7)", "V evaluates g2(7) = 75 = 7 mod 17"),
      ("msg", 2, 1, "Return f(4, 7) = 194 = 7 mod 17", "7 == 7 -> Verifier ACCEPTS!"),
    ),
    col-spacing: 5.1,
    row-step: 0.90,
  ),
  caption: [Two-variable sumcheck interaction over $FF_(17)$. Four hypercube evaluations collapse into two degree-1 univariate polynomials and one final oracle opening at $(4, 7)$.],
) <fig-appB-sumcheck>

== Reed–Solomon codes, additive-subspace FFTs, the Johnson bound, and WHIR <appB-rs-whir>

Sumcheck leaves the verifier with a claim about a polynomial at a single point. A prover free to choose the table at that point could simply agree. A polynomial commitment binds the prover to a table before the challenges and supplies an opening for the claimed evaluation. A Merkle tree can authenticate selected rows of a codeword. The protocol must still establish proximity to the code and link the final evaluation to that same commitment.

Given a message polynomial $p(X)$ of degree $< k$ over a finite field $FF$ and an evaluation domain $L subset.eq FF$ of size $N = |L| > k$, the Reed–Solomon codeword is the vector of evaluations $(p(x))_(x in L) in FF^N$, with *rate* $rho = k / N$. Because two distinct polynomials of degree $< k$ agree on at most $k - 1$ points, any two distinct codewords disagree in at least $N - k + 1$ positions—giving relative minimum Hamming distance $delta = 1 - rho + 1/N$.

=== Why binary towers need additive-subspace FFTs

In prime fields such as Goldilocks ($p_"GL" = 2^(64) - 2^(32) + 1$) or DreggOS's NTT prime ($p_(61) = 127 dot 2^(54) + 1$), the multiplicative group $FF_p^times$ has order $p - 1$ divisible by a large power of 2 ($2^(32)$ or $2^(54)$), so standard radix-2 Cooley–Tukey FFTs split evaluation domains multiplicatively via squaring $x |-> x^2$.

In a binary extension tower such as $FF_(2^(64)) subset FF_(2^(320))$ (`dsig-binfield`, Chapter 6), the multiplicative group has order $2^(64) - 1$ or $2^(320) - 1$—an *odd* number with *zero* powers of 2! A naive multiplicative radix-2 FFT cannot even form a 2-element subgroup.

Instead, binary-field polynomial commitments (`BinPcs`, `[LCH14]`, `[DP24]`) replace multiplicative cosets with *$FF_2$-linear additive subspaces* $V subset FF_(2^k)$ of size $2^ell$. Pick a non-zero subspace element $c in V$ and form the quadratic linearized polynomial
$ q(X) = X^2 + c X = X(X + c). $
The identity $(x + y)^2 = x^2 + y^2$ in characteristic two makes $q$ additive. We have $q(x + y) = q(x) + q(y)$, and $q(x) = q(x + c)$ maps every pair `{x, x + c}` onto the same point in a half-sized subspace $V' = q(V)$ of dimension $ell - 1$! Using these pairs with the Lin–Chung–Han polynomial basis gives an $O(N log N)$ *additive FFT* and lets `BaseFold` / `BinPcs` fold multilinear claims directly over binary towers using XOR and carryless multiplication.

#example-box("2-to-1 additive subspace folding over GF(16)")[
  Work in $FF_(2^4) = FF_2 [alpha] slash (alpha^4 + alpha + 1)$ (`16` elements, multiplicative group order `15`, which is odd and has zero powers of 2). Represent elements as 4-bit nibbles `b3 b2 b1 b0` for $b_3 alpha^3 + b_2 alpha^2 + b_1 alpha + b_0$. Choose the 4-element $FF_2$-subspace $V = {0, 1, alpha, alpha + 1}$ (`{0000, 0001, 0010, 0011}`) and folding element $c = 1$, giving $q(X) = X^2 + X$:
  - $q(0) = 0 + 0 = 0$ (`0000`),
  - $q(1) = 1 + 1 = 0$ (`0000`),
  - $q(alpha) = alpha^2 + alpha$ (`0110`),
  - $q(alpha + 1) = (alpha^2 + 1) + (alpha + 1) = alpha^2 + alpha$ (`0110`).
  For example, $q(1) + q(alpha) = 0 + (alpha^2 + alpha) = q(alpha + 1)$. Every pair `{x, x + 1}` collapses onto one element of the half-sized 2-element subspace $V' = {0, alpha^2 + alpha}$ (`{0000, 0110}`). Similarly, folding the 8-element subspace $W = "span"{1, alpha, alpha^2}$ collapses 8 points onto the 4-element subspace ${0, 1, alpha^2 + alpha, alpha^2 + alpha + 1}$, demonstrating one full stage of an additive-subspace FFT without a multiplicative subgroup of order two.
]

=== Proximity regimes, the Johnson bound, and WHIR

A *proximity test* checks whether a word is near a code in relative Hamming distance. At rate $rho = 1/8$, two useful thresholds are visible in @fig-appB-proximity.

- Below $(1-rho)/2 = 0.4375$ at most one codeword can be close, by the triangle inequality.
- The Johnson bound controls the list of nearby codewords at radii below $1-sqrt(rho) approx 0.6464$. Several candidates can remain. A protocol using this larger radius has to keep the candidates consistent through successive folds.

The radius alone gives no detection probability for a complete proof. Against *one fixed candidate* at distance $theta$, a uniform coordinate exposes a mismatch with probability $theta$. With $s$ independent samples with replacement the chance of missing all mismatches is $(1-theta)^s$. If the verifier could accept any of $L$ candidates at least that far away, a union bound gives $L (1-theta)^s$ for that test. Adaptive folds need a further argument about agreement on common coordinates across the words being combined.

*WHIR* (`[ACFY25]`) interleaves sumcheck with proximity tests. Folding $k$ variables cuts the message length by $2^k$. In the illustrated schedule the next domain shrinks by $2^(k-1)$, so the rate halves. Evaluations outside the domain help distinguish candidate polynomials. Each such evaluation becomes a claim to check as the verifier reduces the next sum. The rates, sample counts, field and transcript rules all enter a concrete soundness calculation.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Top panel: Proximity distance regimes (at rho = 1/8)
    content((7.9, 5.15), text(size: 8.2pt, weight: "bold", fill: rgb("#163857"))[(a) Reed–Solomon Proximity Regimes (illustrated at rate $rho = 1/8$)])
    let y0 = 4.15
    let h = 0.62
    // Segments on [0, 15.8] proportional to distance in [0, 1]:
    // Unique: 0 .. 0.4375 -> 0 .. 6.91
    // Johnson: 0.4375 .. 0.6464 -> 6.91 .. 10.21
    // Capacity: 0.6464 .. 0.875 -> 10.21 .. 13.82
    // Above 1-rho: 0.875 .. 1.0 -> 13.82 .. 15.8
    rect((0.0, y0), (6.91, y0 + h), fill: rgb("#eaf0f6"), stroke: 0.65pt + rgb("#1f4e78"))
    content((3.45, y0 + h/2), text(size: 7.3pt, weight: "bold", fill: rgb("#163857"))[Unique decoding $< (1-rho)/2 = 0.4375$])

    rect((6.91, y0), (10.21, y0 + h), fill: rgb("#f3faf4"), stroke: 0.65pt + rgb("#2f6b3c"))
    content((8.56, y0 + h/2), text(size: 7.2pt, weight: "bold", fill: rgb("#1e4d28"))[Johnson $1-sqrt(rho)$])

    rect((10.21, y0), (13.82, y0 + h), fill: rgb("#fdf8f2"), stroke: 0.65pt + rgb("#7a4b1e"))
    content((12.01, y0 + h/2), text(size: 7.1pt, fill: rgb("#5c3612"))[Capacity $1-rho$])

    rect((13.82, y0), (15.8, y0 + h), fill: rgb("#fcf6f6"), stroke: 0.65pt + rgb("#8a2424"))
    content((14.81, y0 + h/2), text(size: 6.9pt, fill: rgb("#8a2424"))[Beyond capacity])

    // Ticks below
    for t in ((0.0, "0"), (6.91, "0.438"), (10.21, "0.646"), (13.82, "0.875"), (15.8, "1.0")) {
      line((t.at(0), y0), (t.at(0), y0 - 0.12), stroke: 0.5pt + luma(80))
      content((t.at(0), y0 - 0.30), text(font: "DejaVu Sans Mono", size: 7.0pt, fill: luma(70))[#t.at(1)])
    }

    // Bottom panel: WHIR interleaved folding pipeline
    content((7.9, 3.15), text(size: 8.2pt, weight: "bold", fill: rgb("#163857"))[(b) WHIR Interleaved Sumcheck + Rate-Decreasing Fold Pipeline])
    let boxes = (
      (0.1, 3.4, rgb("#eaf0f6"), rgb("#1f4e78"), [Initial Codeword], [Domain $L_0$, rate $rho_0$\ Merkle commit]),
      (4.2, 7.6, rgb("#f3faf4"), rgb("#2f6b3c"), [Sumcheck + Fold], [Fold $k$ variables\ and query $f_1$]),
      (8.4, 11.8, rgb("#fdf8f2"), rgb("#7a4b1e"), [Tighter Code $L_1$], [Rate $rho_1 = rho_0 / 2$\ new Merkle root]),
      (12.6, 15.7, rgb("#f6f2fa"), rgb("#4a2d70"), [Final Poly], [Send coeffs directly;\ check final sum]),
    )
    for (idx, b) in boxes.enumerate() {
      rect((b.at(0), 1.05), (b.at(1), 2.65), radius: 0.12, fill: b.at(2), stroke: 0.75pt + b.at(3))
      let cx = (b.at(0) + b.at(1)) / 2
      content((cx, 2.25), text(size: 7.6pt, weight: "bold", fill: b.at(3))[#b.at(4)])
      content((cx, 1.55), box(width: (b.at(1) - b.at(0) - 0.25) * 1cm, align(center, {
        set par(justify: false, leading: 0.42em)
        set text(size: 6.9pt)
        b.at(5)
      })))
      if idx < 3 {
        let nx = boxes.at(idx + 1).at(0)
        line((b.at(1), 1.85), (nx, 1.85), stroke: 0.85pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
      }
    }
    content((7.9, 0.55), text(size: 7.3pt, style: "italic", fill: luma(65))[
      An example schedule halves the rate after each group of sumcheck rounds.
    ])
  }),
  caption: [Decoding thresholds at rate $1/8$ and an example of interleaved WHIR folds. The capacity marker gives a reference point for list decoding.],
) <fig-appB-proximity>

== Lookup IOPs: LogUp-GKR versus Twist and Shout <appB-lookups>

A circuit can implement a bitwise shift or a quantized `SiLU` activation by looking up an input and output together. A *lookup argument* checks many such accesses at once. For example, given a public table $t = (t_1, ..., t_T)$ and a witness vector $w = (w_1, ..., w_M)$, prove that every $w_j$ appears somewhere in $t$.

=== LogUp fractional sums and GKR tree reduction

Suppose each table entry $t_i$ is accessed $m_i$ times across the witness $w$. As multisets, $w$ equals the table $t$ with multiplicities $m$ if and only if their characteristic polynomials coincide:
$ product_(i=1)^T (X - t_i)^(m_i) = product_(j=1)^M (X - w_j). $
One way to check grand products inside a circuit commits to columns of running partial products. Ulrich Haböck (`[Hab22]`) took the *logarithmic derivative* ($(d / (d X)) ln P(X) = (P'(X)) / P(X)$) of both sides and evaluated at a random verifier challenge $alpha <- FF$:
$ sum_(i=1)^T m_i / (alpha - t_i) = sum_(j=1)^M 1 / (alpha - w_j). $
Papini and Haböck (`[PH23]`) represent a fraction by its numerator and denominator. A binary *GKR* circuit combines two pairs using $(p_1 / q_1) + (p_2 / q_2) = (p_1 q_2 + p_2 q_1) / (q_1 q_2)$. A tree of these additions reduces the lookup check to a sequence of small sumchecks without committing to a column of inverses. In `dsig-piop/src/logup.rs` the prover uses this `LogUp-GKR` construction for bus terms and the verifier returns claims about the leaves.

There are two qualifications to the fraction check. The protocol must handle a challenge that hits a pole. Also, a multiplicity enters the sum as a field element. In characteristic two, two identical queries contribute zero, even in an extension field with hundreds of bits. The bare identity loses that count. Using it to establish membership requires an appropriate characteristic or extra machinery to distinguish repeated occurrences.

#example-box([Pen-and-paper LogUp check over $FF_(17)$])[
  Let $FF = FF_(17)$, public table $t = [1, 3, 7]$, and witness $w = [3, 7, 3, 1]$. The table multiplicities are $m = [1, 2, 1]$ (`1` appears once, `3` appears twice, `7` appears once). Suppose the verifier draws challenge $alpha = 5$. First compute the needed inverses mod `17`:
  - $(5 - 1)^(-1) = 4^(-1) equiv 13 mod 17$ (check: $4 dot 13 = 52 = 3 dot 17 + 1$),
  - $(5 - 3)^(-1) = 2^(-1) equiv 9 mod 17$ (check: $2 dot 9 = 18 equiv 1$),
  - $(5 - 7)^(-1) = (-2)^(-1) equiv 15^(-1) equiv 8 mod 17$ (check: $15 dot 8 = 120 = 7 dot 17 + 1$).

  Now compare the table sum and the witness sum:
  - *LHS (table with multiplicities):* $1 dot 13 + 2 dot 9 + 1 dot 8 = 13 + 18 + 8 = 39 equiv 5 mod 17$.
  - *RHS (witness queries):* $9 + 8 + 9 + 13 = 39 equiv 5 mod 17$. Both equal `5`!

  Now suppose a cheating prover sneaks an illegal value `4` into slot 2: $w^* = [3, 4, 3, 1]$. Since $(5 - 4)^(-1) = 1$, the witness sum shifts to $9 + 1 + 9 + 13 = 32 equiv 15 != 5 mod 17$, exposing the forged entry immediately!
]

=== Twist and Shout: one-hot addressing without memory hashing

For the memory pages of Chapter 2 (`RwTwistPage` and `RoShoutPage`), a Merkle path per read or write would mean repeated hashing. *Shout* (read-only memory) and *Twist* (read-write memory) by Setty and Thaler (`[ST25]`) avoid Merkle hashing per memory op by committing to sparse *one-hot address indicator vectors*.

For each memory access $j$ to address $a_j in [0, K)$, a length-$K$ Boolean vector $bold("ra")_j$ has a single `1` at index $a_j$ and `0` everywhere else. For $K = B^d$ the prover can commit to $d$ digit indicators of length $B$ whose tensor product gives this vector. A binary digit takes just one bit. For a read-only table `Val` (*Shout*), the value read at step $j$ is simply the inner product
$ "rv"(j) = sum_(k=0)^(K-1) "ra"(k, j) dot "Val"(k), $
which can be checked across many accesses by sumcheck. For read-write RAM (*Twist*), each write records the increment $Delta_j = v_"new" - v_"old"$ at its address. Before step $j$ the value is
$ "Val"(k, j) = "Val"_"initial"(k) + sum_(j' < j) "wa"(k, j') dot Delta_(j'). $
The protocol also needs to tie the one-hot selectors to the claimed addresses and the increments to the values read and written. For instance, a vector with two ones could return the sum of two valid cells. The inner-product equation alone would accept that answer.

== Fiat–Shamir challenges, witness privacy and VOLE <appB-qrom-vole>

In the interactive game the verifier samples $r_i$ *after* the prover fixes $g_i$. Return to the example over $FF_(17)$. If the prover knew $r_1 = 4$ first, it could add $12(X-4)$ to the honest first message. The endpoint sum would change by $12(1-8) equiv 1 mod 17$, turning $6$ into $7$. Yet the evaluation at $4$ stays $16$. Every subsequent message can be honest. This is why the order of two short messages matters.

The *Fiat–Shamir transform* derives each public challenge by hashing the transcript through the corresponding prover message. The verifier reconstructs the transcript in the same order. The computation is deterministic. Any bound on an adversary's ability to try many prefixes must come from the security analysis of the transform.

=== What opening a salted row reveals <appB-salted>

The retired browser prover (`dreggference-p3/src/p3_native.rs` at revision `818992368`) built a table of shares $(X xor S, S)$ of the logical witness. In its `DWWP3S03` profile, commitment precedes sampling the gate points. The initial state hashes the program identifier, public statement and first root under tag 4. Each call to `draw` hashes the previous state and the serialized message under tag 5, then decodes a field element. Even an empty message advances the state. After 22 gate rounds and 23 wiring rounds the opening must match the original root and the point derived from those rounds.

Two other tags derive *private* seeds from 32 bytes of fresh entropy, the statement and the witness words. Tag 6 supplies the mask stream and tag 7 supplies the salt stream. The leaf hash uses the eight bytes `DWWP3S03`, byte 0, the row and 64 salt bytes. A parent uses the same prefix, byte 1 and two 32-byte child digests. Reopening one position uses the same salt. The proof carries opened rows, their salts and authentication data.

#example-box("A hidden neighbor and a visible equation")[
  Suppose a two-leaf tree opens its left leaf. The authentication path gives the verifier the digest of the right leaf. If the right row has two possible values and the hash is deterministic over that row alone, the verifier can hash both guesses. A fresh undisclosed salt adds a secret input to this test.

  Now let the two rows contain $X xor S$ and $S$. Opening *both* reveals $X$ by a single XOR, even with perfect leaf hiding. The same problem occurs if two linear measurements reveal their sum. A privacy argument has to account for the joint distribution of the answers.
]

Fix a complete list of challenges and queries, called a tape. For this tape `Maps` in `Dreggference/Evm/P3Privacy.lean` asks for two ways to choose masks. One reproduces all the opening measurements $H$. The other can set the free wiring observations $W$ arbitrarily while leaving $H$ unchanged. Combining them lets the prover match both sets of observations at once. With the reversible gate transformation, this gives a permutation of the uniform coins and hence equal multiplicities of observed views.

How does this help if the challenges themselves depend on the messages? In the experiment of `docs/notes/p3-salted-simulation.md`, give each committed position its own independent random label and hash the parents as usual. Fix the labels, salts, hash functions, public input and observation policy for both witnesses. For each candidate tape, keep a view only when replay produces that tape and the common disclosure policy releases the packet. Applying the same filter to equal multisets preserves equality. Concatenate the surviving lists and regroup by coins. The premise `Implements` requires each coin choice to contribute exactly the packet the implementation releases, or no packet on refusal.

In `Dreggference/Evm/P3Hiding.lean`, `released` equates packet multiplicities over a complete, duplicate-free list of coins with those of a sampler that enumerates tapes using the public fibers and coins. `screened` follows for two witnesses, with equal totals for a single generic refusal. The theorem `retries` extends this to deterministic observations of an ordered list of independent attempts, including the index of the first success. The S03 browser harness retried a local disclosure refusal up to twice. Distinct failure messages, time, the concrete seed expansion, and the correspondence between the actual packet and the abstract observations still require separate arguments. The lemma `untilHit` gives equal outcomes for two classical oracles that agree outside a hidden set, provided the observer avoids that set in the first run. Bounding the chance of a hit takes a separate argument. An efficient witness-free packet simulator remains open.

=== Reading a quantum security budget

As a budgeting exercise, suppose a quantum random oracle analysis charges terms proportional to $Q^2 epsilon_"RBR"$ and $Q^3 / 2^sigma$, where $Q$ counts queries, $epsilon_"RBR"$ is a round-by-round error and $sigma$ is a digest length in bits. At $Q = 2^(64)$, keeping each displayed term individually below or equal to $2^(-128)$ with unit coefficients requires $epsilon_"RBR" <= 2^(-256)$ and $sigma >= 320$. Adding the terms, allowing for constants and composing many proofs all consume further margin.

For example, a union bound over at most $2^(20)$ nodes spends up to 20 extra bits of per-node error budget (#link(<ch-recursion>)[Chapter 18]). The `Qrom148` profile in Chapter 6 and the earlier browser prover’s `Poly192` challenges and 32-byte Keccak digests belong to different parameter sets. Each needs its own argument. The calculation above is conditional on the displayed loss terms.

=== VOLE and QuickSilver authentication

A *vector oblivious linear evaluation* (VOLE) correlation lets a prover hold $(x,M_x)$ and a verifier hold a local key $K_x$ and secret $Delta$, with the sign of $Delta$ chosen so that
$ M_x = K_x + Delta x. $
In the binary field used by Chapter 24, addition and subtraction coincide. Using the same $Delta$ for a batch makes linear combinations local. For example, adding authenticated values gives $M_x + M_y = (K_x + K_y) + Delta (x+y)$. For a multiplication gate $z = x y$, express the verifier's keys using the prover's tags and expand
$ K_x K_y + Delta K_z = M_x M_y + Delta (M_z - x M_y - y M_x) + Delta^2 (x y - z). $
The prover can compute both coefficients of the linear part with its own inputs. The verifier can compute the left side with its keys. This division of knowledge is the point of the check. QuickSilver combines many gate checks and blinds the transmitted coefficients. Generating the correlations and protecting the masks are separate parts of the protocol.

#example-box([One unblinded multiplication check over $FF_(17)$])[
  Take $Delta=11$, $(K_x,K_y,K_z)=(5,8,2)$ and $(x,y,z)=(4,3,12)$. The corresponding tags are $(15,7,15)$. The prover computes
  $ A_0 = 15 dot 7 equiv 3, quad A_1 = 15 - 4 dot 7 - 3 dot 15 equiv 10. $
  The verifier finds $5 dot 8 + 11 dot 2 equiv 11$, matching $3 + 11 dot 10 equiv 11$.

  Change $z$ to $13$ with the same keys. The tag $M_z$ becomes $9$, giving $A_1 equiv 4$. The linear part evaluates to $3+11 dot 4 equiv 13$. The missing quadratic term is $-11^2 equiv -2$, precisely the discrepancy. For a false gate and a linear answer fixed independently of uniform $Delta$, the nonzero quadratic difference has at most two roots.
]

=== Where the checks enter the system

#manual-table(
  (98pt, 116pt, 1fr),
  [*Primitive*], [*Example*], [*Obligation*],
  [Sumcheck], [Gate and wiring rounds], [Bind the terminal point and value to the original table (Chapter 19).],
  [Additive FFT], [`BinPcs`], [Pair $x$ with $x+c$ in a binary subspace (Chapter 6).],
  [WHIR], [Weight openings], [Connect successive encoded words and their evaluation claims (Chapter 13).],
  [LogUp-GKR], [`dsig-piop` bus terms], [Check the leaf claims, a nonzero denominator and a zero total numerator.],
  [Twist and Shout], [`RwTwistPage` and `RoShoutPage`], [Link one-hot addresses to values and account for writes on mutable pages (Chapter 2).],
  [Fiat–Shamir], [Recursive receipts], [Reconstruct transcript order and budget error across the accepted history (Chapter 18).],
  [VOLE], [`StreamingVoleSession`], [Authenticate the arithmetic of each certified frame (Chapter 24).],
)

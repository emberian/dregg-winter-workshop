#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of sumcheck, proximity testing, and lookup IOPs <app-iops-proximity>

DreggOS's proving stack—`sem_vm`, `ZKU1`, `BinPcs`, `WHIR`, `LogUp-GKR`, `Twist & Shout`, `MicroVoleith`, and quantized zkML—builds on modern Interactive Oracle Proofs (IOPs) over multilinear polynomials rather than pairing-based elliptic-curve SNARKs. This appendix explains those cryptographic building blocks from scratch, with pen-and-paper arithmetic over small fields so a systems engineer with no prior zero-knowledge background can trace every check by hand.

== Multilinear extensions and the sumcheck protocol <appB-sumcheck>

Suppose a prover holds a table of $N = 2^m$ field elements $f : {0, 1}^m -> FF$—for example, the values of a circuit witness column or a `rwTwistPage` memory array. To check algebraic relations over $f$ without reading all $2^m$ entries, we lift $f$ from the Boolean hypercube ${0, 1}^m$ to a polynomial over the entire space $FF^m$.

A polynomial is *multilinear* if its individual degree in every variable $X_i$ is at most `1` (no $X_i^2$ terms, though cross-terms such as $X_1 X_2$ are allowed). Every function $f : {0, 1}^m -> FF$ has a *unique* multilinear extension (MLE) $tilde(f) in FF[X_1, ..., X_m]$ given by Lagrange interpolation over the hypercube:
$ tilde(f)(X_1, ..., X_m) = sum_(w in {0, 1}^m) f(w) dot tilde("eq")(X, w), quad "where" quad tilde("eq")(X, w) = product_(i=1)^m (w_i X_i + (1 - w_i)(1 - X_i)). $
Check that $tilde("eq")(w, w) = 1$ and $tilde("eq")(x, w) = 0$ for every other Boolean point $x in {0, 1}^m$, so $tilde(f)(x) = f(x)$ on every corner of the cube. Why does lifting to $FF^m$ give cryptographic power? By the *Schwartz–Zippel lemma*, two distinct polynomials of total degree at most $d$ over a finite field $FF$ can agree on at most a $d / abs(FF)$ fraction of points in $FF^m$. If $abs(FF) >= 2^(320)$ and $d <= 10^6$, checking equality at *one* random point $bold(r) in FF^m$ catches a forged polynomial with failure probability below $2^(-300)$.

=== The sumcheck protocol (`LFKN92`)

Nearly every constraint in a modern zkVM—dot products, matrix multiplications, gate checks $a(x) b(x) - c(x) = 0$, and grand products—reduces to verifying a hypercube sum
$ H = sum_(x_1 in {0, 1}) sum_(x_2 in {0, 1}) ... sum_(x_m in {0, 1}) f(x_1, ..., x_m) $
where $f$ is an $m$-variate polynomial of individual degree at most $d$ in each variable. Evaluating this sum directly costs $2^m$ operations for the verifier. The *Sumcheck protocol* (`[LFKN92]`) replaces all $2^m$ evaluations with $m$ tiny interactive rounds plus *one* final query to $f(r_1, ..., r_m)$:

In round $i$ (holding previously chosen verifier challenges $r_1, ..., r_(i-1)$), the prover sums out the remaining variables $x_(i+1), ..., x_m$ and sends the univariate polynomial of degree $<= d$:
$ g_i (X_i) = sum_(x_(i+1), ..., x_m in {0, 1}) f(r_1, ..., r_(i-1), X_i, x_(i+1), ..., x_m). $
The verifier checks two lightweight conditions: $"deg"(g_i) <= d$, and $g_i (0) + g_i (1)$ equals the previous round's claimed target ($H$ in round 1, or $g_(i-1) (r_(i-1))$ in round $i > 1$). The verifier then samples a fresh uniform challenge $r_i <- FF$ and sends it to the prover. After round $m$, the verifier makes a single oracle query to $f(r_1, ..., r_m)$ (answered later by a polynomial commitment scheme) and checks $g_m (r_m) == f(r_1, ..., r_m)$.

By induction and Schwartz–Zippel, if the prover's initial claim $H^*$ is false, then $g_1^* (X_1)$ must differ from the true $g_1 (X_1)$ (otherwise $g_1^* (0) + g_1^* (1) = H != H^*$), so $g_1^* (r_1) = g_1 (r_1)$ happens with probability at most $d / abs(FF)$. Repeating across all $m$ rounds bounds total soundness error by $m d / abs(FF)$.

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

  *What if a cheating prover claims $H^* = 7$ instead of $6$?* To pass round 1's consistency check $g_1^* (0) + g_1^* (1) = 7$, the cheater must alter $g_1$, say sending $g_1^* (X_1) = 12 X_1 + 6$ ($g_1^* (0) + g_1^* (1) = 6 + 18 equiv 7$). When the verifier chooses $r_1 = 4$, the cheater's target becomes $g_1^* (4) = 54 equiv 3 mod 17$, whereas the true sum at $x_1 = 4$ is $16 mod 17$! The two degree-1 lines $12 X_1 + 6$ and $11 X_1 + 6$ cross at only one point ($X_1 = 0$), so the cheater had just a $1/17$ chance of dodging the trap; now stuck claiming a false sum `3` for round 2, the cheater will fail the final oracle check unless it hits a second $1/17$ fluke.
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

Sumcheck reduces checking a giant computation to evaluating a committed polynomial $f$ at one random point $bold(r)$. To instantiate that oracle cleanly without elliptic-curve pairings (which fall to Shor's algorithm), post-quantum systems commit to the *Reed–Solomon encoding* of $f$ inside a Merkle tree.

Given a message polynomial $p(X)$ of degree $< k$ over a finite field $FF$ and an evaluation domain $L subset.eq FF$ of size $N = |L| > k$, the Reed–Solomon codeword is the vector of evaluations $(p(x))_(x in L) in FF^N$, with *rate* $rho = k / N$. Because two distinct polynomials of degree $< k$ agree on at most $k - 1$ points, any two distinct codewords disagree in at least $N - k + 1$ positions—giving relative minimum Hamming distance $delta = 1 - rho$.

=== Why binary towers need additive-subspace FFTs

In prime fields such as Goldilocks ($p_"GL" = 2^(64) - 2^(32) + 1$) or DreggOS's NTT prime ($p_(61) = 127 dot 2^(54) + 1$), the multiplicative group $FF_p^times$ has order $p - 1$ divisible by a large power of 2 ($2^(32)$ or $2^(54)$), so standard radix-2 Cooley–Tukey FFTs split evaluation domains multiplicatively via squaring $x |-> x^2$.

In a binary extension tower such as $FF_(2^(64)) subset FF_(2^(320))$ (`dsig-binfield`, Chapter 6), the multiplicative group has order $2^(64) - 1$ or $2^(320) - 1$—an *odd* number with *zero* powers of 2! A naive multiplicative radix-2 FFT cannot even form a 2-element subgroup.

Instead, binary-field polynomial commitments (`BinPcs`, `[LCH14]`, `[DP24]`) replace multiplicative cosets with *$FF_2$-linear additive subspaces* $V subset FF_(2^k)$ of size $2^ell$. Pick a non-zero subspace element $c in V$ and form the quadratic linearized polynomial
$ q(X) = X^2 + c X = X(X + c). $
Because $(x + y)^2 = x^2 + y^2$ in characteristic 2, $q$ is an *additive homomorphism*: $q(x + y) = q(x) + q(y)$, and $q(x) = q(x + c)$ maps every pair `{x, x + c}` onto the same point in a half-sized subspace $V' = q(V)$ of dimension $ell - 1$! Iterating this 2-to-1 additive folding gives an $O(N log N)$ *additive FFT* (Lin–Chung–Han) and lets `BaseFold` / `BinPcs` fold multilinear claims directly over binary towers with free XORs and single-cycle `PCLMULQDQ` carryless products.

#example-box("2-to-1 additive subspace folding over GF(16)")[
  Work in $FF_(2^4) = FF_2 [alpha] slash (alpha^4 + alpha + 1)$ (`16` elements, multiplicative group order `15`, which is odd and has zero powers of 2). Represent elements as 4-bit nibbles `b3 b2 b1 b0` for $b_3 alpha^3 + b_2 alpha^2 + b_1 alpha + b_0$. Choose the 4-element $FF_2$-subspace $V = {0, 1, alpha, alpha + 1}$ (`{0000, 0001, 0010, 0011}`) and folding element $c = 1$, giving $q(X) = X^2 + X$:
  - $q(0) = 0 + 0 = 0$ (`0000`),
  - $q(1) = 1 + 1 = 0$ (`0000`),
  - $q(alpha) = alpha^2 + alpha$ (`0110`),
  - $q(alpha + 1) = (alpha^2 + 1) + (alpha + 1) = alpha^2 + alpha$ (`0110`).
  Check additivity: $q(1) + q(alpha) = 0 + (alpha^2 + alpha) = q(alpha + 1)$. Every pair `{x, x + 1}` collapses onto one element of the half-sized 2-element subspace $V' = {0, alpha^2 + alpha}$ (`{0000, 0110}`). Similarly, folding the 8-element subspace $W = "span"{1, alpha, alpha^2}$ collapses 8 points onto the 4-element subspace ${0, 1, alpha^2 + alpha, alpha^2 + alpha + 1}$, demonstrating one full stage of an additive-subspace FFT with zero multiplicative roots of unity!
]

=== Proximity regimes, the Johnson bound, and WHIR

A *proximity test* checks that a Merkle-committed vector $u in FF^N$ is close in relative Hamming distance $Delta(u, "RS"[FF, L, k])$ to some valid low-degree codeword. How close must $u$ be before random folding stays sound? Three distance regimes govern Reed–Solomon codes (@fig-appB-proximity):

- *Unique decoding radius* $theta < (1 - rho)/2$: every received vector $u$ has *at most one* codeword within distance $theta$. At rate $rho = 1/8$, unique decoding stops at $theta = 7/16 = 0.4375$.
- *Johnson bound (list decoding)* $theta < 1 - sqrt(rho)$: beyond $(1 - rho)/2$, more than one codeword can sit inside a Hamming ball, yet up to $1 - sqrt(rho)$ the number of nearby codewords stays polynomially small! At rate $rho = 1/8$, the Johnson bound reaches $1 - sqrt(0.125) approx 0.6464$—nearly `50%` wider than unique decoding, meaning each verifier Merkle query catches a cheating word with probability `0.6464` instead of `0.4375`, slashing proof sizes and query counts dramatically.
- *Mutual correlated agreement (`[BCIKS20]`, `[CWYZ26]`, `[DKT26]`)*: proves that if a random affine or linear combination of several committed vectors lands within distance $theta$ of the code with non-negligible probability, then *all* the original vectors already share a large agreed-upon set of coordinates matching valid codewords—extending soundness cleanly up to the Johnson bound (and, under recent capacity conjectures `[DKT26]`, toward $1 - rho$).

*WHIR* (`[ACFY25]`) combines multilinear sumcheck and Reed–Solomon proximity testing into a single interleaved loop (@fig-appB-proximity). In each round, rather than only folding the code as in plain FRI, WHIR folds the evaluation domain by a factor of $2^k$ while *simultaneously* shrinking the code rate ($rho_(i+1) = rho_i / 2$), samples out-of-domain (OOD) challenge points to pin the folded polynomial uniquely, and links the new OOD evaluation claims straight into the next sumcheck round. Because the rate drops geometrically at every stage, the verifier achieves 128-bit security with far fewer Merkle opening queries than FRI—yielding the `~38 ms` weightless verifier latency for zkML checkpoints in Chapter 11.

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
    content((14.81, y0 + h/2), text(size: 6.9pt, fill: rgb("#8a2424"))[Unsound])

    // Ticks below
    for t in ((0.0, "0"), (6.91, "0.438"), (10.21, "0.646"), (13.82, "0.875"), (15.8, "1.0")) {
      line((t.at(0), y0), (t.at(0), y0 - 0.12), stroke: 0.5pt + luma(80))
      content((t.at(0), y0 - 0.30), text(font: "DejaVu Sans Mono", size: 7.0pt, fill: luma(70))[#t.at(1)])
    }

    // Bottom panel: WHIR interleaved folding pipeline
    content((7.9, 3.15), text(size: 8.2pt, weight: "bold", fill: rgb("#163857"))[(b) WHIR Interleaved Sumcheck + Rate-Decreasing Fold Pipeline])
    let boxes = (
      (0.1, 3.4, rgb("#eaf0f6"), rgb("#1f4e78"), [Initial Codeword], [Domain $L_0$, rate $rho_0$\ Merkle commit]),
      (4.2, 7.6, rgb("#f3faf4"), rgb("#2f6b3c"), [Sumcheck + Fold], [Fold $k$ vars; OOD\ query pins $f_1$]),
      (8.4, 11.8, rgb("#fdf8f2"), rgb("#7a4b1e"), [Tighter Code $L_1$], [Rate $rho_1 = rho_0 / 2$\ fewer Merkle queries]),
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
      Iterating Sumcheck + OOD shift + rate-halving fold shrinks verifier query work while staying inside the Johnson bound
    ])
  }),
  caption: [(a) Reed–Solomon proximity regimes at rate $rho = 1/8$: list decoding up to the Johnson bound ($1 - sqrt(rho) approx 0.646$) catches cheating words far more aggressively per query than unique decoding ($0.438$). (b) WHIR folding stages combining sumcheck rounds with shrinking code rates.],
) <fig-appB-proximity>

== Lookup IOPs: LogUp-GKR versus Twist and Shout <appB-lookups>

Non-algebraic operations—bitwise shifts, 16-bit `SiLU` / `Softmax` activations, or random-access memory reads—cost dozens of arithmetic constraints if expressed as bit decompositions. *Lookup arguments* replace bit decomposition with a single table-membership check: given a public table $t = (t_1, ..., t_T)$ and a witness vector $w = (w_1, ..., w_M)$, prove that every $w_j$ appears somewhere in $t$.

=== LogUp fractional sums and GKR tree reduction

Suppose each table entry $t_i$ is accessed $m_i$ times across the witness $w$. As multisets, $w$ equals the table $t$ with multiplicities $m$ if and only if their characteristic polynomials coincide:
$ product_(i=1)^T (X - t_i)^(m_i) = product_(j=1)^M (X - w_j). $
Checking grand products directly inside a circuit requires committing to running partial-product columns. Ulrich Haböck (`[Hab22]`) took the *logarithmic derivative* ($(d / (d X)) ln P(X) = (P'(X)) / P(X)$) of both sides and evaluated at a random verifier challenge $alpha <- FF$:
$ sum_(i=1)^T m_i / (alpha - t_i) = sum_(j=1)^M 1 / (alpha - w_j). $
Because the left- and right-hand sides are *sums* of rational fractions (with poles only at $t_i$ and $w_j$), they reduce cleanly via sumcheck. Even better, Papini and Haböck (`[PH23]`) observed that the prover does not need to commit to any field-inverse columns at all: a binary *GKR* circuit adds pairs of fractions $(p_1 / q_1) + (p_2 / q_2) = (p_1 q_2 + p_2 q_1) / (q_1 q_2)$ up a logarithmic tree, reducing the entire lookup check to a sequence of small sumchecks over `LogUp-GKR` (used in DreggOS's `D1b` nonlinearities and MoE routing in Chapter 11).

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

LogUp excels when table entries are dense or unsorted, yet when checking RAM inside a zkVM (`rwTwistPage` and `!roShoutPage` in Chapter 2), hashing every memory access into a Merkle tree costs hundreds of constraints per load/store. *Shout* (read-only memory) and *Twist* (read-write memory) by Setty and Thaler (`[ST25]`) avoid Merkle hashing per memory op by committing to sparse *one-hot address indicator vectors*:

For each memory access $j$ to address $a_j in [0, K)$, the prover commits to a length-$K$ Boolean vector $bold("ra")_j$ containing a single `1` at index $a_j$ and `0` everywhere else (factored into $d$-dimensional tensor chunks of size $K^(1/d)$ so commitment cost stays tiny). For a read-only table `Val` (*Shout*), the value read at step $j$ is simply the inner product
$ "rv"(j) = sum_(k=0)^(K-1) "ra"(k, j) dot "Val"(k), $
checked across all $T$ accesses by a single sumcheck with zero sorting and zero hashes. For read-write RAM (*Twist*), each write at step $j$ records only the sparse *increment* $Delta_j = v_"new" - v_"old"$ at the written address; the value stored at cell $k$ at time $j$ equals the prefix sum of all prior increments to cell $k$:
$ "Val"(k, j) = sum_(j' < j) "wa"(k, j') dot Delta_(j'). $
Because only one cell changes per cycle, the increment table is sparse, enabling `rwTwistPage` RAM inside `sem_vm` with zero hash calls per load or store—which is also why a `rwTwistPage` is committed as one indivisible multilinear polynomial that cannot be sub-sliced internally (Chapter 2).

== Quantum Fiat–Shamir (QROM) and Silent-VOLE / QuickSilver IT-MACs <appB-qrom-vole>

Converting an interactive proof into a non-interactive proof replaces each verifier challenge $r_i$ with a cryptographic hash of the transcript so far (the *Fiat–Shamir transform*). Against classical adversaries making $Q$ hash queries, a protocol with round-by-round soundness error $epsilon_"RBR"$ and digest length $sigma$ loses roughly $Q dot epsilon_"RBR" + Q^2 / 2^sigma$ in security, so 256-bit hashes and 128-bit challenge fields suffice.

Against a quantum adversary evaluating the hash function in superposition—the *Quantum Random Oracle Model (QROM)*—Grover search and quantum collision-finding tighten the bound dramatically (`[CDHZ25]`):
$ epsilon_"QROM" approx O(Q^2 dot epsilon_"RBR" + Q^3 / 2^sigma). $
Plug in concrete numbers for 128-bit post-quantum security against $Q = 2^(64)$ quantum queries:
- *Hash collision term:* $Q^3 / 2^sigma = 2^(192 - sigma) <= 2^(-128)$ forces $sigma >= 320$ bits! Adding margin for multi-target Merkle trees and proof-of-work slack pushes DreggOS to *`384`-bit (`48 B` `Digest48`)* and *`400`-bit (`50 B` `Digest50`)* digests across `DRGLINK/BUS/v1`, `EnvRoot`, and `PrefixRadixUmem`.
- *Round-by-round state-restoration term:* $Q^2 dot epsilon_"RBR" = 2^(128) dot epsilon_"RBR" <= 2^(-128)$ requires $epsilon_"RBR" <= 2^(-256)$. Once sumcheck degree $d$, folding rounds, and the $M <= 2^(20)$ `DagPcd` causal-cone union bound (`Qrom148` = `285` RBR bits, Chapter 6) are included, a 256-bit challenge field falls short without expensive proof-of-work grinding! That single inequality explains why DreggOS builds all three primary proof substrates over `>= 305–320`-bit extension fields: `GF(2^320)`, pure-quintic Goldilocks $E_"GL" approx 2^(320)$, and `Ext5(p_61)` $approx 2^(305)$.

=== Silent-VOLE and QuickSilver IT-MACs

For sub-2 ms zero-wait Proof-of-Innocence (`MicroVoleith`, Chapter 8) and kHz-rate real-time physics (`StreamingVole`, Chapter 11), polynomial commitments are heavier than necessary. *Vector Oblivious Linear Evaluation (VOLE)* and *QuickSilver* (`[BCG+19]`, `[YSWW21]`) authenticate every private witness wire $x in FF_2$ (or $FF_(2^64)$) with an information-theoretic MAC (IT-MAC) over the large extension field $E = FF_(2^(320))$:
$ M_x = K_x + Delta dot x in E. $
Here the prover holds $(x, M_x)$ while the verifier holds the local key $K_x$ and a single global secret $Delta in E$. Notice two properties that make IT-MACs extraordinarily fast:
1. *Free linear combinations:* Because $M_(x + y) = M_x + M_y = (K_x + K_y) + Delta (x + y)$, XOR gates and constant additions require zero communication and zero prover multiplications.
2. *Single-check multiplication gates:* For a nonlinear gate $z = x dot y$, expand $M_x dot M_y$:
   $ M_x M_y = (K_x + Delta x)(K_y + Delta y) = underbrace(K_x K_y, A_0) + underbrace((K_x y + K_y x), A_1) Delta + x y Delta^2. $
   Subtracting $Delta dot M_z = Delta K_z + z Delta^2$ cancels the $Delta^2$ term if and only if $z = x y$, leaving a degree-1 equation in $Delta$ checked across *all* multiplication gates simultaneously by one random linear combination!

In *Silent-VOLE* (and non-interactive *VOLE-in-the-Head* / `MicroVoleith`), the prover expands millions of correlated $(x, M_x)$ pairs locally from a tiny `Half-Tree` GGM PRF seed tree using `TurboSHAKE128`—turning a multi-thousand-gate circuit into a `~1.88 ms` post-quantum proof over `GF(2^320)` with $2^(-319)$ per-gate soundness.

#example-box([QuickSilver IT-MAC multiplication gate check over $FF_(17)$])[
  Work over $FF_(17)$ with verifier global secret $Delta = 11$ and verifier MAC keys $K_x = 5$, $K_y = 8$, $K_z = 2$. Suppose the prover holds private wires $x = 4$, $y = 3$, and honest product $z = x dot y = 12$. Their IT-MACs $M = K + Delta dot w mod 17$ are:
  $ M_x = 5 + 11(4) = 49 equiv 15, quad M_y = 8 + 11(3) = 41 equiv 7, quad M_z = 2 + 11(12) = 134 equiv 15. $
  The prover sends the linear coefficient $A_1 = K_x y + K_y x - K_z$ (in practice blinded by a random VOLE mask, here shown unblinded so the algebra is transparent):
  $ A_0 = K_x K_y = 5 dot 8 = 40 equiv 6, quad A_1 = 5(3) + 8(4) - 2 = 45 equiv 11. $
  *Verifier check:* compute $M_x M_y - Delta M_z = 15(7) - 11(15) = -60 equiv 8 mod 17$, and compare against $A_0 + A_1 Delta = 6 + 11(11) = 127 equiv 8 mod 17$. Both equal `8`!

  *Now suppose the prover cheats with $z^* = 13 != 12$:* then $M_z^* = 2 + 11(13) = 145 equiv 9 mod 17$, so the verifier obtains $M_x M_y - Delta M_z^* = 105 - 99 = 6 mod 17 != 8$. The discrepancy is $(x y - z^*) Delta^2 = (12 - 13) dot 11^2 = -121 equiv 15 = (6 - 8) mod 17$: without knowing the secret $Delta$, the prover cannot cancel the nonzero $Delta^2$ term except with probability $1 / abs(E)$ (`2^(-320)` in `MicroVoleith`)!
]

=== QROM security budgets and IOP lineage in DreggOS

The table below collects the concrete bit-budget thresholds derived in Section B.4 and maps each IOP primitive from this appendix to the DreggOS modules that deploy it:

#manual-table(
  (118pt, 128pt, 1fr),
  [*IOP primitive / parameter*], [*DreggOS module / profile*], [*Quantitative role in Chapters 6–11*],
  [Multilinear sumcheck (`LFKN92`)], [`sem_vm`, `EinSumcheck`, `Four-Russians`], [Reduces $2^m$ circuit, lookup, and matrix-multiply constraints to one random point evaluation (Chapters 6 & 11).],
  [Additive-subspace FFT (`LCH14`)], [`BinPcs` (`ZKU1`), `dsig-binfield`], [Folds multilinear polynomials over $FF_(2^64) subset FF_(2^320)$ using $q(X) = X^2 + c X$ with zero multiplicative roots of unity (Chapter 6).],
  [Johnson bound & WHIR (`ACFY25`)], [`Akita`, `PikkuFold`, zkML weight PCS], [Interleaves sumcheck with rate-halving proximity folds (`~38 ms` weightless zkML verification; Chapter 11).],
  [LogUp-GKR (`Hab22`, `PH23`)], [`D1b` nonlinearities & MoE Top-$K$], [Eliminates bit decompositions and committed inverse columns for `SiLU`, `RMSNorm`, and `Softmax` (Chapter 11).],
  [Twist & Shout (`ST25`)], [`rwTwistPage`, `!roShoutPage`, `PointerLinkCo`], [One-hot ROM and increment-only RAM with zero hash calls per memory op inside `sem_vm` (Chapters 2 & 6).],
  [QROM Fiat–Shamir (`CDHZ25`)], [`Qrom128` (`265`b RBR) / `Qrom148` (`285`b)], [At $Q = 2^(64)$, forces `>= 305–320`-bit challenge fields and `384–400`-bit digests (`48 B` `Digest48`, `50 B` `Digest50`) across $<= 2^(20)$ `DagPcd` nodes (Chapter 6).],
  [Silent-VOLE & QuickSilver], [`MicroVoleith` PoI & `StreamingVole`], [Half-Tree GGM IT-MACs over `GF(2^320)` (`1.88 ms` native PoI in Chapter 8; kHz physics frames in Chapter 11).],
)

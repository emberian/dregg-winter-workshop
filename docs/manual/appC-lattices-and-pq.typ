#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of lattice cryptography, Galois rings, and post-quantum protocols <app-lattices-pq>

Shor's quantum algorithm breaks RSA, Diffie–Hellman, and elliptic-curve cryptography in polynomial time. DreggOS builds all key exchange, signatures, threshold witness encryption (`DRGWIBE1`), air-gapped registration-based encryption (`DRGBLE1`), interchain PTLCs (`pq_ptlc`), and dark batch auctions (`GR(2^128, 5)`) on post-quantum lattice, Galois-ring, and symmetric-hash foundations. This appendix develops those algebraic tools from first principles, highlighting the specific ring properties that make DreggOS's constructions work.

== Cyclotomic rings: NTT splitting versus prime-cyclotomic fields <appC-cyclotomics>

Plain lattice cryptography over unstructured matrices in $ZZ_q^(n times n)$ pays $O(n^2)$ key size and $O(n^2)$ matrix-vector multiplication cost. To shrink keys and speed arithmetic by orders of magnitude, modern lattice schemes replace unstructured matrices with small modules over a *cyclotomic polynomial ring*
$ R_q = ZZ_q [X] slash (Phi_m (X)), $
where $Phi_m (X)$ is the $m$-th cyclotomic polynomial (the minimal polynomial of primitive $m$-th roots of unity over $QQ$, of degree $phi(m)$).

Not all cyclotomic rings behave alike modulo a prime $q$. DreggOS deliberately uses *two opposite factorization regimes* for different workloads:

1. *Power-of-two NTT splitting (`ML-KEM`, `ML-DSA`, `Pikku`, `Matrix-FHE`):* When $m = 2^(k+1)$, the cyclotomic polynomial is $Phi_m (X) = X^(2^k) + 1$ (for instance $X^(256) + 1$ in `ML-KEM` and `Pikku`). Choosing a prime $q equiv 1 mod 2^(k+1)$ supplies a primitive $2^(k+1)$-th root of unity $omega in FF_q$, splitting $X^(2^k) + 1$ completely into linear factors:
   $ ZZ_q [X] slash (X^(2^k) + 1) tilde.equiv product_(i=0)^(2^k - 1) FF_q. $
   Through the Number-Theoretic Transform (NTT), polynomial multiplication becomes $O(n log n)$ pointwise multiplication, and SIMD/Matrix-FHE schemes pack independent plaintext values into parallel slots. That speed carries an algebraic catch, however: a fully split ring is packed with *zero-divisors*. Any nonzero polynomial that evaluates to `0` at even one root $omega_i$ has *no multiplicative inverse* in $R_q$!
2. *Irreducible prime cyclotomics (`Ring71` in `DRGWIBE1`, `DRGBLE1`, `pq_ptlc`, `RLWE-IPFE`):* When $m = 71$ is prime, $Phi_(71)(X) = 1 + X + X^2 + ... + X^(70)$ has degree $70$. Modulo DreggOS's prime $p_(61) = 2^(61) - 2^(54) + 1 = 2,287,828,610,704,211,969$, we have $p_(61) equiv 67 mod 71$, and the multiplicative order of $67$ modulo $71$ is the full $70$ ($67$ is a primitive root mod $71$). By elementary cyclotomic theory, $Phi_(71)(X)$ is therefore *completely irreducible* over $FF_(p_(61))$, making
   $ "Ring"_(71) = ZZ_(p_(61))[X] slash (Phi_(71)(X)) tilde.equiv FF_(p_(61)^(70)) $
   a *finite field*! Every nonzero element—and in particular every nonzero short tag difference $Delta_g = G^(-1)(H("alice")) - G^(-1)(H("bob")) != 0$—has an exact multiplicative inverse (`[LS18]`). Zero-divisors do not exist. That single property powers `DRGBLE1`'s zero-loss Cuckoo roommate isolation (Chapter 9) and avoids the splitting-slot soundness traps that complicate lattice proofs over power-of-two rings.

== Module-LWE, Module-SIS, and the gadget matrix G <appC-mlwe-msis>

Two complementary worst-case lattice problems anchor post-quantum security over $R_q$:

- *Module-LWE (Learning With Errors):* Given a uniformly random public matrix $bold(A) in R_q^(n times k)$ and a short secret vector $bold(s) in R_q^k$ plus a short noise vector $bold(e) in R_q^n$ (coefficients bounded by a small integer $eta$), compute
  $ bold(b) = bold(A) bold(s) + bold(e) mod q. $
  Without $bold(e)$, recovering $bold(s)$ from $(bold(A), bold(A) bold(s))$ is trivial Gaussian elimination. Adding tiny noise $bold(e)$ makes $(bold(A), bold(b))$ computationally indistinguishable from a uniform random pair $(bold(A), bold(u))$, even against quantum computers—powering encryption and key encapsulation (`ML-KEM`, `DRGWIBE1`, `DRGBLE1`).
- *Module-SIS (Short Integer Solution):* Given a wide uniform matrix $bold(A) in R_q^(n times m)$ ($m > n$), find a *nonzero short* vector $bold(z) in R_q^m$ ($norm(bold(z)) <= beta$) such that
  $ bold(A) bold(z) = bold(0) mod q. $
  Finding *any* solution is easy by linear algebra, yet finding a *short* solution is believed exponentially hard. Module-SIS immediately gives *Ajtai hash commitments*: committing to a short vector $bold(z)$ as $bold(h) = bold(A) bold(z) mod q$ is collision-resistant, because two distinct openings $bold(A) bold(z)_1 = bold(A) bold(z)_2$ yield a nonzero short kernel vector $bold(z)_1 - bold(z)_2$ solving Module-SIS (`cuckoo_tree_binding_extracts_short_msis`, `ptlc_atomic_extract_or_msis`).

#example-box("Extracting a short SIS kernel vector from an Ajtai hash collision")[
  Take modulus $q = 97$ and public $1 times 4$ matrix $bold(A) = [7, 19, 34, 41]$. Suppose an adversary finds two distinct short vectors $bold(z)_1 = [0, 0, 1, 2]^top$ and $bold(z)_2 = [0, 1, 0, 0]^top$ hashing to the same Ajtai digest:
  - $bold(A) bold(z)_1 = 34(1) + 41(2) = 116 equiv 19 mod 97$,
  - $bold(A) bold(z)_2 = 19(1) = 19 mod 97$.
  Subtracting the two openings immediately produces $bold(w) = bold(z)_1 - bold(z)_2 = [0, -1, 1, 2]^top != bold(0)$ with tiny infinity norm $norm(bold(w))_infinity = 2$, satisfying $bold(A) bold(w) = -19 + 34 + 82 = 97 equiv 0 mod 97$. In DreggOS's Rogaway-style Lean reductions (Chapter 12), any prover who breaks tree binding or PTLC extraction outputs this explicit short kernel vector directly without postulating collision resistance as an axiom.
]

=== The gadget matrix $bold(G)$ and short radix decomposition $bold(G)^(-1)(dot)$

A recurring obstacle in lattice protocols (such as hashing a tree child $bold(y) in R_q^n$ into its parent node) is that $bold(y)$ looks uniformly random modulo $q$—its entries are *huge* (near $q$), not short! Multiplying $bold(y)$ directly by a secret or noise term blows up error norms by a factor of $q$, immediately destroying decryption correctness.

The standard fix is the *gadget matrix* $bold(G)$. Pick a small radix base $B >= 2$ and digit count $ell = ceil(log_B q)$, let $bold(g)^top = [1, B, B^2, ..., B^(ell-1)]$, and define the block-diagonal gadget matrix
$ bold(G) = bold(I)_n times.o bold(g)^top in R_q^(n times n ell). $
Its deterministic non-linear inverse $bold(G)^(-1) : R_q^n -> R^(n ell)$ expands every coefficient of $bold(u) in R_q^n$ into $ell$ base-$B$ digits (unsigned in $[0, B-1]$, or balanced signed in $[-B/2, B/2 - 1]$), satisfying two properties simultaneously:
$ bold(G) dot bold(G)^(-1)(bold(u)) = bold(u) mod q, quad "and" quad norm(bold(G)^(-1)(bold(u)))_infinity <= B. $
Thus $bold(G)^(-1)(bold(u))$ converts any large uniform ring vector $bold(u)$ into a *short* vector whose inner product with $bold(G)$ reconstructs $bold(u)$ losslessly.

#example-box([4-digit base-16 gadget decomposition over $ZZ_(65536)$])[
  Take dimension $n = 2$, modulus $q = 2^(16) = 65,536$, radix $B = 16$, and $ell = 4$ digits, so $bold(g)^top = [1, 16, 256, 4096]$ and
  $ bold(G) = mat(1, 16, 256, 4096, 0, 0, 0, 0; 0, 0, 0, 0, 1, 16, 256, 4096). $
  Consider the large 2-element vector $bold(u) = [4,660, \; 27,149]^top = ["0x1234", \; "0x6a0d"]^top$:
  - *Unsigned base-16 decomposition:* Reading nibbles from least- to most-significant gives
    $ bold(G)^(-1)(bold(u)) = [4, 3, 2, 1, \; 13, 0, 10, 6]^top, $
    with $norm(bold(G)^(-1)(bold(u)))_infinity = 13 << 65,536$. Check: $4 + 3(16) + 2(256) + 1(4096) = 4,660$, and $13 + 0(16) + 10(256) + 6(4096) = 27,149$.
  - *Balanced signed base-16 decomposition (halving max norm):* Whenever a digit $d >= 8$, subtract `16` and propagate a `+1` carry into the next digit:
    - `13` becomes `-3` with carry `+1` into slot 1 (`0 + 1 = 1`);
    - `10` becomes `-6` with carry `+1` into slot 3 (`6 + 1 = 7`).
    This gives $bold(G)^(-1)_"bal"(bold(u)) = [4, 3, 2, 1, \; -3, 1, -6, 7]^top$ with every entry in $[-8, 7]$. Check: $-3 + 1(16) - 6(256) + 7(4096) = -3 + 16 - 1,536 + 28,672 = 27,149$!
]

== Threshold LWE decryption, smudging, and well-formedness <appC-threshold-lwe>

Suppose a $(t, N)$ threshold committee (as in `DRGWIBE1`, Chapter 9) shares an LWE master secret $bold(s) in R_q^k$ via linear shares $bold(s)_i$ satisfying $sum_(i in S) lambda_i bold(s)_i = bold(s)$, and decrypts ciphertexts $(bold(u), v)$ where $bold(u) in R_q^k$ and $v approx bold(u)^top bold(s) + "Encode"(mu)$.

A naive implementation has each committee member compute and return its exact partial inner product $d_i = bold(u)^top bold(s)_i mod q$. That design collapses catastrophically after just $k$ queries (`k = 43` in `DRGWIBE1`): an attacker submits $k$ ciphertexts with linearly independent public vectors $bold(u)_1, ..., bold(u)_k$, collects the noise-free linear equations
$ bold(U) bold(s)_i = bold(d)_i mod q, $
and solves for member $i$'s entire secret share $bold(s)_i$ by Gaussian elimination! Even if each ciphertext carries legitimate LWE noise $e_"ct"$, submitting a malformed ciphertext whose $bold(u)$ has large norm—or averaging small-noise decryptions across many queries—still leaks $bold(s)_i$.

Threshold LWE decryption achieves unbounded-$Q$ security by combining two defenses:
1. *Noise smudging:* Before releasing $d_i$, seat $i$ adds a fresh independent flooding noise $e_("smudge", i)$ sampled from a range exponentially wider than the legitimate ciphertext noise ($B_"smudge" >> B_"ct"$). Because adding a wide uniform noise statistically hides the tiny ciphertext error $e_"ct"$, the sum $e_"ct" + e_("smudge", i)$ carries negligible mutual information about $bold(s)_i$, while the modulus $p_(61) approx 2^(61)$ leaves $> 40 times$ headroom so combining $t$ smudged shares still rounds cleanly to the plaintext nibble.
2. *Ciphertext well-formedness ($Pi_"wf"$):* Smudging only hides errors smaller than $B_"smudge"$. If a malicious sender supplies a wild chosen vector $bold(u)$ not generated from honest short randomness, its residual term overwhelms $B_"smudge"$. Every `DRGWIBE1` sender therefore attaches a `Phi71LnpLiteZk` proof $Pi_"wf"$ proving honest short ciphertext formation before any committee seat releases a smudged share.

#example-box([Two-query key recovery against noise-free threshold LWE over $ZZ_(97)$])[
  Suppose a threshold seat holds a secret 2-element share $bold(s) = [13, 29]^top mod 97$ and answers decryption queries $d = bold(u)^top bold(s) mod 97$ without smudging noise. An attacker sends two Sybil queries $bold(u)_1 = [1, 2]^top$ and $bold(u)_2 = [3, 5]^top$:
  - Query 1 returns $d_1 = 1(13) + 2(29) = 71 mod 97$.
  - Query 2 returns $d_2 = 3(13) + 5(29) = 184 equiv 87 mod 97$.
  Forming the $2 times 2$ matrix $bold(U) = mat(1, 2; 3, 5)$ with determinant $1(5) - 2(3) = -1 equiv 96 mod 97$ (inverse `96`), the attacker inverts $bold(U)$ directly:
  $ s_0 = (-1)(5 dot 71 - 2 dot 87) = -181 equiv 13, quad s_1 = (-1)(-3 dot 71 + 1 dot 87) = 126 equiv 29 mod 97, $
  recovering the seat's complete secret key in two queries! Adding fresh per-query smudging noise $e_"smudge"$ destroys exact linear inversion while staying small enough relative to $p_(61) approx 2^(61)$ for clean 4-bit nibble decoding in `DRGWIBE1`.
]

== Laconic encryption, Registration-Based Encryption, and ternary Cuckoo trees <appC-rbe-ble>

In ordinary public-key encryption, a sender must fetch the recipient's public key online. In Identity-Based Encryption (IBE), a sender encrypts directly to `"alice"`, yet a trusted PKG holds a master secret key capable of decrypting every user's mail. *Registration-Based Encryption (RBE / BLE, `[GHMR18]`, `[FKdP23]`)* eliminates *both* requirements: users generate their own normal-form LWE keypairs $(s_"id", p k_"id")$ and register $p k_"id"$ into a transparent public tree with a tiny root $bold(y)_"root"$. An air-gapped sender holding *only* $bold(y)_"root"$ encrypts to `"alice"` without downloading `"alice"`'s public key or any sibling keys!

How can a sender encrypt to one leaf using *only* the tree root? The trick is a *laconic linear commitment* built from the gadget matrix $bold(G)$ (@fig-appC-rbe). At each internal node with arity $k = 3$ children $(bold(y)_0, bold(y)_1, bold(y)_2)$, the tree hashes children upward linearly using public CRS matrices $(bold(A)_0, bold(A)_1, bold(A)_2)$:
$ bold(y)_"parent" = bold(A)_0 bold(G)^(-1)(bold(y)_0) + bold(A)_1 bold(G)^(-1)(bold(y)_1) + bold(A)_2 bold(G)^(-1)(bold(y)_2) mod q. $
To route a message to child slot $j^* in {0, 1, 2}$ knowing only $bold(y)_"parent"$, the sender draws fresh LWE secrets $bold(r)_0, bold(r)_1$ and emits three ciphertext blocks:
$ bold(c)_j = bold(r)_0^top bold(A)_j + bold(e)_j + cases(bold(r)_1^top bold(G) &"if" j = j^*, bold(0) &"if" j != j^*) mod q, quad d = bold(r)_0^top bold(y)_"parent" - "Encode"(mu) + e_d mod q. $
Watch the algebra cancel when the recipient holding the sibling opening $(bold(y)_0, bold(y)_1, bold(y)_2)$ computes $sum_(j=0)^2 bold(c)_j bold(G)^(-1)(bold(y)_j) - d$:
$ sum_(j=0)^2 bold(r)_0^top bold(A)_j bold(G)^(-1)(bold(y)_j) - bold(r)_0^top bold(y)_"parent" + bold(r)_1^top bold(G) bold(G)^(-1)(bold(y)_(j^*)) + "Encode"(mu) + "noise" = bold(r)_1^top bold(y)_(j^*) + "Encode"(mu) + "noise"! $
The unknown $bold(r)_0^top bold(y)_"parent"$ term vanishes identically, leaving a fresh LWE encryption addressed to child $bold(y)_(j^*)$! Repeating this peeling step down $D$ tree levels reaches Alice's leaf key $bold(y)_"leaf" = bold(b) s_"alice" + e_"pk"$, which Alice peels in one final step using $s_"alice"$.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root node
    rect((4.2, 4.75), (11.6, 5.55), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.9, 5.30), text(size: 8.0pt, weight: "bold", fill: rgb("#163857"))[Directory Root $y_"root" = 83 mod 97$])
    content((7.9, 4.95), text(size: 6.9pt, fill: luma(60))[$y_"root" = bold(a)_0 G^(-1)(y_0) + bold(a)_1 G^(-1)(y_1) + bold(a)_2 G^(-1)(y_2)$])

    // Sender callout on left
    rect((0.0, 4.45), (3.6, 5.65), radius: 0.10, fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#7a4b1e"))
    content((1.8, 5.35), text(size: 7.4pt, weight: "bold", fill: rgb("#5c3612"))[Air-Gapped Sender])
    content((1.8, 4.82), align(center, text(size: 6.8pt)[Knows ONLY $y_"root" = 83$\ Injects $+ r_1 bold(g)$ in slot 1]))
    line((3.6, 5.15), (4.2, 5.15), stroke: 0.8pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))

    // Three children
    let kids = (
      (2.4, "Slot 0 (Bob)", [$y_0 = 42$\ $G^(-1) = [2, 4]$\ $bold(c)_0 = [15, 56]$], rgb("#f1f5f9"), luma(90)),
      (7.9, "Slot 1 (Alice — Target)", [$y_1 = 15 dot 2 + 1 = 31$\ $G^(-1) = [1, 3]$\ $bold(c)_1 = 5 bold(a)_1 + bold(3 g) + bold(e)_1$], rgb("#f3faf4"), rgb("#2f6b3c")),
      (13.4, "Slot 2 (Carol)", [$y_2 = 28$\ $G^(-1) = [8, 2]$\ $bold(c)_2 = [26, 65]$], rgb("#f1f5f9"), luma(90)),
    )
    for k in kids {
      let cx = k.at(0)
      line((7.9, 4.75), (cx, 3.60), stroke: 0.85pt + k.at(4), mark: (end: ">", fill: k.at(4)))
      rect((cx - 2.35, 1.80), (cx + 2.35, 3.60), radius: 0.12, fill: k.at(3), stroke: 0.8pt + k.at(4))
      content((cx, 3.30), text(size: 7.5pt, weight: "bold", fill: k.at(4))[#k.at(1)])
      line((cx - 2.1, 3.05), (cx + 2.1, 3.05), stroke: 0.35pt + luma(185))
      content((cx, 2.40), box(width: 4.4cm, align(center, {
        set par(justify: false, leading: 0.42em)
        set text(size: 6.9pt)
        k.at(2)
      })))
    }

    // Bottom peel box
    rect((1.0, 0.25), (14.8, 1.35), radius: 0.10, fill: rgb("#eef4fa"), stroke: 0.75pt + rgb("#1f4e78"))
    content((7.9, 0.98), text(size: 7.5pt, weight: "bold", fill: rgb("#163857"))[Alice's Two-Step Peel (knows sibling vector $(42, 31, 28)$ and secret $s_"alice" = 2$)])
    content((7.9, 0.55), text(size: 7.0pt)[
      Step 1: $sum bold(c)_j G^(-1)(y_j) - d_"root" equiv 54 = r_1 y_1 + 48 mu + "err"$ #h(1.2em) $->$ #h(1.2em) Step 2: $54 - c_"leaf" s_"alice" equiv 63 approx 48 => mu = 1$
    ])
    line((7.9, 1.80), (7.9, 1.35), stroke: 0.9pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
  }),
  caption: [Three-slot ternary Registration-Based Encryption toy over $ZZ_(97)$. The sender encrypts to Alice's slot knowing only $y_"root" = 83$; during peeling, $r_0 y_"root"$ cancels identically, leaving an LWE mask only Alice's secret $s_"alice"$ can remove.],
) <fig-appC-rbe>

#example-box([Complete 3-slot ternary RBE encryption and decryption over $ZZ_(97)$])[
  Set modulus $q = 97$, base $B = 10$ ($bold(g) = [1, 10]$, $G^(-1)(x) = [x mod 10, floor(x / 10)]$), public CRS vectors $bold(a)_0 = [3, 11]$, $bold(a)_1 = [7, 19]$, $bold(a)_2 = [5, 13]$, and $b = 15$. Three users occupy the slots: Bob ($y_0 = 42$), Alice ($y_1 = 15 dot 2 + 1 = 31$ with secret $s_"alice" = 2$, $e_"pk" = 1$), and Carol ($y_2 = 28$).
  1. *Public root:* $G^(-1)(y_0) = [2, 4]$, $G^(-1)(y_1) = [1, 3]$, $G^(-1)(y_2) = [8, 2]$, so
     $ y_"root" = (3 dot 2 + 11 dot 4) + (7 dot 1 + 19 dot 3) + (5 dot 8 + 13 dot 2) = 50 + 64 + 66 = 180 equiv 83 mod 97. $
  2. *Air-gapped encryption of bit $mu = 1$ to slot 1:* Knowing *only* $y_"root" = 83$, the sender picks $r_0 = 5$, $r_1 = 3$, small noises $bold(e)_0 = [0, 1]$, $bold(e)_1 = [-1, 0]$, $bold(e)_2 = [1, 0]$, $e_d = 1$, $e_b = -1$, and computes (mod `97`, with $floor(97/2) = 48$):
     - $bold(c)_0 = 5[3, 11] + [0, 1] = [15, 56]$,
     - $bold(c)_1 = 5[7, 19] + 3[1, 10] + [-1, 0] = [37, 125] equiv [37, 28]$,
     - $bold(c)_2 = 5[5, 13] + [1, 0] = [26, 65]$,
     - $d_"root" = 5 dot 83 - 1 dot 48 + 1 = 368 equiv 77$, and $c_"leaf" = 3 dot 15 - 1 = 44$.
  3. *Alice decrypts:*
     - *Peel root:* $(15 dot 2 + 56 dot 4) + (37 dot 1 + 28 dot 3) + (26 dot 8 + 65 dot 2) - 77 = 254 + 121 + 338 - 77 = 636 equiv 54 mod 97$. Notice $r_1 y_1 + 48 mu = 93 + 48 = 141 equiv 44$, so `54` equals $r_1 y_1 + 48 mu$ plus just `10` units of noise!
     - *Peel leaf:* $54 - c_"leaf" s_"alice" = 54 - 44 dot 2 = -34 equiv 63 mod 97$. Because `63` sits within distance $15 < 24$ of `48` (and far from `0`), Alice rounds cleanly to $mu = 1$!
  Notice why Bob (slot 0) cannot read Alice's bit even though Bob knows the same public leaves $(42, 31, 28)$: Bob can compute `peel = 54`, yet without $s_"alice" = 2$, Bob cannot strip the LWE pad $r_1 y_1$.
]

=== Why arity $k = 3$ and 3-choice Cuckoo hashing minimize cost

To index $N$ users in a $k$-ary RBE tree of depth $D = log_k N$, the sender encrypts $k$ sibling blocks at each of the $D$ levels, so total ciphertext size is proportional to
$ k dot log_k N = (k / ln k) dot ln N. $
Differentiating $f(k) = k / ln k$ reveals a unique global minimum at $k = e approx 2.718$. Among integers, *$k = 3$ beats every other arity*: $3 / ln 3 approx 2.7307$ improves on binary trees ($2 / ln 2 approx 2.8854$) and crushes 256-ary Verkle trees ($256 / ln 256 approx 46.17$, a `16.85x` blowup!). Equally important, indexing users directly by a 256-bit identity hash trie would require depth $D approx 162$ ternary levels; placing users into a *3-choice Cuckoo hash table* compresses `531,441` identities into just $D = 12$ ternary levels ($3^(12) = 531,441$, $> 90\%$ load factor), with `Ring71` field-unit isolation preventing any corrupted roommate occupying an alternate Cuckoo slot from decrypting Alice's payload (Chapter 9).

== Adaptor signatures, PTLCs, and why Evasive-LWE constructions collapsed <appC-adaptors-ptlc>

An *adaptor signature* (or *Point Time-Locked Contract*, PTLC) ties the validity of a signature or payment lock on Chain B to a hidden secret witness $y$: once the receiver claims funds on Chain B by revealing $y$, the upstream router automatically extracts its own secret to claim on Chain A—achieving atomic multi-hop routing without repeating a linkable hash across chains (Chapter 10).

Between 2022 and 2026, several research proposals attempted to build post-quantum witness encryption, functional encryption, and lattice adaptors on *Evasive-LWE*—a strong non-falsifiable assumption asserting that certain public auxiliary trapdoor samples leak nothing beyond what a simulator can explain. Subsequent cryptanalytic attacks dismantled multiple Evasive-LWE constructions by exploiting concrete algebraic correlations between the auxiliary trapdoors and public matrices.

DreggOS avoids Evasive-LWE and all non-falsifiable lattice assumptions entirely. Both `RLWE-IPFE` and `pq_ptlc` rest solely on plain normal-form Module-LWE and Module-SIS over `Ring71`, telescoping per-hop secrets cleanly via $s_k = s_(k+1) xor delta_k$ (or $y_i = y_(i+1) + delta_i$ in `RLWE-IPFE` functional release) while redrawing per-hop magnitudes and tail noise independently so witness norms never grow with hop count ($norm(y_k)_infinity <= 2^(17)$ for every $H in NN$).

== Galois rings $"GR"(2^(128), 5)$, Hensel lifting, and post-quantum standards <appC-galois-rings>

Standard Shamir secret sharing over a prime field $FF_p$ evaluates a degree-$(t-1)$ polynomial $P(X)$ at distinct points $x_1, ..., x_t$ and recovers $P(0)$ by Lagrange interpolation:
$ P(0) = sum_(i=1)^t P(x_i) product_(j != i) (-x_j) / (x_i - x_j). $
Look closely at the denominator: Lagrange interpolation requires every pairwise difference $(x_i - x_j)$ to have a multiplicative inverse! When secret-sharing 128-bit financial quantities directly modulo $2^(128)$ (for DreggOS's Dark CoW batch clearing in Chapter 8), ordinary Shamir sharing fails immediately because half of all integers are even zero-divisors.

#example-box([Why Shamir fails mod $2^(128)$ and how $"GR"(2^(128), 5)$ + Hensel lifting fixes it])[
  *1. Failure in $ZZ_(2^(128))$:* Suppose two parties hold shares at $x_1 = 1$ and $x_2 = 3$. Lagrange interpolation needs $(x_2 - x_1)^(-1) = 2^(-1) mod 2^(128)$. No such inverse exists: for any integer $u$, $2 u$ is even and can never be $equiv 1 mod 2^(128)$ (equivalently, $2$ is a zero-divisor since $2 dot 2^(127) equiv 0 mod 2^(128)$). Even choosing ${1, 2, 3}$ forces at least two points to share the same parity by the pigeonhole principle, so Shamir sharing breaks past $N = 2$ parties over $ZZ_(2^(128))$!

  *2. Fix via the Galois ring $"GR"(2^(128), 5) = ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$:* Because $Y^5 + Y^2 + 1$ is irreducible over $FF_2$, reducing any element of $"GR"(2^(128), 5)$ modulo `2` maps it into the 32-element finite field $FF_(2^5)$. Pick the `31` nonzero polynomials with binary coefficients ${0, 1}$ (representing $1, Y, 1+Y, ..., 1+Y+Y^2+Y^3+Y^4$). Any two distinct points $x_i != x_j$ have a *nonzero* difference modulo `2`—making $(x_i - x_j)$ invertible in $FF_(2^5)$, and therefore invertible in $"GR"(2^(128), 5)$!

  *3. 7-step quadratic Hensel lifting:* Once we find the tiny 5-bit inverse $u_0$ satisfying $a u_0 equiv 1 mod 2$, each Newton step $u_(k+1) = u_k (2 - a u_k) mod 2^(2^(k+1))$ *doubles* the number of exact binary bits (`1 -> 2 -> 4 -> 8 -> 16 -> 32 -> 64 -> 128` bits in just 7 steps, @fig-appC-hensel)! For $a = 1 + Y + Y^2$ (coefficient vector `[1, 1, 1, 0, 0]`):
  - Mod `2`: $u_0 = Y^2 + Y^3$ (`[0, 0, 1, 1, 0]`), since $a u_0 = Y^2 + Y^3 + Y^3 + Y^4 + Y^4 + Y^5 equiv Y^2 + (Y^2 + 1) equiv 1 mod 2$.
  - Step 1 (mod `4`): $u_1 = [2, 0, 3, 3, 2]$ ($a u_1 equiv 1 mod 4$).
  - Step 2 (mod `16`): $u_2 = [6, 4, 11, 11, 10]$ ($a u_2 equiv 1 mod 16$).
  - Step 3 (mod `256`): $u_3 = [86, 84, 171, 171, 170]$ ($a u_3 equiv 1 mod 256$).
  Four more steps reach the exact 128-bit inverse in $"GR"(2^(128), 5)$, giving exact Shamir reconstruction for up to 31 custodians!
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    content((7.9, 2.35), text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[Seven-Step Hensel-Newton Lifting Ladder in $"GR"(2^(128), 5)$ ($u_(k+1) = u_k (2 - a u_k)$)])
    let bits = ("1b", "2b", "4b", "8b", "16b", "32b", "64b", "128b")
    let mods = ($2^1$, $2^2$, $2^4$, $2^8$, $2^(16)$, $2^(32)$, $2^(64)$, $2^(128)$)
    for i in range(8) {
      let x0 = i * 2.02
      let col = if i == 0 { rgb("#fdf8f2") } else if i == 7 { rgb("#f3faf4") } else { rgb("#eaf0f6") }
      let strk = if i == 0 { rgb("#7a4b1e") } else if i == 7 { rgb("#2f6b3c") } else { rgb("#1f4e78") }
      rect((x0, 0.75), (x0 + 1.55, 1.85), radius: 0.10, fill: col, stroke: 0.75pt + strk)
      content((x0 + 0.775, 1.52), text(size: 7.4pt, weight: "bold", fill: strk)[#bits.at(i)])
      content((x0 + 0.775, 1.05), text(size: 6.9pt, fill: luma(55))[mod #mods.at(i)])
      if i < 7 {
        line((x0 + 1.55, 1.30), (x0 + 2.02, 1.30), stroke: 0.75pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78"), scale: 0.7))
      }
    }
    content((7.9, 0.30), text(size: 7.1pt, style: "italic", fill: luma(65))[
      Mod-2 inverse in $FF_(2^5)$ lifts quadratically to full 128-bit precision in 7 ring multiplications
    ])
  }),
  caption: [Quadratic precision doubling of Hensel-Newton lifting in $"GR"(2^(128), 5)$. Starting from a 1-bit inverse in $FF_(2^5)$, seven steps reach an exact 128-bit inverse for all 31 pairwise-invertible Shamir points.],
) <fig-appC-hensel>

=== Deployed post-quantum standards and 1-RTT Garbled-RAM `pqtlsn`

Alongside its custom `Ring71` and `GR(2^128, 5)` constructions, DreggOS deploys standardized post-quantum primitives wherever a NIST standard already fits the job:

#manual-table(
  (98pt, 114pt, 1fr),
  [*Primitive*], [*Hardness basis*], [*Role inside DreggOS*],
  [FIPS 203 `ML-KEM` (`[FIPS203]`)], [Module-LWE over $ZZ_(3329)[X] slash (X^(256)+1)$], [`ML-KEM-1024` (NIST Cat-5) stealth keys in `Cipherclerk`, `DRGDISC2`, `DRGRABE1`, and `DRGWIBE1` share blinding; hybrid `ML-KEM-768 + Decaf448` in `dregg-onion` and `X25519MLKEM768` in `pqtlsn`.],
  [FIPS 204 `ML-DSA` (`[FIPS204]`)], [Module-LWE / SIS over $ZZ_(8380417)[X] slash (X^(256)+1)$], [`ML-DSA-44` outbound `BeltLatch` anti-equivocation chains in `Lair`s (Chapter 2) and peer cohort checkpoints.],
  [FIPS 205 (`[FIPS205]`) & `Jorts`], [Pure symmetric hash (`TurboSHAKE256`)], [Stateless (`SLH-DSA`) and low-latency stateful hash-based (`Jorts`) post-quantum signatures with zero lattice assumptions.],
  [1-RTT `pqtlsn` (`X25519MLKEM768`)], [Hybrid PQ TLS 1.3 + Garbled-RAM / MPC-TLS], [Proves HTTPS server responses (`github:handle`, ATProto PDS, DNS, fiat rails, and `Public Operatorless Agent` `IoJournal` calls) in 1 round trip without server cooperation, exporting `48 B` `DRGLINK/BUS/v1` facts into `sem_vm`.],
)

=== Summary of DreggOS lattice and Galois-ring instantiations

#manual-table(
  (112pt, 128pt, 1fr),
  [*Algebraic construction*], [*Concrete parameters*], [*Deployed protocol and security margin*],
  [Irreducible `Ring71` field], [$ZZ_(p_(61))[X] slash Phi_(71)(X) tilde.equiv FF_(p_(61)^(70))$], [Zero zero-divisors; powers `DRGWIBE1`, `DRGBLE1` roommate isolation, `pq_ptlc`, and `RLWE-IPFE` (Chapters 6, 9, 10).],
  [Smudged threshold LWE + $Pi_"wf"$], [`k = 43, eta = 4, beta = 500` (`132.5b`)], [`DRGWIBE1` unbounded-$Q$ witness-KEM (`> 40x` nibble margin, `64 B` zero-NIZK seat slashing; Chapter 9).],
  [3-choice ternary Cuckoo BLE], [Depth `12`, $3^(12) = 531,441$ slots], [`DRGBLE1` air-gapped RBE (`3.12 ms` decrypt, `96 B` L1 anchor + `6,062 B` `PikkuFold`; Chapter 9).],
  [Constant-norm `Ring71` PTLC], [$norm(y_k)_infinity <= 2^(17)$, `BKZ` $beta = 548..770$], [Unbounded-hop interchain swaps with `0` TV linkability and `0` norm growth across hops (Chapter 10).],
  [Galois ring $"GR"(2^(128), 5)$], [$ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$, `31` pts], [7-step Hensel-lifted Shamir clearing for Dark CoW batch auctions over 128-bit amounts (Chapter 8).],
)

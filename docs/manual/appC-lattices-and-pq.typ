#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of lattice cryptography, Galois rings, and post-quantum protocols <app-lattices-pq>

Subtracting two openings of a commitment can reveal a short vector in the kernel of a public matrix. Two different tables of account changes that give the same bank accumulator can also yield a short relation. How much of the first argument carries over to the second? The answer depends on the modulus, the allowed coefficients and the way the public columns are chosen. Those same details determine when a tag can isolate a recipient and when a committee can interpolate its shares.

== Cyclotomic rings: NTT splitting versus prime-cyclotomic fields <appC-cyclotomics>

Storing every entry of a public matrix in $ZZ_q^(n times n)$ takes $n^2$ field elements for prime $q$. Direct matrix-vector multiplication takes $O(n^2)$ operations. Many lattice schemes instead use small modules over a *cyclotomic polynomial ring*
$ R_q = ZZ_q [X] slash (Phi_m (X)), $
where $Phi_m (X)$ is the $m$-th cyclotomic polynomial (the minimal polynomial of primitive $m$-th roots of unity over $QQ$, of degree $phi(m)$).

The factorization of $Phi_m$ modulo $q$ determines which products and inverses are available.

1. *Power-of-two transforms.* For $m=2^(k+1)$, $Phi_m(X)=X^(2^k)+1$. When the prime $q equiv 1 mod 2^(k+1)$, evaluating at the odd powers of a primitive $2^(k+1)$-th root gives
   $ ZZ_q [X] slash (X^(2^k) + 1) tilde.equiv product_(i=0)^(2^k - 1) FF_q. $
   A number-theoretic transform (NTT) computes these evaluations in $O(n log n)$ operations for $n=2^k$. Multiplication in the transformed representation takes $n$ field products. An element with a zero in any slot has no inverse. At $n=256$, the ML-DSA modulus $8380417$ admits this full split. The ML-KEM modulus $3329$ has $3328=13 dot 256$, so the transform stops at 128 quadratic factors.
2. *Irreducible prime cyclotomics (`Ring71` in `SecGatedRelease`, `DRGBLE1`, `pq_ptlc`, `RLWE-IPFE`):* When $m = 71$ is prime, $Phi_(71)(X) = 1 + X + X^2 + ... + X^(70)$ has degree $70$. Modulo DreggOS's prime $p_(61) = 2^(61) - 2^(54) + 1 = 2,287,828,610,704,211,969$, we have $p_(61) equiv 67 mod 71$, and the multiplicative order of $67$ modulo $71$ is the full $70$ ($67$ is a primitive root mod $71$). By elementary cyclotomic theory, $Phi_(71)(X)$ is therefore *completely irreducible* over $FF_(p_(61))$, making
   $ "Ring"_(71) = ZZ_(p_(61))[X] slash (Phi_(71)(X)) tilde.equiv FF_(p_(61)^(70)) $
   a *finite field*. Every nonzero element has an inverse. For the roommate argument of Chapter 9, one first needs a nonzero coordinate in the difference of the gadget decompositions of two distinct tags. Exact reconstruction proves this by contradiction. If every coordinate agreed, multiplying by the gadget would recover equal tags. The field property then supplies an inverse for a nonzero ring element. The Lean roommate argument works with integer matrices modulo $q$ and assumes a prime modulus for the scalar inverse.

== Module-LWE, Module-SIS, and the gadget matrix G <appC-mlwe-msis>

These are two distributional problems. The choices of dimensions, modulus, secret and error distributions, and norm bound are part of each instance.

- *Module-LWE (Learning With Errors).* Sample a uniform public matrix $bold(A) in R_q^(n times k)$, a secret $bold(s)$ and an error $bold(e)$. Form $bold(b) = bold(A) bold(s) + bold(e) mod q$. The decision problem asks whether a sample $(bold(A),bold(b))$ can be distinguished from $(bold(A),bold(u))$ with independent uniform $bold(u)$. The search problem asks for $bold(s)$.
- *Module-SIS (Short Integer Solution).* Given a wide uniform matrix $bold(A)$, find a nonzero vector of integer polynomials $bold(z)$ with coefficient norm bounded by $beta$ and $bold(A) bold(z) = bold(0) mod q$. The bound matters. If it allows a coordinate equal to $q$, that coordinate and zeros elsewhere give a trivial solution.

An Ajtai hash maps $bold(z)$ to $bold(A) bold(z) mod q$. If two distinct integer openings with infinity norm at most $B$ have the same hash, subtracting them over the integers gives a nonzero kernel vector of infinity norm at most $2B$. Binding needs hardness at the *difference* bound. Hiding requires its own argument. For instance, a deterministic hash of a single bit can be evaluated at both inputs.

#example-box("Extracting a short SIS kernel vector from an Ajtai hash collision")[
  Take modulus $q = 97$ and public $1 times 4$ matrix $bold(A) = [7, 19, 34, 41]$. Suppose an adversary finds two distinct short vectors $bold(z)_1 = [0, 0, 1, 2]^top$ and $bold(z)_2 = [0, 1, 0, 0]^top$ hashing to the same Ajtai digest:
  - $bold(A) bold(z)_1 = 34(1) + 41(2) = 116 equiv 19 mod 97$,
  - $bold(A) bold(z)_2 = 19(1) = 19 mod 97$.
  Subtracting the two openings immediately produces $bold(w) = bold(z)_1 - bold(z)_2 = [0, -1, 1, 2]^top != bold(0)$ with tiny infinity norm $norm(bold(w))_infinity = 2$, satisfying $bold(A) bold(w) = -19 + 34 + 82 = 97 equiv 0 mod 97$. The signed representative matters. Encoding the second coordinate as `96` preserves the congruence and obscures the shortness bound.
]

=== A bank transition as a signed sum <appC-bank-difference>

The bank replay in #link(<ch-foreign>)[Chapter 20] opens a frozen bank through the sum of all net account changes. Think of a matrix with one column $L(x)$ for every possible live account image $x$, including its address. Each column is a BLAKE3 expansion into 1,024 little-endian 16-bit words. No one stores that matrix. A verifier computes only the columns named by the proposed changes. A zero balance means absence and contributes no column.

Let $P$ contain the new live images and $N$ the old ones. In a canonical table a key occurs at most once and each row actually changes. Thus an image occurs at most once per side and never on both sides. Its coefficient $d(x) = bold(1)_(x in P) - bold(1)_(x in N)$ is $-1$, $0$ or $1$. For submitted and actual tables giving equal children from the same parent, subtraction gives
$ c(x) = d_"submitted"(x) - d_"actual"(x), quad sum_x c(x) L(x) equiv 0 mod 2^16. $
If a submitted postimage is missing from the actual postimages, its coefficient in $c$ is either $1$ or $2$. This witnesses nonzero support. With $m$ submitted and $n$ actual changes, at most $2m + 2n$ columns occur. A cap on submitted rows bounds only the first summand.

#example-box("Why dividing out a common factor loses a bit")[
  In one toy coordinate set $L(a)=5$ and $L(b)=32773$ for two images of a single key. Replacing $a$ by $b$ adds $32768$. Reversing the change adds $-32768$. Both updates lead to the same residue modulo $65536$, although the reported postimages differ.

  Subtracting the updates gives $2 L(b) - 2 L(a)=65536$. Dividing by two gives a zero relation modulo $32768$ only. A security argument that silently cancels the two at the original modulus would miss this case. The values here illustrate the algebra of one coordinate. A real relation must hold in all 1,024.
]

In `panzk/lean/Solana/Difference.lean`, `false_positive` proves this implication for canonical image lists and a given column function. Each budget bounds the live images on each side separately. The public columns here come from hashing encodings that participants can influence. Binding requires hardness of finding a bounded signed second preimage in that setting. The uniform-matrix assumption above supplies no such estimate. Even under binding, the positive observation concerns a changed live image at freeze. A write followed by its undo can leave the sum unchanged.

=== The gadget matrix $bold(G)$ and short radix decomposition $bold(G)^(-1)(dot)$

A tree child $bold(y) in R_q^n$ can have coefficients with representatives of size comparable to $q$. Multiplying directly by those coefficients can take a small error outside the decoding interval. To hash a child into its parent we want a short representation that still determines the child.

The standard fix is the *gadget matrix* $bold(G)$. Pick a small radix base $B >= 2$ and digit count $ell = ceil(log_B q)$, let $bold(g)^top = [1, B, B^2, ..., B^(ell-1)]$, and define the block-diagonal gadget matrix
$ bold(G) = bold(I)_n times.o bold(g)^top in R_q^(n times n ell). $
Write $bold(G)^(-1)$ for a chosen decomposition, a right inverse modulo $q$. Expanding each coefficient of $bold(u) in R_q^n$ in $ell$ unsigned base-$B$ digits in $[0,B-1]$ gives two properties
$ bold(G) dot bold(G)^(-1)(bold(u)) = bold(u) mod q, quad "and" quad norm(bold(G)^(-1)(bold(u)))_infinity <= B. $
Thus multiplying the short vector by $bold(G)$ recovers $bold(u)$. For even $B$ we can also use balanced digits in $[-B/2, B/2 - 1]$. Choose a representative that fits the digit range or allow another digit for a carry.

#example-box([4-digit base-16 gadget decomposition over $ZZ_(65536)$])[
  Take dimension $n = 2$, modulus $q = 2^(16) = 65,536$, radix $B = 16$, and $ell = 4$ digits, so $bold(g)^top = [1, 16, 256, 4096]$ and
  $ bold(G) = mat(1, 16, 256, 4096, 0, 0, 0, 0; 0, 0, 0, 0, 1, 16, 256, 4096). $
  Consider the large 2-element vector $bold(u) = [4,660, \; 27,149]^top = ["0x1234", \; "0x6a0d"]^top$:
  - *Unsigned base-16 decomposition:* Reading nibbles from least- to most-significant gives
    $ bold(G)^(-1)(bold(u)) = [4, 3, 2, 1, \; 13, 0, 10, 6]^top, $
    with $norm(bold(G)^(-1)(bold(u)))_infinity = 13 << 65,536$. Check: $4 + 3(16) + 2(256) + 1(4096) = 4,660$, and $13 + 0(16) + 10(256) + 6(4096) = 27,149$.
  - *Balanced signed base-16 decomposition (norm at most 8):* Whenever a digit $d >= 8$, subtract `16` and propagate a `+1` carry into the next digit:
    - `13` becomes `-3` with carry `+1` into slot 1 (`0 + 1 = 1`);
    - `10` becomes `-6` with carry `+1` into slot 3 (`6 + 1 = 7`).
    This gives $bold(G)^(-1)_"bal"(bold(u)) = [4, 3, 2, 1, \; -3, 1, -6, 7]^top$ with every entry in $[-8, 7]$. Check: $-3 + 1(16) - 6(256) + 7(4096) = -3 + 16 - 1,536 + 28,672 = 27,149$. The largest absolute digit here is 7.
]

== Threshold LWE decryption, smudging, and well-formedness <appC-threshold-lwe>

Suppose a $(t, N)$ threshold committee shares an LWE master secret $bold(s) in R_q^k$ via linear shares $bold(s)_i$ satisfying $sum_(i in S) lambda_i bold(s)_i = bold(s)$, and decrypts ciphertexts $(bold(u), v)$ where $bold(u) in R_q^k$ and $v approx bold(u)^top bold(s) + "Encode"(mu)$.

A naive implementation has each committee member compute and return its exact partial inner product $d_i = bold(u)^top bold(s)_i mod q$. In this simplified field model an observer with $k$ linearly independent public vectors $bold(u)_1, ..., bold(u)_k$ obtains the noise-free linear equations
$ bold(U) bold(s)_i = bold(d)_i mod q, $
and solves for member $i$'s share by Gaussian elimination. The example assumes access to exact answers on a full-rank set of inputs.

Two checks address different parts of the problem in a threshold protocol that answers with partial decryptions. The committees of Chapter 9 work differently. `SecGatedRelease` makes a condition's decryption key public. A gate slot releases committed seeds to the claimant.
1. *Noise smudging.* The seat adds fresh noise to a partial decryption of a particular ciphertext. For a uniform integer mask on $[-B,B]$, translating by $d$ changes the distribution by total variation $min(1,abs(d)/(2B+1))$, obtained by counting the nonoverlapping end of the interval. A small one-sample distance can accumulate under repeated observations. A query bound needs a separate analysis of the whole transcript.
2. *Ciphertext well-formedness.* The size of the error being hidden must itself be bounded. A proof of short ciphertext formation constrains that error before the committee releases shares. For correctness the combined error, including the masks and interpolation factors, must fit inside the decoding interval.

#example-box([Checking exact partial products over $ZZ_(97)$])[
  Take the example share $bold(s)_i = [13, 29]^top mod 97$ and two public vectors $bold(u)_1 = [1, 2]^top$ and $bold(u)_2 = [3, 5]^top$. With no noise, the two products are
  - $d_1 = 1(13) + 2(29) = 71 mod 97$.
  - $d_2 = 3(13) + 5(29) = 184 equiv 87 mod 97$.
  The matrix $bold(U) = mat(1, 2; 3, 5)$ has determinant $1(5) - 2(3) = -1 equiv 96 mod 97$, a unit. The two products therefore determine the share held by this seat.

  With smudging, the decoding check must cover the weighted sum of the errors. A large ciphertext modulus alone gives no such guarantee. Privacy also depends on where the noise enters the reconstruction. The workshop withdrew its earlier partial-decryption scheme `DRGWIBE1` for this reason (`1d91db532c`).
]

== Laconic encryption, Registration-Based Encryption, and ternary Cuckoo trees <appC-rbe-ble>

In ordinary public-key encryption, the sender needs an authenticated copy of the recipient's public key. Identity-based encryption lets a sender address a name directly, with a trusted authority issuing the corresponding secret key. In *registration-based encryption* (`[GHMR18]`, `[FKdP23]`), recipients generate their own keys and register the public halves in a directory. A sender with public parameters, an authenticated directory root and a target identity can prepare a ciphertext offline.

Consider an exact, single-level example with three children in @fig-appC-rbe. A gadget decomposition lets the directory hash them linearly using public matrices $bold(A)_0, bold(A)_1, bold(A)_2$.
$ bold(y)_"parent" = bold(A)_0 bold(G)^(-1)(bold(y)_0) + bold(A)_1 bold(G)^(-1)(bold(y)_1) + bold(A)_2 bold(G)^(-1)(bold(y)_2) mod q. $
To route a message to child slot $j^* in {0, 1, 2}$ using $bold(y)_"parent"$, the sender draws fresh LWE secrets $bold(r)_0, bold(r)_1$ and emits three ciphertext blocks:
$ bold(c)_j = bold(r)_0^top bold(A)_j + bold(e)_j + cases(bold(r)_1^top bold(G) &"if" j = j^*, bold(0) &"if" j != j^*) mod q, quad d = bold(r)_0^top bold(y)_"parent" - "Encode"(mu) + e_d mod q. $
Watch the algebra cancel when the recipient holding the sibling opening $(bold(y)_0, bold(y)_1, bold(y)_2)$ computes $sum_(j=0)^2 bold(c)_j bold(G)^(-1)(bold(y)_j) - d$:
$ sum_(j=0)^2 bold(r)_0^top bold(A)_j bold(G)^(-1)(bold(y)_j) - bold(r)_0^top bold(y)_"parent" + bold(r)_1^top bold(G) bold(G)^(-1)(bold(y)_(j^*)) + "Encode"(mu) + "noise" = bold(r)_1^top bold(y)_(j^*) + "Encode"(mu) + "noise"! $
The root term cancels. The child term, the encoded message and the accumulated noise remain. In this toy the leaf is $bold(y)_"leaf" = bold(b) s_"alice" + bold(e)_"pk"$. Alice needs a final ciphertext component for $bold(b)$ as well as her secret to remove the last mask.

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
    content((1.8, 4.82), align(center, text(size: 6.8pt)[Uses $y_"root" = 83$\ Injects $+ r_1 bold(g)$ in slot 1]))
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
  caption: [Three-slot ternary Registration-Based Encryption toy over $ZZ_(97)$. When Alice uses the sibling vector, the root term cancels and the remaining mask depends on the target slot.],
) <fig-appC-rbe>

#example-box([Complete 3-slot ternary RBE encryption and decryption over $ZZ_(97)$])[
  Set modulus $q = 97$, base $B = 10$ ($bold(g) = [1, 10]$, $G^(-1)(x) = [x mod 10, floor(x / 10)]$), public CRS vectors $bold(a)_0 = [3, 11]$, $bold(a)_1 = [7, 19]$, $bold(a)_2 = [5, 13]$, and $b = 15$. Three users occupy the slots: Bob ($y_0 = 42$), Alice ($y_1 = 15 dot 2 + 1 = 31$ with secret $s_"alice" = 2$, $e_"pk" = 1$), and Carol ($y_2 = 28$).
  1. *Public root:* $G^(-1)(y_0) = [2, 4]$, $G^(-1)(y_1) = [1, 3]$, $G^(-1)(y_2) = [8, 2]$, so
     $ y_"root" = (3 dot 2 + 11 dot 4) + (7 dot 1 + 19 dot 3) + (5 dot 8 + 13 dot 2) = 50 + 64 + 66 = 180 equiv 83 mod 97. $
  2. *Air-gapped encryption of bit $mu = 1$ to slot 1:* Using $y_"root" = 83$ and the public parameters, the sender picks $r_0 = 5$, $r_1 = 3$, small noises $bold(e)_0 = [0, 1]$, $bold(e)_1 = [-1, 0]$, $bold(e)_2 = [1, 0]$, $e_d = 1$, $e_b = -1$, and computes (mod `97`, with $floor(97/2) = 48$):
     - $bold(c)_0 = 5[3, 11] + [0, 1] = [15, 56]$,
     - $bold(c)_1 = 5[7, 19] + 3[1, 10] + [-1, 0] = [37, 125] equiv [37, 28]$,
     - $bold(c)_2 = 5[5, 13] + [1, 0] = [26, 65]$,
     - $d_"root" = 5 dot 83 - 1 dot 48 + 1 = 368 equiv 77$, and $c_"leaf" = 3 dot 15 - 1 = 44$.
  3. *Alice decrypts:*
     - *Peel root:* $(15 dot 2 + 56 dot 4) + (37 dot 1 + 28 dot 3) + (26 dot 8 + 65 dot 2) - 77 = 254 + 121 + 338 - 77 = 636 equiv 54 mod 97$. Notice $r_1 y_1 + 48 mu = 93 + 48 = 141 equiv 44$, so `54` equals $r_1 y_1 + 48 mu$ plus just `10` units of noise!
     - *Peel leaf:* $54 - c_"leaf" s_"alice" = 54 - 44 dot 2 = -34 equiv 63 mod 97$. Because `63` sits within distance $15 < 24$ of `48` (and far from `0`), Alice rounds cleanly to $mu = 1$!
  This checks one message and one path. `DRGBLE1` uses the opposite sign for the selected gadget term and subtracts the internal products from the carrier. At each level the next mask cancels against the following product, up to noise and the internal gadget's rounding remainder. The leaf binds the identity tag as well as the key.
]

The binding extractor `cuckoo_tree_binding_extracts_short_msis` in `CuckooModuleBleRbe.lean` takes two valid openings of the same root at the same path with distinct payloads modulo $q$. It returns an internal or leaf collision. At an internal level its equation is
$ sum_(j=0)^2 A_j z_j - z_"rem" equiv 0 mod q. $
The digit differences have norm at most twice the gadget bound. The residual has its own doubled remainder bound, and at least one digit difference is nonzero. An exact internal gadget forces $z_"rem"=0$. With an approximate internal gadget the kernel equation retains the extra identity block, even in the leaf case.

=== Choosing the branching factor

To index $N$ users in a $k$-ary RBE tree of depth $D = log_k N$, the sender encrypts $k$ sibling blocks at each of the $D$ levels, so total ciphertext size is proportional to
$ k dot log_k N = (k / ln k) dot ln N. $
Differentiating $f(k)=k/ln k$ gives a minimum at $e approx 2.718$. Of the two neighboring integers, three wins ($2.731$ versus $2.885$). This is a continuous depth estimate. For finite trees use $ceil(log_k N)$ and include the number of candidate paths. A depth-12 ternary tree has $3^12=531441$ *slots*. Cuckoo placement needs room for collisions and displacement, so slot count alone gives no guaranteed user capacity.

== Adaptor signatures and signed extraction <appC-adaptors-ptlc>

An adaptor signature lets a router prepare a signature tied to a public statement $Y=A y$. A holder of a short witness $y$ can complete the pre-signature. Given a verified pre-signature and a verified signature on the same message under the same key with a common commitment, subtracting the response vectors gives $y_"ext"=z-tilde(z)$ satisfying the same public relation. Chapter 10 follows a proposed payment through a path of local escrows.

There are two norm calculations. To adapt without overflow, reserve a margin $B$ so that $gamma_"pre"+B <= gamma_"sig"$. For extraction, an arbitrary pair of accepted responses can differ by as much as $gamma_"sig"+gamma_"pre"$. Comparing that difference to the intended short witness adds another $B$.

The theorem `ptlc_atomic_extract_or_msis` in `PqPtlcUnboundedHops.lean` assumes the verified incoming and outgoing pre-signatures, a matching verified downstream signature, both link equations, the sign and coordinate bounds and the adaptation margin for $q >= 4$. Either extraction recovers the linked witness and permits adaptation upstream, or the difference $y_"ext"-y$ is a nonzero kernel vector bounded by $gamma_"sig"+gamma_"pre"+B$. The per-hop construction combines sign bits by XOR and samples new magnitudes. This keeps the witness radius independent of path length. Expiry and refund ordering remain separate protocol obligations.

== Galois rings $"GR"(2^(128), 5)$, Hensel lifting, and post-quantum standards <appC-galois-rings>

Standard Shamir secret sharing over a prime field $FF_p$ evaluates a polynomial $P(X)$ of degree at most $t-1$ at distinct nonzero points $x_1, ..., x_t$ and recovers $P(0)$ by Lagrange interpolation.
$ P(0) = sum_(i=1)^t P(x_i) product_(j != i) (-x_j) / (x_i - x_j). $
The denominator matters. This interpolation formula requires a multiplicative inverse for every pairwise difference $(x_i - x_j)$. Over the coefficient ring modulo $2^(128)$ studied in Chapter 23, every even difference is a nonunit. For a threshold greater than one and uniform random nonconstant coefficients, single-share privacy for arbitrary secrets also requires the points themselves to be units.

#example-box([Why Shamir fails mod $2^(128)$ and how $"GR"(2^(128), 5)$ + Hensel lifting fixes it])[
  *1. Failure in $ZZ_(2^(128))$:* Suppose two parties hold shares at $x_1 = 1$ and $x_2 = 3$. Lagrange interpolation needs $(x_2 - x_1)^(-1) = 2^(-1) mod 2^(128)$. No such inverse exists: for any integer $u$, $2 u$ is even and can never be $equiv 1 mod 2^(128)$ (equivalently, $2$ is a zero-divisor since $2 dot 2^(127) equiv 0 mod 2^(128)$). Even choosing ${1, 2, 3}$ forces at least two points to share the same parity by the pigeonhole principle, so ordinary interpolation for arbitrary subsets already faces an obstruction with three parties. Requiring distinct nonzero residues for privacy leaves just one usable point.

  *2. Fix via the Galois ring $"GR"(2^(128), 5) = ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$:* Because $Y^5 + Y^2 + 1$ is irreducible over $FF_2$, reducing any element of $"GR"(2^(128), 5)$ modulo `2` maps it into the 32-element finite field $FF_(2^5)$. For the example take the `31` nonzero polynomials of degree below five with binary coefficients ${0, 1}$ (representing $1, Y, 1+Y, ..., 1+Y+Y^2+Y^3+Y^4$). Any two distinct points $x_i != x_j$ have a *nonzero* difference modulo `2`—making $(x_i - x_j)$ invertible in $FF_(2^5)$, and therefore invertible in $"GR"(2^(128), 5)$!

  *3. 7-step quadratic Hensel lifting:* Once we find the tiny 5-bit inverse $u_0$ satisfying $a u_0 equiv 1 mod 2$, each Newton step $u_(k+1) = u_k (2 - a u_k) mod 2^(2^(k+1))$ *doubles* the number of exact binary bits (`1 -> 2 -> 4 -> 8 -> 16 -> 32 -> 64 -> 128` bits in just 7 steps, @fig-appC-hensel)! For $a = 1 + Y + Y^2$ (coefficient vector `[1, 1, 1, 0, 0]`):
  - Mod `2`: $u_0 = Y^2 + Y^3$ (`[0, 0, 1, 1, 0]`), since $a u_0 = Y^2 + Y^3 + Y^3 + Y^4 + Y^4 + Y^5 equiv Y^2 + (Y^2 + 1) equiv 1 mod 2$.
  - Step 1 (mod `4`): $u_1 = [2, 0, 3, 3, 2]$ ($a u_1 equiv 1 mod 4$).
  - Step 2 (mod `16`): $u_2 = [6, 4, 11, 11, 10]$ ($a u_2 equiv 1 mod 16$).
  - Step 3 (mod `256`): $u_3 = [86, 84, 171, 171, 170]$ ($a u_3 equiv 1 mod 256$).
  Four more steps reach the exact inverse in $"GR"(2^(128), 5)$. The sharing code uses the Teichmüller lifts of the 31 nonzero residues. With distinct residues and consistent shares, any threshold-sized subset suffices for reconstruction.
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
      Mod-2 inverse in $FF_(2^5)$ lifts quadratically to full 128-bit precision in 7 Newton steps
    ])
  }),
  caption: [Quadratic precision doubling of Hensel-Newton lifting in $"GR"(2^(128), 5)$. Starting from an inverse modulo 2 in $FF_(2^5)$, seven steps invert each of the 31 Shamir points and each difference of distinct points modulo $2^(128)$.],
) <fig-appC-hensel>

=== Matching the primitive to the claim

#manual-table(
  (108pt, 130pt, 1fr),
  [*Construction*], [*Arithmetic*], [*Question for the reader*],
  [ML-KEM and ML-DSA], [Power-of-two cyclotomic rings], [How far does the NTT split for the chosen modulus? See Chapters 2 and 11.],
  [`SecGatedRelease`], [For an exact threshold, Shamir over $FF_(p_(61))$], [Does an accepted condition key decrypt every honest ciphertext? See Chapter 9.],
  [`DRGBLE1`], [Ternary gadget tree], [Which digit and remainder bounds does an extracted collision satisfy? See Chapter 9.],
  [Lattice PTLC], [Signed response differences], [How much room does a pre-signature leave for the next witness? See Chapter 10.],
  [Galois-ring sharing], [31 nonzero residue classes], [Is every interpolation denominator a unit? See Chapter 23.],
  [Bank transition], [1,024 wrapping coordinates], [What bounds the support and coefficients of a false observation? See Chapter 20.],
)

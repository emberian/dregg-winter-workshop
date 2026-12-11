# Ragavan, "Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication"

arXiv 2612.01006v2 (9 December 2026). Filed as
`~/paperbin/2026-ragavan-doubly-efficient-2-server-pir-quasi-polylog-communication-2612.01006.{pdf,txt}`.
Read 2026-12-11: abstract, AI-use statement, sections 1, 2.1, 2.2, the openings of 10.1 and 10.3,
and section 12. Not read: the proofs (sections 4 to 9, 11).

Tags: **[paper]** stated in the paper, **[classical]** an older result the paper cites and I have
not read, **[ours]** read in this repository, **[mine]** my inference, unchecked.

## 1. What it is

**Results [paper].** Two-server information-theoretic PIR for an `n`-bit database with
communication `2^{O((log log n)^2)}`, against `2^{O(sqrt(log n log log n))}` (Dvir–Gopi). From the
same construction: a doubly-efficient version (after preprocessing each server answers in
`O(n^eps)`), polylogarithmic communication with `O(log log n)` servers, `t`-private schemes with
`t + 1` servers, perfectly secure 3- and 4-party distributed point functions over `F_2` with short
keys, the shortest known 3- and 4-query binary locally decodable codes, conditional disclosure of
secrets, and a lower bound: any perfectly private two-server scheme with linear reconstruction
over a finite field communicates `Omega(log^2 n / log log n)` bits.

**It is asymptotic [paper].** "The concrete costs of our constructions are galactic": the
doubly-efficient scheme beats sending the database only beyond about `n = 2^256`, the main scheme
beats the 1995 `O(n^{1/3})` scheme only beyond about `2^1180`, and the preprocessing exponent for
`eps = 1` is about `2^1464`. No headline theorem applies at any size we run.

**Status [paper].** The mathematics came mostly from models (about a hundred autonomous runs, 20
blind audits of frozen write-ups). A Lean formalisation covers Theorem 5.1 so far; the author has
not yet checked the proofs line by line. Treat it as a preprint whose main theorem is
machine-checked in a weaker-constant form and whose other results are audited, not verified.

## 2. The framework, which is the part that transfers

**Designs [paper].** Write a record index as bits `z in {0,1}^w`, the target as `i`, and
`lambda_p = 1` exactly when `z_p = i_p`. A *design* is a polynomial `F(lambda, y)` over `F_2`, with
one entry `y_u` per set `u` of positions, such that

    F(lambda, y + delta(lambda)) + F(lambda, y) = lambda_1 ... lambda_w,   delta(lambda)_u = prod_{p in u} lambda_p.

The scheme: for each query set `u` the client sends server 1 a uniformly random table
`{0,1}^u -> {0,1}` and server 2 the same table with the entry at `i_u` flipped. A server sets
`y_u(z)` to its table's entry at `z_u`, and for each answer set `a` and each `gamma` returns the
bit `sum_z DB_z f_a(y(z))` over records with `z_a = gamma`. The client adds the two servers' bits
at `gamma = i_a`. Upload is `2^|u|` bits per query set, download `2^|a|` per answer set; the
degree of `F` in `y` costs nothing in communication.

So: **queries are tables of bits, hidden by adding a vector over `F_2`; a server's work per record
is a few table lookups and ANDs; answers are `F_2`-linear in the database.** The 1995 cube scheme
is the design `lambda_1 y_2 y_3 + lambda_2 y_3 y_1 + lambda_3 y_1 y_2`. The paper's two operations
are the *cycle lift* (the cube identity on any odd cycle, applied recursively) and the *lowering
step* (which shrinks answer sets; the new idea).

**A way to see it [paper].** The shift satisfies `Delta^2 = 0`; a design is a solution of
`Delta F = lambda_1 ... lambda_w`, and two solutions differ by an invariant (`Delta I = 0`). Over
`F_2` the shift cannot be diagonalized, "and the degree has to do the work".

**[mine]** In the vocabulary of `open-world.md`: a private opening is a finite difference. The two
servers see queries that differ by a shift at the secret position, and the difference of the
answers is the evaluation there. PIR, perfectly smooth locally decodable codes with XOR decoding,
and perfectly secure distributed point functions are one object [paper, section 1.4]; that object
is the sixth kind of opening, the one where the opener does not learn the position. The lower
bound says what hiding an address costs with linear reconstruction: more than its length,
`Omega(log^2 n / log log n)` against `log n`. And doubly-efficient PIR is the counterexample to
"a server that must not learn the position touches every record": true without preprocessing
(Beimel–Ishai–Malkin, cited in the paper), false with it.

## 3. Where private retrieval lives in our constructions [ours]

- **`dragons-breath` dead drops** (`dragons-breath-condenser/src/dead_drop.rs`): private pickup
  from frozen epoch boards by four schemes over one board: two-server AES DPF PIR (the default;
  256 B upload at 16,384 slots), two-server raw XOR PIR (information-theoretic, upload one bit per
  slot), and two single-server RLWE schemes. Recipient discovery fetches a bucket by DPF PIR.
- **`dreggference` sketch records** (`dreggference-node/src/dsketch.rs`): a zero-weight client
  fetches its private sketch probes by single-server Merkle-authenticated PIR.
- **The committee substrate** (`hfhss/crates/dark-nonlin`, `dark-ram`): exact nonlinearities by
  DPF and DCF splines on a GGM tree (keys 228 to 292 B for 12- to 16-bit domains), a
  two-plane vector DPF whose header lists what a corrupt dealer can do with the key format, and
  an oblivious RAM built on a vector DPF over `Z_{2^64}`.
- **StreamReinsPIRe** itself is PIR-shaped linear algebra (an encrypted activation against public
  weights). Nothing in this paper touches single-server lattice schemes.

## 4. What it could do for us

Nothing from the headline theorems. Three things from the framework and from the older results it
organizes, each to be checked before anyone builds:

1. **Perfectly private pickup without AES, between our two two-server schemes.** [mine] The cube
   design at `M = 2^14` slots sends about `3 M^{1/3} = 78` bits to each server, against one bit per
   slot for raw XOR and a 128 B key for the DPF. The catch is the download: a balanced scheme
   returns `2^|a|` values per answer set, so for a 4 KiB slot each server would return 78 slots.
   The paper's section 10.1 gives the two classical repairs: *server doubling* (four servers, each
   receives query plus mask, about `6 M^{1/3}` bits, and returns one record) and the *cyclic
   compiler* (three servers, from a 2-private scheme). So the candidate is a four-server pickup
   with roughly 20-byte queries at 16,384 slots, perfect privacy against any one server, and a
   server scan that is the raw XOR scan plus a cheap selection bitmap. Whether dead drops can have
   four non-colluding servers is a deployment question.
2. **Privacy that survives two of three.** [paper + classical] `t`-private schemes with `t + 1`
   servers: for three servers and two colluders the classical bound is `O(sqrt n)`, which the paper
   improves only asymptotically. Our committee "is readable at 2 of 3" (`docs/atlas/p05`). For
   *retrieval* (a public or replicated table read at a secret index) a 2-private three-server
   scheme hides the index from any two custodians at about 128 bits of query for 16,384 slots.
   This is retrieval only; it does not make the committee's computation 2-private.
3. **Information-theoretic point functions in the committee's nonlinear gates.** [mine] Two
   parties cannot have sublinear perfectly secure DPF keys with one-bit outputs, but three can
   (`O(sqrt n)` classically; subpolynomial here, galactically). At 16-bit domains that is about
   32 bytes against 292 B, with no hash calls in full-domain evaluation and no pseudorandom
   generator in the assumption set. Open: who deals the keys in `dark-nonlin`, and how its
   verifiable-DPF checks (the two-plane dealer attacks) translate.

Also noted, lower priority: the answers of a design scheme are a sum over the cube of products of
multilinear functions of the record index, which is a sum-check statement against a committed
database [mine]; our boards are content-addressed, so a whole-record pickup already authenticates
itself, and a proof would matter only for answers the client cannot check (aggregates). And
conditional disclosure of secrets (section 10.5) is an information-theoretic *release* primitive
among custodians; small predicates are practical by older constructions.

## 5. First checks

- Section 10 in full, and the two classical sources it leans on for small parameters
  (Beimel–Ishai–Kushilevitz 2005; Boyle–Gilboa–Ishai–Kolobov 2022), for exact key sizes and
  privacy thresholds at `n = 2^12 .. 2^20`.
- The concrete cost of the cube design and of one cycle lift at `2^14` and `2^20` slots, with the
  server-doubling compiler, against the measured DPF scan in `dead_drop.rs`.
- The dealing model of `dark-nonlin`'s DPF and DCF keys.

## 6. The neighbouring result and the claims around it (as of 2026-12-10)

**Ball, Podolskii, Prior, "Quasipolynomial-size Private Simultaneous Messages, Improved PIR and
LDC"** (arXiv 2612.15483, same day; filed in `~/paperbin` as
`2026-ball-podolskii-prior-quasipolynomial-psm-improved-pir-ldc-2612.15483`). Read: abstract,
introduction, open problems. [paper]

- Every `f : {0,1}^n -> {0,1}` has a private-simultaneous-messages protocol in which each of `n`
  parties holds one input bit, sends one message to a referee, and the referee learns `f(x)` and
  nothing else, with perfect privacy and communication and shared randomness `n^{O(log n)}`. The
  previous general bound was `O(n^3 2^{n/2})`. The same object is a perfect decomposable
  randomized encoding, also called an information-theoretic garbling scheme.
- The parties run in time `2^{O(n)}`, polynomial in the truth table.
- It reaches the same two-server PIR bound as Ragavan, independently, by a different structure:
  a uniformly distributed prefix plus a correction of degree `O(log n)`.
- Its own open problems: polynomial size ("new ideas are needed even for `n^{o(log n)}`"), and
  efficiency: "for which functions can [the encoder] be made to run in time polynomial in the
  size of the encoding? A positive answer for all functions with small circuits would give
  information-theoretic garbling of circuits with quasi-polynomial overhead."

**Claims on social media, 2026-12-10, not in either paper** (a thread by Henry Yuen, with a reply
by Vinod Vaikuntanathan pointing at Ishai–Kushilevitz, EUROCRYPT 2004, which relates
low-communication information-theoretic MPC to PIR): that models, starting from the two papers,
derive *polynomial*-communication CDS, PSM and garbling for all functions, and
information-theoretic, constant-round MPC with polynomial communication for every function at
the optimal corruption thresholds. These are stated as "the robot thinks" and "proposed theorem".
Polynomial size is the first open problem of the paper above. Unverified; nothing here should
rest on them.

**What it would mean for the committee substrate [mine].** The functions the new bounds are
about are arbitrary truth tables, and that is what our nonlinear gates are: an exact function of a
12- to 16-bit quantized activation, evaluated today by DPF and DCF splines with a dealer, at 109 to
179 rounds per layer (`docs/atlas/p06`). A PSM protocol is one message per party and no rounds.
Three reasons not to plan on it yet:
1. At `n = 16` the truth table is `2^16` bits, and sharing it outright is already practical;
   `n^{O(log n)}` beats `2^n` only for constants nobody has stated, and the encoder is `2^{O(n)}`.
2. For functions with small circuits (everything we compute) efficient encoding is open, by the
   authors' own list.
3. Our layer cost is dominated by rounds and by the matrix products, which these results do not
   touch.

What to keep in view: if the efficiency question is answered for small circuits, constant-round
unconditional computation among custodians follows, and the nonlinear-gate interface in
`dark-nonlin` is where it would plug in. PSM and CDS are also the minimal-interaction forms of a
*release* event (`survey/SYNTHESIS.md`): parties who share randomness each send one message and
the receiver learns exactly one function value.

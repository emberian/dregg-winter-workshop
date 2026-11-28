#set page(paper: "us-letter", margin: (x: 0.68in, y: 0.72in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.5pt)
#set par(justify: true, leading: 0.45em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show math.equation: set text(size: 8.6pt)
#set figure(gap: 6pt)
#show heading: set block(above: 0.98em, below: 0.46em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: ("DejaVu Sans Mono", "Menlo"), size: 7.3pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  text(size: 7.6pt, table(
    columns: cols,
    inset: (x: 3.3pt, y: 3.4pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}
#let panel(body) = rect(width: 100%, inset: 6.5pt, stroke: 0.5pt + luma(110), radius: 2pt, body)

#let stmt(kind, name, body, src: none, accent: luma(70), bg: luma(246)) = block(
  width: 100%, inset: (x: 6.5pt, y: 5.2pt), above: 0.82em, below: 0.82em,
  stroke: (left: 1.5pt + accent), fill: bg, breakable: true,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.22em)
    align(right, text(size: 6.9pt, fill: luma(55))[#src])
  }
]
#let theorem(name, body, src: none) = stmt("Theorem", name, body, src: src)
#let lemma(name, body, src: none) = stmt("Lemma", name, body, src: src)
#let definition(name, body, src: none) = stmt("Definition", name, body, src: src)
#let protocol(name, body, src: none) = stmt("Protocol", name, body, src: src)
#let assumption(name, body) = stmt("Assumption", name, body, accent: rgb("#1d4ed8"), bg: rgb("#f4f7fe"))
#let falsifier(name, body, src: none) = stmt("Falsifier", name, body, src: src, accent: rgb("#991b1b"), bg: rgb("#fdf4f4"))

#let Tr = math.op("Tr")
#let coeff = math.op("coeff")
#let cond = math.op("cond")
#let Gal = math.op("Gal")
#let ord = math.op("ord")
#let rk = math.op("rank")
#let msb = math.op("msb")
#let cstar = math.class("binary", "⊛")
#let cstarX = $attach(#cstar, br: X)$
#let nround(x) = $lr(⌊ #x ⌉)$
#let share(x) = $lr(⟦ #x ⟧)$
#let inner(a, b) = $lr(chevron.l #a, #b chevron.r)$

#place(top + center, float: true, scope: "parent", clearance: 13pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 15.6pt, weight: "bold")[Zero-NTT Dark Continual State Custody via Odd-Conductor Traced-Axis Matrix-HSS and Reverse-Time Adjoint Verification]
    #v(6pt)
    #text(size: 10.8pt)[Ember Arlynx]
    #v(2pt)
    #text(size: 8.4pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(8pt)
  #block(inset: (x: 14pt))[
    #set par(justify: true, leading: 0.45em)
    *Abstract.* Linear-recurrence memory adapters—such as Gated DeltaNet (`GDN`) fast-weight matrices $S_t in ZZ^(d times d)$—enable continual test-time personalization while keeping dense transformer backbone weights frozen. Custodially splitting $S_t$ across $c$ servers with threshold confidentiality and public execution integrity faces three obstacles: threshold BFV decrypts full-ring ciphertexts at every nonlinear crossing (`66.50 s/step` measured for $16 times 128 times 128$ fast weights), published interval-encoded Homomorphic Secret Sharing (`HSS`) schemes suffer rounding cliffs and unexamined algebraic key-recovery flaws, and proving $T$-step recurrences in zero knowledge naively materializes $O(T d^2)$ state witnesses. We first exhibit four constructive cryptanalytic falsifiers: first-axis secrets fail to commute across Gentry–Lee trace contraction (`T0`), tensoring $Y^128 + 1$ with a power-of-two subring $W^32 + 1$ admits a keyless norm-preserving ring split into 32 degree-128 RLWE projections (`C2`), 1D transpose key-switching leaks $n - 1$ secret coordinates directly (`T2b`), and three-party local rounding fails on $1 slash 4$ of coordinates while static-key boundary passes leak half-spaces even on zero-error steps (`R1`, `R2`). We repair custody via odd-conductor _Traced-Axis Matrix-HSS_ (`TM-HSS`) over the index-7 Gaussian-period subring $C_127^((7))$ ($deg_W = 18, N_"sec" = "4,608", gcd(512, 127) = 1$), achieving exact zero-NTT matrix contractions under an explicit cross-axis KDM assumption, paired with one-round zero-oracle `Po2` carry rounding (`2026/1058`) and a Riesel-slice $FF_(p_61) -> ZZ_q$ share lift over $p_61 = 2^61 - 2^54 + 1$. For public integrity, a _rank-one reverse-time adjoint_ verifier checks all $T$ state transitions and readouts in $O(d^2 + T d)$ operations (`128×` state-witness compression at $d = 128$) over the quintic challenge field $"B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5)$. Core algebra, hardware reduction, carry rounding, adjoint completeness, and literature falsifiers are mechanized in 42 `#guard_msgs`-audited Lean 4 theorems (`v4.35.0`, zero Mathlib, `0 sorry`). On an Intel Core `i9-12900`, eliminating the `32,768`-point NTT accelerates plastic GDN memory-adapter kernels by `109.9×` (`0.777 ms` vs. `85.362 ms`), while full modeled public-ZK epoch accounting (`Symphony` Ajtai folding + `WhirPcs61` + exact `D1b` LogUp) reaches `6.19–19.31 ms/step`.
  ]
]

= Introduction

Test-time continual learning architectures increasingly separate frozen, publicly auditable backbone parameters from compact _plastic fast-weight states_ that adapt online to private user context. In Gated DeltaNet (`GDN`) and modern linear-attention layers [YBT+25], each of $H$ heads updates a $d times d$ matrix $S_t$ per token via a gated rank-one delta rule:
$ p_t = S_(t-1)^top k_t, quad u_t = v_t - p_t, quad S_t = alpha_t S_(t-1) + beta_t k_t u_t^top, quad y_t = S_t^top q_t. $
At the `Qwen3.5-0.8B` linear-attention geometry ($H = 16$ heads, $d = 128$), the plastic state comprises $"262,144"$ scalars per step. Note an explicit scope boundary that governs this entire paper: we study confidential custody and public verification of the _plastic linear-recurrence memory adapter_ ($S_t$ and its readouts $p_t, y_t$), *not* homomorphic evaluation of all 24 dense transformer MLP, softmax, and normalization layers. Even restricted to this plastic adapter, existing cryptographic stacks hit a severe wall.

*Three walls in confidential continual state custody.* A practical dark-custody engine distributes $S_t$ across $c = 3$ custodians so that no $t <= 2$ semi-honest colluding servers learn $S_t$ (`2-of-3` threshold privacy), while any external verifier can audit a succinct epoch proof certifying that $S_T$ and all emitted readouts $y_1, dots, y_T$ follow honestly from $S_0$ (`3-of-3` public integrity). Existing approaches stall on three bottlenecks:

1. *Full-ring `E2S`/`S2E` crossing amplification.* Threshold BFV stores `262,144` weights across 32 degree-$8192$, 3-limb RNS ciphertexts. Because the residual $u_t = v_t - p_t$ feeds back into $S_t$, multiplicative depth grows every step unless custodians convert ciphertexts to shares (`E2S`) and back (`S2E`). In our measured single-step baseline (`dark_gdn_continual.rs` on Apple M2 Max), each adaptation step requires `66,504.11 ms` (`106.62 s` with full succinct proving), of which `88.2%` (`58.59 s`) is spent decrypting `786,432` ring scalars and proving 96 Reed–Solomon partial-decryption relations.
2. *1D NTT overhead, algebraic ring splits, and rounding cliffs in lattice HSS.* Lattice Homomorphic Secret Sharing (`HSS`) [BKS19] holds intermediate state in noiseless additive memory shares, eliminating FHE bootstrapping. Recently, Kim et al. (`2026/485`) [KLLL26] packed $Theta(sqrt(n))$ slots via interval encoding, and Kim (`2026/1569`) [Kim26] introduced tensor-encoded SIMD HSS. However, univariate encodings still pay large-ring NTTs and $O(log n)$ trace automorphisms, local 3-party rounding fails unconditionally on $1 slash 4$ of coordinates, and natural attempts to lift Gentry–Lee multivariate trace contraction [GL25] to bivariate HSS conceal subtle key-recovery traps (§3).
3. *Intermediate $O(T d^2)$ witness materialization and fixed-point soundness traps.* Committing all $T$ intermediate $d times d$ matrices $S_1, dots, S_T$ across $H = 16$ heads at $T = 64$ materializes $16.78 times 10^6$ scalars (`52.4M` 5-bit Ajtai nibbles/step). Worse, naive fixed-point rescaling of $S_t$ either injects a full-rank rounding remainder that breaks rank-one verification (`Falsifier P5`), wraps readout dot products modulo $p_61$ (`Falsifier P6`), or—if deferred too long—overflows the HSS rounding margin $Delta slash 2$ (`Falsifier P7`).

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.5pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1fr, 1.35fr, 1.25fr, 1.25fr),
      gutter: 5pt,
      panel([
        *1. Backbone / Client*\
        Public/committed $(alpha_t, beta_t)$;\
        encrypted or public $(k_t, q_t)$;\
        secret-shared value $share(v_t)_(p_61)$.\
        #v(3pt)
        _Scope:_ plastic $16 times 128^2$\
        `GDN` fast-weight state;\
        backbone layers frozen.
      ]),
      panel([
        *2. Odd-Conductor `TM-HSS` ($c = 3$)*\
        Secret $s(Y, eta) in C_127^((7))[Y] slash (Y^256 + 1)$\
        ($deg_W = 18, N_"sec" = "4,608", gcd = 1$).\
        Dual share: $share(S_t)_q, share(s(Y) S_t)_q$.\
        #v(2pt)
        *Zero-NTT Read:* `2` MatVecs/head\
        via $cstar = coeff_(Z^0)$ over $q = Delta dot p_61$.
      ]),
      panel([
        *3. Zero-Oracle 3P Crossings*\
        - *`2026/1058` `Po2` Carry Round:*\
          `4,096` coords ($p_t, y_t$), `1` round,\
          $c in {0, 1, 2}$, `0` cliff leakage.\
        - *Riesel-61 Top-Slice Lift:*\
          $share(u_t)_(p_61) -> share(u_t)_q$ (`2,048` coords)\
          + Beaver rank-1 dual update.
      ]),
      panel([
        *4. Public Epoch Verifier*\
        Commit only $(S_0, S_T)$ + 1D step\
        vectors (`128×` fewer state cells).\
        #v(2pt)
        *Rank-1 Backward Adjoint:*\
        $a_(t-1) = m_(t-1) + alpha_t a_t$ in $"B61Ext5"^d$\
        + `Symphony` $Phi_81$ fold & `D1b` LogUp.
      ]),
    )
  },
  caption: [Architecture of our 3-custodian dark continual fast-weight custody and public epoch verification pipeline. Only 1D step vectors cross MPC modulus-conversion boundaries (`>128×` fewer scalars than full-ring BFV `E2S`/`S2E`), and zero intermediate $128 times 128$ matrices enter the public ZK witness.],
) <archfig>

*Contributions.* @archfig summarizes our end-to-end architecture. Specifically, we make five contributions:

1. *Constructive Cryptanalytic Falsifiers (§3).* We formalize and execute four concrete attacks and four primary-source errata: (i) non-commutation of first-axis secrets under Gentry–Lee trace contraction (`Falsifier T0`); (ii) a keyless public ring-splitting attack (`Falsifier C2`) factoring power-of-two tensor rings $ZZ_q[W, Y] slash (W^32 + 1, Y^128 + 1)$ via $W |-> Y^(4(2r+1))$ into 32 weak degree-128 RLWE projections; (iii) direct rounding recovery of $n - 1$ secret coordinates from 1D `Path A` transpose key-switching (`Falsifier T2b`); and (iv) the exact $1 slash 4$ three-party local rounding failure (`Falsifier R1`) and zero-error half-space `IND-CPA-D` key recovery (`Falsifier R2`, plus four errata in `2026/485`, the characteristic-2 zero-divisor flaw in `2025/1767`, and `Hole B` approximate-range quotient forgery in `2025/1905`).
2. *Repaired Odd-Conductor Bivariate `TM-HSS` (§4).* Placing the secret on the traced second axis over an odd-conductor Gaussian-period subring $cal(O)_W = C_127^((7))$ ($deg_W = 18, n_Y = 256, N_"sec" = "4,608", gcd(512, 127) = 1$) gives an exact commutation and secret-restoration law $((s(Y) u) cstar v) = u cstar (s(Y^(-1)) v)$ with *zero NTTs*, *zero `Switch_big` relinearization keys*, uniform ternary secrets, and two exact transpose modes (PRG-seeded 2D `Path A` and zero-key-switch alternating `Path B`), resting on an explicitly stated `Cross-Axis KDM-RLWE` assumption (or standard RLWE under leveled keys for bounded depth).
3. *Zero-Oracle 3-Party Carry Rounding and Riesel-Slice Share Lift (§5).* Pairing divisible modulus $q = Delta dot p_61$ ($Delta = 2^27$) with Damgård et al. (`2026/1058`) [DKOP26] one-round `Po2` carry extraction eliminates the 3-party rounding cliff without trusted-dealer reconstruction. To close the reciprocal $FF_(p_61) -> ZZ_q$ wrap hazard (`Falsifier R_lift`), we construct a zero-oracle 3-party Riesel-61 7-bit top-slice share lift exploiting $516 dot 127 = 2^16 - 4$ and $p_61 equiv 1 (mod 2^27)$.
4. *Rank-One Reverse-Time Adjoint Verifier and Reconciled Fixed-Point Budgets (§6).* By propagating a backward vector adjoint $a_(t-1) = m_(t-1) + alpha_t a_t$ over $"B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5)$ ($abs(E) approx 2^304.94$), we verify all $T$ matrix transitions and readouts in $O(d^2 + T d)$ operations without materializing $S_1, dots, S_(T-1)$. We reconcile fixed-point readout non-overflow (`P6`) jointly with HSS noise bounds (`P7`), pinning `SubChunk-2` ($q = 2^27 p_61$), `SubChunk-6` ($q = 2^64 p_61$), and division-free `WY` regimes alongside `Symphony` $Phi_81$ folding and exact `D1b` LogUp.
5. *Mechanized Lean 4 Audit and Honest Decomposed Evaluation (§7).* We verify 42 theorems in standalone Lean 4 (`v4.35.0`, zero Mathlib, `0 sorry`), pinned via `#guard_msgs` to standard kernel axioms, and evaluate compiled Rust AVX2/AdvSIMD kernels separately from modeled full-epoch PCS costs.

= Algebraic Substrate and Threat Model

== Linear fast-weight recurrence and the Riesel-61 field

Let $p_61 = 2^61 - 2^54 + 1 = 127 dot 2^54 + 1 = "2,287,828,610,704,211,969"$ (`0x1fc0_0000_0000_0001`). Across an epoch of $T in {64, 256}$ tokens, each head $h in [H]$ ($H = 16, d = 128$) evolves $S_t in FF_(p_61)^(d times d)$ from committed initial state $S_0$ according to the four-step recurrence in §1, emitting per-token readout $y_t in FF_(p_61)^d$ and terminal state $S_T$.

To achieve multi-round interactive-oracle soundness without proof-of-work grinding, verifier challenges are drawn from a quintic extension of $FF_(p_61)$. Because $2^61 equiv 2 (mod 5)$ and $2^54 equiv 4 (mod 5)$, we have $p_61 equiv 4 (mod 5)$. A Fermat dichotomy (`nat_pow5_sub_self_mod5` and `mod5_eq_one_iff_pow5_mod5_eq_one` in `Riesel61.lean`) shows that $gcd(5, p - 1) = 1 <==> gcd(5, p^5 - 1) = 1$: consequently, $x |-> x^5$ is an invertible permutation on *both* $FF_(p_61)$ and $FF_(p_61^5)$ with explicit inverse exponent $d_"inv5" = (3 p_61^5 - 2) slash 5$ (`p61_sub_one_coprime_5`, `p61_pow5_sub_one_coprime_5`, `d_inv5_spec`), which simultaneously implies that every pure binomial $X^5 - xi$ ($xi in FF_(p_61)$) has a base-field root and is reducible. We therefore instantiate the minimal irreducible ultra-sparse trinomial:
$ E := "B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5), quad abs(E) = p_61^5 approx 2^304.94. $

#lemma("multiplier-free quintic reduction", src: [`reduceB61Ext5Deg8_eq_polyRem`, `reduceB61Ext5Deg8_euclid_identity`])[
  For any degree-8 product $T(X) = sum_(k=0)^8 t_k X^k$ produced by 15-multiply Karatsuba over $ZZ[X]$, reducing modulo $X^5 - X - 5$ yields $[t_0 + 5 t_5, t_1 + t_5 + 5 t_6, t_2 + t_6 + 5 t_7, t_3 + t_7 + 5 t_8, t_4 + t_8]$. Computing $5 z = (z << 2) + z$ requires zero hardware multiplications.
]

#figure(
  tbl(
    (1.15fr, 2.75fr),
    [*Symbol*], [*Definition and Concrete Instantiation*], table.hline(),
    [$p_61, E$], [Riesel prime $2^61 - 2^54 + 1$; quintic field $FF_(p_61)[X] slash (X^5 - X - 5)$ ($abs(E) approx 2^304.94$).],
    [$q = Delta dot p_61$], [Divisible HSS modulus: $Delta = 2^27$ (`88b` compact) or $Delta = 2^64$ (`125b` `SubChunk-6`).],
    [$cal(O)_W = C_127^((7))$], [Index-7 Gaussian-period subring $ZZ[zeta_127]^(H_7)$, $deg_W = 18$, odd conductor $127$.],
    [$R'_q, N_"sec"$], [$cal(O)_(W,q)[X, Y] slash (X^n + 1, Y^(n_Y) + 1)$; secret dim. $N_"sec" = deg_W dot n_Y = "4,608"$ ($n_Y = 256$).],
    [$u cstar v$], [Normalized trace $(1 slash n_Y) Tr_Z (u(X, Z) v(Y^(-1), Z^(-1))) = coeff_(Z^0)(dots)$, `0` NTTs.],
    [$H, d, T$], [`GDN` heads $H = 16$, head dim. $d = 128$ (`262,144` weights), epoch $T in {64, 256}$.],
    [$S_t, (p_t, u_t, y_t)$], [Fast-weight matrix $S_t in ZZ^(d times d)$; prediction $p_t$, residual $u_t$, readout $y_t in ZZ^d$.],
  ),
  placement: top,
  caption: [Summary of algebraic parameters and recurrence notation.],
) <nottbl>

== Threat model, corruption boundary, and gate visibility

We separate confidentiality during online MPC execution from integrity of the published epoch state transition (@nottbl):

- *Semi-honest $(t, c)$ threshold confidentiality ($t < c$, default $2$-of-$3$).* State matrices $S_t$ and secret vectors $(v_t, p_t, u_t, y_t)$ are held across $c = 3$ custodians in `3-of-3` additive shares (or `2-of-2` subtractive shares in the two-server BKS setting). Up to $t = 2$ statically corrupted custodians follow the protocol specification but pool their internal views, correlated randomness shares, and opened transcripts to infer secret inputs or HSS keys. *Explicit malicious-crossing caveat:* Our 1-round `Po2` carry rounding and Riesel-slice lift (§5) do *not* claim active security against a custodian that shifts an opened masked remainder: for instance, shifting $y_i$ by $+1$ when the masked low bits equal $Delta - 1$ flips the carry bit silently without triggering an abort. Upgrading the online MPC crossings themselves to dishonest-majority active security with abort requires attaching SPDZ or `aHMAC` MAC shares with pooled blinded zero tests [DPSZ12] to each opened mask.
- *Unconditional $3$-of-$3$ public epoch integrity (post-commitment).* Before verification challenges are squeezed, custodians publish binding commitments to boundary states $(S_0, S_T)$ and step vectors ${(alpha_t, beta_t, k_t, v_t, p_t, u_t, q_t, y_t)}_(t=1)^T$. Even if *all three* custodians collude maliciously and adaptively re-propagate subsequent states from a forged intermediate value, the public verifier rejects except with soundness error $<= 2 slash abs(E) + epsilon_"PCS"$.
- *Gate and query visibility regimes.* Because `GDN` gates $(alpha_t, beta_t)$ and keys $(k_t, q_t)$ derive from upstream layer activations, we distinguish three concrete regimes rather than silently assuming cleartext gates:
  1. *`G-Pub` (Public/committed gates & keys, private values/state):* $(alpha_t, beta_t, k_t, q_t)$ are public to custodians and committed to the verifier; $v_t, S_t, p_t, u_t, y_t$ are secret-shared. Online crossings touch strictly $2 H d = "4,096"$ rounding scalars and $H d = "2,048"$ lift scalars per step.
  2. *`G-EncQuery` (Encrypted $k_t, q_t$, public scalar decay $alpha_t$):* Queries $k_t, q_t$ arrive encrypted under $s(Y^(-1))$ via `TM-HSS.Encrypt`, evaluated via dual-share `cstar` contractions (`2` MatVecs/head) with the *same* `4,096`-scalar vector crossing volume, plus Beaver dual-share updates (§5.2).
  3. *`G-EncGate` (Encrypted scalar gate $alpha_t$):* If $alpha_t$ is also secret, computing $alpha_t S_(t-1)$ requires a ciphertext-by-share scalar-matrix multiplication across all $d^2$ state entries per head (`262,144` MACs/step) and forces sub-chunk/per-step rescaling on $S_t$.

= Cryptanalytic Falsifiers and Literature Flaws

Before presenting our repaired protocols, we document four structural breaks we discovered while auditing natural bivariate Matrix-HSS candidates and recent literature (`2026/485`, `2025/1767`, `2025/1905`, `F076`). Every falsifier is constructively witnessed in Python and mechanized in Lean 4 (@falstbl).

== Falsifier T0: first-axis secrets fail under trace contraction

In Gentry–Lee Matrix-FHE [GL25], ciphertexts over $R'_q = R_(0,q)[X, Y] slash (X^n + 1, Y^n + 1)$ contract via $(u cstar v)(X, Y) = (1 slash n) Tr_Z (u(X, Z) v(Y^(-1), Z^(-1)))$, and the RLWE secret lives on the *first* variable $s(X)$. Attempting to build BKS-style HSS with memory shares $share((1, s(X)) u)$ fails immediately:

#falsifier("T0 — first-axis HSS non-commutation", src: [`first_axis_hss_counterexample`])[
  Substituting $(X |-> Y^(-1), Y |-> Z^(-1))$ into the right operand maps $s(X) |-> s(Y^(-1))$. Consequently, $((s(X) u) cstar v) = s(X)(u cstar v) != s(Y^(-1))(u cstar v) = u cstar (s(X) v)$ already at $n = 2$ for $s(X) = X$ and $u = v = 1$.
]

In FHE, this axis mismatch creates a tensor secret $s(X) s(Y^(-1))$ requiring two `560 MiB` `Switch_big` relinearization keys [GL25]. In HSS, where custodians hold additive shares without relinearization keys, $share(s(X) u)$ fails to cancel the right-operand RLWE mask $a_0$ altogether.

== Falsifier C2: public subring-splitting on power-of-two $W^kappa + 1$

At head dimension $d = n = 128$, univariate $Y^128 + 1$ has RLWE degree only $128$. To reach post-quantum security $N_"sec" >= "4,096"$, a seemingly natural tensor extension sets $R_0 = ZZ_q[W] slash (W^kappa + 1)$ with $kappa = "4,096" slash 128 = 32$, placing the secret in $R_"bad" = ZZ_q[W, Y] slash (W^32 + 1, Y^128 + 1)$.

#falsifier("C2 — keyless power-of-two RLWE splitting", src: [`gl8_pow2_cyclotomic_four_public_roots`, `gl_pow2_phi_rlwe_projection`])[
  Whenever $kappa = 2^a$ and $n = 2^b$ with $kappa <= n$, $gcd(2 kappa, 2 n) = 2 kappa != 1$. In $ZZ_q[Y] slash (Y^n + 1)$, the $kappa$ public elements $rho_r = Y^((n slash kappa)(2r + 1))$ ($r in {0, dots, kappa - 1}$) satisfy $rho_r^kappa = (Y^n)^(2r + 1) = -1$, so $W |-> rho_r$ defines $kappa$ distinct, keyless surjective ring homomorphisms $text("ev")_r : R_"bad" ->> ZZ_q[Y] slash (Y^n + 1)$. Any RLWE sample $b + a s = e$ in $R_"bad"$ projects publicly to $b(rho_r) + a(rho_r) s(rho_r) = e(rho_r)$ in dimension $n = 128$, with short projected secret $norm(s(rho_r))_infinity <= kappa = 32$ and noise $norm(e(rho_r))_infinity <= kappa norm(e)_infinity$.
]

At $n = 128$ and $log_2 q approx 88$, dimension-128 RLWE has $< 15$ bits of lattice security: BKZ recovers each $s(rho_r)$ independently in seconds, and inverting the 32 negacyclic projections recovers $s(W, Y)$ completely. Lean 4 mechanizes both the existence of distinct odd-power roots inside $R_8 = ZZ[I, X] slash (I^2 + 1, X^4 - I)$ (`gl8_defining_relations`, `gl8_pow2_cyclotomic_four_public_roots`) and the keyless RLWE homomorphism (`gl_pow2_phi_rlwe_projection`). Preventing C2 mandates an *odd-conductor* auxiliary ring $cal(O)_W$ satisfying $gcd(2 n_Y, cond(cal(O)_W)) = 1$ (§4.1).

== Falsifier T2b: 1D Path-A transpose key-switch leaks the secret

Under traced-axis `TM-HSS` (§4), transposing a matrix locally via $tau : X <-> Y$ maps a `Type-Y` share $share((1, s(Y)) u(X, Y))$ to a `Type-X` share $share((1, s(X)) u(Y, X))$. To switch $s(X)$ back to $s(Y)$ (`Path A`), one publishes an encryption of $Delta s(Y)$ under $s(X)$: $b_"ks" + s(X) a_"ks" equiv Delta s(Y) + e_"ks" (mod q)$. Because $s(X)$ depends only on $X$, an early prototype sampled a 1D mask $a_"ks" (X) in ZZ_q[X] slash (X^n + 1)$ to save PRG expansion.

#falsifier("T2b — full key recovery from 1D Path-A mask", src: [`traced_matrix_hss_projected_epoch.py`])[
  If $a_"ks" = a_"ks" (X)$ has $Y$-degree zero, then $s(X) a_"ks" (X)$ also has $Y$-degree zero and masks *only* column $Y^0$. For every $j in {1, dots, n - 1}$, coefficient $(0, j)$ of $b_"ks" (X, Y)$ equals $b_("ks", 0, j) = Delta s_j + e_("ks", 0, j) (mod q)$. Computing $nround(b_("ks", 0, j) slash Delta)$ publicly recovers $s_1, dots, s_(n-1)$ in cleartext; three guesses for ternary $s_0 in {-1, 0, 1}$ recover the entire secret key from one public key-switch sample.
]

== Falsifiers R1, R2, and primary-source errata in literature

#falsifier("R1 & R2 — 3-party Irwin–Hall cliff and zero-error IND-CPA-D leak", src: [`zero_error_halfspace_leakage`, `okdm_2026_485_sign_erratum`])[
  1. *Irwin–Hall $1 slash 4$ cliff (`R1`):* In `2-of-3` dishonest-majority custody, any two mod-$q$ shares $(t_0, t_1)$ of $Delta m + e$ ($q = Delta p$) are independent uniform over $ZZ_q$. Their normalized remainders $(u_0, u_1) in [-1 slash 2, 1 slash 2)^2$ trigger a wrap discrepancy whenever $abs(u_0 + u_1) > 1 slash 2$—two corner triangles of combined area $2 dot (1 slash 8) = 1 slash 4$, causing `25.0%` per-coordinate failure as $Delta -> infinity$ (`100%` ring failure at $n = 8192$).
  2. *Zero-error half-space leakage (`R2`):* A corrupted custodian $P_0$ knows its own remainder $r_0 = t_0 mod_(plus.minus) Delta$. By `zero_error_halfspace_leakage`, *even when local rounding makes zero error* ($nround((t_0 + t_1) slash Delta) = q_0 + q_1$), agreement holds *iff* $2(r_0 + r_1) < Delta$, leaking a strict linear half-space $2 r_1 < Delta - 2 r_0$ on static `evk` noise (`661` passive steps recover exact static noise with only `9` observed errors; `88` active share-shift queries recover a 16-coordinate ternary key).
]

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.15fr, 1.55fr, 1.65fr, 1.55fr),
    [*Falsifier / Target*], [*Vulnerability Mechanism*], [*Concrete Impact*], [*Mechanized Anchor & Repair*], table.hline(),
    [`T0` (`GL25` axis)], [$s(X) |-> s(Y^(-1))$ under $cstar$], [Mask $a_0$ fails to cancel in HSS], [`first_axis_hss_counterexample`; place secret on traced $Y$-axis (§4.2).],
    [`C2` ($W^32 + 1$)], [$gcd(2 kappa, 2 n) != 1 => W |-> Y^(4(2r+1))$], [Splits $N="4,096"$ into $32 times$ dim-128 RLWE (`<15b` sec.)], [`gl_pow2_phi_rlwe_projection`; odd-conductor $C_127^((7))$, $gcd(512, 127) = 1$ (§4.1).],
    [`T2b` (1D `Path A`)], [$s(X) a_"ks" (X)$ has zero $Y$-degree], [$nround(b_("ks",0,j) slash Delta)$ leaks $s_(1..n-1)$ in 1 sample], [Suite 1 regression; full-2D PRG mask $a_"ks" (X, Y)$ or `0`-KS `Path B` (§4.3).],
    [`R1` (3P local round)], [Irwin–Hall corner wrap $abs(u_0 + u_1) > 1 slash 2$], [`25.0%` coeff. failure as $Delta -> infinity$], [`2026/1058` divisible $q = Delta dot p_61$ 1-round `Po2` carry extraction (§5.1).],
    [`R2` (`2026/485` `evk`)], [Agreement iff $2(r_0 + r_1) < Delta$], [`661` passive / `88` active steps leak key], [`zero_error_halfspace_leakage`; exact carry cancellation + 4 errata fixes.],
    [`R_lift` ($FF_(p_61) -> ZZ_q$)], [$sum y_c = u + k_"lift" p_61$ ($k_"lift" in {0,1,2}$)], [$k_"lift" p_61 mod Delta != 0$ wipes next `Mult`], [Zero-oracle 3-party Riesel-61 7-bit top-slice lift (`516 * 127 = 2^16 - 4`, §5.2).],
    [`2025/1767` (GR PCS)], [$T'_i = -T_i => 2 T_i in (2)$ nilpotent], [Interpolation non-invertible in $"GR"(2^64, d)$], [`wu2025_char2_bug_and_teichmuller_fix`; Teichmüller $T'_i = zeta T_i$; use `p61`.],
    [`Hole B` (`2025/1905`)], [Approx. $Pi_"rg"$ slack $B' approx 27.7 sqrt(ell_h) 2^(w-1)$], [Forges $y' = y - 1, tilde(s)' = tilde(s) + Q$], [`symphony_approx_slack_forgery`; Epoch-Wide Exact `D1b` LogUp (§6.2).],
  ),
  caption: [Cryptanalytic falsifiers and primary-source bugs uncovered, verified in Python/Lean 4, and repaired in this work.],
) <falstbl>

Our primary-source audit of `2026/485` [KLLL26] additionally caught four specification bugs: (i) Construction 8 Eq. (5) flips signs to evaluate $"ct"_(s,x) dot (1, s)^top = -Delta(x, s x)^top + "err"$ (`okdm_2026_485_sign_erratum`), fixed by restoring `BKS19` signs; (ii) Algorithm 3 divides `ClearCoeff` by $2^S$ instead of $2^(log_2 S) = S$ (fixed on shares via exact floor identity $floor((u_0 + S w) slash S) - floor(u_0 slash S) = w$); (iii) §5.7 `SIMDMultTag` writes $x share(x)_1 + y share(y)_1$ for cross-term $x share(y)_1 + y share(x)_1$; and (iv) Construction 1 omits pre-rounding masking when $2 log_2 p < log_2 q$ (`168 < 266` bits), fixed at zero wire cost by adding $"PRF"_q (K, "id")$ prior to division. Separately, we mechanized the characteristic-2 zero-divisor bug in Wu et al. (`2025/1767`) [WZD+25] together with its Teichmüller $T'_i = zeta T_i$ unit inverse `0xaaaaaaaaaaaaaaab` $dot (2 + U)$ (`wu2025_char2_bug_and_teichmuller_fix`), and the Gentry–Szydlo autocorrelation leak $N h bar(h) equiv g bar(g) - delta h bar(h) (mod q)$ on ultraflat Littlewood NTRU secrets [GS02] (`f076_ultraflat_ntru_autocorrelation_leak`).

= Odd-Conductor Traced-Axis Matrix-HSS

== Enforcing coprime odd conductors via $C_127^((7))$

To defeat `Falsifier C2` at matrix dimensions $d <= 256$, we replace power-of-two $W^kappa + 1$ with an *odd-conductor* abelian number ring $cal(O)_W$ satisfying $gcd(2 n_Y, cond(cal(O)_W)) = 1$. Let $K = QQ(zeta_127)$ ($deg = 126$, prime conductor $127$), whose Galois group $Gal(K slash QQ) tilde.equiv (ZZ slash 127 ZZ)^times tilde.equiv C_126$ is generated by $sigma : zeta_127 |-> zeta_127^3$. Letting $H_7 = chevron.l 3^18 mod 127 chevron.r$ be the unique subgroup of order $7$, its fixed subfield $M = K^(H_7)$ has degree $deg_W = 126 slash 7 = 18$ and ring of integers $cal(O)_W = C_127^((7)) = ZZ[zeta_127]^(H_7)$ spanned by the normal integral Gaussian-period basis $eta_j = sum_(u in H_7) zeta_127^(3^j u)$ ($0 <= j < 18$) [PP25, HLS+26].

#definition("repaired bivariate TM-HSS ring", src: [`custody.rs`, `TracedMatrixHss.lean`])[
  For matrix size $d <= 256$, set $n_Y = max(d, 256) = 256$ and define:
  $ R_"sec" := cal(O)_W [Y] slash (Y^(n_Y) + 1), quad R'_q := (cal(O)_W slash q cal(O)_W)[X, Y] slash (X^d + 1, Y^(n_Y) + 1). $
  Because $gcd(2 n_Y, 127) = gcd(512, 127) = 1$, $QQ(zeta_512)$ and $M$ are linearly disjoint over $QQ$, so $R_"sec"$ is the full ring of integers of a single irreducible number field of RLWE dimension $N_"sec" = 18 times 256 = "4,608"$ (giving $> 135$-bit post-quantum security at $log_2 q approx 88$). Alternative coprime instantiations are $C_127^((3))$ ($deg_W = 42, n_Y = 128, N_"sec" = "5,376"$) and $ZZ[W] slash (Phi_51 (W))$ ($deg_W = 32, n_Y = 128, N_"sec" = "4,096"$).
]

Because $127 mid (p_61 - 1)$ (`eta127_primitive_order_127`) and $(2^27 mod 127) = 2^6 = 64 in H_7$ ($64^7 = 2^42 = (2^7)^6 equiv 1 (mod 127)$!), $cal(O)_W$ splits completely into 18 degree-1 CRT slots modulo *both* $p_61$ and $Delta = 2^27$! In the normal period basis, bilinear multiplication has small $ell_infinity$ noise expansion $gamma_eta (C_127^((7))) = 239$, whereas a uniform ternary secret $s <- {-1, 0, 1}^("4,608")$ requires zero entropic zero-padding.

== Traced-axis commutation and restoration laws

Lift $u, v in R'_q$ into $R''_q = cal(O)_(W,q)[X, Y, Z] slash (X^d + 1, Y^(n_Y) + 1, Z^(n_Y) + 1)$ and define normalized trace contraction:
$ (u cstar v)(X, Y) := frac(1, n_Y) Tr_Z (u(X, Z) dot v(Y^(-1), Z^(-1))) = coeff_(Z^0) (u(X, Z) dot v(Y^(-1), Z^(-1))). $
Because off-diagonal monomials $Z^k$ ($1 <= k < n_Y$) have multiplication-operator trace zero (`ringTraceNegacyclic_eq_n_mul_zero`), $(1 slash n_Y) Tr_Z$ equals $coeff_(Z^0)$ *division-free over $ZZ$*, making $cstar$ valid over even-factor composite moduli $q = 2^27 dot p_61$ where $gcd(n_Y, q) != 1$. Encoding right-hand matrix $B$ via zero-multiply row conjugation $tilde(v)_B (X, Y) = sum_(j,k) B_(j,k) X^(-j) Y^k$ reduces $(u_A cstar tilde(v)_B)$ to the plain matrix product $A B^top$ with *zero NTTs*.

#theorem("traced-axis commutation and secret restoration", src: [`traceMul_eq_matmul_transpose`, `negacyclic_adjoint`, `traced_axis_hss_commutes`])[
  Place the secret polynomial on the *second (traced) axis* $s(Y) in R_("sec", q)$. Then for all $u, v in R'_q$:
  1. *(T1a, Traced-Axis Transfer):* $(s(Y) dot u) cstar v = u cstar (s(Y^(-1)) dot v)$.
  2. *(T1b, Left Pull-Out):* $(s(X^(-1)) dot u) cstar v = s(X^(-1)) dot (u cstar v)$.
  3. *(T1c, Right-to-Traced Restoration):* $u cstar (s(X^(-1)) dot v) = s(Y) dot (u cstar v)$.
]

_Proof._ Under $(u(X, Y), v(X, Y)) |-> (u(X, Z), v(Y^(-1), Z^(-1)))$ in commutative $R''_q$: in (T1a), $(s(Y) u)(X, Z) = s(Z) u(X, Z)$ while $(s(Y^(-1)) v)(Y^(-1), Z^(-1)) = s((Z^(-1))^(-1)) v(Y^(-1), Z^(-1)) = s(Z) v(Y^(-1), Z^(-1))$, so both sides extract $coeff_(Z^0)$ of the identical polynomial (`traced_axis_hss_commutes`, proved in Lean 4 for arbitrary `n` via `negacyclic_adjoint` on `traceMul u v = U V^top`). In (T1b), $s(X^(-1))$ has $Z$-degree zero and pulls out of $coeff_(Z^0)$. In (T1c), substituting $X |-> Y^(-1)$ maps $s(X^(-1)) |-> s((Y^(-1))^(-1)) = s(Y)$, which has $Z$-degree zero and pulls out onto the traced-axis secret $s(Y)$. $square$

#figure(
  kind: image, supplement: [Figure],
  {
    set text(size: 7.6pt)
    set par(justify: false, leading: 0.38em)
    stack(dir: ttb, spacing: 4pt,
      panel([
        *Closed-Loop `Type-Y` Contraction (`T1a` + `T1c`, `0` NTTs):*\
        Share $t_c = (share(u)_c, share(s(Y) u)_c)$ contracts against $"ct"(B) = ((b_0, a_0), (b_1, a_1))$ under $s(Y^(-1))$:\
        $sum_c (t_(c,0) cstar b_0 + t_(c,1) cstar a_0) = u cstar (b_0 + s(Y^(-1)) a_0) = Delta (u cstar tilde(v)) + u cstar e_0$;\
        $sum_c (t_(c,0) cstar b_1 + t_(c,1) cstar a_1) = u cstar (Delta s(X^(-1)) tilde(v) + e_1) = Delta s(Y)(u cstar tilde(v)) + u cstar e_1$.
      ]),
      grid(columns: (1fr, 1fr), gutter: 4pt,
        panel([
          *Transpose `Path A` (2D Seeded KS):*\
          $tau : (X <-> Y)$ yields $share(s(X) u^top)$.\
          2D $b_"ks" + s(X) a_"ks" (X,Y) = Delta s(Y) + e_"ks"$\
          (`32 B` PRG seed, `~352 KiB`, fixes `T2b`).
        ]),
        panel([
          *Transpose `Path B` (`0` KS, Kim26):*\
          First-axis trace $w cstarX v = coeff_(Z^0)(w(Z,X) v(Z^(-1),Y^(-1)))$:\
          $w cstarX (s(Y^(-1)) v) = s(Y)(w cstarX v)$\
          (`0` key-switches, `0` evaluation keys).
        ]),
      ),
    )
  },
  caption: [Secret movement in `TM-HSS`: `Z`-axis trace cancels $s(Y)$ against $s(Y^(-1))$, while $s(X^(-1))$ restores `Type-Y` $s(Y)$ invariants across chained GEMMs and transposes.],
) <tmfig>

== Protocol, transpose paths, and Cross-Axis KDM-RLWE

#protocol("odd-conductor TM-HSS", src: [`traced_matrix_hss_projected_epoch.py`, `custody.rs`])[
  1. *`Setup(1^lambda)`*: Sample $s <- {-1, 0, 1}^(N_"sec")$ in $R_"sec" = C_127^((7))[Y] slash (Y^(n_Y) + 1)$.
  2. *`Encrypt(B)`*: Form $tilde(v) = tilde(v)_B (X, Y)$. Sample 2D masks $a_0, a_1 <- R'_q$ and short Gaussian/cbd errors $e_0, e_1$, outputting $"ct"(B) = ((b_0, a_0), (b_1, a_1))$ with $b_0 + s(Y^(-1)) a_0 equiv Delta tilde(v) + e_0 (mod q)$ and $b_1 + s(Y^(-1)) a_1 equiv Delta s(X^(-1)) tilde(v) + e_1 (mod q)$. *(At a vector crossing $p_t = S_(t-1)^top k_t$, $"ct"_1$ is omitted and $(b_0, a_0)$ is projected via trace weights $L_0$ of $C_127^((7))$ to stride $d + N_"sec"$, costing `2` local dot-product sweeps per row instead of `4` GEMMs.)*
  3. *`Mult(t_c, ct(B))`*: Custodian $c$ computes $w_(c,m) = t_(c,0) cstar b_m + t_(c,1) cstar a_m mod q$ ($m in {0, 1}$) in `4` $ZZ_q$ GEMMs (`0` NTTs), then runs §5's rounding + lift to restore noiseless `Type-Y` shares of $U B^top$.
  4. *`Transpose` ($tau : X <-> Y$)*: Locally swap indices $u(X, Y) |-> u(Y, X)$ (`0` arithmetic ops), turning `Type-Y` into `Type-X` $share((1, s(X)) u^top)$. Restore `Type-Y` via *`Path A`* (multiply $share(s(X) u^top)$ by full-2D PRG-seeded $b_"ks" (X, Y) = Delta s(Y) - s(X) a_"ks" (X, Y) + e_"ks"$, `~352 KiB`) or *`Path B`* [Kim26] (contract directly via $(w cstarX v)(X, Y) = coeff_(Z^0)(w(Z, X) v(Z^(-1), Y^(-1)))$ against a connector ciphertext under $s(X^(-1))$ with `0` key-switch keys, @tmfig).
]

*Why Cross-Axis KDM security must be stated explicitly.* In univariate BKS19 [BKS19], encrypting $Delta s dot x$ under $s$ reduces to plain RLWE when $x$ is public via anti-circulant reparameterization $b + s(a - Delta x) = e$. Here, $"ct"_1$ encrypts $Delta s(X^(-1)) tilde(v)$ under $s(Y^(-1))$, and fixed 2D `Path A` encrypts $Delta s(Y) = sum_j Delta s_j Y^j$ under $s(X)$. Because $s_j$ is a *coefficient-linear / cross-axis* image of $s$ rather than a ring multiple of $s(X)$, anti-circulant absorption does not apply.

#assumption("Cross-Axis KDM-RLWE (`KDM-2D`)")[
  For $s <- {-1, 0, 1}^(N_"sec")$ in $R_"sec"$ ($gcd(2 n_Y, cond(cal(O)_W)) = 1$, $N_"sec" >= "4,096"$), polynomial-many samples $(a_i, b_i = -s(Y^(-1)) a_i + Delta Phi_i (s) + e_i) in (R'_q)^2$—where $a_i <- R'_q$ is uniform, $e_i$ has standard RLWE error width, and $Phi_i (s) in {s(X^(-1)) tilde(v)_i, s(X)}$—are computationally indistinguishable from uniform over $(R'_q)^2$.
]

For bounded-depth pipelines of length $L$, replacing $s$ with an acyclic leveled key chain $s_0 -> s_1 -> dots -> s_L$ eliminates `KDM-2D` completely, reducing security to standard worst-case ideal-lattice RLWE over $R_"sec"$ by a routine hybrid argument. Unbounded continual learning over a fixed secret share requires circularity—just as FHE bootstrapping does—and relies on `KDM-2D`.

*Comparison with 1D reversed-column `M1`, Module-GEMM `M2`, and literature.* We also formalize our best univariate baseline `M1` in `TracedMatrixHss.lean`: encoding $W in ZZ^(d times d)$ as $hat(E)_W (X) = sum_(i,j < d) W_(i,j) X^((i+1)d - j)$ extracts *both* forward $W x$ (at $X^((i+1)d)$) and transpose $W^top q$ (at $X^(d^2 + d - j)$) from the *unchanged* state share (`reversed_col_dual_readout`), while rank-1 outer products satisfy $P_(beta k) (X) P_u (X) = hat(E)_(beta k u^top) (X)$ with zero off-grid interference (`reversed_col_rank1_update`). Note that Lean states `reversed_col_*` in $ZZ[X]$; deploying `M1` without negacyclic wrap at $d = 128$ ($2 d^2 = "32,768"$) requires ring degree $N = "32,768"$ (`3`-prime NTT in `benches/`), which is precisely the transform bottleneck `TM-HSS` eliminates. @schemetbl and @sectbl compare Matrix-HSS families and concrete post-quantum lattice security parameters.

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.45fr, 1.35fr, 0.95fr, 0.85fr, 1.15fr, 1.05fr),
    [*Construction ($d = 128$)*], [*Ring / Transform*], [*Secret $N_"sec"$*], [*Eval / Relin Key*], [*Chained $128^2$ MatMul*], [*Transpose $U^top$ Cost*], table.hline(),
    [Gentry–Lee FHE [GL25]], [$R'_Q$ (`244b` RNS, 3D NTT)], [`32,256` tern.], [`560 MiB` (`Switch_big`)], [`4` GEMMs + `2` `Switch_big`], [`1` `Switch_big` (`~1.6 s`)],
    [Interval SIMD-HSS [KLLL26]], [$ZZ_q[X] slash (X^16384+1)$, 1D NTT], [`16,384` zero-pad], [`~6 MiB` (`CC`+`CA`)], [`64` `Mult`s + $O(d)$ `Aut`s], [$O(d)$ key-switches],
    [Tensor SIMD-HSS [Kim26]], [$R_(512 dot 243)$, `124k` FFT], [`41,472` tern.], [`~14.2 MiB` (`540b` $q$)], [`128` `Mult`s + $O(d log N)$ `Aut`], [$O(log N)$ `Aut`s],
    [1D Reversed-Col `M1`], [$ZZ_q[X] slash (X^32768+1)$, 1D NTT], [`32,768` tern.], [`0 B` (crossing)], [`3` `32k`-NTT muls / cust.], [`0` ops (`Q_q` dual poly)],
    [Module-GEMM `M2`], [$R_(0,q)^(d times d)$ ($n_0=4096$)], [`4,096` tern.], [`0 B` / `0.13 MiB` `pd`], [$4 d^2$ NTTs + `3–4` GEMMs], [`0` ops (index swap)],
    [*Odd-Cond. `TM-HSS` (Ours)*], [*$C_127^((7))[X,Y]$, `0` NTTs*], [*`4,608` tern.*], [*`0 B` (`B`) / `0.35 MiB` (`A`)*], [*`4` pure $ZZ_q$ GEMMs (`2` MV)*], [*`0` ops + `0` KS (`Path B`)*],
  ),
  caption: [Structural comparison across Matrix-FHE and Matrix-HSS families at matrix dimension $d = 128$ ($lambda >= 128$).],
) <schemetbl>

#figure(
  tbl(
    (1.4fr, 0.65fr, 0.65fr, 0.75fr, 1.15fr),
    [*Ring Instantiation*], [*$N_"sec"$*], [*$log_2 q$*], [*$gcd(2n_Y, c)$*], [*PQ Security (BKZ)*], table.hline(),
    [*Broken* $W^32+1, Y^128+1$], [`4,096`#super[‡]], [`88 b`], [`64 != 1`], [*`< 15 b` (`C2` -> dim 128!)*],
    [$Phi_51 (W), Y^128+1$], [`4,096`], [`88 b`], [`1` ($c=51$)], [`> 135 b` (`SubChunk-2`/`WY`)],
    [*$C_127^((7)), Y^256+1$ (Default)*], [*`4,608`*], [*`88 b`*], [*`1` ($c=127$)*], [*`> 152 b` (`SubChunk-2`/`WY`)*],
    [$C_127^((3)), Y^128+1$ (`125b`)], [`5,376`], [`125 b`], [`1` ($c=127$)], [`> 136 b` (`SubChunk-6`)],
  ),
  placement: top,
  caption: [Lattice-estimator primal/dual BKZ security of secret rings $R_"sec"$. #super[‡]Nominal degree collapses under `Falsifier C2`.],
) <sectbl>

= Zero-Oracle 3-Party Rounding and Share Lift

== Divisible-modulus `Po2` carry rounding (`2026/1058`)

To eliminate `Falsifier R1` and `Falsifier R2` across three custodians, we choose divisible modulus $q = Delta dot p_61$ with $Delta = 2^k$ ($k in {27, 28, 64}$). Suppose custodians hold additive shares $x_0, x_1, x_2 in ZZ_q$ of $Delta m + e_"signed"$ with $abs(e_"signed") < Delta slash 4$, biased locally by $x'_0 = (x_0 + Delta slash 4) mod q$ so $e' = e_"signed" + Delta slash 4 in [0, Delta slash 2)$. Over $ZZ$, $x'_0 + x_1 + x_2 = Delta m + e' + k_"wrap" (Delta p_61)$ for some $k_"wrap" in {0, 1, 2}$.

#theorem("divisible-modulus carry cancellation", src: [`damgard_divisible_modulus_carry_rounding`])[
  For any $Delta > 0, t > 0$, and $z_0 + z_1 + z_2 = x + k (Delta t)$ over $NN$, letting $q_c = floor(z_c slash Delta)$, $r_c = z_c mod Delta$, and $c = floor((r_0 + r_1 + r_2) slash Delta)$ satisfies $c <= 2$ and $(q_0 + q_1 + q_2 + c) mod t = floor(x slash Delta) mod t$, cancelling $k$ identically.
]

Lean 4's `damgard_divisible_modulus_carry_rounding` proves the exact Euclidean carry identity. Computing $c$ securely *without* an oracle that sees $r_0, r_1, r_2$ uses Damgård et al.'s 1-round `Po2` conversion [DKOP26]: offline, a silent Ring-LPN Pseudorandom Correlation Generator (`PCG`) over Galois rings (`2025/1223` [LXYY25]—chosen specifically over constant-locality Goldreich `NC^0` maps because `F378` Corollary C.2 inverts $d$-local maps in $2^(o(n))$ time) deals shares of uniform $r in [0, Delta slash 2)$ and $b in {0, 1}$ across both $ZZ_Delta$ and $FF_(p_61)$. Online, custodian $c$ broadcasts the `27`-bit masked remainder $z_c = (x'_c + [r + (Delta slash 2) b]_Delta) mod Delta$ (`1` round). From $z_"pub" = sum_c z_c mod Delta$, parties read $b' = msb(z_"pub") = msb(e' + r) xor b$ and $y_"low" = z_"pub" mod (Delta slash 2)$, form $[e']_(p_61) = y_"low" + (Delta slash 2)[b xor b']_(p_61) - [r]_(p_61)$ locally (where $[b xor b'] = [b]$ if $b' = 0$ else $1 - [b]$), and output $y_c = (x'_c - [e']_(p_61)) dot Delta^(-1) mod p_61$. Because $e' + r in [0, Delta)$, no bit of $e'$ leaks ($0$ cliff TVD over unbounded steps).

== Closing the 3-party share-lift gap (`Falsifier R_lift`)

A critical subtlety missed by naive prototypes (`Falsifier R_lift`) arises when lifting rounded shares $y_0, y_1, y_2 in [0, p_61)$ of $u_t = v_t - p_t in [-B, B]$ ($B <= 2^48$) back into $ZZ_q$ ($q = 2^27 p_61$) for the next step. Over $ZZ$, $y_0 + y_1 + y_2 = u_t + k_"lift" p_61$ with $k_"lift" in {0, 1, 2}$. Because $p_61 = 127 dot 2^54 + 1 equiv 1 (mod 2^27)$, feeding unadjusted $(y_c mod 2^27, y_c)$ into $ZZ_q$ shifts the $mod 2^27$ CRT limb by $+k_"lift" != 0$, corrupting subsequent multiplications by uniform $k_"lift" dot a mod q$! (In 2-of-2 BKS sharing, centered shares wrap with probability $<= 2 B slash p_61 < 2^(-12)$, or $< 2^(-40)$ at $B <= 2^20$; at 3 parties, $k_"lift" in {0, 1, 2}$ occurs with probability $approx 1$.)

We eliminate any trusted reshare oracle via an exact algebraic consequence of Riesel-61's structure $p_61 = 127 dot 2^54 + 1$:

#protocol("zero-oracle Riesel-61 top-slice share lift & Beaver update", src: [`custody.rs:lift_round1_vec..lift_finish_vec`])[
  Given 3-party shares $y_0, y_1, y_2 in FF_(p_61)$ of $u in [-2^50, 2^50)$ and preprocessed lift tuple $(["pad"]_(2^16), [r_ell]_(2^43), [b_ell]_(2^43), [r_k]_Delta, [2^16 r_k]_(2^43))$ ($r_ell in [0, 2^15), b_ell in {0, 1}, r_k in ZZ_Delta$):
  1. *Top-slice scaling:* Party $0$ sets $y'_0 = (y_0 + 2^51) mod p_61$ ($y'_1 = y_1, y'_2 = y_2$), so $u' = u + 2^51 in [0, 2^52)$ and $sum_c y'_c = u' + k_"lift" (127 dot 2^54 + 1)$. Writing $y'_c = 2^54 h_c + ell_c$ ($h_c = y'_c >> 54 in [0, 127], ell_c < 2^54$) gives $sum_c h_c = 127 k_"lift" - delta_ell$ where $delta_ell = floor((sum_c ell_c - u' - k_"lift") slash 2^54) in {0, 1, 2}$.
  2. *`516 × 127 = 2^16 - 4` quotient isolation:* Party $c$ locally forms $x_("lift", c) = (516 h_c + bb(1)_[c=0] dot 2^14) mod 2^43$. Summing over $c in {0, 1, 2}$ yields:
     $ sum_(c=0)^2 x_("lift", c) = 516(127 k_"lift" - delta_ell) + 2^14 = 2^16 k_"lift" + underbrace((2^14 - 4 k_"lift" - 516 delta_ell), e_"lift" in [15344, 16384] subset [0, 2^15)). $
  3. *2-round masked carry open:* Parties open $z_ell = sum_c (x_("lift", c) + ["pad"]_(2^16)) mod 2^16$ (`2 B`/party), reconstruct $[e_"lift"]_(2^43)$ from $z_ell$ and $([r_ell], [b_ell])$, open $2^16 (k_"lift" + r_k) = sum_c (x_("lift", c) - [e_"lift"]_(2^43) + [2^16 r_k]_(2^43)) mod 2^43$, shift right by $16$ to obtain $[k_"lift"]_Delta = (k_"lift" + r_k) - [r_k]_Delta$, and output exact CRT shares $share(u)_(q, c) = ((y_c - [k_"lift"]_(Delta, c)) mod Delta, y_c)$.
  4. *Beaver rank-1 dual-share update:* To update $share(s(Y) S_t)_q += beta_t share(u_t)_q times.o share(s(Y) k_t)_q$ under `G-EncQuery` without revealing $u_t$ or $s$, custodians consume one preprocessed outer-product triple $([a_u], [b_"sk"], [a_u times.o b_"sk"])$, opening only masked $(u_t - a_u, s(Y) k_t - b_"sk")$.
]

#figure(
  tbl(
    (1.6fr, 0.7fr, 0.7fr, 1.05fr, 1.15fr),
    [*Crossing Regime ($H=16, d=128$)*], [*Parties*], [*Rounds*], [*Scalars / Step*], [*Online Wire / Step*], table.hline(),
    [Threshold BFV `E2S`+`S2E` (`HoistedB61`)], [`2-of-3`], [`2`], [`786,432` (`32` cts)], [`~5,376 KiB`],
    [2-Server BKS `TM-HSS` (centered lift)], [`1-of-2`], [`0` / `1`], [`4,096` (`p_t, y_t`)], [`0`–`32.0 KiB`],
    [3P `TM-HSS` (`G-Pub`: `Po2` + Riesel lift)], [`2-of-3`], [`3`], [`4,096` + `2,048`], [`84.0 KiB` (`64×` < BFV)],
    [3P `TM-HSS` (`G-EncQuery` + Beaver upd.)], [`2-of-3`], [`4`], [`6,144` + Beaver], [`~1,216 KiB` (`4.4×` < BFV)],
  ),
  placement: top,
  caption: [Online crossing rounds, scalar counts, and wire traffic across 16 heads.],
) <crosstbl>

@crosstbl compares crossing traffic across regimes: under `G-Pub`, online wire drops `64×` in bytes (`>128×` in scalar count) relative to threshold BFV while maintaining zero trusted-party plaintext exposure.

= Reverse-Time Adjoint Verification and Exactness

== $O(d^2 + T d)$ rank-one backward adjoint verifier

Proving $T$ transitions $S_t = alpha_t S_(t-1) + beta_t k_t u_t^top$ and readouts $p_t = S_(t-1)^top k_t$, $y_t = S_t^top q_t$ directly inside a SNARK commits $T d^2$ intermediate state scalars per head (`1,048,576` scalars/head at $T = 64, d = 128$). Instead, custodians commit *only* boundary matrices $(S_0, S_T) in (FF_(p_61)^(d times d))^2$ and 1D step vectors ${(alpha_t, beta_t, k_t, v_t, p_t, u_t, q_t, y_t)}_(t=1)^T$ (`128×` fewer state witnesses). After commitment, Fiat–Shamir squeezes random probe vectors $r, w <- E^d$ and step weights $lambda_1, dots, lambda_T, mu_1, dots, mu_T <- E$ over $E = "B61Ext5"$.

#theorem("projected-state and rank-1 reverse-time adjoint", src: [`adjoint_projected_gdn_identity`, `matInner_outerProd_eq_vecDot_matVec`, `adjoint_rank1_probe_matvec_step`])[
  Let $S_0^"true" := S_0$ and $S_t^"true" := alpha_t S_(t-1)^"true" + beta_t k_t u_t^top$ ($1 <= t <= T$). Define:
  1. *Forward terminal scan ($O(d^2 + T d)$):* $z_0 = S_0^top r in E^d$, $z_t = alpha_t z_(t-1) + beta_t inner(k_t, r) u_t$, checking $z_T =^? S_T^top r$.
  2. *Reverse-time rank-1 adjoint scan ($O(d^2 + T d)$):* Set $m_0 := mu_1 k_1$, $m_t := lambda_t q_t + mu_(t+1) k_(t+1)$ ($1 <= t < T$), $m_T := lambda_T q_T in E^d$, propagate $a_T := m_T$ and $a_(t-1) := m_(t-1) + alpha_t a_t$ for $t = T, dots, 1$, and check:
     $ sum_(t=1)^T (lambda_t inner(y_t, w) + mu_t inner(p_t, w)) =^? a_0^top (S_0 w) + sum_(t=1)^T beta_t inner(k_t, a_t) inner(u_t, w). $
  Then: (i) *Completeness* holds identically over $ZZ$ and $E$ without materializing $S_1, dots, S_(T-1)$; and (ii) *Soundness:* combined with $u_t = v_t - p_t$, if any $p_(t^*) != (S_(t^*-1)^"true")^top k_(t^*)$, $y_(t^*) != (S_(t^*)^"true")^top q_(t^*)$, or $S_T != S_T^"true"$—*even if an adaptive cheating prover re-propagates $u_(t^*), S_(t^*..T), y_(t^*..T), S_T$ consistently from a false $p_(t^*)^*$ (`Falsifier P1`)*—the verifier rejects except with probability $<= 2 slash abs(E) approx 2^(-303.94)$ over random $(r, w, lambda, mu)$.
]

_Proof._ By summation by parts (`adjoint_projected_gdn_step_identity` and `adjoint_projected_gdn_identity` in `CarryRoundingAndFolding.lean`), for any matrix probes $M_0, dots, M_T$ with backward matrix adjoint $A_(t-1) = M_(t-1) + alpha_t A_t$ ($A_(T+1) = 0$),
$ sum_(t=0)^T inner(S_t^"true", M_t)_F = inner(S_0, A_0)_F + sum_(t=1)^T beta_t inner(k_t u_t^top, A_t)_F. $
Choosing shared-right-factor rank-1 probes $M_t = m_t w^top$ forces every matrix adjoint $A_t = a_t w^top$ to have *rank 1*, collapsing $inner(k_t u_t^top, a_t w^top)_F = inner(k_t, a_t) inner(u_t, w)$ (`matInner_outerProd_eq_vecDot_matVec` and `adjoint_rank1_probe_matvec_step`) and reducing $O(T d^2)$ matrix propagation to the $O(T d)$ vector scan $a_(t-1) = m_(t-1) + alpha_t a_t$. For soundness, let $t^*$ be the *first* step where $(Delta p_t, Delta y_t) := (p_t - (S_(t-1)^"true")^top k_t, y_t - (S_t^"true")^top q_t) != (0, 0)$ (where $S_t^"true"$ is defined from the committed $(S_0, u_1, dots, u_T)$). Even if a cheating prover sets $u_(t^*) = v_(t^*) - p_(t^*)^*$ and updates all subsequent states honestly from $u_(t^*)$, $S_(t^*-1)^"true"$ is already fixed before $t^*$, so $Delta p_(t^*) != 0$! Thus $sum_t (lambda_t Delta y_t + mu_t Delta p_t)$ is a nonzero linear polynomial in $(lambda, mu)$ whose inner product with $w$ vanishes with probability $<= 2 slash abs(E)$ by Schwartz–Zippel; independently, $z_T - S_T^top r = (S_T^"true" - S_T)^top r$ vanishes for $S_T != S_T^"true"$ with probability $<= 1 slash abs(E)$. Once $p_t$ is pinned at every step, $u_t = v_t - p_t$ uniquely pins $S_t^"true"$ by forward induction. $square$

*Scope note on Lean mechanization, `Falsifiers P1–P4`, and QROM soundness.* Lean 4 mechanizes the universal algebraic completeness and rank-1 reduction identities (`adjoint_projected_gdn_identity`, `matInner_outerProd_eq_vecDot_matVec`, `adjoint_rank1_probe_matvec_step`), while the Schwartz–Zippel inductive soundness bound above holds relative to binding commitments on $(S_0, S_T)$ and the step vectors. @tampertbl summarizes the four adversarial forgery classes verified deterministically in both `traced_matrix_hss_projected_epoch.py` and `bench_hfhss.rs`. Note a subtle bug caught during our hostile audit: an earlier benchmark checked only `y_t` readouts (`mu_t = 0`), which fails to catch `P1` if an attacker forges $p_(t^*)^*$ and consistently updates $S_(t^*..T)$; sampling nonzero `mu_t <- B61Ext5` binds *both* $p_t$ and $y_t$. Under `[CDHZ25]` multi-round QROM state-restoration soundness at $Q_"qrom" = 2^64$ quantum oracle queries (requiring round-by-round error $<= 2^(-264.4)$), $abs(E) approx 2^304.94$ eliminates all *algebraic* sumcheck/adjoint error terms; the PCS *query* phase error $(1 - delta)^q$ is independent of $abs(E)$ and is discharged by unique-decoding query counts in `WhirPcs61`.

#figure(
  tbl(
    (1.15fr, 1.85fr, 1.35fr),
    [*Adversarial Class*], [*Cheating Prover Strategy ($T = 64$)*], [*Catch Mechanism & Soundness*], table.hline(),
    [`P1` (Adaptive `p_t`)], [Forge $p_(t^*)^* = p_(t^*) + delta$, recompute $u_(t^*), S_(t^*..T), y_(t^*..T), S_T$ honestly], [Caught at first deviation $t^*$ by $mu_(t^*) inner(Delta p_(t^*), w) != 0$ ($<= 2^(-303.9)$).],
    [`P2` (Mid-epoch `y_t`)], [Flip 1 LSB of $y_(29, 7)$ while keeping $S_0, S_T$ unchanged], [Caught by backward scan $lambda_29 inner(Delta y_29, w) != 0$ (`100%` in self-test).],
    [`P3` (Boundary `S_T`)], [Perturb $S_T [13, 91] += 1$ without altering readouts $y_(1..T)$], [Caught by forward scan $z_T != S_T^top r$ ($<= 2^(-304.9)$).],
    [`P4` (Cross-step cancel)], [Inject opposite errors $+delta, -alpha_(t+1) delta$ across two steps], [Random independent $(lambda_t, mu_t) <- E^T$ break algebraic cancellation.],
  ),
  placement: top,
  caption: [Adversarial tamper-rejection matrix for the combined forward-projection and reverse-time rank-1 adjoint verifier.],
) <tampertbl>

== Epoch folding (`Symphony` $Phi_81$) and closing `Hole B`

To prove the $O(T d)$ vector dot products and `27`-bit carry/remainder range bounds across $T$ steps without embedding Fiat–Shamir hashes inside R1CS circuits, we instantiate Chen's Commit-and-Open high-arity lattice folding (`Symphony`, `2025/1905` [Che25]) over $p_61$, closing two soundness seams:

1. *1-shot field folding over inert $Phi_81 (X) = X^54 + X^27 + 1$:* Over $p_61 = 127 dot 2^54 + 1$, power-of-two $X^64 + 1$ splits completely into 64 linear factors, breaking `[LS18]` ternary difference invertibility. Because $p_61 equiv 2 (mod 9)$, $Phi_81 (X) = X^54 + X^27 + 1$ is *irreducible* over $FF_(p_61)$, making $R_(p_61, Phi_81) tilde.equiv FF_(p_61^54)$ a field in which every nonzero challenge difference in ${-3, dots, 3}^54$ ($abs(S) = 7^54 approx 2^151.6$) is unconditionally invertible, and monomial table polynomial $t_Phi (X) = -sum_(i=1)^26 i X^(54 - i)$ gives exact signed constant-term extraction (`mulPhi81_monomial_reduction_sound`, `phi81_monomial_constant_term_lookup`).
2. *Closing `Hole B` approximate-slack quotient forgery via Epoch-Wide `D1b` LogUp:* Integer rescaling relations $t P = Q y + s$ fail completely under wrapping `u64` arithmetic (`hole_b_u64_wrap_counterexample`) and require exact remainder bounds $0 <= s < Q$ (`exact_euclid_quot_rem_unique`). Crucially, `Symphony`'s built-in projection range proof $Pi_"rg"$ only extracts relaxed bounds $norm(d'_m) <= B' approx 27.7 sqrt(ell_h) 2^(w-1) >> 2^w$: `symphony_approx_slack_forgery` proves universally that whenever $B' >= 2 dot 2^w$, a cheating prover can forge $y' = y - 1$ and $s' = s + Q$ by absorbing the base-$2^w$ digits of $Q$ into $d'_m$! We seal `Hole B` with zero slack by decomposing remainders into `20`-bit digits and accumulating multiplicities across all $T$ steps into *one shared table* `mult_epoch[0 .. 2^20)` (size independent of $T$), checked via a single batched `B61Ext5` LogUp sumcheck.

== Reconciling fixed-point exactness with HSS noise (`P5–P7`)

In fixed-point `GDN` ($alpha_t = tilde(alpha)_t slash s_alpha$ with $s_alpha = 2^(b_alpha) = 64, b_alpha = 6$), three concrete traps govern how $S_t$ may be scaled:

#falsifier("P5, P6, and P7 — rank-d remainders, readout wrap, and HSS noise overflow", src: [`traced_matrix_hss_projected_epoch.py`])[
  1. *Per-step matrix rounding breaks rank-1 compression (`P5`):* Rounding all $d^2$ entries of $S_t$ every step ($s_alpha S_t = tilde(alpha)_t S_(t-1) + tilde(beta)_t k_t u_t^top - R_t$) produces a generically *full-rank* remainder $R_t$ ($rk(R_t) = d$ in `16/16` trials). Leaving $rho_t = R_t w$ uncommitted allows `100%` readout forgery (`P5b`); committing $R_t$ restores $O(T d^2)$ witnesses (`P5a`).
  2. *Readout dot-product wrap at $C = 8$ (`P6`):* Deferring matrix division across $C$ steps via $S_t^"num" = tilde(alpha)_t S_(t-1)^"num" + D_(t-1) tilde(beta)_t k_t u_t^top$ ($D_t = s_alpha^t$, so $R_t equiv 0$ inside the chunk) keeps $norm(S_8^"num")_infinity approx 2^57.9 < p_61 slash 2$, *yet* the readout dot product $abs(tilde(y)_8) = abs((S_8^"num")^top q_8)$ reaches $5.37 times 10^20 > p_61 slash 2$ (`470×` overflow!), wrapping modulo $p_61$.
  3. *Sub-chunk numerator growth vs. `TM-HSS` noise (`P7`):* Correctness of `TM-HSS.Mult` requires $norm(S_C^"num" cstar e)_infinity < Delta slash 4$. At $C = 6$, $norm(S_6^"num")_infinity approx 2^45..2^51$ satisfies $abs(tilde(y)_6) < 2^55.5 < p_61 slash 2$, *but* $norm(S_6^"num" cstar e)_infinity approx 2^50..2^58$ overflows compact $Delta = 2^27..2^28$ (`88–89b` $q$)!
]

#figure(
  kind: image, supplement: [Figure],
  {
    set text(size: 7.3pt)
    set par(justify: false)
    let row_bar(lbl, y_bits, e_bits, status) = (
      [#lbl],
      [#box(width: (y_bits / 72.0) * 100%, height: 6.5pt, fill: if y_bits < 60.0 { rgb("#2563eb") } else { rgb("#dc2626") }, radius: 1pt) #h(2pt) #y_bits b],
      [#box(width: (e_bits / 72.0) * 100%, height: 6.5pt, fill: if e_bits < 26.0 { rgb("#16a34a") } else if e_bits < 62.0 { rgb("#d97706") } else { rgb("#dc2626") }, radius: 1pt) #h(2pt) #e_bits b],
      [#status],
    )
    tbl(
      (0.75fr, 1.55fr, 1.55fr, 1.35fr),
      [*Chunk $C$*], [*Readout $log_2 abs(tilde(y)_C)$ (`<60b` $p_61$)*], [*HSS Noise $log_2 norm(S_C^"num" cstar e)_infinity$*], [*Admissible Regime*], table.hline(),
      ..row_bar([$C = 1$], 25.5, 20.2, [`88b` ($Delta = 2^27$) OK]),
      ..row_bar([$C = 2$], 31.5, 26.2, [`89b` ($Delta = 2^28$) `SubChunk-2`]),
      ..row_bar([$C = 4$], 43.5, 38.4, [Needs $Delta >= 2^41$ (`102b`)]),
      ..row_bar([$C = 6$], 55.5, 50.8, [`125b` ($Delta = 2^64$) `SubChunk-6`]),
      ..row_bar([$C = 8$], 68.9, 63.1, [*FAILS* (`P6` wraps $p_61$!)]),
    )
  },
  placement: top,
  caption: [Joint fixed-point readout magnitude ($b_alpha = 6, d = 128$) and `TM-HSS` contraction noise across deferred sub-chunk lengths $C$. `SubChunk-6` requires $Delta = 2^64$ ($q = 2^64 p_61$), while compact `88–89b` $q$ uses `SubChunk-2` or division-free `WY` epochs.],
) <budgetfig>

Enforcing *both* $C b_alpha + b_S + b_q + log_2 d < 60.98 L - 1$ and $norm(S_C^"num" cstar e)_infinity < Delta slash 4$ (@budgetfig) yields three consistent operating points: (1) *Compact `88–89b` (`SubChunk-2` / `WY`):* $q = 2^28 p_61$, $N_"sec" = "4,608"$ ($C_127^((7))$), supporting $C = 2$ or division-free Neumann `WY` representation $(I + L)^(-1)(V - K S_0^top)$ where $S_t$ rescales once per $T$-step epoch; (2) *2-Word `125b` (`SubChunk-6`):* $q = 2^64 p_61$ (`(u64, u64)` CRT), $N_"sec" = "5,376"$ ($C_127^((3))$), where $norm(S_6^"num" cstar e)_infinity < 2^59.8 < Delta slash 4 = 2^62$ and $abs(tilde(y)_6) < 2^55.47 < p_61 slash 2$ (`4.52b` margin, `0` intra-chunk drift), checkpointing $S_(6m)$ every 6 steps; and (3) *2-Limb `(p61, p_Sol61)` (`SubChunk-16`):* 122-bit base field with $C = 16$.

= Mechanized Verification and Evaluation

== Mechanized Lean 4 kernel audit (`42` `#guard_msgs` theorems)

We mechanized the algebraic core of `hfhss` in standalone Lean 4 (`leanprover/lean4:v4.35.0`, zero Mathlib or external dependencies, `~2,940` LOC across five files in `lean/Hfhss/`). Every exported theorem in @leantbl is wrapped in `#guard_msgs in #print axioms` inside `AuditAxioms.lean` so `lake build` fails if any `sorryAx` or custom `axiom` enters the dependency cone. All 42 theorems depend exclusively on standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`, with four computational `rfl` certificates depending on zero axioms).

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.15fr, 0.42fr, 2.55fr, 1.55fr),
    [*Lean 4 Module*], [*Count*], [*Representative `#guard_msgs`-Pinned Theorem Identifiers*], [*Scope & Explicit Boundary*], table.hline(),
    [`Riesel61.lean`], [`17`], [`mul_lt_p61_sq`, `mul_lt_two_pow_122`, `wire_concat_eq_arith_suffix_sums`, `telescoping_suffix_sum_identity`, `reduceP61_spec`, `reduceP61_eq_mod`, `reduceP61_eq_3way_of_lt_sq`, `i_p61_sq_add_one_mod`, `eta127_root_spec`, `eta127_primitive_order_127`, `nat_pow5_sub_self_mod5`, `mod5_eq_one_iff_pow5_mod5_eq_one`, `p61_sub_one_coprime_5`, `p61_pow5_sub_one_coprime_5`, `d_inv5_spec`, `reduceB61Ext5Deg8_eq_polyRem`, `reduceB61Ext5Deg8_euclid_identity`], [Proves `122b` suffix-sum wire reducer, order-4/127 roots, mod-5 S-box dichotomy, & `0`-mul `B61Ext5` polynomial remainder.],
    [`TracedMatrixHss.lean`], [`6`], [`traceMul_eq_matmul_transpose`, `negacyclic_adjoint`, `traced_axis_hss_commutes`, `first_axis_hss_counterexample`, `reversed_col_dual_readout`, `reversed_col_rank1_update`], [Proves universal `traceMul = U V^T`, `(T1a)` commutation, `T0` refutation, & `M1` dual readout in $ZZ[X]$ (`N >= 2d^2` wrap outside Lean).],
    [`CarryRoundingAndFolding.lean`], [`12`], [`damgard_divisible_modulus_carry_rounding`, `hole_b_u64_wrap_counterexample`, `exact_euclid_quot_rem_unique`, `symphony_approx_slack_forgery`, `crt_unique_of_pairwise_coprime`, `ozaki_crt8_and_crt17_injective`, `mulPhi81_monomial_reduction_sound`, `phi81_monomial_constant_term_lookup`, `adjoint_projected_gdn_step_identity`, `adjoint_projected_gdn_identity`, `matInner_outerProd_eq_vecDot_matVec`, `adjoint_rank1_probe_matvec_step`], [Proves Euclidean `c <= 2` carry identity, `Hole B` slack forgery, Ozaki 8/17B CRT, $Phi_81$ lookup, & universal `T`-step adjoint completeness.],
    [`CryptanalysisFalsifiers.lean`], [`7`], [`gl8_defining_relations`, `gl8_pow2_cyclotomic_four_public_roots`, `gl_pow2_phi_rlwe_projection`, `okdm_2026_485_sign_erratum`, `zero_error_halfspace_leakage`, `wu2025_char2_bug_and_teichmuller_fix`, `f076_ultraflat_ntru_autocorrelation_leak`], [Proves keyless $W^4+1$ RLWE split (`C2`), `2026/485` sign & zero-error half-space leaks, `2025/1767` char-2 fix, & `F076` NTRU leak.],
  ),
  caption: [Complete inventory of the 42 `#guard_msgs`-audited theorems in `lean/Hfhss/AuditAxioms.lean` (`Lean v4.35.0`, zero Mathlib, `0 sorry`).],
) <leantbl>

== Measured plastic-adapter kernel benchmarks

We evaluate compiled Rust 2021 kernels (`rustc 1.99.1`, `-C opt-level=3`, `lto="thin"`, deterministic self-tests prior to timing) on an uncontended Intel Core `i9-12900` (`x86_64` AVX2, 22 hardware threads, 8 GiB Linux cgroup) and an Apple M2 Max (`aarch64` AdvSIMD `udot`, 12 threads; captured under concurrent host load `543.8`, which dilates single-thread wall times while preserving intra-host algorithmic ratios).

#figure(
  tbl(
    (2.15fr, 0.88fr, 0.88fr, 0.95fr, 0.95fr),
    [*Measured Rust Kernel (`benches/`)*], [*`i9-12900` 1T*], [*`i9-12900` MT*], [*M2 Max 1T#super[†]*], [*Speedup / Ratio*], table.hline(),
    [`Mont64` 64-bit Montgomery mul (REDC)], [`1.106 ns`], [—], [`34.13 ns`], [`1.00×` (base)],
    [`p61` Lazy-128 dot (`1` red / `128` MACs)], [*`0.493 ns`*], [—], [*`26.86 ns`*], [*`2.25×`* vs. `Mont64`],
    [`Mont64Ext5` quintic mul ($X^5 - X - 5$)], [`43.513 ns`], [—], [`1,307.0 ns`], [`1.00×` (base)],
    [*`B61Ext5` Karatsuba-15 + `0`-mul fold*], [*`16.723 ns`*], [—], [*`563.3 ns`*], [*`2.60×`* vs. `Mont64Ext5`], table.hline(),
    [1D `M1` (`N=32,768` 3-prime NTT) + `DKOP`], [`619.89 ms`], [`85.362 ms`], [`12,961.8 ms`], [`1.00×` (32k NTT)],
    [*0-NTT Bivariate Share + `DKOP` (`16` heads)*], [*`4.293 ms`*], [*`0.777 ms`*], [*`159.69 ms`*], [*`109.9×` MT / `144.4×` 1T*],
    [`T=64` `B61Ext5` Sumcheck Prover (`2^17` / step)], [`0.131 ms`], [`0.131 ms`], [`0.347 ms`], [`8.371 ms` / epoch],
    [`T=64` Reverse-Time Adjoint Verifier (/ step)], [`0.145 ms`], [*`0.040 ms`*], [`0.368 ms`], [`2.572 ms` / epoch],
  ),
  placement: top,
  caption: [`[Measured]` arithmetic and `16 × 128 × 128` plastic GDN adapter kernel latencies (`16T` on `i9-12900` for GDN heads). #super[†]M2 Max captured under shared system load (`12T` bivariate step = `7.330 ms` vs. `1,398.36 ms` `M1` = `190.8×`).],
) <kerneltbl>

*Dissecting the `109.9×` kernel speedup and its exact boundaries (@kerneltbl).* Deferring Riesel-61 reduction across 128 `u128` MACs reaches `2.030 GMAC/s` (`0.493 ns/MAC`, `2.25×` over Montgomery REDC), and `B61Ext5`'s shift-add $X^5 = X + 5$ reduction accelerates quintic extension products by `2.60×` (`16.723 ns`). Across 16 `GDN` heads ($d = 128$), replacing `M1`'s three `N = 32,768` 3-prime NTT products per custodian with direct bivariate matrix operations cuts 16-thread execution + `2026/1058` 88-bit carry rounding from `85.362 ms/step` to `0.777 ms/step` (`109.86×`, or `144.4×` on 1 thread). For full transparency (`Gate H1`), note what this in-process kernel benchmark isolates and what it omits: it benchmarks *additive-share public-gate matrix updates + 88-bit `DKOP` carry rounding* against `M1`'s `32,768`-point NTT overhead on the same host, without inter-custodian socket RTT, without the $N_"sec" = "4,608"$ encrypted query contraction of `G-EncQuery`, and without outer `WhirPcs61` polynomial commitment openings.

== Honest end-to-end public-ZK step accounting

@e2etbl and @e2efig combine our measured single-step baseline and kernel measurements with the full modeled outer public-ZK cost (`Symphony` streaming Module-SIS Ajtai commitment over $Phi_81$, epoch-end `WhirPcs61` Reed–Solomon opening, `D1b` exact `2^20`-entry LogUp range proof, and `0.55 ms` co-located LAN crossing + Riesel-slice lift on calibrated 8-thread Apple M2 Max throughput).

#figure(
  placement: top, scope: "parent",
  tbl(
    (2.15fr, 0.42fr, 0.72fr, 0.65fr, 0.65fr, 0.72fr, 0.78fr, 0.78fr, 0.72fr),
    [*Plastic `GDN` Adapter Stack ($16 times 128^2$)*], [*$T$*], [* Provenance*], [*Compute*], [*Cross+Lift*], [*Stream ZK*], [*Epoch ZK/$T$*], [*Total / Step*], [*Proof / Step*], table.hline(),
    [Single-Step Threshold BFV (`dark_gdn_continual`)], [`1`], [`[Measured]`], [`631.7 ms`], [`58,591 ms`], [—], [`7,281.4 ms`], [*`66,504.1 ms`*], [`478.1 KiB`],
    [Eager Full-Succinct `HoistedB61 + WhirPcs61`], [`1`], [`[Modeled]`], [`631.7 ms`], [`58,591 ms`], [—], [`47,401 ms`], [`106,624 ms`], [`7,319.8 KiB`],
    [`Symphony × HoistedB61` (Threshold BFV, Rayon)], [`64`], [`[Modeled]`], [`140.0 ms`], [`520.0 ms`], [`280.0 ms`], [`176.0 ms`], [`1,117.0 ms`], [`9.97 KiB`],
    [`Symphony × HoistedB61` (Threshold BFV, Rayon)], [`256`], [`[Modeled]`], [`140.0 ms`], [`520.0 ms`], [`280.0 ms`], [`49.0 ms`], [`989.0 ms`], [`2.49 KiB`],
    [`TM-HSS` + Per-Step Matrix Round (No Adjoint)], [`256`], [`[Modeled]`], [`0.655 ms`], [`0.550 ms`], [`22.94 ms`], [`5.35 ms`], [`29.49 ms`], [`1.33 KiB`],
    [*`TM-HSS` ($q=2^64 p_61, C_127^((3))$) + `SubChunk-6` Adjoint*], [`64`], [`[Modeled]`], [`0.753 ms`], [`0.550 ms`], [`4.341 ms`], [`18.44 ms`], [*`24.08 ms`*], [`4.97 KiB`],
    [*`TM-HSS` ($q=2^64 p_61, C_127^((3))$) + `SubChunk-6` Adjoint*], [`256`], [`[Modeled]`], [`0.753 ms`], [`0.550 ms`], [`4.341 ms`], [`4.609 ms`], [*`10.25 ms`*], [`1.24 KiB`],
    [*`TM-HSS` ($C_127^((7))$) + Full-Epoch `WY` Adjoint*], [`64`], [`[Modeled]`], [`0.655 ms`], [`0.550 ms`], [`0.605 ms`], [`17.50 ms`], [*`19.31 ms`*], [`4.62 KiB`],
    [*`TM-HSS` ($C_127^((7))$) + Full-Epoch `WY` Adjoint*], [`256`], [`[Modeled]`], [`0.655 ms`], [`0.550 ms`], [`0.605 ms`], [`4.375 ms`], [*`6.19 ms`*], [*`1.16 KiB`*],
  ),
  caption: [Decomposed per-step latency and proof size for `16 × 128 × 128` continual fast-weight custody (`G-Pub` / `G-EncQuery` vector crossings), explicitly separating `[Measured]` baseline execution from `[Modeled]` full-epoch `Symphony + WhirPcs61 + D1b LogUp` public-ZK proving.],
) <e2etbl>

#figure(
  kind: image, supplement: [Figure],
  {
    set text(size: 7.3pt)
    set par(justify: false)
    panel([
      *Log-Scale Wall-Clock Progression (`16 × 128 × 128` Plastic GDN Adapter Step, Public ZK Integrity):*\
      #v(3pt)
      #grid(columns: (1.5fr, 2.2fr, 0.85fr), row-gutter: 4pt, column-gutter: 5pt,
        [Eager BFV (`66.5 s` `[Meas.]`)], [#box(width: 100%, height: 7pt, fill: luma(150), radius: 1pt)], [`1.0×`],
        [`Symphony × BFV` (`989 ms`)], [#box(width: 62%, height: 7pt, fill: rgb("#64748b"), radius: 1pt)], [`67.2×`],
        [`TM-HSS` No-Adjoint (`29.5 ms`)], [#box(width: 38%, height: 7pt, fill: rgb("#d97706"), radius: 1pt)], [`2,255×`],
        [`TM-HSS SubChunk-6` (`10.25 ms`)], [#box(width: 28%, height: 7pt, fill: rgb("#2563eb"), radius: 1pt)], [`6,486×`],
        [`TM-HSS WY` $T=256$ (`6.19 ms`)], [#box(width: 22%, height: 7pt, fill: rgb("#16a34a"), radius: 1pt)], [`10,752×`],
      )
    ])
  },
  caption: [Why all four layers are jointly required: `Symphony` alone stalls near `1 s/step` due to `786k`-scalar BFV crossings; `TM-HSS` without the rank-1 adjoint stalls near `30 ms/step` on `4.29M` Ajtai nibbles; combining both reaches `6.19–10.25 ms/step` (`[Modeled]` at $T = 256$).],
) <e2efig>

Three engineering lessons stand out in @e2etbl:
1. *Why epoch folding alone plateaus at `~1 s/step`:* Amortizing `WhirPcs61` via `Symphony` cuts threshold-BFV step time by `67.2×` (`66.5 s -> 989 ms`), yet `520 ms` of raw 32-ciphertext `E2S`/`S2E` mask encryption and `280 ms` of `52.4M`-nibble Ajtai commitment remain every step.
2. *Why `TM-HSS` + Riesel lift without the rank-1 adjoint plateaus at `~30 ms/step`:* Replacing BFV crossings with zero-NTT `TM-HSS` drops online compute + crossing + lift to `1.21 ms/step`, but committing all `262,144` intermediate fast-weight scalars still costs `22.94 ms/step` in streaming Ajtai commitments.
3. *Honest full-ZK total (`6.19–24.08 ms/step`):* Compressing intermediate matrices via the reverse-time rank-1 adjoint cuts streaming Ajtai work `38×` (`22.94 -> 0.605 ms/step`), leaving amortized epoch-end `WhirPcs61` + `D1b` LogUp (`17.50 ms` at $T = 64$; `4.38 ms` at $T = 256$) as the dominant term—delivering `19.31 ms/step` ($T = 64$) and `6.19 ms/step` ($T = 256$) in `WY` mode (`10.25 ms/step` in `125b` `SubChunk-6`) at `1.16–4.97 KiB/step` public proof size. Over wide-area networks (`RTT` $in {5, 30}$ ms), sequential 3-round crossings add $3 times "RTT"$ per token unless pipelined across multi-request batches.

= Related Work, Limitations, and Conclusion

*Related work.* Boyle, Kohl, and Scholl [BKS19] introduced RLWE-based RMS HSS with subtractive noiseless memory shares. Kim, Li, Lin, and Liu (`2026/485`) [KLLL26] packed $Theta(sqrt(n))$ slots via interval encoding, and Kim (`2026/1569`) [Kim26] eliminated zero-padded secrets via tensor encodings over mixed-radix FFTs (`N = 41,472`); `TM-HSS` instead exploits Gentry–Lee's trace contraction [GL25] over odd-conductor Gaussian periods [PP25, HLS+26] to achieve *zero NTTs* and *zero relinearization keys* for dense matrices. Damgård et al. (`2026/1058`) [DKOP26] introduced divisible-modulus `Po2` conversion for threshold FHE decryption, which we extend with a Riesel-slice $FF_(p_61) -> ZZ_q$ lift to close multi-hop 3-party HSS chains using Ring-LPN PCGs [LXYY25]. Chen's `Symphony` (`2025/1905`) [Che25] introduced high-arity Commit-and-Open lattice folding; we port its ring to inert $Phi_81 mod p_61$, repair its `Hole B` range-slack vulnerability via Epoch-Wide `D1b` LogUp, and compress stateful recurrence witnesses by $d times$ via reverse-time rank-1 adjoints.

*Limitations and open seams.* (1) *Adapter vs. full-model scope:* Our protocols execute and prove linear-recurrence memory adapters (`GDN` / SSMs); secret-sharing nonlinearities (`SiLU`, `RMSNorm`, softmax) across a full LLM requires separate function-secret-sharing (`DPF`/`DCF`) or MPC garbling protocols. (2) *Semi-honest crossings:* Online `Po2` rounding and Riesel-slice lifting assume semi-honest custodians; active abort security requires authenticated SPDZ/`aHMAC` shares. (3) *Secret decay gates and circularity:* Encrypting scalar gates $alpha_t$ (`G-EncGate`) incurs $O(H d^2)$ ciphertext-share products per step, and unbounded-horizon custody under a static key relies on `Cross-Axis KDM-RLWE` unless periodic key rotation is run. (4) *Collaborative ZK proving:* Generating the epoch-end `Symphony`/`WhirPcs61` proof without any single prover seeing $u_t$ requires collaborative linear/MPC-in-the-head sumcheck masking across the 3 custodians (`zero_sum_poly_masks` in `custody.rs`).

*Conclusion.* Placing an odd-conductor Gaussian-period secret on the traced axis of a bivariate ring turns homomorphic secret-shared matrix multiplication into plain integer GEMMs with zero NTTs, while rank-one reverse-time adjoints verify moving $d times d$ fast-weight states from 1D boundary and vector commitments alone. Pairing algebraic falsifiers with mechanized Lean 4 proofs keeps every cryptographic shortcut anchored to exact arithmetic invariants.

#heading(numbering: none)[References]
#{
  set text(size: 7.3pt)
  set par(justify: false, leading: 0.37em, spacing: 2.5pt, hanging-indent: 1.55em)
  let refs = (
    [[BKS19] E. Boyle, L. Kohl, P. Scholl, "Homomorphic Secret Sharing from Lattices Without FHE", EUROCRYPT 2019 (IACR ePrint 2019/129).],
    [[CDHZ25] A. Chiesa, Z. Dai, S. Humphreys, N. Ward, "Multi-Round State-Restoration Soundness in the Quantum Random Oracle Model", 2025.],
    [[Che25] B. Chen, "Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding", IACR ePrint 2025/1905 (rev. 2026).],
    [[DKOP26] I. Damgård, S. Kolby, C. Orlandi, S. Pawlak, "Efficient MPC-Based Modulus Conversion for Threshold FHE Decryption", IACR ePrint 2026/1058, 2026.],
    [[DPSZ12] I. Damgård, V. Pastro, N. Smart, S. Zakarias, "Multiparty Computation from Somewhat Homomorphic Encryption", CRYPTO 2012.],
    [[F076] OpenAI Math Corpus, "Ultraflat Real Littlewood Polynomials" (`F076`), Oct 2026.],
    [[F378] OpenAI Math Corpus, "The Exponential Time Hypothesis is False" (`F378`, Appendix C.2 & D.4.2), Oct 2026.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, Oct 2025.],
    [[GS02] C. Gentry, M. Szydlo, "Cryptanalysis of the Revised NTRU Signature Scheme", EUROCRYPT 2002.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, May 2026.],
    [[ILL24] R. Ishai, H. Lin, Z. Liu, "Algebraic Homomorphic MACs and Succinct 2PC from Lattices", IACR ePrint 2024/2073.],
    [[Kim26] J. Kim, "Tensor Encodings for SIMD HSS", IACR ePrint 2026/1569, 2026.],
    [[KLLL26] J. Kim, H. Li, H. Lin, Z. Liu, "SIMD HSS and aHMAC from Interval Encoding with Application to One-Bit-Per-Gate Garbling", IACR ePrint 2026/485, 2026.],
    [[LS18] V. Lyubashevsky, G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018.],
    [[LXYY25] Z. Li, C. Xing, Y. Yao, C. Yuan, "Efficient Pseudorandom Correlation Generators over Z/p^k Z", IACR ePrint 2025/1223, 2025.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[PP25] C. Peikert, Z. Pepin, "Vive Galois! Part I: Optimal SIMD Packing and Packed Bootstrapping for FHE", IACR ePrint 2025/1760, Sep 2025.],
    [[WZD+25] Z. Wu, X. Zhang, Y. Deng, Y. Wei, Z. Zhang, L. Yang, "Polylogarithmic Polynomial Commitment Scheme over Galois Rings", IACR ePrint 2025/1767, 2025.],
    [[YBT+25] S. Yang, J. Kautz, A. Hatamizadeh, "Gated Delta Networks: Improving Mamba2 with Delta Rule", ICLR 2025.],
  )
  for r in refs {
    par(r)
  }
}

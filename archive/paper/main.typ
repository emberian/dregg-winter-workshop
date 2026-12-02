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
    #block(fill: luma(232), inset: 6pt)[*Superseded draft. The modeled quantum cost for the cited parameter set is 127.4 bits, below the claimed 135 bits. Use the parameter-specific estimates in the current security model.*]
    *Abstract.* Linear-recurrence memory adapters—such as Gated DeltaNet (`GDN`) fast-weight matrices $S_t in ZZ^(d times d)$—enable continual test-time personalization while keeping dense transformer backbone weights frozen. Custodially splitting $S_t$ across $c$ servers with threshold confidentiality and public execution integrity faces three obstacles: threshold BFV decrypts full-ring ciphertexts at every nonlinear crossing (`66.50 s/step` for $16 times 128 times 128$ fast weights in our earlier single-server RLWE prototype on an Apple M2 Max; external to this artifact and used only as a fixed reference constant), published interval-encoded Homomorphic Secret Sharing (`HSS`) schemes suffer rounding cliffs and unexamined algebraic key-recovery flaws, and proving $T$-step recurrences in zero knowledge naively materializes $O(T d^2)$ state witnesses. We first exhibit four constructive cryptanalytic falsifiers: first-axis secrets fail to commute across Gentry–Lee trace contraction (`T0`), tensoring $Y^128 + 1$ with a power-of-two subring $W^32 + 1$ admits a keyless norm-preserving ring split into 32 degree-128 RLWE projections (`C2`), 1D transpose key-switching leaks $n - 1$ secret coordinates directly (`T2b`), and three-party local rounding fails on $1 slash 4$ of coordinates while static-key boundary passes leak half-spaces even on zero-error steps (`R1`, `R2`). We repair custody via odd-conductor _Traced-Axis Matrix-HSS_ (`TM-HSS`) over the index-7 Gaussian-period subring $C_127^((7))$ ($deg_W = 18, N_"sec" = "4,608", gcd(512, 127) = 1$), achieving exact zero-NTT matrix contractions under an explicit cross-axis KDM assumption, paired with one-round `Po2` carry rounding (`2026/1058`) with no online reconstruction oracle (correlated randomness is dealt by a trusted offline dealer in our implementation) and a Riesel-slice $FF_(p_61) -> ZZ_q$ share lift over $p_61 = 2^61 - 2^54 + 1$. For public integrity, a _rank-one reverse-time adjoint_ verifier checks all $T$ state transitions and readouts in $O(d^2 + T d)$ operations (per-step state witness $d^2 -> O(d)$ scalars; `~24×` fewer verifier-input bytes at $T = 1024, d = 128$ once boundary states and step vectors are counted) over the quintic challenge field $"B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5)$. Core algebra, hardware reduction, carry rounding, adjoint completeness, and literature falsifiers are mechanized in 42 of the 94 `#guard_msgs`-audited Lean 4 theorems in the repository's `AuditAxioms.lean` (`v4.36.0`, zero Mathlib, `0 sorry`). Our evaluation uses only the `Qwen3.5-0.8B` linear-attention shape ($H = 16$, $d = 128$): no model weights or activations enter any experiment, the recurrence is a synthetic small-integer fixture with $alpha_t = beta_t = 1$, and no private full layer is evaluated. Across three Landlock-isolated worker processes driven by a trusted dealer/coordinator over Unix sockets on one host (`31` timed steps), the online custody step takes `95.084 ms` p50 with public $k_t$ (`pubk`), including the amortized cost of a separately benchmarked cleartext $T = 64$ adjoint sumcheck (`180 B/step` of sumcheck messages, excluding commitments and PCS openings), and `119.080 ms` p50 with no cleartext $k_t$ or $u_t$ at any custodian worker (`shk`; the dealer/client holds them). In process, the full step beats our 1D `32,768`-NTT `M1` step by `4.7×` (`16T`)–`7.9×` (`1T`) (isolated contraction crossings: `0.90×` at $d = 32$ to `6.70×` at $d = 512$). At $T = 1024$ the adjoint verifier replaces the `2.0 GiB` intermediate-state witness by `~88 MB` of boundary states and step vectors plus a `19,200 B` sumcheck transcript, and checks `10.72×` faster.
  ]
]

= Introduction

Test-time continual learning architectures increasingly separate frozen, publicly auditable backbone parameters from compact _plastic fast-weight states_ that adapt online to private user context. In Gated DeltaNet (`GDN`) and modern linear-attention layers [YKH25], each of $H$ heads updates a $d times d$ matrix $S_t$ per token via a gated rank-one delta rule:
$ p_t = S_(t-1)^top k_t, quad u_t = v_t - p_t, quad S_t = alpha_t S_(t-1) + beta_t k_t u_t^top, quad y_t = S_t^top q_t. $
At the `Qwen3.5-0.8B` linear-attention geometry ($H = 16$ heads, $d = 128$; we use only this shape, never the model's weights or activations), the plastic state comprises $"262,144"$ scalars per step. Note an explicit scope boundary that governs this entire paper: we study confidential custody and public verification of the _plastic linear-recurrence memory adapter_ ($S_t$ and its readouts $p_t, y_t$), *not* homomorphic evaluation of all 24 dense transformer MLP, softmax, and normalization layers. Even restricted to this plastic adapter, existing cryptographic stacks hit a severe wall.

*Three walls in confidential continual state custody.* A practical dark-custody engine distributes $S_t$ across $c = 3$ custodians so that no $t <= 2$ semi-honest colluding servers learn $S_t$ (privacy against any 2 of 3 custodians under `3-of-3` additive sharing; no robustness to a missing custodian), while any external verifier can audit a succinct epoch proof certifying that $S_T$ and all emitted readouts $y_1, dots, y_T$ follow honestly from $S_0$ (`3-of-3` public integrity). Existing approaches stall on three bottlenecks:

1. *Full-ring `E2S`/`S2E` crossing amplification.* Threshold BFV stores `262,144` weights across 32 degree-$8192$, 3-limb RNS ciphertexts. Because the residual $u_t = v_t - p_t$ feeds back into $S_t$, multiplicative depth grows every step unless custodians convert ciphertexts to shares (`E2S`) and back (`S2E`). In an earlier single-server RLWE prototype (`dark_gdn_continual.rs`, Apple M2 Max; not part of this artifact and not re-measured here), each adaptation step took `66,504.11 ms` (`106.62 s` with full succinct proving), of which `58.59 s` (`88.2%`) was ciphertext-to-share crossing work. We use `66.5 s` only as a fixed external reference; it was measured on different hardware from every other number in this paper.
2. *1D NTT overhead, algebraic ring splits, and rounding cliffs in lattice HSS.* Lattice Homomorphic Secret Sharing (`HSS`) [BKS19] holds intermediate state in noiseless additive memory shares, eliminating FHE bootstrapping. Recently, Kim et al. (`2026/485`) [KLLL26] packed $Theta(sqrt(n))$ slots via interval encoding, and Kim (`2026/1569`) [Kim26] introduced tensor-encoded SIMD HSS. However, univariate encodings still pay large-ring NTTs and $O(log n)$ trace automorphisms, local 3-party rounding fails unconditionally on $1 slash 4$ of coordinates, and natural attempts to lift Gentry–Lee multivariate trace contraction [GL25] to bivariate HSS conceal subtle key-recovery traps (§3).
3. *Intermediate $O(T d^2)$ witness materialization and fixed-point soundness traps.* Committing all $T$ intermediate $d times d$ matrices $S_1, dots, S_T$ across $H = 16$ heads at $T = 64$ materializes $16.78 times 10^6$ scalars. Worse, naive fixed-point rescaling of $S_t$ either injects a full-rank rounding remainder that breaks rank-one verification (`Falsifier P5`), wraps readout dot products modulo $p_61$ (`Falsifier P6`), or—if deferred too long—overflows the HSS rounding margin $Delta slash 2$ (`Falsifier P7`).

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
        *3. Dealer-Preprocessed 3P Crossings (no online oracle)*\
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
        + `Symphony` $Phi_81$ fold & `D1b` LogUp (`[Modeled]`, not implemented).
      ]),
    )
  },
  caption: [Architecture of our 3-custodian dark continual fast-weight custody and public epoch verification pipeline. Only 1D step vectors cross MPC modulus-conversion boundaries (`>128×` fewer scalars than full-ring BFV `E2S`/`S2E`), and zero intermediate $128 times 128$ matrices enter the verifier's input (the outer commitment/ZK layer is modeled).],
) <archfig>

*Contributions.* @archfig summarizes our end-to-end architecture. Specifically, we make five contributions:

1. *Constructive Cryptanalytic Falsifiers (§3).* We formalize four concrete attacks (algebraic identities mechanized at toy parameters; no lattice reduction is run) and four primary-source errata: (i) non-commutation of first-axis secrets under Gentry–Lee trace contraction (`Falsifier T0`); (ii) a keyless public ring-splitting attack (`Falsifier C2`) factoring power-of-two tensor rings $ZZ_q[W, Y] slash (W^32 + 1, Y^128 + 1)$ via $W |-> Y^(4(2r+1))$ into 32 weak degree-128 RLWE projections; (iii) direct rounding recovery of $n - 1$ secret coordinates from 1D `Path A` transpose key-switching (`Falsifier T2b`); and (iv) the exact $1 slash 4$ three-party local rounding failure (`Falsifier R1`) and zero-error half-space `IND-CPA-D` key recovery (`Falsifier R2`, plus four errata in `2026/485`, the characteristic-2 zero-divisor flaw in `2025/1767`, and `Hole B` approximate-range quotient forgery in `2025/1905`).
2. *Repaired Odd-Conductor Bivariate `TM-HSS` (§4).* Placing the secret on the traced second axis over an odd-conductor Gaussian-period subring $cal(O)_W = C_127^((7))$ ($deg_W = 18, n_Y = 256, N_"sec" = "4,608", gcd(512, 127) = 1$) gives an exact commutation and secret-restoration law $((s(Y) u) cstar v) = u cstar (s(Y^(-1)) v)$ with *zero NTTs*, *zero `Switch_big` relinearization keys*, uniform ternary secrets, and two exact transpose modes (PRG-seeded 2D `Path A` and zero-key-switch alternating `Path B`), resting on an explicitly stated `Cross-Axis KDM-RLWE` assumption (or standard RLWE under leveled keys for bounded depth).
3. *Oracle-Free Online 3-Party Carry Rounding and Riesel-Slice Share Lift (§5).* Pairing divisible modulus $q = Delta dot p_61$ ($Delta = 2^27$) with Damgård et al. (`2026/1058`) [DKOP26] one-round `Po2` carry extraction eliminates the 3-party rounding cliff without any online reconstruction oracle (offline correlations come from a trusted dealer in our implementation; a PCG instantiation is future work). To close the reciprocal $FF_(p_61) -> ZZ_q$ wrap hazard (`Falsifier R_lift`), we construct a 3-party Riesel-61 7-bit top-slice share lift with the same property, exploiting $516 dot 127 = 2^16 - 4$ and $p_61 equiv 1 (mod 2^27)$.
4. *Rank-One Reverse-Time Adjoint Verifier and Reconciled Fixed-Point Budgets (§6).* By propagating a backward vector adjoint $a_(t-1) = m_(t-1) + alpha_t a_t$ over $"B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5)$ ($abs(E) approx 2^304.94$), we verify all $T$ matrix transitions and readouts in $O(d^2 + T d)$ operations without materializing $S_1, dots, S_(T-1)$. We reconcile fixed-point readout non-overflow (`P6`) jointly with HSS noise bounds (`P7`), pinning `SubChunk-1` ($q = 2^27 p_61$), `SubChunk-2` ($q = 2^29 p_61$), `SubChunk-6` ($q = 2^64 p_61$), and division-free `WY` regimes alongside `Symphony` $Phi_81$ folding and exact `D1b` LogUp (`SubChunk-6`, `WY`, `Symphony` $Phi_81$ and `D1b` LogUp are analyzed and partially mechanized, not implemented; all measurements use $q = 2^27 p_61$).
5. *Mechanized Lean 4 Audit and Multi-Process Custody Evaluation (§7).* We verify 42 theorems in standalone Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`), pinned via `#guard_msgs` to standard kernel axioms [MU21], and evaluate 3-worker-process socket custody under a trusted dealer on a synthetic recurrence (`pubk`, and `shk` with no cleartext at any worker), epoch verification scaling ($T = 1..1024$), and client-side-sleep RTT emulation (`0..30 ms`), separately from modeled `WhirPcs61` PCS openings.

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

- *Semi-honest $(t, c)$ threshold confidentiality ($t < c$, default $c = 3, t = 2$).* State matrices $S_t$ and secret vectors $(v_t, p_t, u_t, y_t)$ are held across $c = 3$ custodians in `3-of-3` additive shares (or `2-of-2` subtractive shares in the two-server BKS setting). Up to $t = 2$ statically corrupted custodians follow the protocol specification but pool their internal views, correlated randomness shares, and opened transcripts to infer secret inputs or HSS keys. Correlated randomness, key shares and input shares are produced by a trusted dealer/client that is outside the corruption set; our implementation routes all custodian-to-custodian openings through that coordinator. *Explicit malicious-crossing caveat:* Our 1-round `Po2` carry rounding and Riesel-slice lift (§5) do *not* claim active security against a custodian that shifts an opened masked remainder: for instance, shifting $y_i$ by $+1$ when the masked low bits equal $Delta - 1$ flips the carry bit silently without triggering an abort. Upgrading the online MPC crossings themselves to dishonest-majority active security with abort requires attaching SPDZ or `aHMAC` MAC shares with pooled blinded zero tests [DPSZ12] to each opened mask.
- *Statistical public epoch integrity relative to binding commitments (post-commitment; commitment/PCS layer `[Modeled]`).* Before verification challenges are squeezed, custodians publish binding commitments to boundary states $(S_0, S_T)$ and step vectors ${(alpha_t, beta_t, k_t, v_t, p_t, u_t, q_t, y_t)}_(t=1)^T$. Even if *all three* custodians collude maliciously and adaptively re-propagate subsequent states from a forged intermediate value, the public verifier rejects except with soundness error $<= 2 slash abs(E) + epsilon_"PCS"$.
- *Gate and query visibility regimes.* Because `GDN` gates $(alpha_t, beta_t)$ and keys $(k_t, q_t)$ derive from upstream layer activations, we distinguish three concrete regimes rather than silently assuming cleartext gates:
  1. *`G-Pub` (Public/committed gates & keys, private values/state):* $(alpha_t, beta_t, k_t, q_t)$ are public to custodians and committed to the verifier; $v_t, S_t, p_t, u_t, y_t$ are secret-shared. Online crossings touch strictly $2 H d = "4,096"$ rounding scalars and $H d = "2,048"$ lift scalars per step.
  2. *`G-EncQuery` (Encrypted $k_t, q_t$, public scalar decay $alpha_t$):* Queries $k_t, q_t$ arrive as RLWE connector ciphertexts under $s(Y^(-1))$ via `TM-HSS.Encrypt`, evaluated via dual-share `cstar` contractions (`2` MatVecs/head) with `4,096` rounding + `2,048` lift scalars, plus rank-1 Beaver dual-share updates (§5.2)—instantiated in `validation/` both with public $k_t$ (`pubk`) and with dual-shared $(share(k_t), share(u_t))$ exposing no cleartext $k_t, v_t,$ or $u_t$ to any custodian worker (`shk`; the dealer/client knows them).
  3. *`G-EncGate` (Encrypted scalar gate $alpha_t$):* If $alpha_t$ is also secret, computing $alpha_t S_(t-1)$ requires a ciphertext-by-share scalar-matrix multiplication across all $d^2$ state entries per head (`262,144` MACs/step) and forces sub-chunk/per-step rescaling on $S_t$.

= Cryptanalytic Falsifiers and Literature Flaws

Before presenting our repaired protocols, we document four structural breaks we discovered while auditing natural bivariate Matrix-HSS candidates and recent literature (`2026/485`, `2025/1767`, `2025/1905`). Every falsifier is constructively witnessed in Python, in Lean 4, or both (@falstbl lists which).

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

At $n = 128$ and $log_2 q approx 88$, dimension-128 RLWE at an 88-bit modulus is far below any accepted security level (we did not run lattice reduction; `[Unreproduced]`), and inverting the 32 negacyclic projections would recover $s(W, Y)$ from the projected secrets. Lean 4 mechanizes the $kappa = 4, n = 4$ instance: the distinct odd-power roots inside $R_8 = ZZ[I, X] slash (I^2 + 1, X^4 - I)$ (`gl8_defining_relations`, `gl8_pow2_cyclotomic_four_public_roots`) and the keyless RLWE homomorphism (`gl_pow2_phi_rlwe_projection`); the general-$kappa$ statement above is a hand proof. Preventing C2 mandates an *odd-conductor* auxiliary ring $cal(O)_W$ satisfying $gcd(2 n_Y, cond(cal(O)_W)) = 1$ (§4.1).

== Falsifier T2b: 1D Path-A transpose key-switch leaks the secret

Under traced-axis `TM-HSS` (§4), transposing a matrix locally via $tau : X <-> Y$ maps a `Type-Y` share $share((1, s(Y)) u(X, Y))$ to a `Type-X` share $share((1, s(X)) u(Y, X))$. To switch $s(X)$ back to $s(Y)$ (`Path A`), one publishes an encryption of $Delta s(Y)$ under $s(X)$: $b_"ks" + s(X) a_"ks" equiv Delta s(Y) + e_"ks" (mod q)$. Because $s(X)$ depends only on $X$, an early prototype sampled a 1D mask $a_"ks" (X) in ZZ_q[X] slash (X^n + 1)$ to save PRG expansion.

#falsifier("T2b — full key recovery from 1D Path-A mask", src: [`traced_matrix_hss_projected_epoch.py`])[
  If $a_"ks" = a_"ks" (X)$ has $Y$-degree zero, then $s(X) a_"ks" (X)$ also has $Y$-degree zero and masks *only* column $Y^0$. For every $j in {1, dots, n - 1}$, coefficient $(0, j)$ of $b_"ks" (X, Y)$ equals $b_("ks", 0, j) = Delta s_j + e_("ks", 0, j) (mod q)$. Computing $nround(b_("ks", 0, j) slash Delta)$ publicly recovers $s_1, dots, s_(n-1)$ in cleartext; three guesses for ternary $s_0 in {-1, 0, 1}$ recover the entire secret key from one public key-switch sample.
]

== Falsifiers R1, R2, and primary-source errata in literature

#falsifier("R1 & R2 — 3-party Irwin–Hall cliff and zero-error IND-CPA-D leak", src: [`zero_error_halfspace_leakage`, `okdm_2026_485_sign_erratum`])[
  1. *Irwin–Hall $1 slash 4$ cliff (`R1`):* In 3-party dishonest-majority custody ($t = 2$), any two mod-$q$ shares $(t_0, t_1)$ of $Delta m + e$ ($q = Delta p$) are independent uniform over $ZZ_q$. Their normalized remainders $(u_0, u_1) in [-1 slash 2, 1 slash 2)^2$ trigger a wrap discrepancy whenever $abs(u_0 + u_1) > 1 slash 2$—two corner triangles of combined area $2 dot (1 slash 8) = 1 slash 4$, causing `25.0%` per-coordinate failure as $Delta -> infinity$ (`100%` ring failure at $n = 8192$).
  2. *Zero-error half-space leakage (`R2`):* A corrupted custodian $P_0$ knows its own remainder $r_0 = t_0 mod_(plus.minus) Delta$. By `zero_error_halfspace_leakage`, *even when local rounding makes zero error* ($nround((t_0 + t_1) slash Delta) = q_0 + q_1$), agreement holds *iff* $2(r_0 + r_1) < Delta$, leaking a strict linear half-space $2 r_1 < Delta - 2 r_0$ on static `evk` noise (in a toy fixed-seed experiment ($Delta = 256$, scalar noise; `matrix_hss_rounding_proto.py`), `661` passive steps recover exact static noise with only `9` observed errors; `88` active share-shift queries recover a 16-coordinate ternary key).
]

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.15fr, 1.55fr, 1.65fr, 1.55fr),
    [*Falsifier / Target*], [*Vulnerability Mechanism*], [*Concrete Impact*], [*Mechanized Anchor & Repair*], table.hline(),
    [`T0` (`GL25` axis)], [$s(X) |-> s(Y^(-1))$ under $cstar$], [Mask $a_0$ fails to cancel in HSS], [`first_axis_hss_counterexample`; place secret on traced $Y$-axis (§4.2).],
    [`C2` ($W^32 + 1$)], [$gcd(2 kappa, 2 n) != 1 => W |-> Y^(4(2r+1))$], [Splits $N="4,096"$ into $32 times$ dim-128 RLWE (insecure; no estimate run)], [`gl_pow2_phi_rlwe_projection`; odd-conductor $C_127^((7))$, $gcd(512, 127) = 1$ (§4.1).],
    [`T2b` (1D `Path A`)], [$s(X) a_"ks" (X)$ has zero $Y$-degree], [$nround(b_("ks",0,j) slash Delta)$ leaks $s_(1..n-1)$ in 1 sample], [Suite 1 regression; full-2D PRG mask $a_"ks" (X, Y)$ or `0`-KS `Path B` (§4.3).],
    [`R1` (3P local round)], [Irwin–Hall corner wrap $abs(u_0 + u_1) > 1 slash 2$], [`25.0%` coeff. failure as $Delta -> infinity$], [`2026/1058` divisible $q = Delta dot p_61$ 1-round `Po2` carry extraction (§5.1).],
    [`R2` (`2026/485` `evk`)], [Agreement iff $2(r_0 + r_1) < Delta$], [`661` passive / `88` active steps (toy $Delta = 256$)], [`zero_error_halfspace_leakage`; exact carry cancellation + 4 errata fixes.],
    [`R_lift` ($FF_(p_61) -> ZZ_q$)], [$sum y_c = u + k_"lift" p_61$ ($k_"lift" in {0,1,2}$)], [$k_"lift" p_61 mod Delta != 0$ wipes next `Mult`], [Zero-oracle 3-party Riesel-61 7-bit top-slice lift (`516 * 127 = 2^16 - 4`, §5.2).],
    [`2025/1767` (GR PCS)], [$T'_i = -T_i => 2 T_i in (2)$ nilpotent], [Interpolation non-invertible in $"GR"(2^64, d)$], [`wu2025_char2_bug_and_teichmuller_fix`; Teichmüller $T'_i = zeta T_i$; use `p61`.],
    [`Hole B` (`2025/1905`)], [Approx. $Pi_"rg"$ slack $B' approx 27.7 sqrt(ell_h) 2^(w-1)$], [Forges $y' = y - 1, tilde(s)' = tilde(s) + Q$], [`symphony_approx_slack_forgery`; Epoch-Wide Exact `D1b` LogUp (§6.2).],
  ),
  caption: [Cryptanalytic falsifiers and primary-source bugs uncovered, verified in Python/Lean 4, and repaired in this work.],
) <falstbl>

Our primary-source audit of `2026/485` [KLLL26] additionally caught four specification bugs: (i) Construction 8 Eq. (5) flips signs to evaluate $"ct"_(s,x) dot (1, s)^top = -Delta(x, s x)^top + "err"$ (`okdm_2026_485_sign_erratum`), fixed by restoring `BKS19` signs; (ii) Algorithm 3 divides `ClearCoeff` by $2^S$ instead of $2^(log_2 S) = S$ (fixed on shares via exact floor identity $floor((u_0 + S w) slash S) - floor(u_0 slash S) = w$); (iii) §5.7 `SIMDMultTag` writes $x share(x)_1 + y share(y)_1$ for cross-term $x share(y)_1 + y share(x)_1$; and (iv) Construction 1 omits pre-rounding masking when $2 log_2 p < log_2 q$ (`168 < 266` bits), fixed at zero wire cost by adding $"PRF"_q (K, "id")$ prior to division. Separately, we mechanized the characteristic-2 zero-divisor bug in Wu et al. (`2025/1767`) [WZD+25] together with its Teichmüller $T'_i = zeta T_i$ unit inverse `0xaaaaaaaaaaaaaaab` $dot (2 + U)$ (`wu2025_char2_bug_and_teichmuller_fix`), and the scalar congruence $N h bar(h) equiv g bar(g) - delta h bar(h) (mod q)$ underlying the Gentry–Szydlo autocorrelation leak on ultraflat Littlewood NTRU secrets [GS02] (`f076_ultraflat_ntru_autocorrelation_leak`, stated over $ZZ$, not over the NTRU ring)—mirroring how public-rewrite "noise-free" group FHE (`GRAFHEN`) collapses under $"Aut"(T)$-orbit reduction (`HEnbane` [Dum26]) and Todd–Coxeter coset enumeration (`Maverick` [GS26]).

= Odd-Conductor Traced-Axis Matrix-HSS

== Enforcing coprime odd conductors via $C_127^((7))$

To defeat `Falsifier C2` at matrix dimensions $d <= 256$, we replace power-of-two $W^kappa + 1$ with an *odd-conductor* abelian number ring $cal(O)_W$ satisfying $gcd(2 n_Y, cond(cal(O)_W)) = 1$. Let $K = QQ(zeta_127)$ ($deg = 126$, prime conductor $127$), whose Galois group $Gal(K slash QQ) tilde.equiv (ZZ slash 127 ZZ)^times tilde.equiv C_126$ is generated by $sigma : zeta_127 |-> zeta_127^3$. Letting $H_7 = chevron.l 3^18 mod 127 chevron.r$ be the unique subgroup of order $7$, its fixed subfield $M = K^(H_7)$ has degree $deg_W = 126 slash 7 = 18$ and ring of integers $cal(O)_W = C_127^((7)) = ZZ[zeta_127]^(H_7)$ spanned by the normal integral Gaussian-period basis $eta_j = sum_(u in H_7) zeta_127^(3^j u)$ ($0 <= j < 18$) [PP25, HLS+26].

#definition("repaired bivariate TM-HSS ring", src: [`custody.rs`, `TracedMatrixHss.lean`])[
  For matrix size $d <= 256$, set $n_Y = max(d, 256) = 256$ and define:
  $ R_"sec" := cal(O)_W [Y] slash (Y^(n_Y) + 1), quad R'_q := (cal(O)_W slash q cal(O)_W)[X, Y] slash (X^d + 1, Y^(n_Y) + 1). $
  Because $gcd(2 n_Y, 127) = gcd(512, 127) = 1$, $QQ(zeta_512)$ and $M$ are linearly disjoint over $QQ$, so $R_"sec"$ is the full ring of integers of a single irreducible number field of RLWE dimension $N_"sec" = 18 times 256 = "4,608"$ (estimated $> 135$-bit post-quantum security at $log_2 q approx 88$; `[Unreproduced]`: estimator inputs and outputs are not archived, and our implementation samples errors from $"CBD"(1)$). This is the parameter set implemented in `benches/` and `validation/`. Alternative coprime instantiations are $C_127^((3))$ ($deg_W = 42, n_Y = 128, N_"sec" = "5,376"$) and $ZZ[W] slash (Phi_51 (W))$ ($deg_W = 32, n_Y = 128, N_"sec" = "4,096"$).
]

Because $127 mid (p_61 - 1)$ (`eta127_primitive_order_127`) and $2 in H_7$ ($2^7 equiv 1 (mod 127)$), both $p_61$ and $2$ split completely in $cal(O)_W$, so by Hensel lifting $cal(O)_W slash 2^27$ also decomposes into 18 copies of $ZZ slash 2^27$, alongside the 18 degree-1 CRT slots modulo $p_61$. In the normal period basis, bilinear multiplication has small $ell_infinity$ noise expansion $gamma_eta (C_127^((7))) = 239$, whereas a uniform ternary secret $s <- {-1, 0, 1}^("4,608")$ requires zero entropic zero-padding.

== Traced-axis commutation and restoration laws

Lift $u, v in R'_q$ into $R''_q = cal(O)_(W,q)[X, Y, Z] slash (X^d + 1, Y^(n_Y) + 1, Z^(n_Y) + 1)$ and define normalized trace contraction:
$ (u cstar v)(X, Y) := frac(1, n_Y) Tr_Z (u(X, Z) dot v(Y^(-1), Z^(-1))) = coeff_(Z^0) (u(X, Z) dot v(Y^(-1), Z^(-1))). $
Because off-diagonal monomials $Z^k$ ($1 <= k < n_Y$) have multiplication-operator trace zero (`ringTraceNegacyclic_eq_n_mul_zero`), $(1 slash n_Y) Tr_Z$ equals $coeff_(Z^0)$ *division-free over $ZZ$*, making $cstar$ valid over even-factor composite moduli $q = 2^27 dot p_61$ where $gcd(n_Y, q) != 1$. Encoding right-hand matrix $B$ via zero-multiply row conjugation $tilde(v)_B (X, Y) = sum_(j,k) B_(j,k) X^(-j) Y^k$ reduces $(u_A cstar tilde(v)_B)$ to the plain matrix product $A B^top$ with *zero NTTs*.

#theorem("traced-axis commutation and secret restoration", src: [(T1a) over $ZZ[Y] slash (Y^n+1)$: `traceMul_eq_matmul_transpose`, `negacyclic_adjoint`, `traced_axis_hss_commutes`; (T1b), (T1c) and the $C_127^((7))$ extension: proof below])[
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

#protocol("odd-conductor TM-HSS", src: [`traced_matrix_hss_projected_epoch.py` (full protocol, toy dimensions), `custody.rs` (vector crossings, lift, Beaver update at $d <= 512$)])[
  1. *`Setup(1^lambda)`*: Sample $s <- {-1, 0, 1}^(N_"sec")$ in $R_"sec" = C_127^((7))[Y] slash (Y^(n_Y) + 1)$.
  2. *`Encrypt(B)`*: Form $tilde(v) = tilde(v)_B (X, Y)$. Sample 2D masks $a_0, a_1 <- R'_q$ and short centered-binomial errors $e_0, e_1$ ($"CBD"(1)$ in our implementation), outputting $"ct"(B) = ((b_0, a_0), (b_1, a_1))$ with $b_0 + s(Y^(-1)) a_0 equiv Delta tilde(v) + e_0 (mod q)$ and $b_1 + s(Y^(-1)) a_1 equiv Delta s(X^(-1)) tilde(v) + e_1 (mod q)$. *(At a vector crossing $p_t = S_(t-1)^top k_t$, $"ct"_1$ is omitted and $(b_0, a_0)$ is projected via trace weights $L_0$ of $C_127^((7))$ to stride $d + N_"sec"$, costing `2` local dot-product sweeps per row instead of `4` GEMMs.)*
  3. *`Mult(t_c, ct(B))`*: Custodian $c$ computes $w_(c,m) = t_(c,0) cstar b_m + t_(c,1) cstar a_m mod q$ ($m in {0, 1}$) in `4` $ZZ_q$ GEMMs (`0` NTTs), then runs §5's rounding + lift to restore noiseless `Type-Y` shares of $U B^top$.
  4. *`Transpose` ($tau : X <-> Y$)*: Locally swap indices $u(X, Y) |-> u(Y, X)$ (`0` arithmetic ops), turning `Type-Y` into `Type-X` $share((1, s(X)) u^top)$. Restore `Type-Y` via *`Path A`* (multiply $share(s(X) u^top)$ by full-2D PRG-seeded $b_"ks" (X, Y) = Delta s(Y) - s(X) a_"ks" (X, Y) + e_"ks"$, `~352 KiB`) or *`Path B`* [Kim26] (contract directly via $(w cstarX v)(X, Y) = coeff_(Z^0)(w(Z, X) v(Z^(-1), Y^(-1)))$ against a connector ciphertext under $s(X^(-1))$ with `0` key-switch keys, @tmfig).
]

*Why Cross-Axis KDM security must be stated explicitly.* In univariate BKS19 [BKS19], encrypting $Delta s dot x$ under $s$ reduces to plain RLWE when $x$ is public via anti-circulant reparameterization $b + s(a - Delta x) = e$. Here, $"ct"_1$ encrypts $Delta s(X^(-1)) tilde(v)$ under $s(Y^(-1))$, and fixed 2D `Path A` encrypts $Delta s(Y) = sum_j Delta s_j Y^j$ under $s(X)$. Because $s_j$ is a *coefficient-linear / cross-axis* image of $s$ rather than a ring multiple of $s(X)$, anti-circulant absorption does not apply.

#assumption("Cross-Axis KDM-RLWE (`KDM-2D`)")[
  For $s <- {-1, 0, 1}^(N_"sec")$ in $R_"sec"$ ($gcd(2 n_Y, cond(cal(O)_W)) = 1$, $N_"sec" >= "4,096"$), polynomial-many samples $(a_i, b_i = -s(Y^(-1)) a_i + Delta Phi_i (s) + e_i) in (R'_q)^2$—where $a_i <- R'_q$ is uniform, $e_i$ is drawn from the scheme's error distribution ($"CBD"(1)$ in our implementation), and $Phi_i (s) in {s(X^(-1)) tilde(v)_i, s(X)}$—are computationally indistinguishable from uniform over $(R'_q)^2$.
]

For bounded-depth pipelines of length $L$, replacing $s$ with an acyclic leveled key chain $s_0 -> s_1 -> dots -> s_L$ eliminates `KDM-2D` completely, reducing security to decisional RLWE over $R_"sec"$ with our secret and error distributions by a standard hybrid argument (not written out here). Unbounded continual learning over a fixed secret share requires circularity—just as FHE bootstrapping does—and relies on `KDM-2D`.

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
  caption: [Structural comparison across Matrix-FHE and Matrix-HSS families at matrix dimension $d = 128$ (parameters targeting $lambda >= 128$; estimates `[Unreproduced]`). Rows for [GL25], [KLLL26], [Kim26] are taken or derived from those papers and were not re-measured.],
) <schemetbl>

#figure(
  tbl(
    (1.4fr, 0.65fr, 0.65fr, 0.75fr, 1.15fr),
    [*Ring Instantiation*], [*$N_"sec"$*], [*$log_2 q$*], [*$gcd(2n_Y, c)$*], [*Est. Security (`[Unreproduced]`)*], table.hline(),
    [*Broken* $W^32+1, Y^128+1$], [`4,096`#super[‡]], [`88 b`], [`64 != 1`], [*insecure (`C2` -> dim 128)*],
    [$Phi_51 (W), Y^128+1$], [`4,096`], [`88 b`], [`1` ($c=51$)], [`> 135 b` (`SubChunk-1`/`WY`)],
    [*$C_127^((7)), Y^256+1$ (Default)*], [*`4,608`*], [*`88 b`*], [*`1` ($c=127$)*], [*`> 135 b` (`SubChunk-1`/`WY`)*],
    [$C_127^((3)), Y^128+1$ (`125b`)], [`5,376`], [`125 b`], [`1` ($c=127$)], [`> 136 b` (`SubChunk-6`)],
  ),
  placement: top,
  caption: [Estimated primal/dual BKZ security of secret rings $R_"sec"$ (`[Unreproduced]`: the estimator version, error distribution and raw output are not archived in the artifact). Only the $C_127^((7)), Y^256 + 1$ row at $q = 2^27 p_61$ is implemented; the $Phi_51$ and $C_127^((3))$ rows are design alternatives. #super[‡]Nominal degree collapses under `Falsifier C2`.],
) <sectbl>

= Oracle-Free Online 3-Party Rounding and Share Lift (Dealer Preprocessing)

== Divisible-modulus `Po2` carry rounding (`2026/1058`)

To eliminate `Falsifier R1` and `Falsifier R2` across three custodians, we choose divisible modulus $q = Delta dot p_61$ with $Delta = 2^k$ ($k in {27, 28, 64}$). Suppose custodians hold additive shares $x_0, x_1, x_2 in ZZ_q$ of $Delta m + e_"signed"$ with $abs(e_"signed") < Delta slash 4$, biased locally by $x'_0 = (x_0 + Delta slash 4) mod q$ so $e' = e_"signed" + Delta slash 4 in [0, Delta slash 2)$. Over $ZZ$, $x'_0 + x_1 + x_2 = Delta m + e' + k_"wrap" (Delta p_61)$ for some $k_"wrap" in {0, 1, 2}$.

#theorem("divisible-modulus carry cancellation", src: [`damgard_divisible_modulus_carry_rounding`])[
  For any $Delta > 0, t > 0$, and $z_0 + z_1 + z_2 = x + k (Delta t)$ over $NN$, letting $q_c = floor(z_c slash Delta)$, $r_c = z_c mod Delta$, and $c = floor((r_0 + r_1 + r_2) slash Delta)$ satisfies $c <= 2$ and $(q_0 + q_1 + q_2 + c) mod t = floor(x slash Delta) mod t$, cancelling $k$ identically.
]

Lean 4's `damgard_divisible_modulus_carry_rounding` proves the exact Euclidean carry identity. Computing $c$ securely *without* an oracle that sees $r_0, r_1, r_2$ uses Damgård et al.'s 1-round `Po2` conversion [DKOP26]: offline, a dealer distributes shares of uniform $r in [0, Delta slash 2)$ and $b in {0, 1}$ across both $ZZ_Delta$ and $FF_(p_61)$ (a trusted dealer in our implementation; a Ring-LPN PCG over Galois rings [LXYY25] with PIR-authenticated verification [BGH+26] is the intended replacement and is not implemented). Online, custodian $c$ broadcasts the `27`-bit masked remainder $z_c = (x'_c + [r + (Delta slash 2) b]_Delta) mod Delta$ (`1` round). From $z_"pub" = sum_c z_c mod Delta$, parties read $b' = msb(z_"pub") = msb(e' + r) xor b$ and $y_"low" = z_"pub" mod (Delta slash 2)$, form $[e']_(p_61) = y_"low" + (Delta slash 2)[b xor b']_(p_61) - [r]_(p_61)$ locally (where $[b xor b'] = [b]$ if $b' = 0$ else $1 - [b]$), and output $y_c = (x'_c - [e']_(p_61)) dot Delta^(-1) mod p_61$. Because $e' + r in [0, Delta)$, the opened $z_"pub"$ is uniform and independent of $e'$ (by the one-time-pad argument of [DKOP26]; not mechanized). Exact divisibility $q = Delta dot p_61$ ($t = p_61 mid q$) makes the scaling-bias term $nu(mu) = q mu - t Delta(mu)$ of Choe, Kang, and Stehlé's `IND-CPA-D` Attack 3 [CKS26] vanish identically (`divisible_modulus_kills_cks26_bias` in `DeepSoundness.lean`, also pinned in `AuditAxioms.lean`). A KeyGen canonical-norm filter ($max_omega abs(s(omega)) <= 3.0 sqrt(2 N_"sec" slash 3)$) together with $C_127^((7))$'s worst-case normal-basis bound `239` is the intended mitigation for canonical-spike decryption failures; the filter is not yet implemented in `validation/`.

== Closing the 3-party share-lift gap (`Falsifier R_lift`)

A critical subtlety missed by naive prototypes (`Falsifier R_lift`) arises when lifting rounded shares $y_0, y_1, y_2 in [0, p_61)$ of $u_t = v_t - p_t in [-B, B]$ ($B <= 2^48$) back into $ZZ_q$ ($q = 2^27 p_61$) for the next step. Over $ZZ$, $y_0 + y_1 + y_2 = u_t + k_"lift" p_61$ with $k_"lift" in {0, 1, 2}$. Because $p_61 = 127 dot 2^54 + 1 equiv 1 (mod 2^27)$, feeding unadjusted $(y_c mod 2^27, y_c)$ into $ZZ_q$ shifts the $mod 2^27$ CRT limb by $+k_"lift" != 0$, corrupting subsequent multiplications by uniform $k_"lift" dot a mod q$! (In 2-of-2 BKS sharing, centered shares wrap with probability $<= 2 B slash p_61 < 2^(-12)$, or $< 2^(-40)$ at $B <= 2^20$; at 3 parties, $k_"lift" in {0, 1, 2}$ occurs with probability $approx 1$.)

We eliminate any trusted reshare oracle via an exact algebraic consequence of Riesel-61's structure $p_61 = 127 dot 2^54 + 1$:

#protocol("oracle-free-online Riesel-61 top-slice share lift & Beaver update (dealer-preprocessed)", src: [`custody.rs:lift_round1_vec..lift_finish_vec`])[
  Given 3-party shares $y_0, y_1, y_2 in FF_(p_61)$ of $u in [-2^50, 2^50)$ and preprocessed lift tuple $(["pad"]_(2^16), [r_ell]_(2^43), [b_ell]_(2^43), [r_k]_Delta, [2^16 r_k]_(2^43))$ ($r_ell in [0, 2^15), b_ell in {0, 1}, r_k in ZZ_Delta$):
  1. *Top-slice scaling:* Party $0$ sets $y'_0 = (y_0 + 2^51) mod p_61$ ($y'_1 = y_1, y'_2 = y_2$), so $u' = u + 2^51 in [0, 2^52)$ and $sum_c y'_c = u' + k_"lift" (127 dot 2^54 + 1)$. Writing $y'_c = 2^54 h_c + ell_c$ ($h_c = y'_c >> 54 in [0, 127], ell_c < 2^54$) gives $sum_c h_c = 127 k_"lift" - delta_ell$ where $delta_ell = floor((sum_c ell_c - u' - k_"lift") slash 2^54) in {0, 1, 2}$.
  2. *`516 × 127 = 2^16 - 4` quotient isolation:* Party $c$ locally forms $x_("lift", c) = (516 h_c + bb(1)_[c=0] dot 2^14) mod 2^43$. Summing over $c in {0, 1, 2}$ yields:
     $ sum_(c=0)^2 x_("lift", c) = 516(127 k_"lift" - delta_ell) + 2^14 = 2^16 k_"lift" + underbrace((2^14 - 4 k_"lift" - 516 delta_ell), e_"lift" in [15344, 16384] subset [0, 2^15)). $
  3. *2-round masked carry open:* Parties open $z_ell = sum_c (x_("lift", c) + ["pad"]_(2^16)) mod 2^16$ (`2 B`/party), reconstruct $[e_"lift"]_(2^43)$ from $z_ell$ and $([r_ell], [b_ell])$, open $2^16 (k_"lift" + r_k) = sum_c (x_("lift", c) - [e_"lift"]_(2^43) + [2^16 r_k]_(2^43)) mod 2^43$, shift right by $16$ to obtain $[k_"lift"]_Delta = (k_"lift" + r_k) - [r_k]_Delta$, and output exact CRT shares $share(u)_(q, c) = ((y_c - [k_"lift"]_(Delta, c)) mod Delta, y_c)$.
  4. *Beaver rank-1 dual-share update:* To update $share(s(Y) S_t)_q += beta_t share(u_t)_q times.o share(s(Y) k_t)_q$ under `G-EncQuery` without revealing $u_t$ or $s$, custodians consume one preprocessed outer-product triple $([a_u], [b_"sk"], [a_u times.o b_"sk"])$, opening only masked $(u_t - a_u, s(Y) k_t - b_"sk")$.
]

#figure(
  tbl(
    (1.75fr, 0.62fr, 0.62fr, 1.05fr, 1.15fr),
    [*Crossing Regime ($H=16, d=128$)*], [*Parties*], [*Rounds*], [*Scalars / Step*], [*Online Wire / Step*], table.hline(),
    [RLWE `E2S`+`S2E` prototype (external, not re-measured)], [—], [`2`], [`786,432` (`32` cts)], [`~5,376 KiB` (`E2S` only)],
    [2-Server BKS `TM-HSS` (centered lift)], [`2` ($t=1$)], [`0` / `1`], [`4,096` (`p_t, y_t`)], [`0`–`32.0 KiB`],
    [3P `TM-HSS` (`G-Pub`: `Po2` + Riesel lift)], [`3` ($t=2$)], [`3`], [`4,096` + `2,048`], [`84.0 KiB` (computed)],
    [3P `TM-HSS` `pubk` (6-rd IPC + `128×4608` Beaver)], [`3` ($t=2$)], [`6`], [`6,144` + `9.44M`], [`15.14 MB` (`95.1 ms` p50)],
    [3P `TM-HSS` `shk` (no cleartext `k_t, u_t` at workers)], [`3` ($t=2$)], [`6`], [`6,144` + `14.16M`], [`22.46 MB` (`119.1 ms` p50)],
  ),
  placement: top,
  caption: [Online crossing rounds, scalar counts, and socket traffic across 16 heads (`15.14 MB` and `22.46 MB` include full `ct_k, ct_q` ingress and $128 times 4,608$ Beaver dual-share updates across 3 worker processes; `[Reported]`, log not archived). All openings are relayed through the dealer/coordinator process (star topology); bytes are loopback Unix-socket bytes.],
) <crosstbl>

@crosstbl compares crossing traffic across regimes: under `G-Pub`, online wire is `84.0 KiB/step` (computed) and the scalar count is `>128×` below the external RLWE prototype's crossing, while full `G-EncQuery` 3-worker custody (`pubk`, and `shk` with no cleartext at workers) streams `15.14–22.46 MB/step` across 6 framed socket rounds with no plaintext exposure to any custodian worker (the dealer/client that prepares inputs and correlations sees everything).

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

*Scope note on Lean mechanization, `Falsifiers P1–P4`, and QROM soundness.* Lean 4 mechanizes the universal algebraic completeness and rank-1 reduction identities (`adjoint_projected_gdn_identity`, `matInner_outerProd_eq_vecDot_matVec`, `adjoint_rank1_probe_matvec_step`), while the Schwartz–Zippel inductive soundness bound above holds relative to binding commitments on $(S_0, S_T)$ and the step vectors. @tampertbl summarizes the four adversarial forgery classes verified deterministically in both `traced_matrix_hss_projected_epoch.py` and `bench_hfhss.rs` (fixed-seed self-tests; the live multi-process `P1` test runs at $d = 16, T = 4$). Note a subtle bug caught during our hostile audit: an earlier benchmark checked only `y_t` readouts (`mu_t = 0`), which fails to catch `P1` if an attacker forges $p_(t^*)^*$ and consistently updates $S_(t^*..T)$; sampling nonzero `mu_t <- B61Ext5` binds *both* $p_t$ and $y_t$. Under a QROM analysis of the compiled argument [CDHZ25] at $Q_"qrom" = 2^64$ quantum oracle queries (requiring round-by-round error $<= 2^(-264.4)$), $abs(E) approx 2^304.94$ eliminates all *algebraic* sumcheck/adjoint error terms; the PCS *query* phase error $(1 - delta)^q$ is independent of $abs(E)$ and would be discharged by unique-decoding query counts in a `WhirPcs61`-style PCS (`[Modeled]`; our implementation uses interactive verifier coins and has no Fiat–Shamir transform or PCS).

#figure(
  tbl(
    (1.15fr, 1.85fr, 1.35fr),
    [*Adversarial Class*], [*Cheating Prover Strategy ($T = 64$)*], [*Catch Mechanism & Soundness*], table.hline(),
    [`P1` (Adaptive `p_t`)], [Forge $p_(t^*)^* = p_(t^*) + delta$, recompute $u_(t^*), S_(t^*..T), y_(t^*..T), S_T$ honestly], [Caught at first deviation $t^*$ by $mu_(t^*) inner(Delta p_(t^*), w) != 0$ ($<= 2^(-303.9)$).],
    [`P2` (Mid-epoch `y_t`)], [Flip 1 LSB of $y_(29, 7)$ while keeping $S_0, S_T$ unchanged], [Caught by backward scan $lambda_29 inner(Delta y_29, w) != 0$ (caught in the fixed-seed self-test).],
    [`P3` (Boundary `S_T`)], [Perturb $S_T [13, 91] += 1$ without altering readouts $y_(1..T)$], [Caught by forward scan $z_T != S_T^top r$ ($<= 2^(-304.9)$).],
    [`P4` (Cross-step cancel)], [Inject opposite errors $+delta, -alpha_(t+1) delta$ across two steps], [Random independent $(lambda_t, mu_t) <- E^T$ break algebraic cancellation.],
  ),
  placement: top,
  caption: [Adversarial tamper-rejection matrix for the combined forward-projection and reverse-time rank-1 adjoint verifier.],
) <tampertbl>

== Epoch folding (`Symphony` $Phi_81$) and closing `Hole B`

To prove the $O(T d)$ vector dot products and `27`-bit carry/remainder range bounds across $T$ steps without embedding Fiat–Shamir hashes inside R1CS circuits, we specify an instantiation of Chen's Commit-and-Open high-arity lattice folding (`Symphony`, `2025/1905` [Che25]) over $p_61$ (design + Lean lemmas; `[Modeled]`, not implemented), which closes two soundness seams:

1. *1-shot field folding over inert $Phi_81 (X) = X^54 + X^27 + 1$:* Over $p_61 = 127 dot 2^54 + 1$, power-of-two $X^64 + 1$ splits completely into 64 linear factors, breaking `[LS18]` ternary difference invertibility. Because $p_61 equiv 2 (mod 9)$, $Phi_81 (X) = X^54 + X^27 + 1$ is *irreducible* over $FF_(p_61)$, making $R_(p_61, Phi_81) tilde.equiv FF_(p_61^54)$ a field in which every nonzero challenge difference in ${-3, dots, 3}^54$ ($abs(S) = 7^54 approx 2^151.6$) is unconditionally invertible, and monomial table polynomial $t_Phi (X) = -sum_(i=1)^26 i X^(54 - i)$ gives exact signed constant-term extraction (`mulPhi81_monomial_reduction_sound`, `phi81_monomial_constant_term_lookup`).
2. *Closing `Hole B` approximate-slack quotient forgery via Epoch-Wide `D1b` LogUp:* Integer rescaling relations $t P = Q y + s$ fail completely under wrapping `u64` arithmetic (`hole_b_u64_wrap_counterexample`) and require exact remainder bounds $0 <= s < Q$ (`exact_euclid_quot_rem_unique`). Crucially, `Symphony`'s built-in projection range proof $Pi_"rg"$ only extracts relaxed bounds $norm(d'_m) <= B' approx 27.7 sqrt(ell_h) 2^(w-1) >> 2^w$: `symphony_approx_slack_forgery` proves universally that whenever $B' >= 2 dot 2^w$, a cheating prover can forge $y' = y - 1$ and $s' = s + Q$ by absorbing the base-$2^w$ digits of $Q$ into $d'_m$! We propose sealing `Hole B` with zero slack by decomposing remainders into `20`-bit digits and accumulating multiplicities across all $T$ steps into *one shared table* `mult_epoch[0 .. 2^20)` (size independent of $T$), checked via a single batched `B61Ext5` LogUp sumcheck (not implemented; its cost enters @kerneltbl only as a modeled constant).

== Reconciling fixed-point exactness with HSS noise (`P5–P7`)

In fixed-point `GDN` ($alpha_t = tilde(alpha)_t slash s_alpha$ with $s_alpha = 2^(b_alpha) = 64, b_alpha = 6$), three concrete traps govern how $S_t$ may be scaled:

#falsifier("P5, P6, and P7 — rank-d remainders, readout wrap, and HSS noise overflow", src: [`traced_matrix_hss_projected_epoch.py`])[
  1. *Per-step matrix rounding breaks rank-1 compression (`P5`):* Rounding all $d^2$ entries of $S_t$ every step ($s_alpha S_t = tilde(alpha)_t S_(t-1) + tilde(beta)_t k_t u_t^top - R_t$) produces a generically *full-rank* remainder $R_t$ ($rk(R_t) = 16$ at $d = 16$ in our fixed-seed spike). Leaving $rho_t = R_t w$ uncommitted allows readout forgery (`P5b`, demonstrated in the spike); committing $R_t$ restores $O(T d^2)$ witnesses (`P5a`).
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
      ..row_bar([$C = 2$], 31.5, 26.2, [`90b` ($Delta = 2^29$) `SubChunk-2`]),
      ..row_bar([$C = 4$], 43.5, 38.4, [Needs $Delta >= 2^41$ (`102b`)]),
      ..row_bar([$C = 6$], 55.5, 50.8, [`125b` ($Delta = 2^64$) `SubChunk-6`]),
      ..row_bar([$C = 8$], 68.9, 63.1, [*FAILS* (`P6` wraps $p_61$!)]),
    )
  },
  placement: top,
  caption: [`[Modeled]` (worst-case bounds from `traced_matrix_hss_projected_epoch.py`; only the $C = 1$, $Delta = 2^27$ point is exercised by the Rust implementation, with $alpha_t = 1$). Joint fixed-point readout magnitude ($b_alpha = 6, d = 128$) and `TM-HSS` contraction noise across deferred sub-chunk lengths $C$. `SubChunk-6` requires $Delta = 2^64$ ($q = 2^64 p_61$), while compact $q = 2^27 p_61$ admits only $C = 1$; `SubChunk-2` needs $Delta = 2^29$ (`90b`), since $2^26.2 > Delta slash 4 = 2^26$ at $Delta = 2^28$.],
) <budgetfig>

Enforcing *both* $C b_alpha + b_S + b_q + log_2 d < 60.98 L - 1$ and $norm(S_C^"num" cstar e)_infinity < Delta slash 4$ (@budgetfig) yields two consistent operating points: (1) *Compact `88–90b` (`SubChunk-1` / `SubChunk-2` / `WY`):* $q = 2^27 p_61$ supports $C = 1$ and $q = 2^29 p_61$ supports $C = 2$ ($norm(S_2^"num" cstar e)_infinity approx 2^26.2$ is past $Delta slash 4 = 2^26$ at $Delta = 2^28$), $N_"sec" = "4,608"$ ($C_127^((7))$), or division-free Neumann `WY` representation $(I + L)^(-1)(V - K S_0^top)$ where $S_t$ rescales once per $T$-step epoch; (2) *2-Word `125b` (`SubChunk-6`):* $q = 2^64 p_61$ (`(u64, u64)` CRT), $N_"sec" = "5,376"$ ($C_127^((3))$), where $norm(S_6^"num" cstar e)_infinity < 2^59.8 < Delta slash 4 = 2^62$ and $abs(tilde(y)_6) < 2^55.47 < p_61 slash 2$ (`4.52b` margin, `0` intra-chunk drift), checkpointing $S_(6m)$ every 6 steps.

= Mechanized Verification and Evaluation

== Mechanized Lean 4 kernel audit (`42` of `94` `#guard_msgs` theorems)

We mechanized the algebraic core of `hfhss` in standalone Lean 4 [MU21] (`leanprover/lean4:v4.36.0`, zero Mathlib or external dependencies; the four modules in @leantbl plus `AuditAxioms.lean` are `~3,340` LOC of the `8,639` in `lean/Hfhss/`, which holds 285 public theorems across eight files). Every exported theorem in @leantbl is wrapped in `#guard_msgs in #print axioms` inside `AuditAxioms.lean` so `lake build` fails if any `sorryAx` or custom `axiom` enters the dependency cone. All 42 theorems depend only on a subset of `[propext, Classical.choice, Quot.sound]`: 11 on all three, 27 on `[propext, Quot.sound]`, and four computational certificates on no axioms at all. `AuditAxioms.lean` pins 94 theorems in total; the other 52 belong to companion results outside this paper's scope.

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.15fr, 0.42fr, 2.55fr, 1.55fr),
    [*Lean 4 Module*], [*Count*], [*Representative `#guard_msgs`-Pinned Theorem Identifiers*], [*Scope & Explicit Boundary*], table.hline(),
    [`Riesel61.lean`], [`17`], [`mul_lt_p61_sq`, `mul_lt_two_pow_122`, `wire_concat_eq_arith_suffix_sums`, `telescoping_suffix_sum_identity`, `reduceP61_spec`, `reduceP61_eq_mod`, `reduceP61_eq_3way_of_lt_sq`, `i_p61_sq_add_one_mod`, `eta127_root_spec`, `eta127_primitive_order_127`, `nat_pow5_sub_self_mod5`, `mod5_eq_one_iff_pow5_mod5_eq_one`, `p61_sub_one_coprime_5`, `p61_pow5_sub_one_coprime_5`, `d_inv5_spec`, `reduceB61Ext5Deg8_eq_polyRem`, `reduceB61Ext5Deg8_euclid_identity`], [Proves `122b` suffix-sum wire reducer, order-4/127 roots, mod-5 S-box dichotomy, & `0`-mul `B61Ext5` polynomial remainder.],
    [`TracedMatrixHss.lean`], [`6`], [`traceMul_eq_matmul_transpose`, `negacyclic_adjoint`, `traced_axis_hss_commutes`, `first_axis_hss_counterexample`, `reversed_col_dual_readout`, `reversed_col_rank1_update`], [Proves universal `traceMul = U V^T`, `(T1a)` commutation, `T0` refutation, & `M1` dual readout in $ZZ[X]$ (`N >= 2d^2` wrap outside Lean).],
    [`CarryRoundingAndFolding.lean`], [`12`], [`damgard_divisible_modulus_carry_rounding`, `hole_b_u64_wrap_counterexample`, `exact_euclid_quot_rem_unique`, `symphony_approx_slack_forgery`, `crt_unique_of_pairwise_coprime`, `ozaki_crt8_and_crt17_injective`, `mulPhi81_monomial_reduction_sound`, `phi81_monomial_constant_term_lookup`, `adjoint_projected_gdn_step_identity`, `adjoint_projected_gdn_identity`, `matInner_outerProd_eq_vecDot_matVec`, `adjoint_rank1_probe_matvec_step`], [Proves Euclidean `c <= 2` carry identity, `Hole B` slack forgery, Ozaki 8/17B CRT, $Phi_81$ lookup, & universal `T`-step adjoint completeness.],
    [`CryptanalysisFalsifiers.lean`], [`7`], [`gl8_defining_relations`, `gl8_pow2_cyclotomic_four_public_roots`, `gl_pow2_phi_rlwe_projection`, `okdm_2026_485_sign_erratum`, `zero_error_halfspace_leakage`, `wu2025_char2_bug_and_teichmuller_fix`, `f076_ultraflat_ntru_autocorrelation_leak`], [Proves keyless $W^4+1$ RLWE split (`C2`), `2026/485` sign & zero-error half-space leaks, `2025/1767` char-2 fix, & the scalar autocorrelation congruence behind the Gentry–Szydlo NTRU leak.],
  ),
  caption: [Inventory of the 42 `#guard_msgs`-audited theorems this paper relies on (`lean/Hfhss/AuditAxioms.lean` audits 94 in total; `Lean v4.36.0`, zero Mathlib, `0 sorry`).],
) <leantbl>

== In-process kernels, 3-worker-process custody, and scaling sweeps

*Trust model and scope of every measurement below.* All custody runs use a trusted dealer/coordinator: one process samples the HSS secret, holds the cleartext state, deals all correlated randomness, and relays every opening between custodians (star topology on one host). The inputs are a synthetic small-integer recurrence ($k_t, q_t, u_t$ in $[-3, 3]$, $v_t = p_t + u_t$ chosen by the coordinator, $alpha_t = beta_t = 1$) at the `Qwen3.5-0.8B` linear-attention shape ($H = 16$, $d = 128$); no model weights or activations are used, the state $S_t$ is the only secret-shared object, and nothing here evaluates a private full layer. Raw result logs are not archived with this version, so every number in this section is `[Reported]` (regenerable with `benches/src/bin/bench_hfhss.rs` and `validation/src/bin/run_scaling_suite.rs` driven by `validation/measure.py`).

We evaluate two standalone Rust 2021 suites (MSRV `1.99`; `benches/`: `opt-level = 3`, `lto = "thin"`; `validation/`: default release profile) on Linux `x86_64` (`Intel Core i9-12900`, AVX2, affinity-pinned to `22` of `24` logical CPUs, `8 GiB` cgroup per `validation/measure.py`): (i) `benches/` (`bench_hfhss`), benchmarking arithmetic primitives and a full in-process 3-custodian simulation (single address space, fixed-seed `SplitMix64` randomness, synthetic inputs, integer gates $alpha = 2, beta = 1$) of `C_127^((7))` vs. 1D `M1` (`N = 32,768` 3-prime NTT) `Dark-GDN` steps over $q = 2^27 dot p_61$; and (ii) `validation/` (`run_scaling_suite`), executing three separate `custodian_worker` OS processes over framed `UnixStream` sockets, each confined via *Linux Landlock ABI 3* (`PR_SET_NO_NEW_PRIVS` + `0700` directory scope) and kernel `SO_PEERCRED` peer authentication, driven by a fourth coordinator process that acts as trusted dealer and client and relays all openings.

#figure(
  placement: top, scope: "parent",
  tbl(
    (2.35fr, 0.72fr, 0.88fr, 0.92fr, 1.05fr),
    [*Pipeline Stage (`16 × 128 × 128` `Dark-GDN`, $q = 2^27 p_61$)*], [*Provenance*], [*`i9-12900` `1T`*], [*`i9-12900` `16T`*], [*Comparison (vs. external M2 Max reference where noted)*], table.hline(),
    [`Mont64` REDC mul / `p61` Lazy-128 dot (`1` red / `128` MACs)], [`[Reported]`], [`1.106` / *`0.493 ns`*], [—], [*`2.25×–3.08×`* (`2.03 GMAC/s`)],
    [`Mont64Ext5` / `B61Ext5` Karatsuba-15 + `0`-mul $X^5 = X + 5$], [`[Reported]`], [`43.51` / *`16.72 ns`*], [—], [*`2.60×–2.62×`* faster], table.hline(),
    [Single-server RLWE prototype (`dark_gdn_continual`, Apple M2 Max, external)], [`[External]`], [—], [—], [`66,504.11 ms` reference (`32` $N=8192$ cts; not re-measured)],
    [Local `TM-HSS` Contraction (`p_t + y_t`, 1 cust., Slot-CRT `L_0`)], [`[Reported]`], [—], [`14.871 ms`], [18-slot projection],
    [*Local `TM-HSS` Contraction (`p_t + y_t`, Period `c18 + tr_c127_pair`)*], [`[Reported]`], [—], [*`10.429 ms`*], [Coset W-conv `14.78 ms`],
    [3-Party `dkop27` Rounding (`4,096`) + Riesel Lift (`2,048`)], [`[Reported]`], [*`0.034 + 0.006 ms`*], [—], [no online oracle, `0` cliff],
    [Full 3-Custodian `M1` (`N = 32,768` 3-Prime NTT + Lift + Beaver)], [`[Reported]`], [`7,408.751 ms`], [`1,203.457 ms`], [`4.7×` slower than `TM-HSS` (`16T`)],
    [*Full In-Process 3-Custodian `C_127^((7))` `TM-HSS` Step*], [`[Reported]`], [*`939.864 ms`*], [*`258.359 ms`*], [*`4.7×` (`16T`) / `7.9×` (`1T`) vs. `M1`*],
    [`T = 64` `B61Ext5` Sumcheck Prover (`131,072` constr., / step)], [`[Reported]`], [`0.3717 ms`], [`0.3717 ms`], [`23.788 ms` / epoch],
    [`T = 64` Reverse-Time Adjoint (`p_t + y_t`) + SC Verifier (/ step)], [`[Reported]`], [`0.7351 ms`], [*`0.1008 ms`*], [`6.454 ms` / epoch (`16T`)],
    [*End-to-End In-Process `TM-HSS` + Adjoint + Sumcheck*], [`[Reported]`], [*`940.970 ms`*], [*`258.832 ms`*], [—],
    [*End-to-End In-Process + `Symphony` + `WhirPcs61` + `D1b` ($T=64 slash 256$)*], [`[Rep.+Mod.]`], [—], [*`276.94 / 263.81 ms`*], [`+18.1 / +5.0 ms` modeled],
  ),
  caption: [Decomposed `benches/` arithmetic and 3-custodian `C_127^((7))` ($N_"sec" = "4,608"$) `Dark-GDN` pipeline latencies on Intel Core `i9-12900`, executing encrypted `ct_k` & `ct_q` contractions, `dkop27` rounding, Riesel-slice lifting, and $128 times 4,608$ Beaver dual-share updates. In-process simulation of all three custodians with fixed-seed non-cryptographic randomness and synthetic inputs; best-of uncontended runs are reported (`[Reported]`, bench log not archived). The reference row is external (Apple M2 Max). Modeled outer-layer costs are constants (`0.605`, `17.5`, `4.375 ms/step`) from our M2 Max cost model.],
) <kerneltbl>

*In-process `C_127^((7))` vs. `M1` (`32k` NTT) and 3-worker-process socket custody (@kerneltbl, @ipctbl).* In `benches/`, a single custodian's pure `C_127^((7))` local contraction (`p_t + y_t`) runs in `10.429 ms/step` using period-basis `c18` coset W-convolution + `tr_c127_pair` Galois trace (`14.871 ms` in Slot-CRT `L_0`), while `4,096` `dkop27` roundings and `2,048` Riesel-slice lifts take `0.034 ms + 0.006 ms`. Executing all three custodians with freshly generated (fixed-seed) $128 times 4,608$ Beaver dual-share updates in one process takes `258.359 ms/step` (`16T`) vs. `1,203.457 ms/step` for apples-to-apples `M1` (`N = 32,768` 3-prime NTT)—*`4.7×` faster at `16T` and `7.9×` faster at `1T`* (`939.86 ms` vs. `7,408.75 ms`). Adding modeled outer `Symphony` Ajtai + `WhirPcs61` + `D1b` LogUp brings total `G-EncQuery` in-process step time to `276.937 ms` ($T = 64$) and `263.812 ms` ($T = 256$).

When each custodian runs in its own isolated OS address space and thread pool (`validation/`, @ipctbl), executing all 6 online socket rounds per step achieves *`95.084 ms/step` p50* (`16T`, `15.14 MB/step` socket; `31` timed steps on a synthetic $alpha_t = beta_t = 1$ recurrence) in `pubk` mode, where each sample includes the amortized prover+verifier time of a separately run cleartext $T = 64$ fixture adjoint sumcheck (`180 B/step` of sumcheck messages), and *`119.080 ms/step` p50* (`22T`, `22.46 MB/step` socket) in `shk` mode with no cleartext $k_t, v_t,$ or $u_t$ exposed to any worker (the coordinator holds them). The `T = 64` fixture proof is computed and checked inside the coordinator, in the clear, with interactive challenges; it is not a proof over the live trace, it is not distributed, and it has no commitments or Fiat–Shamir transform. *Proof bytes* throughout this section mean the sumcheck round polynomials only (`120 B` per round): the adjoint verifier additionally reads $S_0$, $S_T$ and the step vectors $k_t, u_t, q_t, p_t, y_t$ in the clear. Live fault-injection tests at toy size (`run_scaling_suite validate`, $d = 16$, $T = 4$, one head) exercise the distributed 3-party zero-sum-masked `ADJOINT` and range sumchecks (`14,400 B` prover messages), WAL anti-rollback (`STALE` rejection after mid-commit `SIGKILL`), malicious `DELTA` range-fault rejection, `Falsifier P1` adaptive `p_t`-lie rejection, and erasure of one custodian's share (one run: survivor $chi^2_30 = 27.44$, $I approx 10^(-4)$ bits).

#figure(
  placement: top, scope: "parent",
  tbl(
    (2.05fr, 0.45fr, 0.78fr, 0.78fr, 0.68fr, 0.78fr, 0.78fr),
    [*3-Worker-Process Mode (`validation/`, dealer-coordinated, synthetic; `[Reported]`)*], [*Thr*], [*`p50` / Step*], [*`p95` / Step*], [*`steps/s`*], [*Socket / Step*], [*Sumcheck msgs / Step*], table.hline(),
    [`pubk` (public `k_t`, shared `v_sh, u_sh`)], [`3`], [`245.615 ms`], [`417.369 ms`], [`3.82`], [`15.14 MB`], [`180 B`],
    [*`pubk` (public `k_t`, shared `v_sh, u_sh`)*], [*`16`*], [*`95.084 ms`*], [*`100.873 ms`*], [*`10.47`*], [*`15.14 MB`*], [*`180 B`*],
    [`shk` (dual-shared `(k_sh, u_sh)`, no cleartext `k_t, u_t` at workers)], [`3`], [`279.899 ms`], [`405.614 ms`], [`3.44`], [`22.46 MB`], [`180 B`],
    [*`shk` (dual-shared `(k_sh, u_sh)`, no cleartext `k_t, u_t` at workers)*], [*`22`*], [*`119.080 ms`*], [*`137.915 ms`*], [*`8.24`*], [*`22.46 MB`*], [*`180 B`*],
  ),
  caption: [`[Reported]` 3-worker-process custody step (`d=128, H=16`, `31` timed steps, synthetic $alpha_t = beta_t = 1$ recurrence, trusted dealer/coordinator relaying all openings) over Landlock-confined `UnixStream` sockets (`3.03–3.10 GiB` cluster peak RSS), executing all 6 online rounds; each sample adds the amortized time of a separately benchmarked cleartext $T = 64$ fixture adjoint sumcheck.],
) <ipctbl>

== Epoch verification scaling, emulated round delay, and modeled `G-Pub` ablation

@epochtbl and @wantbl report `[Reported]` scaling across epoch horizons $T in [16, 1024]$, matrix dimensions $d in [32, 512]$, and client-side sleep delays emulating round-trip latency `RTT` $in [0, 30]$ ms:
1. *Epoch verification without intermediate states (@epochtbl):* Materializing intermediate $128 times 128$ states grows witness size to `512 MiB` ($T = 256$) and `2.0 GiB` (`2.15 GiB` peak RSS, `4,543.1 ms` at $T = 1024$). Our rank-1 reverse-time adjoint check needs only $(S_0, S_T)$ and the step vectors (`~88 MB` at $T = 1024$, `105.4 MiB` RSS) plus a `19,200 B` sumcheck transcript, and runs `10.72×` faster (`423.72 ms`); at $T = 256$ the transcript is `15,360 B` and the check is `14.34×` faster (`82.76 ms`). The transcript sizes exclude commitments/openings to the step vectors, which the benchmark verifier reads in the clear.
2. *Dimension crossing ($d = 32..512$) and pipelining under emulated delay (@wantbl):* Across $d = 32..512$ (`16` heads, `16T`, in-process crossing sweep), `TM-HSS` crossings range from `0.90×` (`d = 32`, slower than `M1`) through `1.60×` (`d = 128`) to `6.70×` (`d = 512`: `58.366` vs. `391.329 ms`) relative to `M1`, and `23.9×`–`4.47×` relative to `RLWE BSGS`. Under an emulated `30 ms` round-trip delay (one client-side sleep per request over loopback Unix sockets; no bandwidth, jitter or loss model; `d = 128, H = 16`), pipelining a batch of $B = 32$ requests amortizes round-trips from `17.13 steps/s` (`B = 1`, `58.74 ms`) to *`59.53 steps/s` (`p50 = 388.05 ms`)*—within `10%` of `0 µs` throughput (`66.03 steps/s` at `16T`, `66.18 steps/s` at `22T`). The run moves `1.32 Gbps` over loopback, which a real cross-region link would also have to carry.
3. `[Modeled]` *Architectural `G-Pub` ZK ablation (not part of the reported measurements):* Under public-gate vector crossings (`G-Pub`, `84.0 KiB/step` wire, modeled 8-thread M2 Max cost model), `Symphony × HoistedB61` alone plateaus at `989.0 ms/step` ($T = 256$) due to `786k`-scalar BFV `E2S`/`S2E` crossings (`520 ms`) and `52.4M`-nibble Ajtai commitments (`280 ms`); `TM-HSS` without the rank-1 adjoint plateaus at `29.49 ms/step` (`22.94 ms` streaming Ajtai); combining `TM-HSS` + Riesel lift + Reverse-Time Adjoint + `WhirPcs61` + `D1b` LogUp reaches `10.25 ms/step` (`SubChunk-6`, `1.24 KiB`) and `6.19 ms/step` (`WY`, `1.16 KiB` at $T = 256$).

#figure(
  tbl(
    (0.44fr, 0.90fr, 0.88fr, 0.68fr, 0.82fr, 0.82fr, 1.00fr),
    [*$T$*], [*`Full` `p50`*], [*`Adjoint` `p50`*], [*Speedup*], [*`Full` Size*], [*Sumcheck Transcript*], [*Verifier Input*], table.hline(),
    [`16`], [`79.62 ms`], [*`17.58 ms`*], [*`4.53×`*], [`32.0 MiB`], [`7,680 B`], [`≈5.5 MB`],
    [`64`], [`212.98 ms`], [*`25.92 ms`*], [*`8.22×`*], [`128 MiB`], [`11,520 B`], [`≈9.4 MB`],
    [`256`], [`1,186.87 ms`], [*`82.76 ms`*], [*`14.34×`*], [`512 MiB`], [*`15,360 B`*], [`≈25.2 MB`],
    [*`1024`*], [`4,543.12 ms`], [*`423.72 ms`*], [*`10.72×`*], [`2.00 GiB`], [*`19,200 B`*], [*`≈88.1 MB`*],
  ),
  placement: top,
  caption: [`[Reported]` epoch witness verification scaling (`16 × 128 × 128`, `1T` `i9-12900`; `Adjoint` peak RSS = `105.4 MiB` vs. `2.15 GiB` `Full` at $T = 1024$); cleartext fixture traces with $alpha_t = beta_t = 1$, interactive verifier coins, no commitments; transcript bytes exclude the step vectors and boundary states the verifier reads, which make up the *Verifier Input* column ($16 dot (2 d^2 + 5 T d)$ words of `8 B`).],
) <epochtbl>

#figure(
  tbl(
    (1.25fr, 1.15fr, 1.25fr, 0.95fr),
    [*Emulated Round Delay (client sleep)*], [*`B = 1` `p50` (`steps/s`)*], [*`B = 32` `p50` (`steps/s`)*], [*Socket BW*], table.hline(),
    [`0 µs` (Unix, `22T` / `16T`)], [`27.16 ms` (`36.83/s`)], [`331.7 / 302.9 ms` (*`66.2/s`*)], [`1.46 Gbps`],
    [`250 µs` (LAN-like)], [`27.95 ms` (`35.87/s`)], [`334.90 ms` (`61.87/s`)], [`1.37 Gbps`],
    [`5 ms` (metro-like)], [`33.72 ms` (`29.33/s`)], [`372.95 ms` (`59.78/s`)], [`1.32 Gbps`],
    [*`30 ms` (cross-region-like)*], [`58.74 ms` (`17.13/s`)], [*`388.05 ms` (`59.53/s`)*], [*`1.32 Gbps`*],
  ),
  placement: top,
  caption: [`[Reported]` 3-worker-process `TM-HSS` readout crossing throughput (`d = 128, H = 16`, `16T`) under emulated latency (client-side sleep on loopback Unix sockets; single readout crossing, not the full 6-round step).],
) <wantbl>

= Related Work, Limitations, and Conclusion

*Related work.* Boyle, Kohl, and Scholl [BKS19] introduced RLWE-based RMS HSS with subtractive noiseless memory shares. Kim, Li, Lin, and Liu (`2026/485`) [KLLL26] packed $Theta(sqrt(n))$ slots via interval encoding, and Kim (`2026/1569`) [Kim26] eliminated zero-padded secrets via tensor encodings over mixed-radix FFTs (`N = 41,472`); `TM-HSS` instead exploits Gentry–Lee's trace contraction [GL25] over odd-conductor Gaussian periods [PP25, HLS+26] to achieve *zero NTTs* and *zero relinearization keys* for dense matrices. Damgård et al. (`2026/1058`) [DKOP26] introduced divisible-modulus `Po2` conversion for threshold FHE decryption, which we extend with a Riesel-slice $FF_(p_61) -> ZZ_q$ lift to close multi-hop 3-party HSS chains (with dealer-generated correlations; Ring-LPN PCGs [LXYY25] are the intended source). Chen's `Symphony` (`2025/1905`) [Che25] introduced high-arity Commit-and-Open lattice folding; we propose porting its ring to inert $Phi_81 mod p_61$ and repairing its `Hole B` range-slack vulnerability via Epoch-Wide `D1b` LogUp (design and Lean lemmas only), and we compress stateful recurrence witnesses by $d times$ via reverse-time rank-1 adjoints.

*Limitations and open seams.* (1) *Adapter vs. full-model scope:* Our protocols execute and prove linear-recurrence memory adapters (`GDN` / SSMs); secret-sharing nonlinearities (`SiLU`, `RMSNorm`, softmax) across a full LLM requires separate function-secret-sharing (`DPF`/`DCF`) or MPC garbling protocols (a prototype exists in `crates/dark-nonlin`; it is out of scope here). (2) *Semi-honest crossings and trusted dealer:* Online `Po2` rounding and Riesel-slice lifting assume semi-honest custodians and dealer-generated correlations; replacing the dealer by a Ring-LPN PCG [LXYY25] and adding active abort security via `O(m^2 w)` PIR-authenticated MACs [BGH+26] and SPDZ/`aHMAC` checks [DPSZ12] is future work. (3) *Secret decay gates and circularity:* Encrypting scalar gates $alpha_t$ (`G-EncGate`) incurs $O(H d^2)$ ciphertext-share products per step, and unbounded-horizon custody under a static key relies on `Cross-Axis KDM-RLWE` unless periodic key rotation is run. (4) *Collaborative outer PCS opening:* While `validation/` implements distributed 3-party zero-sum-masked `ADJOINT` and range sumchecks (at $d = 16, T = 4$; `14,400 B`, without revealing $u_t$ to workers), extending zero-knowledge masking through the outer `WhirPcs61` Reed–Solomon LDE opening remains modeled rather than wired end-to-end across sockets. No commitment scheme, Fiat–Shamir transform, `Symphony` folding, LogUp, or PCS is implemented; their costs are modeled constants. (5) *Evaluation scope:* all measurements use synthetic small-integer recurrences ($alpha_t = beta_t = 1$ in `validation/`), a trusted dealer/coordinator in a star topology on one host, and an external baseline measured on different hardware; no model weights or activations are used, no private full layer is evaluated, and raw result logs are not archived with this version.

*Conclusion.* Placing an odd-conductor Gaussian-period secret on the traced axis of a bivariate ring turns homomorphic secret-shared matrix multiplication into plain integer GEMMs with zero NTTs, while rank-one reverse-time adjoints verify moving $d times d$ fast-weight states from 1D boundary and vector commitments alone. Pairing algebraic falsifiers with mechanized Lean 4 proofs keeps every cryptographic shortcut anchored to exact arithmetic invariants.

#heading(numbering: none)[References]
#{
  set text(size: 7.3pt)
  set par(justify: false, leading: 0.37em, spacing: 2.5pt, hanging-indent: 1.55em)
  let refs = (
    [[BGH+26] E. Boyle, N. Gilboa, M. Hamilis, Y. Ishai, A. Nof, "Dishonest-Majority Secure Computation via PIR-Authenticated Multiplication Triples", CRYPTO 2026 (IACR ePrint 2026/257).],
    [[BKS19] E. Boyle, L. Kohl, P. Scholl, "Homomorphic Secret Sharing from Lattices Without FHE", EUROCRYPT 2019 (IACR ePrint 2019/129).],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", IACR ePrint 2025/2166, 2025.],
    [[Che25] B. Chen, "Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding", IACR ePrint 2025/1905 (rev. 2026).],
    [[CKS26] H. Choe, M. Kang, D. Stehlé, "New IND-CPA-D Attacks on BFV and BGV", ACM CCS 2026 (IACR ePrint 2026/2546).],
    [[DKOP26] I. Damgård, S. Kolby, C. Orlandi, S. Pawlak, "Efficient MPC-Based Modulus Conversion for Threshold FHE Decryption", IACR ePrint 2026/1058, 2026.],
    [[DPSZ12] I. Damgård, V. Pastro, N. Smart, S. Zakarias, "Multiparty Computation from Somewhat Homomorphic Encryption", CRYPTO 2012.],
    [[Dum26] J. Dumezy, "A Practical Key-Recovery Attack on GRAFHEN (HEnbane)", IACR ePrint 2026/1460, 2026.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, Oct 2025.],
    [[GS02] C. Gentry, M. Szydlo, "Cryptanalysis of the Revised NTRU Signature Scheme", EUROCRYPT 2002.],
    [[GS26] R. Géraud-Stewart, "GRAFHEN is not IND-CPA secure" & "Practical Equivalent-Key Recovery in GRAFHEN (Maverick)", IACR ePrint 2026/700 & 2026/1518, 2026.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, May 2026.],
    [[Kim26] J. Kim, "Tensor Encodings for SIMD HSS", IACR ePrint 2026/1569, 2026.],
    [[KLLL26] J. Kim, H. Li, H. Lin, Z. Liu, "SIMD HSS and aHMAC from Interval Encoding with Application to One-Bit-Per-Gate Garbling", IACR ePrint 2026/485, 2026.],
    [[LS18] V. Lyubashevsky, G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018.],
    [[LXYY25] Z. Li, C. Xing, Y. Yao, C. Yuan, "Efficient Pseudorandom Correlation Generators over Z/p^k Z", IACR ePrint 2025/1223, 2025.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[PP25] C. Peikert, Z. Pepin, "Vive Galois! Part I: Optimal SIMD Packing and Packed Bootstrapping for FHE", IACR ePrint 2025/1760, Sep 2025.],
    [[WZD+25] Z. Wu, X. Zhang, Y. Deng, Y. Wei, Z. Zhang, L. Yang, "Polylogarithmic Polynomial Commitment Scheme over Galois Rings", IACR ePrint 2025/1767, 2025.],
    [[YKH25] S. Yang, J. Kautz, A. Hatamizadeh, "Gated Delta Networks: Improving Mamba2 with Delta Rule", ICLR 2025 (arXiv:2412.06464).],
  )
  for r in refs {
    par(r)
  }
}

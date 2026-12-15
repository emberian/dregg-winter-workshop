# Eliminating intermediate masks from the packing check

This derivation follows [the two-sign Horner chain](stream-equations.md#3-the-workers-exact-map)
in [stream_reinspire.rs](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs),
specifically `chain_with_team`, `adjoint_hat` and `extract_h_prime_block_from_chains`.
Run `python3 scripts/packing_adjoint.py` from the repository root. The scalar
oracle uses the production modulus and root convention at toy degree 64,
starts at arbitrary mask polynomials $F_i$, and independently multiplies
polynomials in coefficient space. It checks a dense probe and row 17.
The latter gives squared norm 150724391. It does not build a proof or call Rust.

## Linear constraints

For each sign $σ$ let $m=n/2$, $a'_l=τ_σ a_l^{ks}$, and
$Z_k=∑_l z^l D_{kl}$. Keep the final public mask $A_0$ for decryption.
Enforce $D_{m-1,l}=0$ by construction. Then for $0≤k<m$ require

$$
 U_k(W)+∑_l a'_l D_{kl} = B_k,\qquad
 B_0=A_0,\qquad B_k=τ_{5^{-1}}Z_{k-1}\quad(k>0).
$$

Indeed $Z_{k-1}=τ_5 A_k$. With coefficient inner products, multiplication
by $a$ transposes to multiplication by $τ_{-1}a$, and $τ_h$ transposes to
$τ_{h^{-1}}$. Contracting the left side minus the right against $λ_k$
gives digit weights
$(τ_{-1}a'_l)λ_k-z^l τ_5λ_{k+1}$ with $λ_m=0$, the input term
$∑_k⟨λ_k,U_k(W)⟩$ and boundary $-⟨λ_0,A_0⟩$. Thus the linear checks can
share a random contraction. To bind the input to committed weights, pull
$λ$ back to $F_i$ by summing
$n^{-1} τ_σ(X^{-i5^{-k}} λ_{σk})$ over both signs and steps. For each
input block $b$, multiply that result by $τ_{-1}a_b$ and read the signed
$X^{-c}$ coordinate. Include the packed row shift if present.

**Canonicality matters.** With $z=256$ even restricting low digits to
$[-128,127]$ and the top digit to $[-2,2]$ admits both
`[0,0,0,-72,0,0,0,2]` and `[-1,0,0,72,0,0,0,-2]` for $⌊q/2⌋$ modulo $q$.
They differ by $q$ as integers. For exact agreement with Rust, compare the
signed digits from most to least significant against the expansions of
$±⌊q/2⌋$, inclusive. Lexicographic order works since the lower digits
can change by at most $z^l-1$ below place $l$. A field recomposition check
alone loses that information. Commit before sampling challenges. Charge
range and comparison constraints, commitments, and final openings even
if batched with the linear relation.

## Adjoint and exact row norms

Let $P$ be the forward negacyclic NTT, $R(s)=n-1-s$ and
$2r_k(s)+1=(2s+1)5^{-k} \bmod 2n$. Zero-pad a probe $ρ$ and put
$w_s=(Pρ)_{R(s)}/n$. For each $k,l,s$ add
$w_{r_k(s)}(PD_{σkl})_s$ to $v_l[s]$ for plus or $v_l[R(s)]$ for minus.
Then $(H^Tρ)_l=P^T v_l$. Equivalently a claimed adjoint can be tested
against a fresh key vector $K$ via $⟨ρ,HK⟩$, linear in the digits once
$ρ,K$ are fixed. Keep private sketch probes out of public transcripts.

For $ρ=e_j$, $PP^T=nR$ gives the exact row sum of squares as

$$
  n∑_{l,s}v_l[s]v_l[R(s)]\pmod q.
$$

Each integer entry sums at most $n$ signed digits, so
$8n(128n)^2≤2^{53}<q$ for $n≤4096$. This permits a unique integer lift
for each row. Bound the additional weight norm separately before adding.
A dense random probe has no such small lift. To check all rows, scatter
digit spectra into the slot matrix as in the Rust extractor and inverse
transform its output dimension. The formula saves the final row transforms.
It still takes $O(ℓn^2\log n)$ field work per full block and requires
checking the quadratic identities and bounds on every live row.

## What the permutation costs

Splitting coefficient $32g+b$ with $n=32T$, write odd slot exponent
$u=u_0+2Tv$, $u_0=2h+1<2T$. Then

$$
 ψ^{u(32g+b)}=(ψ^{32})^{u_0g} ψ^{u_0 b} (ψ^{2T})^{vb}.
$$

This requires the middle twiddle. The split alone does not turn the
full-ring $5^{-k}$ action into a shift on $v$. Alternatively label odd
slots $±5^i$. Then $r_k$ subtracts $k$ modulo $m$ and reversal flips
the sign. The multilinear extension of the shift predicate can be evaluated
bitwise by summing over the two carry states of $i'=i-k$ (test
$i'+k=i$ and discard final carry). Joining those labels back to natural
NTT order still requires a fixed permutation. A direct verifier can sum
the $n$ paired multilinear equality weights using a precomputed index
table, or one must supply a checked opening of that table. A permutation
of Boolean indices cannot in general be applied to an off-cube opening
by permuting its coordinates.

For the separate acyclic BSGS engine, the generator fixes $X^{32}$.
A giant exponent $a≡1\bmod 2T$ preserves $u_0$ and sends
$v$ to $av+u_0(a-1)/(2T)\bmod 32$. Its actual two stages constrain
$Z^1_{pr}=T_{pr}(W)$ and
$Z^2_p=σ^{8p}(∑_{r,l}a^1_{rl}D^1_{prl})$, with final mask
$∑_{p,l}a^2_{pl}D^2_{pl}$. The adjoint scatters stage one by that giant
permutation, stage two by identity. Use its own radix 128, nine digits
and key layout. The scalar oracle above covers the full-ring chain only.

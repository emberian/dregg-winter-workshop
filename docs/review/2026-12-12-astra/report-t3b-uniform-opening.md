# Target 3b • Uniform opening and the two ranks

Static mathematical review of `a774fe466e`, 2026-12-12. All source references are relative to `dsig-v2/`. Rust basenames refer to `crates/dsig-binfield/src/` and Lean basenames to `lean/Dsig/Crypto/`. I used source inspection and arguments only. No Cargo or Lean invocation, no measurements. The single opening is a prototype. The integration and retry loop in `notes/hiding.md:849–869,890–891` are future work.

## Ranked conclusions

1. **Keep the general-position check.** With independent uniform folds the first rank has a nonzero minor for every admitted row count (section 4). Its failure probability exceeds $2^{-128}$ at eight rows, exceeds $2^{-65}$ at ten, and is below $2^{-252}$ from sixteen on (sections 5 and 7). Counting every rejection as total loss cannot certify a $2^{-128}$ target at eight rows. This comparison concerns a proof technique, with no inference that a rejected instance discloses information.
2. **The second rank needs a statement about the inputs.** Some accepted shapes and point descriptions have success probability zero even with fresh opening coins. Check the actual number of claims before retrying. Section 6 gives a division-free matrix for the exact shifts, a conditional probability bound and the remaining nonvanishing problem for independently sampled points.
3. **The Lean hypothesis needs a domain restriction for word claims.** Fixed-coin masking works for differences preserving the public word answer. Section 2 proves this and shows why the unrestricted H3 can fail.
4. **The predicate is public on replay.** Independent retries select a biased coin distribution but preserve equal linear-view laws under the hypotheses in section 1. Section 3 proves at least 448 bits per unopened raw fiber with nine rows in this model. Hashes and Fiat–Shamir require separate treatment.

## 1. What the check conditions on

**The direct dependency claim holds for the intended public layout and statement.** The claim of independence needs a probability space. Let $k$ be the number of word variables and $d_0=k+\text{log_inv_rate}$. Write $F=\mathrm{GF}(2^{64})$, $E=\mathrm{GF}(2^{320})$, $f=f_0$, $R=2^f$, $L=2^{k-f}$, $B=2^s$, $J$ for the number of wholly uniform rows, $K$ for the number of point claims and $q$ for the number of **distinct** opened stage-0 fibers. Here $L$ is the row length and $B$ is the pad block length, both in words. Use $A$ for the event that the check passes. I assume a plan from `UniformPlan::new`, correct claims, fixed public query descriptions, and independent uniform words wherever `commit` asks for them. The callback type by itself promises no particular distribution (`pcs_uniform.rs:349–359,374–425`).

The linear view consists of the opened first-stage fibers $\mathrm{Fib}$, the polynomial $S$ after the first stage, and $LR$, the lanes and round messages through that stage. For one claim and six folds the lanes contribute $64\cdot5=320$ words and the rounds $6\cdot4\cdot5=120$ more. The rank target on the joint kernel is 435 of these 440 words. I use H1, H2 and H3 for the pad, stage and early-message reach conditions of `OpeningMask.lean:165–179`.

* `open` checks that the sparse word functional $W$ reads only caller words, then rotates the indices and points. `general_position` takes the **rotated** arguments. The coordinates read are all $f$ row coordinates and the first $c$ column coordinates in that order, where $2^c$ comes from `check_shape(K,q)`. The first six bit coordinates and the other column coordinates do not enter directly. Neither does any claimed value (`pcs_uniform.rs:395–414,430–445,468–483,533–553,599–623`). The plan itself must be common public information, including $J$. `verify` delegates to the underlying PCS without repeating this prover-side check (449–462).
* The unit row computation at 555–564 passes weights into `first_stage`, but only its polynomial output is used. The coefficient fold and high coefficient never read the weight table (`pcs_uniform.rs:148–176`, `pcs.rs:1569–1589,1737–1743`). Thus the first rank, for fixed layout, uses just the first $f$ fold pairs. The second adds the points as above, $\eta$, the ring challenge, the sparse indices and weights via `WordClaim::dual` (`pcs.rs:1458–1474`), and the distinct indices via $V$ (`pcs_uniform.rs:578–597`). In particular the value field in `WordClaim` does not enter its dual.
* These are public inputs **after replay**. The root, full points, values and sparse claim are absorbed first (`pcs.rs:1513–1547,2107`), then the lanes before the two batching challenges (2110–2122), then messages before each fold pair (1790–1797,2195–2207). The inner roots, final coefficients, tail messages and optional nonce precede the queries (2053–2065,2225–2269). The verifier has the same draws (2357–2381,2406–2427,2448–2483). Thus the list of things the predicate "does not read" in `notes/hiding.md:580–589` describes its arguments with the coins held fixed. Changing any earlier absorption can change those coins. `open_with_coins` actually makes the proof and advances the transcript before testing. The caller receives an error on failure and must discard the attempted transcript, starting over from the header if retrying.

### The law of a retry

Fix the public parameters $p$ of an attempt, including any prescribed points and weights. Here the true point answers are outputs computed from the table. They are not prescribed independently of the masks. In the independent-coin model let $C$ have law $\mu_p$ independently of the table masks $U$, and put $a(p)=\Pr[A(p,C)]$. For $a(p)>0$, independent repeats at fixed $p$ give

$$
 \Pr[C_{\rm out}\in T,U_{\rm out}\in D]
 =\sum_{i\ge1}(1-a(p))^{i-1}\mu_p(T\cap A)\Pr[U\in D]
 =\frac{\mu_p(T\cap A)}{a(p)}\Pr[U\in D].
$$

Thus the coins have total variation distance $1-a(p)$ from the original law (take the set $A$, or sum the positive part of the density difference). The masks retain their original law before observing the view. The retry count is geometric with mean $1/a(p)$ and is independent of the accepted sample. If the prefix $p$ itself is redrawn, its accepted law is weighted by $a(p)$. For dependent inputs the general identity is $dP_{U\mid A}/dP_U=\Pr[A\mid U]/\Pr[A]$. Public computability alone says nothing about constancy of that numerator.

At each good fixed choice, a translation of the masks preserving the linear view gives exactly the same conditional law for two allowed data contents. Mixing those laws with *common* accepted coin weights preserves equality. Equivalently one can count successful transcripts one at a time when their prefixes are determined by the preserved messages and independent coins, with equal probability for each matched prefix. This argument gives no equality for disclosed failed transcripts. The real stage-0 root and siblings are outside that translation. Establishing a common prefix law for them and fresh draws under Fiat–Shamir requires a separate argument. I do not infer a data-dependent bias in the implementation from this distinction.

## 2. From a passing check to the linear view

**Scope correction for a nonzero word functional.** The correct domain of data differences is $\ker W$. This qualification matters to the theorem, even for honest coins. See `notes/hiding.md:550–566`, `pcs_uniform.rs:33–45,437–445,631–635` and `OpeningMask.lean:175–191,287–305,406–413`. Here is a derivation, including why the restriction is necessary.

### Rows, coset and the two bases

Let $v_i=X^i$ in $F$ (`gf64.rs:1–4`), $U_i=\operatorname{span}_{\mathbf F_2}(v_0,\ldots,v_{i-1})$, $T_0(x)=x$, $a_i=T_i(v_{i+1})^2+T_i(v_{i+1})$ and $T_{i+1}=(T_i^2+T_i)/a_i$. This is the recurrence of `pcs.rs:515–556,565–592`. Inductively $T_i$ is additive, has degree $2^i$, kernel $U_i$, and sends $v_i$ to 1. Indeed the two preimages of the *values* 0 and 1 are the cosets $U_i,v_i+U_i$. Their union is $U_{i+1}$, so $a_i\ne0$ by independence of the basis. This also proves that none of the needed coordinates is 0 or 1 on $v_{d_0}+U_{d_0}$, and that different indices after stripping $f$ bits give different $w=T_f(x)$. Thus the normalization and the pad factors are units. With folded basis $T_f(v_{f+t})$, the normalized subspace polynomial at step $t$ in $w$ is $T_{f+t}(x)$. Both expressions as polynomials in $x$ have degree $2^{f+t}$, the same $2^{f+t}$ roots and value 1 at $v_{f+t}$. This identifies the coordinates in `OpeningPads.lean:48–55,194–210,263–287` and `PadsInterpolation.lean:324–332`.

Distinguish a **table row** from a **coefficient row**. For a table row $u$, call its multilinear read in those column coordinates $h_u(w)$. Möbius transformation on the row bits converts the $h_u$ to coefficient rows $p_b=\sum_{u\subseteq b}h_u$, where inclusion is bitwise. Each polynomial has degree below $L$. The row transform is involutive in characteristic two. Crucially the final $J$ indices form an upper set even for non-powers of two. Arbitrary changes confined to those coefficient rows correspond exactly to changes on those uniform table rows. This justifies using coefficient unit vectors at `pcs_uniform.rs:555–564,600–619` when the reserved words are table entries (`pcs.rs:1158–1175`, `poly.rs:542–565,635–667`).

At fixed $w_o$ the $R$ symbols of a fiber are an invertible linear transformation of the $R$ row evaluations. In coefficient form the evaluation matrix has columns $\prod_{i<f}T_i(x)^{b_i}$ on the $R$ distinct preimages $x$ in that fiber. These polynomials have successive degrees $0,\ldots,R-1$ with nonzero leading coefficients, so a zero combination at every point is the zero polynomial. In table form compose with the row transform. In particular `blockFib` models an invertibly decoded fiber. The equality needed for masking is equality of the kernels. This is the algebra of the transform specified at `pcs.rs:665–687` and modeled in `pcs_fiber_pads.rs:140–162,244–334`.

In a table row, pads alone give $H(w)g(w)$, $H=\prod_{s\le t<\log_2 L}(1+T_{f+t}(x))$, with arbitrary $g$ of degree below $B$. The first $s$ coordinates give a triangular basis of degrees 0 through $B-1$ after the invertible column Möbius transform. Therefore interpolate the desired changes divided by $H$ at the $q$ points independently in each data row. This proves H1 for the layout. `OpeningPads.lean:126–137,153–210,281–312` uses pads in every row and the row predicate constantly false. Apply its interpolation to data rows only and take zero changes in the other rows.

### Pencil, representation of the high coefficient and bounded computation

For a coefficient row start with $(c,d)=(1,0)$ and process the bits of its index from low to high. For fold coins $(\alpha_i,\beta_i)$ the even and odd transitions are

$$
 (c,d)\mapsto(c+\alpha_i d,\beta_i d),\qquad
 (c,d)\mapsto(\alpha_i(c+d),a_i d+\beta_i(c+d)).
$$

This follows by expanding $(c+dT_i)(p_e+T_i p_o)$, using $T_i^2=T_i+a_iT_{i+1}$, and replacing the odd multiplier by $\alpha_i+\beta_i T_{i+1}$ (`FiberPads.lean:108–134`). The untouched higher factors pass through. Therefore $S=\sum_b(c_b+d_b w)p_b(w)$ including the coefficient of degree $L$. In the novel basis the extra term at each step has the same basis polynomial $T_k$ before and after the step, so it passes through the even part unchanged. Only the new overflow from the top odd term gets added (`pcs.rs:763–807,2206–2218`). This explains the accumulator in `pcs_uniform.rs:148–176` and why two columns suffice for a unit coefficient row. On a code pair the even part is recovered as $\mathrm{lo}+x(\mathrm{lo}+\mathrm{hi})$, the odd as $\mathrm{lo}+\mathrm{hi}$. Hence `pcs.rs:817–870,2225–2255` computes the same polynomial on the next domain and later stages depend only on $S$ and public inputs at fixed coins.

Zero fibers imply every $p_b$ is divisible by the monic $V=\prod_o(w-w_o)$. Thus $S=VT$ with $\deg T\le N=L-q$. Conversely put $Ve_b$ on the last $J$ coefficient rows with $\deg e_b<N$. These have zero fibers and stage image $V\sum_b(c_b+d_bw)e_b$. These give `hfac` and `hstage` in `OpeningMask.lean:572–605` (truncate arbitrary sequences at $N$ before embedding). Write $P_n$ for the matrix in `pcs_uniform.rs:485–499`. The check requires $P_{n_0}$ onto for $n_0=\lceil5/(J-5)\rceil$. Success implies $N\ge n_0$ by `check_shape`. Onto at $n$ implies onto at $n+1$ by solving separately for the constant and for the shifted tail then adding the two inputs with the second shifted by one. This is `reaches_succ` and `reaches_mono` (459–515). It proves H2.

For the second check put $D=n_0+1$, $m=\lceil(320K+20f+24)/(J-5)\rceil$ and $C=2^c\ge q+m+D$. Every tested row has degree at most $q+(m-1)+(D-1)\le C-2$. At any intermediate step with $b$ row bits remaining, a partially folded term is a row polynomial times a remaining row monomial times a weight of degree at most one in the current coordinate. Its degree is at most $(C-2)2^b+(2^b-1)+1=(C-1)2^b$. The even, odd and multiplied odd terms in the next message also fit. In particular $Yp_o$ has degree at most $(C-1)2^{b-1}$ in the next coordinate. Thus there is no omitted overflow on the family. The dual weights of the low coefficients are exactly the restrictions of the full weights, including sparse terms at large indices because `dual` is formed *before* restriction. Folding weights mixes only within each row-bit block. In the transpose, an odd entry $j$ contributes at $x=j+1$ if in range and at $x=j+1-2^r$ for $0\le r<\nu_2(j+1)$, with the indicated scales. Those are exactly the solutions of $j=x-1$ or $j=x+2^{\nu_2(x)}-1$ for $x>0$. This checks `pcs_uniform.rs:194–260,578–623` against `pcs.rs:769–798,1619–1645,1698–1708,1737–1743`. No assumption that the truncated family gives *all* syzygies is needed for sufficiency.

### The five equations and the exact Lean qualification

Packing the lanes transposes a bit matrix. For fixed point $z$ the packed lane with index $j$ is $\sum_b \operatorname{bit}_j(z^b) p[b]$ over **all coefficient indices** $b$, where $z$ here omits the bit coordinates. Multiplication by a fixed extension-field element on a lane is a binary matrix on its 320 bits, hence the same matrix over $F$ on the packed words. This proves $F$-linearity in the table, including the row multiplier and combining claims (`pcs_uniform.rs:179–192,599–611`, `pcs.rs:1860–1935,2110–2152`). It says nothing about low degree in $z$.

Let $\ell$ be the verifier's computation from the packed lanes and rounds through the first stage **starting with the lane part alone**. Write $a=\eta^K\prod_{i<f}\alpha_i$. For any table difference $x$, with $w_f$ the folded dual weight, one has

$$
 \ell(LR(x))+a W(x)=\langle S_{\rm low}(x),w_f\rangle .
$$

Indeed the initial dot product is the lane part plus $\eta^K W(x)$ by the Möbius transpose (`pcs.rs:1458–1474,2148–2161`). On expanding the folded dot product the update is
$c_0+\alpha h+(\alpha+\alpha^2)c_2+\beta(e_0+\alpha e_1)$
for the previous claim $h$ (`pcs.rs:1620–1644,1710–1713,1790–1797`). Iterate. The last $c_0$ enters with coefficient one, so $\ell$ is onto $E$ and its kernel has dimension $r=320K+20f-5$ over $F$. The family's rows are in $\ker W\cap\ker\mathrm{Fib}\cap\ker S$, by support and the null-space computation (`pcs_uniform.rs:93–132,325–340,501–576`). The incremental elimination preserves prior pivot zeros, even for pivots encountered out of numerical order (263–303). At rank $r$ the images therefore fill $\ker\ell$. This proves exactly the needed early correction for $x$ in those three kernels.

**Why the extra condition cannot simply be dropped.** Suppose $W$ acts nontrivially on a caller word, $a\ne0$, and H1 and H2 hold. Take a difference $d$ supported on that word with $W(d)\ne0$, use H1 and H2 to cancel fibers and stage and call the result $x$. Then $W(x)=W(d)$, since both corrections use only reserved words. Now $\ell(LR(x))=aW(d)\ne0$. Every uniform-row correction $z$ with zero fibers and stage satisfies $\ell(LR(z))=0$. Thus `KernelReachesEarly` as quantified at `OpeningMask.lean:177–179` is **false in this case** even with both ranks. The same identity rules out `Masked` for this difference (181–184). This is a formalization issue. The public word answers differ in this example and no equality of views should be required for them.

A short repair is to add $W(d)=0$ to `Masked` and $W(x)=0$ to H3, assume $W$ additive and zero on reserved support, and carry the equation through `masked_of_three` at lines 192–197. Restrict `one_translation_per_data` and `two_tables_one_view` to equal $W$ answers. Alternatively precompose all three maps with a linear projection onto $\ker W$ fixing every reserved coordinate vector. Such a projection exists by choosing a complement in the caller coordinates. H1 and H2 then apply to projected differences, and H3 to projected kernel elements. Apply the existing theorem to the projected maps and the **difference** in $\ker W$, then use additivity for the original maps. In either version a single translation works for all mask assignments and is its own inverse (`OpeningMask.lean:238–282,287–305,373–413`). Equality of lanes also gives equality of the evaluated bit claims at their fixed points (`pcs.rs:2370–2377`). With no word claim the displayed qualification is vacuous.

In fact the good family projects onto all $320K$ lane coordinates. In $\ker\ell$ these coordinates may be chosen arbitrarily since the last $c_0$ can always supply the remaining correction. Thus with independent uniform masks and fixed good coins, even conditional on attainable fibers and stage, the lanes are jointly uniform by translation along the family. Undoing the bit transpose gives $64K$ independent uniform $E$ elements. Each point answer is a linear combination of its own 64 lanes with coefficients summing to one, hence the answers are jointly uniform in this experiment. If those true answers are subsequently fixed, restrict the mask law to their preimages. The equal-view translation preserves that restriction, even though the restricted masks need no longer be independent uniform words.

## 3. Entropy of a stage-0 leaf

**For the intended sizes, nine rows suffice for at least 256 bits given the linear view. Eight suffice too.** The count in `notes/hiding.md:437–443` is not the derivation. The independent pad coordinates in `pcs_uniform.rs:43–45` and `notes/hiding.md:645–647` refer to residual randomness in a **row**, not the amount one leaf can read from that row.

Precisely, fix caller data, good coins, and any attainable linear view $Y=(\mathrm{Fib},S,LR)$, including any true point answers which are determined by the lanes. Do **not** yet condition on the root, unopened-leaf digests or an oracle table. For any $t\le B-q$ further distinct stage-0 positions, their joint raw fibers have conditional min-entropy at least
$$
                     64t(R-J) \text{ bits}.
$$
For one position the upper bound is $64(R-5)$. More exactly, if $M$ is the linear view matrix restricted to reserved words and $D_*$ the additional raw reads on them, the entropy is
$64(\operatorname{rank}[M;D_*]-\operatorname{rank}M)$.
Indeed conditional masks are uniform on a coset of $\ker M$, and each point of the image under $D_*$ has the same number of preimages.

**Proof of the lower bound.** Specify arbitrary changes in all $t(R-J)$ decoded **data-row** evaluations. In each data row interpolate the pad polynomial to those targets and to zero at the original $q$ points. The combined change preserves the original fibers and $W$. Use H2 and the restricted H3 to cancel $S$ and $LR$ using only uniform rows. Neither operation can change the prescribed data-row evaluations, by the upper-set argument in section 2. Thus the projection from $\ker M$ reaches every tuple of specified evaluations. They are obtained by invertible decoding followed by projection of the new raw fibers, proving the bound. The same proof with arbitrary changes among the $B-q$ free pad parameters per data row shows that their **joint** residual law is uniform. Each single extra row evaluation reads only one word of that freedom.

**Proof of the upper bound.** In coefficient-row coordinates at $w_*$, $S(w_*)$ fixes five independent $F$-linear combinations of the $R$ values. The uniform submatrix $(c_b+d_bw_*)_b$ is onto $E$ since one can take any constant target in the first pencil test and evaluate the solution there. Thus five coordinates are already determined. If one freezes all data-row pads too, the analogous upper bound is $64(J-5)$. Before imposing $LR$ this latter bound is attained for $N-1\ge n_0$. For any vector in the pointwise pencil kernel, interpolate it at $w_*$ with rows $V e$ for constant $e$. The resulting stage is divisible by $V(w)(w-w_*)$. Cancel it by H2's polynomial argument with this larger vanishing polynomial. After imposing $LR$, equality in that count would need a further argument, for example a passing early rank on the enlarged set. The original check only tests the original set.

The actual constructor reserves $B\ge\text{queries}+2$ (`pcs_uniform.rs:349–355`). Hence $t=1,2$ are available even without duplicate queries. For $J=9$ necessarily $R\ge16$, so the one-leaf lower bound is at least 448 bits. At $R=64$ and $J=8,16$ it is 3,584 and 3,072 bits respectively. The estimate is a sufficient bound whenever $R-J\ge4$. It does not settle every allowed $J$ close to $R$ or a custom layout with exhausted pads.

**Boundary at hashing.** `pcs.rs:1170–1177,2271–2280,2483–2495` and `merkle.rs:76–110,162–169` hash the whole contiguous fiber with domain padding and no per-leaf salt. Repeating an identical sibling or already determined node in a canopy path adds no observation once its identifier and value are known. A larger unopened subtree and a single leaf are different objects. Even a one-leaf digest is a new function of the raw fiber. The bound above is for its input in the linear experiment. A proof about the actual hashes needs to handle joint oracle queries, repeated inputs, internal nodes and the timing of the root before the draws. No claim of information-theoretic entropy conditioned on all those observations follows here.

## 4. Route (ii), first rank proved for every admitted row count

**Theorem.** For $4\le f\le8,\ 8\le J<2^f$ and the nonzero fold normalizations above, the actual $P_{n_0}$ has a nonzero maximal minor as a polynomial in the $10f$ base-field limbs of the first fold pairs. For independent uniform fold pairs its probability of failing the first test is at most
$$
       \frac{5(n_0+1)f}{2^{64}}.
$$
In particular this is $90/2^{64}$ for $f=6,J=8$ and $60/2^{64}$ for $f=6,J=16$. These are upper bounds, not estimates of the true probabilities. The ranges follow from `pcs.rs:242–252` and `pcs_uniform.rs:349–359,567–571`.

**Proof.** Multiplication in $E$ is bilinear over $F$ (`ext.rs:1–6,23–25,34–43`). Section 2's even and odd transitions show inductively that each output limb has total degree at most $f$. A minor of size $5(n_0+1)$ therefore has degree at most $5(n_0+1)f$. To prove nonvanishing we can specialize over an algebraic closure $k'$ of $F$. The five roots of $Y^5+Y^2+1$ are distinct (its derivative is $Y^4$ and zero is not a root). Evaluation at the five roots gives an invertible Vandermonde change of coordinates from the five limbs over $k'$ to five scalar components. This takes multiplication to componentwise multiplication by polynomial reduction. In each output coefficient apply this same invertible change to the five rows of the matrix. Each coin now has **five independent indeterminates for the purpose of polynomial identity**, and the **same** $J n_0$ scalar input columns feed all five components. A full row rank specialization of this transformed matrix implies a nonzero minor over $F$ in the original variables. The specialization need not be an actual $E$-valued sample.

Use only the last 8 or 10 columns of row indices, repeating them for each coefficient degree. All index bits from 4 upward are one. In these folds take $(\alpha_i,\beta_i)=(1,0)$, so the common suffix acts on a weight pair by the invertible matrix $(c,d)\mapsto(c+d,a_i d)$ at each step. Call their composite $M$ (identity for $f=4$). In a scalar component take $\beta_0=\beta_1=0$, $\alpha_0=x,\alpha_1=y$. The first two bits give four constant weights
$p=(1,x,y,xy)$.
For bits 2 and 3 write the coins $(u,v),(h,b)$, respectively, and put $a=a_3\ne0$. Before the common suffix the three high-bit patterns in ordinary binary order have the following multipliers, by the odd and even formulas.

| Bits 3,2 | Multiplier of the low-bit weight |
| --- | --- |
| 10 | $A'=h+bw$ |
| 11 | $B'=(u+v)A'+avw$ |
| 01 | $C'=u+hv+bvw$ |

Write $A=MA'$, $B=MB'$, $C=MC'$, with each affine polynomial identified with its coefficient pair. The last eight columns are the groups $p A,p B$, and the two preceding columns are $yC,xyC$. For any prescribed $A,B$ where $A'$ has nonzero constant $h$, take its slope $b$, then $u+v=B'(0)/h$ and $v=([w]B'-(u+v)b)/a$. This realizes the pair.

Use the five choices $(x,y)=(0,0),(1,0),(0,1),(1,1),(\xi,\zeta)$, with $\xi,\zeta\notin\{0,1\}$. The first four $p_i$ form a basis and $p_5=\sum_{i=1}^4\lambda_i p_i$ with
$$
 \lambda=((1+\xi)(1+\zeta),\,\xi(1+\zeta),\,(1+\xi)\zeta,\,\xi\zeta).
$$
All four coefficients are nonzero.

### $J=8,9$, so $n_0=2$

Use only the last eight columns of row indices. Prescribe the following affine multipliers **after** the suffix.

| Component | $A_i$ | $B_i$ |
| --- | --- | --- |
| 1 | $1$ | $1+w$ |
| 2 | $1+\tau w$ | $w$ |
| 3 | $1$ | $\rho w$ |
| 4 | $1$ | $w$ |
| 5 | $1$ | $w$ |

Choose $\rho\ne0,1$ and $\tau\ne0$ avoiding the at most one extra value making $M^{-1}(1+\tau w)$ have zero constant. This works because $M^{-1}(1)=1$. Let $X,Y$ be the vectors of four degree-below-two input polynomials for the two groups. Change input coordinates to $X_i=p_i X,Y_i=p_i Y$ for $i\le4$. The first four components each map onto the three coefficients of a quadratic by $A_i X_i+B_i Y_i$. Indeed $A_i,B_i$ span $1,w$, so with inputs of degree at most one they span $1,w,w^2$. Each kernel is exactly the line $(X_i,Y_i)=(B_i,A_i)t_i$ by dimension and characteristic two.

On their common kernel the fifth output is
$\sum_i\lambda_i (B_i+wA_i)t_i$.
The four factors in parentheses are $1,\tau w^2,(\rho+1)w,0$. The first three span all quadratics. This gives rank $12+3=15$. A ninth row can only add columns.

### $J\ge10$, so $n_0=1$

Use the last ten row indices. Set $h=v=1$ in every component. In components 1, 2 and 5 set $u=1,b=0$, giving $C=0$. In component 3 set $u=0,b=0$, giving $C=A$. In component 4 set $u=1,b=a$, giving $C=B$. Always $A',B'$ are independent, since adding $(u+v)A'$ to $B'$ gives $aw$. Thus $A,B$ remain independent.

Let the two extra scalar inputs be $s,t$, in order $yC,xyC$. A zero output requires
$A_i X_i+B_i Y_i+C_i y_i(s+x_i t)=0$.
The first four components force $X_1=Y_1=X_2=Y_2=0$, $X_3=s,Y_3=0$, $X_4=0,Y_4=s+t$. The fifth forces $\lambda_3 s=\lambda_4(s+t)=0$. Hence $s=t=0$, and all other inputs vanish by invertibility of the four $p_i$. This gives rank 10. Additional row indices preserve it.

Finally the original nonzero minor vanishes on at most a fraction $\deg/|F|$ of independent limb assignments. To see this, take a variable of degree $d$ in the minor. Its leading coefficient has total degree at most $\deg-d$ in the remaining variables. Induct on the number of variables for the exceptional assignments where that coefficient vanishes, then use at most $d$ roots on every other line. Uniform $E$ elements give independent uniform $F$ limbs (`transcript.rs:118–139`). We use the split components only to prove a polynomial identity, never as independent random draws in the extension field. This proves the theorem.

## 5. A lower bound on rank failure, even for ideal coins

**Route (ii) cannot get arbitrarily small error by tightening the determinant estimate.** Put $Q=|F|=2^{64}$. For independent uniform folds the first test alone fails with probability at least
$$
 Q^{-5}+(1-Q^{-5})Q^{-2}>2^{-128}\quad(J=8).
$$
For the also admissible $J=10$ it fails with probability at least
$$
 (1-2Q^{-5})(Q^{-1}-Q^{-2}-Q^{-5}).
$$
These bounds concern rejection by this **sufficient test**. They do not establish any information loss or soundness error. In particular even a perfect proof for the early rank cannot get a loss bounded by $2^{-128}$ for the eight-row case by counting every rank failure as loss one. One could instead prove masking on a larger event. These probabilities concern the unconditioned independent field draws in `transcript.rs:124–129`, with the thresholds in `pcs_uniform.rs:468–483,567–571`.

### Eight rows

All last eight indices have final bit one ($f\ge4$). Condition on everything before the last fold. Their eight weight pairs span a subspace $S_0\subset E^2$ of dimension at most eight over $F$. Identify each dual copy of $E$ with $E$ by $(x,c)\mapsto\psi(xc)$ for any nonzero $F$-linear functional $\psi:E\to F$. This is nondegenerate since multiplication by a nonzero element is onto. Pick **any** two-dimensional $F$-subspace $T\subset S_0^\perp$.

The last odd transition is $B(c,d)=(\alpha(c+d),\beta(c+d)+a d)$, $a=a_{f-1}\ne0$. If $\alpha=0$, the constant coefficient cannot be reached. Otherwise change the dual variables by $B^{-T}$. The new pairs annihilating the final columns include
$$
 (L(s),D(s))=(u x+v(x+y),(x+y)/a),\qquad
 s=(x,y)\in T,\quad u=1/\alpha,\quad v=\beta/(a\alpha).
$$
Indeed $\alpha L+\beta D=x$ and $\alpha L+(\beta+a)D=y$. Here $u$ is uniform on $E^\times$ and $v$ uniform on $E$ independently.

For $P_2$ an annihilating triple $(b_0,b_1,b_2)$ just needs both adjacent pairs to annihilate the final columns, by the two overlapping blocks in `pcs_uniform.rs:487–498`. If $D$ is not injective on $T$, a nonzero pair $(b_0,0)$ gives the triple $(b_0,0,0)$. Otherwise put $H=D(T)$, of dimension two. It suffices that some $s\ne0$ have $L(s)\in H$. Choose $t\in T$ with $D(t)=L(s)$ and use $(L(t),D(t),D(s))$, nonzero since $D(s)\ne0$.

* If $T$ spans $E^2$ over $E$, temporarily draw $u,v$ uniformly on all of $E^2$. Each of the $Q+1$ projective $F$-lines in $T$ gives an event $L(s)\in H$ of probability $Q^{-3}$. Two distinct lines give independent events because the two coefficient vectors $(x,x+y)$ are independent over $E$. The first two inclusion-exclusion terms give at least $(Q+1)Q^{-3}-\binom{Q+1}{2}Q^{-6}$. Removing $u=0$ loses at most $Q^{-5}$ before renormalizing. The result is at least $Q^{-2}$ for this $Q$.
* If $T$ spans an $E$-line, $x=\gamma D(s)$ for a fixed $\gamma\in E$. Now $L(s)=(u\gamma+av)D(s)$, with the multiplier uniform on $E$ even conditional on $u\ne0$. Count multipliers $b$ with some $h\in H\setminus\{0\}$ satisfying $bh\in H$. All $Q$ base scalars work. For $b\notin F$, the space of suitable $h$, including zero, has dimension at most one. Otherwise $bH=H$ and $H$ would be a vector space over $F[b]=E$ since the extension degree is prime, impossible in dimension two over $F$. There are $(Q^2-1)(Q^2-Q)$ ordered pairs $(h,h')$ with $h\ne0,\ h'\in H\setminus Fh$. Each ratio $h'/h$ that occurs has exactly $Q-1$ representations. Thus there are $Q^3-Q$ additional multipliers, for probability $Q^3/Q^5=Q^{-2}$.

Both cases are conditional on arbitrary prior coins. Adding the certain failure when $\alpha=0$ proves the first bound.

### Ten rows

Here $n_0=1$. Strip off folds $i\ge4$ since the last ten indices all take the same odd branch there and a common linear map cannot increase span. Condition on folds 0 through 2. Denote by $S_0$ the span of the eight pairs for the final eight indices just before fold 3. If its dimension is below eight, adding two columns cannot reach ten. Otherwise use $Z=E^2/S_0$, of dimension two over $F$, and write $\pi$ for the quotient map.

For $\alpha_3\ne0$, undo the odd transform of fold 3 on every column. This restores the eight columns. For each preceding extra column, with pre-fold pair $(x_i,y_i)$, the even transform followed by the inverse odd transform gives
$$
 V_i=(\lambda x_i+y_i,\mu x_i),\qquad
 \mu=\beta_3/(a_3\alpha_3),\quad \lambda=\mu+1/\alpha_3 .
$$
These scalars are uniform on $\lambda\ne\mu$. The first extra index ends in 0110, hence $x_1=\alpha_2(\alpha_1+\beta_1)\ne0$ except with probability at most $2Q^{-5}$. For now use unrestricted uniform $\lambda,\mu$. Then $V_1$ is uniform in $E^2$ and $V_2=bV_1+c$ for fixed $b=x_2/x_1\in E$, $c\in E^2$. We require $\pi V_1,\pi V_2$ to span $Z$.

Conditional on $z=\pi V_1$, the other projection is uniform on an affine translate of $D=\pi(bS_0)$. For $\dim D=2$ the probability of dependence is at least $1/Q$ (and is one at $z=0$). For $\dim D=1$ and $z\notin D$, that affine line meets $Fz$ exactly once, so the unconditional probability is at least $(1-1/Q)/Q$. For $D=0$, $bS_0\subseteq S_0$ implies $b\in F$ by the prime-degree argument, as $5\nmid8$. Then dependence occurs whenever $z$ is collinear with the fixed $\pi c$, with probability at least $1/Q$.

Deleting the diagonal $\lambda=\mu$ costs at most $Q^{-5}$ before renormalizing. When $\alpha_3=0$ the eight odd columns already lie in a space of dimension at most five. Combining with the exception for $x_1$ proves the second bound.

## 6. Route (ii), what can and cannot hold for the second rank

### Quantifiers matter even before degree bounds

There is **no** nonzero-minor theorem for all inputs to the current API. These are completeness examples with honest statements. They do not assert that the future slab supplies such statements.

1. **Even fresh independent points cannot fix a shape failure.** At `pcs_plan_rows.rs:123`, Classical128, 21 bit variables, $R=32,L=1024,J=8,B=256$, 179 draws. The constructor checks one claim. With one claim $m=\lceil444/3\rceil=148,\ D=3$, so $179+148+3=330$ fits. With ten claims $m=\lceil3324/3\rceil=1108$, so even $q=0$ cannot fit. The statement permits ten (`pcs.rs:1513–1529`), but `pcs_uniform.rs:355,468–483,533–536,629–630` returns false for every draw. A retry loop should establish feasibility for the actual claim count first.
2. **A feasible shape and a non-cube point are insufficient.** Take `pcs_plan_rows.rs:129`, Classical128, 27 bit variables, $R=64,L=32768,J=8,K=1$. Here $m=155,D=3$, $q\le117$, $c\le9$. Choose all word coordinates used by the check equal to a single $z\in E\setminus\{0,1\}$, even of full field degree. Other coordinates may vary. Every monomial seen by the check is among $1,z,\ldots,z^{15}$. The 320-by-input packed lane matrix has columns equal to the **binary coefficient vectors** of these monomials embedded in $F^{320}$. Its $F$-rank is at most 16. Restricting the table to the family cannot increase it, and all rounds together add at most 120. Thus $136<435$ for every opening coin choice, including all sparse weights. Even redrawing the single shared $z$ does not change this bound. The already documented point at word zero (`pcs_fiber_pads.rs:625–648`) is a special low-span case.
3. **Each point can have full individual span and a pair still fail.** Same plan, $K=2$, $m=262,D=3,c=9$ for every query set. Take arbitrary first word coordinates, and square them componentwise on the used prefix to make the second point. The other six and unused high coordinates can differ freely. In the family, the second lane block is the binary matrix of Frobenius applied to the first since every monomial is squared. The joint lane rank is at most 320. Thus $440<755$, regardless of sparse query or coins. To see that the individual binary monomial spans can be full, take the three low row coordinates and the first six column coordinates to be $g^{2^i}$ for $0\le i<9$ in order, with $g$ of degree 320 over $\mathbf F_2$. Make the three fixed high row factors nonzero. The last eight rows and the first 64 coefficient columns then include the 512 consecutive powers of $g$ times a common nonzero factor, hence both raw monomial spans are full. The claim concerns the monomial spans **before** imposing the kernel. It does not require full rank of either restricted block separately.

These examples use `pcs_uniform.rs:541–550,599–611,629–645` and `poly.rs:636–667`. Two distinct points can even agree on the examined prefix and disagree higher up. Because $q$ may vary one must take the **largest** examined prefix to make this argument uniform over retries. For the independent-coordinate sampling of `pcs_fiber_pads.rs:686–708,903–918` the examples in items 2 and 3 are exceptional, not a bound on the typical failure rate. They rule out a bound uniform over statements and explain why preserving fixed points when redrawing can leave success probability zero.

### The degree issue

The sentence about "limbs of products" in `notes/hiding.md:636–643` applies to the first matrix. Two more operations enter the second one. Gaussian elimination uses inverses and selects pivots, and `pack_lanes` together with `PhiLut` uses **bits** (`pcs_uniform.rs:179–192,501–525`, `pcs.rs:1184–1215,1646–1684`). Any nonzero bit functional of a varying $F$-limb, viewed as an $F$-valued polynomial function, has degree at least $2^{63}$. Its kernel already contains $2^{63}$ distinct roots and it is nonzero elsewhere. This applies even on a line with just one monomial factor varying. The same issue occurs for $\eta$ inside $\phi(\sum_i\eta^i z_i^b)$ for multiple claims. A direct sum of the degrees of the displayed entries does not give a useful small-degree bound in all the coins. The large entry degree alone also does not prove the rank event has high probability. Cancellations or a change of basis could matter.

### A polynomial matrix for the actual finite list of shifts

Here is a way to eliminate pivot inverses without assuming the computed generators are generic or silently adding extra shifts. Freeze the points, $\eta$, sparse terms and the actual distinct query set. Require a feasible shape. Write $n=n_0,\ N'=m+n$. For $J=8,9$ assume $P_1$ has independent columns. For all $J$ assume $P_n$ has full row rank. When $J=8$ the column assumption follows from the latter because one constant kernel vector would give two independent shifts in the one-dimensional kernel of $P_2$. For $J=9$ the column assumption is a nonzero-minor condition as well. In the notation of section 4 take the choices of the ten-row proof except set $C=0$ in the first four components and $C=A$ in the fifth. The last eight columns are independent on the first four components. The ninth from the end is the 0111 column with multiplier $xyC$, zero in the first four and nonzero in the fifth. This proves generic independence. Nonzero minors proved by separate specializations have nonzero product in a polynomial ring.

Order the columns as in `pcs_uniform.rs:485–499`. Let $I$ index the pivots in the last degree block of $P_n$ under the code's left-to-right greedy elimination. Then
$$
 b=|I|=5(n+1)-J(n-1).
$$
Indeed the earlier blocks are independent by assumption, or empty. Let $D_1$ be the pivot indices of the $5\times J$ slope matrix $C_1=(d_v)_v$. This matrix is onto by looking at the last output of $P_n$. Moreover $D_1\subset I$. A dependence on earlier columns of $P_n$ would project to a dependence on earlier slope columns in that last output.

**Claim.** Before multiplication by $V$, the span of exactly the members at `pcs_uniform.rs:572–576` is
$$
 \mathcal K_I=\{e\mid\deg e<N',\ P_{N'}e=0,\quad
                 \operatorname{supp}[w^{N'-1}]e\subseteq I\}.
$$

**Proof.** At bounds below $n$ there are no generators. At $n$ the free columns are precisely the last-block indices outside $I$. The returned null vectors have leading coefficient vectors forming a basis of $\ker C_1$ **subject to lift at this bound**, with an identity matrix on the coordinates outside $I$. In particular they are independent and number $J-b$. At $n+1$ the first $n$ blocks cover all but the new last output. Thus the new last-block pivots are precisely $D_1$. The null vectors from earlier free columns are already known. A new last-block free column $v\notin D_1$ gives leading vector equal to the $v$-th coordinate vector plus a combination supported on $D_1$.

The known shifts from bound $n$ independently cover the coordinates outside $I$ in the top block. To identify the **actual** vectors retained by `syzygy_generators`, one must also account for their order. For a free last-block index $v\notin I$ at bound $n$, its null vector can involve only pivots **earlier** than $v$ in that block, since a nonpivot column is a combination of preceding pivots. After shifting, subtract this known vector from the bound-$n+1$ candidate for $v$. The remaining leading vector is supported in $I$ strictly before $v$ and belongs to $\ker C_1$. It is generated by the preceding candidates indexed by $I\setminus D_1$ (their free entries in those coordinates form an identity). What remains at lower degree is already known. Conversely each $v\in I\setminus D_1$ adds a new independent vector, as known shifts have independent entries outside $I$, and prior retained candidates have zero at $v$. Hence precisely these $b-5$ new generators are kept. This uses the free-column and insertion order at `pcs_uniform.rs:93–132,287–303,504–525`.

Together the two sets have $J-5$ independent leading vectors in $\ker C_1$. Taking $m$ shifts of each gives $m(J-5)$ independent polynomials by looking at the highest remaining degree in any relation. They lie in $\mathcal K_I$. Conversely $P_{N'}$ on the indicated support is onto. Its first $N'-1$ blocks span all outputs except the last by monotonicity, and $D_1\subset I$ supplies that last output. Thus
$$
 \dim\mathcal K_I=J(N'-1)+b-5(N'+1)=m(J-5).
$$
Equality follows. In particular replacing this list by **all** syzygies below $N'$ could incorrectly add $J-b$ dimensions.

### Exactly what a witness would prove

Compute $I_*$ by greedily taking independent columns of $P_n$ over the rational function field of the fold limbs, keeping the last-block indices. Let $\Delta$ be the determinant of the resulting full set of pivot columns, including the earlier blocks. Section 4 and the column argument above give $\Delta\ne0$ as a polynomial. Whenever its value is nonzero, the actual pivots have that same profile. The chosen pivots stay independent and no earlier prefix can increase its generic rank on specialization, since its larger minors vanish identically.

Use the $J(N'-1)+b$ input columns of this support and form the following vertical stack, with no divisions and no elimination in the entries.
$$
 \mathcal B=
 \begin{bmatrix}
   P_{N'}\\
   LR_{\rm reduced}\circ(e\mapsto Ve)
 \end{bmatrix}.
$$
Here the subscript means delete the five words of the last first-stage $c_0$. Use the last $J$ coefficient rows, zero elsewhere. The support bound is exactly the one in section 2. On $\ker P_{N'}$ the deleted coordinates are determined by the rest and the remaining coordinates identify $\ker\ell$ with $F^r$. For linear maps $P,T$, the rank of their vertical stack is $\operatorname{rank}P+\operatorname{rank}(T|_{\ker P})$ by projecting its image to the first factor. Hence away from $\Delta=0$, **the Rust check passes if and only if this stack has full row rank**.

With the frozen inputs above, a single specialization with those pivots and full stack rank gives a nonzero minor $\Gamma$. For independent uniform ring and fold challenges the failure probability at these frozen inputs is then bounded by
$$
 \Pr[\neg A]\ \le\quad
 \frac{5(n+1)f+5(N'+1)f+(20f-5)(319+2(f-1))}{Q}.
$$
Indeed failure forces $\Delta\Gamma=0$. The pencil entries have degree at most $f$, the lane rows are constant, and the weight construction has degree at most 319 in the ring challenge by `pcs.rs:1184–1215,1646–1684`. At round $i$, the folded coefficients and dual weights have each accrued at most $i$ additional degrees in the fold limbs. All four messages are bilinear in them. This proves the degree sum, and the root bound is the one proved in section 4. For $K=1$, $\eta$ may also vary independently here since its zeroth power is the only power inside $\phi$, and the sparse contribution is at most linear in $\eta$. The bound for $f=6,K=1,J=8$ is $42665/Q$, conditional on such a witness. The upper bound is about $2^{-48.6}$.

I have **not** proved that $\Gamma\ne0$ for every intended random-prefix class, or bounded the mass of classes where it is identically zero. To use this reduction unconditionally, add the probability of infeasible inputs and of frozen inputs without a nonzero minor, and average the displayed bounds over the rest. Positions are indices from a small domain, sampled with replacement then deduplicated (`pcs.rs:2264–2269`). They cannot be treated as independent uniform $F$ variables. A passing numerical witness can settle nonvanishing for the fixed inputs and pivot profile it covers. Pooling the counts of `notes/hiding.md:591–613` does not supply the missing quantifier.

### Partial bound for genuinely random point coordinates

There is a useful way to bypass the bit-degree problem for a **necessary** condition on the lanes. For the $f=6,J=8,K=1$ example, the first $128$ coefficient columns of the last eight rows are within the degree window even for $q=1$. Ignore $V$, the kernel and the rounds for this lemma. Their raw monomials contain a common factor (the three fixed high row bits) times all squarefree products of ten independent $E$ elements (three low row and seven column coordinates). With independent uniform coordinates these raw columns have packed rank 320 except with probability below $2^{-144}$.

Here is a direct count. Binary matrices have the same rank over $F$ as over $\mathbf F_2$ by their minors. For the first $i$ factors let $H_i$ be the binary span of the monomials, starting at $H_0=\langle1\rangle$. Then $H_{i+1}=H_i+z H_i$. Exclude zero for the ten coordinates and the three in the common factor at total cost at most $13/2^{320}$. Conditional on the previous span $H$ of dimension $d$ and uniform $z\ne0$, the expected number of nonzero elements of $H\cap zH$ is
$$
 (2^d-1)^2/(2^{320}-1).
$$
Count ordered pairs of nonzero elements of $H$ by their ratio. Likewise the annihilator of $H+zH$ is $H^\perp\cap z^{-1}H^\perp$ under a nondegenerate binary pairing $\psi_2(xy)$ with $\psi_2:E\to\mathbf F_2$ nonzero and linear. Its expected nonzero count is the same expression with $320-d$ in place of $d$. Dimension at least $j$ requires at least $2^j-1$ nonzero elements.

Through seven factors failure to double costs at most $7(2^{64}-1)^2/(2^{320}-1)$. At dimension 128, failing to reach 175 on step eight requires intersection dimension at least 82. From dimension at least 175, failing to reach 234 on step nine requires annihilator dimension at least 87. If that failure occurs, step ten must still fail starting at dimension at least 175. Otherwise step ten starts at dimension at least 234. With $g(d)=(2^d-1)^2/(2^{320}-1)$, a union bound with conditional multiplication gives in total
$$
 13/2^{320}+7g(64)+g(128)/(2^{82}-1)
 +g(145)^2/(2^{87}-1)+g(86)<2^{-144}.
$$
The last three terms are approximately $2^{-146},2^{-147},2^{-148}$. This only rules out a deficient **raw** binary monomial span with high probability in this parameter example. It does not prove that the structured columns remaining after multiplication by $V$, the pencil constraint and the required round messages have the desired rank.

## 7. Sharper first-rank result for the 16-row option

**Theorem.** For $16\le J<R$ and independent uniform fold coins, the probability that the first rank fails is less than $10/Q^4<2^{-252}$. This is much smaller than the one-minor upper bound. It does not bound the second rank.

**Proof.** It suffices to span $E^2$ over $F$ with the last 16 weight pairs since $n_0=1$. For $i=0,\ldots,4$ let $S_i$ be the $F$-span of the $2^i$ pairs generated from $(1,0)$ by the first $i$ index bits. All remaining bits of the last 16 indices are one. Each remaining odd transition has determinant $a_i\alpha_i$ over $E$, so the cost after step four is at most $(f-4)Q^{-5}$. It remains to prove a bound on $S_4$.

For any $S\subset E^2$ of dimension $k$ over $F$, write
$$
 H=\{x:(x,0)\in S\},\quad D=\pi_2 S,\quad h=\dim H,\quad g=\dim D=k-h,
 \quad \delta=\dim\{x:(x,0),(0,x)\in S\}.
$$
At one step the new span is $A S+B S$, where $A,B$ are the even and odd matrices in section 2. Except for $\beta=0$ of probability $Q^{-5}$, its dimension equals that of $S+M S$, with
$$
 M=A^{-1}B,\qquad M(x,y)=(t y,x+v y),\qquad
 t=\alpha a/\beta,\quad v=1+a/\beta .
$$
Thus $t,v$ are uniform on $E\times(E\setminus\{1\})$. We can count over unrestricted independent $t,v$ and multiply upper bounds by $1/(1-Q^{-5})$. The new span already contains $T=S+(0,H)$ of dimension $k+h-\delta$ in these transformed coordinates.

**Step two.** Write the first coins $\alpha_0,\beta_0$, the next $\alpha_1,\beta_1$. The four-column map into $S_2$ on scalars $r,s,t,u\in F$ (bits 00,10,01,11) is
$$
 (r+t\alpha_0+\alpha_1 l,\ \beta_1 l+u a_1\beta_0),
 \qquad l=s+t\beta_0+u(\alpha_0+\beta_0).
$$
Exclude the event that any of
$\alpha_0,\beta_0,\alpha_0+\beta_0,a_1\beta_0,a_1a_2\beta_0$
belongs to $F$, at cost at most $5Q^{-4}$. Fix the first coins outside this event.

* The second projection has dimension at most three. Dimension below three needs a nonzero $(s,t,u)$ with second coordinate zero. Such a relation must have $l\ne0$, since otherwise $u=0$ and $s+t\beta_0=0$ forces both zero. Each projective triple prescribes $\beta_1$, giving probability at most $(Q^2+Q+1)Q^{-5}$.
* Noninjectivity of the first coordinate on the four scalars requires $l\ne0$ for the same type of reason. Otherwise $r+t\alpha_0=0$ implies $r=t=0$, then $s+u(\alpha_0+\beta_0)=0$ implies $s=u=0$. Each projective quadruple prescribes $\alpha_1$, giving probability at most $(Q^3+Q^2+Q+1)Q^{-5}$. These two events are independent conditional on the first coins, so their intersection costs at most $4Q^{-5}$.
* If the first coordinate is injective then $k=4,\delta=0$. If the second projection has dimension three then $k=4$ because $(1,0)\in S_2$, and $H=F$. Now $\delta>0$ requires $(0,1)\in S_2$. This forces $l\ne0$ by the exclusion of $a_1\beta_0\in F$, prescribing both coins for each quadruple, at cost $Q^4Q^{-10}=Q^{-6}$. Also record the unconditional bound with the first coins fixed that $1/a_2\in\pi_2 S_2$ costs at most $Q^3Q^{-5}=Q^{-2}$, since $a_1a_2\beta_0\notin F$ again forces $l\ne0$.

**Step three.** We may now take $k=4,\delta=0$. Modulo $T$, the rest of the new span is the image of $D$ by $y\mapsto M(x_y,y)\bmod T$, with $(x_y,y)\in S_2$. This is well-defined and linear because differences in lifts go to $(0,H)$. With unrestricted $t,v$, each nonzero $y$ gives a uniform vector in $E^2$. The expected number of nonzero kernel vectors conditional on $\beta_2\ne0$ is at most
$$
 \frac{(Q^{4-h}-1)Q^{4+h}}{Q^{10}(1-Q^{-5})}
 \le\frac{Q^{-2}}{1-Q^{-5}}.
$$
For kernel dimension $j$, the image has dimension $4-h-j$ and the new span has dimension $8-j$. Divide by $Q-1$ or $Q^2-1$ to get probability below $2Q^{-3}$ for dimension below eight or $2Q^{-4}$ for dimension below seven. Charge $\beta_2=0$ separately.

If $S_3$ has dimension eight and $\delta=4$, it equals $H\times H$ and contains $(0,1)$ because it contains $(1,0)$. In the **original** coordinates membership of $(0,1)$ requires some $(x,y),(x',y')\in S_2$ with
$$
 x+\alpha_2(y+x'+y')=0,\qquad
 \beta_2(y+x'+y')+a_2 y'=1.
$$
For nonzero $y+x'+y'$ this fixes both coins for each of at most $Q^8$ pairs, costing $Q^{-2}$. Otherwise $1/a_2\in\pi_2 S_2$, already bounded above by $Q^{-2}$. Thus the joint exceptional case costs at most $2Q^{-2}$ before the next independent step, outside the first-coin exclusions.

**Step four.** For a fixed $S_3$, failure to span requires some projective nonzero functional annihilating $T$ to kill $M S_3$. There are $(Q^{10-k-h+\delta}-1)/(Q-1)$ choices. Write one as $\psi(bx+cy)$ as in section 5. Testing it on $M(x_y,y)$ gives $\psi((bt+cv)y)=-\psi(c x_y)$ for $y\in D$. For unrestricted $t,v$ the coefficient $bt+cv$ is uniform on $E$. Nondegeneracy of the pairing gives $g$ independent equations on it by taking a basis of $D$. Consequently, given $\beta_3\ne0$, failure costs at most
$$
 \frac{Q^{10-k-h+\delta}-1}{Q-1}\frac{Q^{-g}}{1-Q^{-5}}
 \le 2Q^{9-2k+\delta}.
$$
Always $2\delta\le k$. For $k=7$ this costs at most $2Q^{-2}$ times the preceding probability $2Q^{-3}$. For $k=8,\delta=4$ it costs at most $2Q^{-3}$ times $2Q^{-2}$. For $k=8,\delta\le3$ it costs at most $2Q^{-4}$. Adding the exclusions, the dimension-below-seven event, the two zero-$\beta$ events and the remaining odd folds, using $f\le8$, gives at most
$9Q^{-4}+18Q^{-5}+Q^{-6}<10Q^{-4}$.
This proves the theorem for the actual five-limb arithmetic.

## 8. Checks and limits

I read the whole brief, `notes/hiding.md`, `pcs_uniform.rs`, `pcs_fiber_pads.rs`, `OpeningMask.lean`, `FiberPads.lean` and `OpeningPads.lean`. I followed the relevant definitions in `pcs.rs`, `poly.rs`, `merkle.rs`, `transcript.rs`, the field and plan files, and `PadsInterpolation.lean`. The Lean results on additive maps, translation and degree extension are sound for their stated premises. The proofs above supplying the coset and factor arguments, the restricted word-claim argument, entropy bounds and rank calculations are mathematical arguments, without machine checking.

I checked what the tests actually compare. `pcs_fiber_pads.rs:244–294` compares one-stage runs on both domains, with no word claim. Lines 597–623 solve for one sampled data change per configuration. Lines 711–746 check the transpose, and 748–798 check every family member at truncated size and every 29th at full size in the listed small cases. Lines 811–885 contain the plan-size round trip. None of these comparisons alone proves a universal rank statement. I did not run them. Every conclusion above has an argument in place of a proposed failing test.

I did not establish a full second-rank bound for independent points, the oracle simulation of the hashes, or a Fiat–Shamir retry theorem. I did not audit the optimized field and FFT kernels instruction by instruction, the older openings, the coprocessor layer, or any future slab composition. I have no claim of a false statement verifying or of disclosure from a released proof.

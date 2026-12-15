# One confidential token, equation by equation

For one outsourced projection the worker knows an integer matrix
$W\in[-127,127]^{K\times N}$, the public parameters and the ciphertexts.
The client wants $xW$ for private integer row $x$. The worker returns a
**field vector**. Only the client turns that vector into a model activation.
Keep three questions separate. Did the worker evaluate the specified field
map? Does rounding recover the integer product? Does that product, rescaled
and used in the model, give the intended next token?

The reference here is the PTQ1 path in
[the Bonsai engine](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
and [StreamReinsPIRe](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs).
Indices start at zero. A *layer ID* in the encryption code identifies a
projection, possibly several matrices concatenated along the output axis.
A transformer block makes several such calls.

## 1. From a token to an integer row

The client looks up the token embedding, decodes each group of 128 trits
times its binary16 scale and applies the inverse signed Hadamard rotation
when specified by the model. At each projection it takes a floating input
$h$ and forms $v=h$ or, blockwise, $v=H_b(\epsilon\odot h)/\sqrt b$
according to the weight metadata. Here $H_b$ is the unnormalized Walsh
matrix and $\epsilon$ the public signs. For activation precision $a$ set

$$
Q_a=2^{a-1}-1,\qquad M=\max_i |v_i|,\qquad
\alpha=M/Q_a,\qquad
u_i=\operatorname{clip}_{[-Q_a,Q_a]}\big(\operatorname{round}(v_i(Q_a/M))\big).
$$

The zero row has $u=0,\alpha=0$. The default is $a=10$, hence $Q_a=511$.
For the PTQ1 weight in column $j$, input group $g=\lfloor i/128\rfloor$,
trit $t_{ij}$ and nonnegative group scale $d_{gj}$, ColMaxNorm7 sets

$$
D_j=\max_g d_{gj},\quad \beta_j=D_j/127,\quad
W_{ij}=t_{ij}\operatorname{round}(127d_{gj}/D_j).
$$

A zero column stays zero. Activation arithmetic uses f32, the group-scale
ratio uses f64, and these rounds break ties away from zero. The registered
tile worker can instead take already-integer group multipliers.
See `embed`, `run_projection`, `run_fused_projection`,
[`quantize_ptq1_columns`](../../dreggference/crates/dreggference-node/src/gguf_import.rs),
[`quantize_activations_absmax` and `quantize_group`](../../hfhss/crates/bonsai-model/src/fast_lm_head.rs)
and [`Ptq1MatrixWorker::decode_int_weights`](../../dreggference/crates/dreggference-node/src/inference.rs).

The unpacked path splits $u=\sum_{p=0}^{P-1}R^p x_p$ exactly, $R=2L+1$,
$|x_{pi}|\le L$. Given the public plaintext window $m$ from §5,
choose the largest $1\le L\le\min(127,Q_a)$ satisfying

$$
L\max_j\|W_{:j}\|_1\le m
\quad\text{or}\quad
K L^2\max_j\|W_{:j}\|_2^2\le m^2.
$$

Take the least $P$ with $(R^P-1)/2\ge Q_a$. A shared session pads to the
largest required $P$ across its projections. This keeps the row count
independent of the actual activation magnitudes. Each token-limb row has
its own secret. Below $x$ means **one** such row.
See `public_balanced_radix_plan`, `choose_balanced_radix_limbs` and
`begin_step` in the Bonsai engine.

## 2. One session, many distinct matrices

Work in $\mathcal R=\mathbb F_q[X]/(X^n+1)$ with
$q=2^{58}-9\cdot2^{28}+1=288230373735792641$,
$\tau_g f=f(X^g)$ for odd $g$ modulo $2n$,
$z=256$ and $\ell=8$. Write $[f]_c$ for coefficient $c$ and
$\operatorname{ctr}$ for the representative in $[-(q-1)/2,(q-1)/2]$.
A $\mathrm{CBD}(h)$ variable is the difference of two independent
$\mathrm{Binomial}(h,1/2)$ draws, with variance $h/2$.

| Profile | $n$ | Error parameter $\eta$ | Packed key bytes per secret |
|---|---:|---:|---:|
| Everyday80, engine default | 2048 | 512 | 118,784 |
| Standard128 | 4096 | 256 | 237,568 |
| Protocol lab test | 128 | 512 | 7,424 |

The last row uses `insecure_test(128)`. Profile names describe parameters,
not the soundness of the client check. `Std128L127` is a sizing profile.
The public seed expands to separate key polynomials $a_l^{\rm ks}$ and
query polynomials $a_{\lambda b}$ indexed by projection $\lambda$ and
input block $b$. The client samples $s$ coefficientwise from
$\mathrm{CBD}(8)$ and errors $e_l,E_b$ from $\mathrm{CBD}(\eta)$ via
domain-separated streams. Session construction rejects zero and related
row secrets. Upload once per secret

$$
K_l=-a_l^{\rm ks}s+e_l+z^l\tau_5(s),\qquad 0\le l<\ell.
$$

Only $K_l$ is sent, in gadget-major coefficient order, 58 bits per
residue. Denote its flattened column by $\kappa\in\mathbb F_q^{\ell n}$.
Suppress $\lambda$ below. For each live input coordinate send

$$
B_{bn+c}=\operatorname{ctr}\big([-a_b s+E_b]_c+\Delta x_{bn+c}\big).
$$

The client records the query, context and consumed row/projection pairs.
Using the same secret for different projection IDs amortizes the upload.
Repeating an ID on that row is refused. See `expand_ksk_a`,
`expand_a_block`, `StreamSession::{new,from_secrets,encrypt}`.

## 3. The worker's exact map

The scan is $Y=BW\bmod q$. In one output block index its columns locally
by $i<n$ and extend missing weights by zero. Define

$$
\widetilde w_{bi}=\sum_{c=0}^{n-1}W_{bn+c,i}X^{-c},
\qquad F_i=\sum_b a_b\widetilde w_{bi}.
$$

Since $[fX^{-c}]_0=[f]_c$, the quantity missing from the scan is exactly

$$
Y_i+[sF_i]_0=\Delta(xW)_i+(EW)_i\pmod q.
$$

The worker needs a packed encryption of all $[sF_i]_0$ without $s$.
For $n$ a power of two the odd residues modulo $2n$ are
$\{\sigma5^k:\sigma=\pm1,\ 0\le k<n/2\}$.
Their trace is $\sum_g\tau_g(f)=n[f]_0$ because the odd powers sum
to zero on every nonconstant basis monomial. Put $u_\sigma=\tau_\sigma s$
and define the public inputs

$$
U_{\sigma k}=n^{-1}\sum_{i=0}^{n-1}X^{i5^{-k}}\tau_\sigma F_i,
\qquad
\sum_{\sigma,k}\tau_{5^k}(U_{\sigma k}u_\sigma)
=\sum_i X^i [sF_i]_0.
$$

The inverse of $5^k$ is modulo $2n$. The inverse of $n$ is in the
field and acts on the public mask. Initialize $A_{\sigma,n/2}=
C_{\sigma,n/2}=0$ and descend from $k=n/2-1$ to zero. Take the balanced
base-$z$ coefficient digits $D_{\sigma kl}$ of
$\tau_5 A_{\sigma,k+1}$, with $\sum_l z^l D_{\sigma kl}=\tau_5 A_{\sigma,k+1}$.
The recurrence is

$$
A_{\sigma k}=U_{\sigma k}+\sum_l D_{\sigma kl}\tau_\sigma a_l^{\rm ks},
\qquad
C_{\sigma k}=\tau_5 C_{\sigma,k+1}+\sum_l D_{\sigma kl}\tau_\sigma K_l.
$$

In $C_{\sigma k}+A_{\sigma k}u_\sigma$ the key's negative product
cancels, leaving $U_{\sigma k}u_\sigma$, the automorphism of the next
phase, and $\sum_l D_{\sigma kl}\tau_\sigma e_l$.
All digits depend only on public data. Thus the live coefficients of
$C_{+,0}+C_{-,0}$ over all blocks define a matrix
$H\in\mathbb F_q^{N\times\ell n}$ acting on $\kappa$. The answer is

$$
\boxed{b^\star=Y^{\mathsf T}+H\kappa.}
$$

The code calls $H$ the $H'$ map. It can prestage $H\kappa$ before seeing
$B$. The two public masks are $A_{+,0},A_{-,0}$ per block. The
implementation unrolls $C$ in transform slots. See
`Engine::{mask_spectra,chain_inputs_hat,chain_with_team,pack_row_group}`,
`extract_h_prime_row_ntt`, and
`StreamServerLayer::{prestage_mask,apply_prestaged_scan}`.

**Packed variant.** For $r=0,\ldots,T-1$ rows under one key use tile
width $c_0=\min(K,\lfloor n/T\rfloor)$ by default. Coordinate $bc_0+c$
of row $r$ uses slot $rc_0+c$ of a separately seeded query polynomial
(with a distinct domain under the same CRS). Use width $c_0$ in
$\widetilde w$ and replace $F_j$ by $X^{-rc_0}F_j$ before grouping
the $TN$ outputs in row-major blocks of $n$. The scan still multiplies
each row by $W$. The packed sketch probes the flattened output, with
per-row adjoint contributions for slices. DRGBIN uses a public i16
limb plan, often fitting a 10-bit row directly. Extra limb or batch
chunks may require fresh sessions. See `project_rotated_drgbin_packed`,
`query_packed_rows_i16` and `PackedDirectStreamSketch`.

## 4. The private verdict

The client checks shape, canonical residues, pending context and the
digest of both masks against its layer record. For each private probe
$\rho\in\mathbb F_q^N$ it has precomputed $v=W\rho$ and
$c=H^{\mathsf T}\rho$. It requires

$$
\rho^{\mathsf T}b^\star=Bv+c^{\mathsf T}\kappa.
$$

For a fixed nonzero discrepancy independent of uniform $\rho$, fixing
all but one coordinate with nonzero discrepancy leaves one passing
value. Two independent probes give $q^{-2}\approx 2^{-116}$ even on
Standard128. Rows checked with the same probes do not multiply that
exponent. Probes are precomputed and can survive successes. The first
relation failure retires and zeroizes the sketch. Adaptive claims must
account for what the worker sees and how often fresh sketches are used.
A public challenge would need binding commitments before its release.

A scan root commits to $Y$ for later opening. The direct equation does
not validate that root. Where enabled, signed query authorizations and
receipts bind a transcript to identities. The numerical verdict is a
separate step. See `DirectStreamSketch::{build_tau,verify_row}`,
`StreamSession::verify_and_decrypt`, `ScanRecord::open` and
[the signed toy trial](../../dreggference/crates/dreggference-node/src/protocol_lab/projection.rs),
which signs both an honest reply and a fresh reply altered by one before
signing. The counter `sk_reads` tracks entry to secret decryption,
not use of $s$ during encryption.

## 5. From a verified field vector to the next token

For each live output $j$ at local index $i$ the client computes

$$
p_j=\operatorname{ctr}\left(b^\star_j+
  [A_{+,0}s+A_{-,0}\tau_{-1}s]_i\right),\qquad
y_j=\left\lfloor(p_j+\Delta/2)/\Delta\right\rfloor.
$$

Modulo $q$ the phase equals $\Delta(xW)_j+\nu_j$ with

$$
\nu_j=(EW)_j+
\left[\sum_{\sigma,k,l}\tau_{5^k}
  (D_{\sigma kl}\tau_\sigma e_l)\right]_i.
$$

If $|\nu_j|<\Delta/2$ and $\Delta|(xW)_j|+|\nu_j|<q/2$, then
$y_j=(xW)_j$ over the integers. The decode ties go toward positive
infinity. See `decrypt_verified` and
[`decrypt_round_shift_scalar`](../../hfhss/crates/dark-pouw/src/stream_reinspire/ntt_q_simd.rs).

`StreamParams::window` estimates scan and packing tails with a
Bernstein budget of $2^{-66}/(N\cdot\text{max_rows})$ apiece. Let
$T_0$ be their two thresholds plus 2. It chooses the smallest
$\Delta=2^d$, $4\le d\le28$, with $T_0<\Delta/2$ and uses
$m=\lfloor(\lfloor q/2\rfloor-\Delta/2-T_0)/\Delta\rfloor-1$.
A missing window rejects the layer. The arithmetic condition is
deterministic. The probability estimate needs separate justification.

After integer limb recombination, the engine returns
$\widehat h_j=\mathrm{f32}((\sum_p R^p y_{pj})\alpha\beta_j)$
using f64 products. This equals the chosen quantized computation under
the above conditions. The two quantizers and floating operations still
affect model accuracy.

For the ordinary trunk write $P$ for one such projection. The client
executes the recurrence

$$
(m_t,S'_t)=\mathrm{Mixer}(P_{\rm in}(\mathrm{Norm}_1(h_t)),S_t,t),
\quad h'=h_t+P_{\rm out}(m_t),
$$
$$
(g,u)=P_{\rm gate,up}(\mathrm{Norm}_2(h')),
\qquad h''=h'+P_{\rm down}(\phi(g)\odot u).
$$

Here the mixer includes local gates, auxiliary inputs and recurrent or
KV state updates. $\phi$ is SiLU or identity. The next block receives
$h''$. The client advances position and applies output normalization and
the local or streamed language head. In greedy decoding the next token
is the argmax of the last logit row. Its embedding and the updated
states enter the next step with fresh query material. The field check
does not certify any of those local transitions. See `run_layer_mode`,
`run_layer_ffn_tail_mode`, `forward_tokens_impl`, `lm_head_rows` and
`trunk_issues_four_queries_per_layer` in the Bonsai engine.

## 6. A concrete noise certificate and remaining questions

The same $\ell n$ key errors occur at every Horner step and in both
signs. Counting $n^2\ell$ independent digit-error terms with digit
second moment $z^2/12$, as suggested by `packing_noise_bound`, needs
justification. There is a direct alternative for a fixed public layer.

Each coefficient of the integer linear map from $e$ to packing noise
is a sum of at most $n$ signed digits, one per sign and step. Its
absolute value is at most $128n<q/2$. Therefore it is exactly the
centered lift $\bar H=\operatorname{ctr}(H)$, since the map on $e$
is the same one applied to $\kappa$. Put
$V_j=\|W_{:j}\|_2^2+\|\bar H_{j:}\|_2^2$.
Under independent ideal CBD coins for the original errors, fixed
public parameters and $V_j>0$,

$$
\mathbb E e^{t\nu_j}\le e^{\eta t^2V_j/4},\qquad
\Pr(|\nu_j|\ge\Delta/2)\le
2\exp\left(-\frac{\Delta^2}{4\eta V_j}\right).
$$

Indeed the one-coordinate generating function is
$\cosh^{2\eta}(t/2)\le e^{\eta t^2/4}$. Multiply over original
independent coordinates and optimize the exponential bound in $t$.
Zero $V_j$ means zero noise. Sum these bounds over a fixed allowed
schedule of rows and projections, even with shared key errors. This
is a proposed certificate, not a measured property of any model.
`h_matrix_root_ntt` already visits each required row when computing
the matrix commitment. Can one certify all row norms during setup much
more cheaply than enumerating $N\ell n$ entries? Does the resulting
bound fit $d\le28$ for an entire target generation?

Two independent research problems remain.

* Prove transcript privacy for the actual automorphism-dependent
  upload under the same secret as the queries, including adaptive
  future inputs and observable scheduling, conditional on explicit
  leakage. The two-key game in
  [`StreamReinsPireGame.lean`](../../hfhss/lean/Hfhss/StreamReinsPireGame.lean)
  separates the key roles. Its two-hop statement alone does not supply
  that instantiation. [`StreamReinsPire.lean`](../../hfhss/lean/Hfhss/StreamReinsPire.lean)
  gives algebraic and conditional decoding results including
  `chain_phase`, `two_mask_phase`, `decode_exact` and `direct_sound`.
* Give a public proof of the field map that binds the authorized upload,
  query and answer to a registered $W$, including the derivation
  $W\mapsto(H,A_{+,0},A_{-,0})$. Account separately for preprocessing,
  online work and openings. At Standard128 a single correction row has
  32,768 entries even for a very narrow projection. Balanced digit
  extraction makes the dependence on $W$ nonlinear.

For scale, [one recorded Standard128 benchmark](../../hfhss/validation/results/stream_reinspire_gpu_standard128.json)
uses $K=5120,N=n=4096$ on a Radeon 890M. It reports a one-row GPU
scan of 0.864 ms kernel time and 1.190 ms wall time, and fused public
block chain-input preparation of 433.37 ms wall time. These measure
different phases. Neither number includes an entire token, a public
proof, or a tail-probability experiment.

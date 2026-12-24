//! Honest-verifier zero knowledge: blinded initial oracle plus a committed mask line, adapted
//! from the donor zk-Hem v2 (Goldilocks, `X^5 - 3`) to standard WHIR over `X^5 - X - 5`.
//!
//! # Construction
//!
//! Witness `f` (`2^n` base cells, monomial coefficients `c_f`, `N = 2^n`). The prover samples
//! `B` uniform in `F_p^b` and commits the polynomial in `n + e` variables (`e = 1` unless
//! `b > N`, which happens only for tiny `n`) with coefficients `c = c_f || B` (zero beyond
//! `N + b`), i.e. `Z^(x) = f^(x) + x^N B^(x)`. Every blinder coefficient has a variable of index
//! `>= n` in its monomial, so a claim `f(z) = v` is the claim `Z(z, 0, ..., 0) = v` and the
//! blinders never touch a claim weight. The code is `RS[L_0, N + b]` with
//! `|L_0| = 2^(n+1)` (rate `(N + b) / 2N`, doubled domain only if that exceeds
//! [`crate::schedule::ZK_MAX_RATE`]).
//!
//! It also samples `R` uniform in `E^(D_1)`, `D_1 = (N + b) / 2^k0`, the dimension of the
//! next code, and puts `R^(y_j)` in initial leaf `j` (whose fiber folds to `y_j`). Each leaf is
//! `hash_leaf(tree_nonce | salt_j | Z^|fiber_j | R^(y_j))` with a fresh 32-byte nonce per tree
//! and 32-byte salt per leaf.
//!
//! Opening: [`crate::schedule::ZK_OOD`] = 2 out-of-domain points `omega_1, omega_2` with answers,
//! then the `k0` initial sumcheck rounds as in WHIR. Then the prover sends
//! `mu = <R, W(r, .)>`, the verifier draws `beta`, and the next oracle is `g = P_1 + beta R`
//! (`P_1 = Z(r, .)`), with running claim `sigma + beta mu`. A shift query at `y_j` reads leaf
//! `j` and computes `Fold(Z^|fiber_j, r) + beta R^(y_j)`. Everything after is plain WHIR on
//! `g`, unsalted.
//!
//! # Simulation argument (statements re-verified for this field and protocol)
//!
//! * **Lemma A (blinders are top coefficients).** `B` appears only in coefficients
//!   `N..N + b`, so `Z^ = f^ + x^N B^` with `B^` uniform of degree `< b`. Unlike the donor's
//!   Lemma V2.1 no triangularity argument is needed: the blinders are placed in coefficient
//!   space directly.
//! * **Lemma B (donor V2.2, Frobenius CRT count).** Let `Q` be the opened points (distinct
//!   elements of `F_p^*`, `|Q| = 2^k0` times the distinct queried fibers) and
//!   `z_j = omega_j^(2^k0)`. If the `z_j` lie outside `F_p` and are pairwise non-conjugate, and
//!   `b >= |Q| + 5 * 2 * 2^k0`, then `B -> (B^(Q), (x^N B^ mod (x^(2^k0) - z_j))_j)` is
//!   `F_p`-linear and surjective. Re-checked hypotheses: the proof uses only that
//!   `m_j = prod_i (x^(2^k0) - sigma^i(z_j))` has `F_p` coefficients (true for the Frobenius
//!   `sigma` of any degree-5 extension; our `sigma` is a dense matrix in the power basis, but
//!   the conjugates `sigma^i(z)` and their invariance are basis-free), that the five conjugates
//!   of `z_j notin F_p` are distinct (5 is prime, so `F_p(z_j) = E`), and CRT over `F_p[x]`.
//!   None of it depends on `X^5 - 3` being a binomial. The schedule sets `b` to
//!   `2^k0 (min(t_0, fibers) + 10)` raised so that `N + b` is a multiple of `2^(total folds)`:
//!   the lemma needs at least that many blinders and holds with more, and the raise makes every
//!   round's code the one the verifier enforces (it fixes only the final polynomial's length).
//! * **Lemma C (sumcheck masking; replaces the donor's V2.3, whose fold scalars are a
//!   different protocol).** Write `T_j` for the `k0`-variate residue of point `j`. The round-`l`
//!   sumcheck polynomial is `h_l = C_l + sum_j gamma_j e_jl eq(w_jl, X) (u_jl + (X - w_jl) D_jl)`
//!   with `w_jl = omega_j^(2^l)`, `e_jl = prod_{i<l} eq(w_ji, r_i)`, `C_l` the claims part,
//!   `u_jl` the value already fixed by the transcript, and `D_jl` a linear functional of `T_j`
//!   that is independent of the earlier ones when `r_i != w_ji` (the evaluation points
//!   `(r_<l, w_j>=l)` of `T_j` form a triangular system). The two polynomials
//!   `q_j = eq(w_jl, X)(X - w_jl)` satisfy `q_j(0) + q_j(1) = 0` and span that plane iff
//!   `2 (w_1 - w_2)(1 - w_1 - w_2 + 2 w_1 w_2) != 0`. So with uniform `T_j`, every `h_l` is
//!   uniform on `{h : h(0) + h(1) = claim}` and the answers `a_j = T_j(pow(omega_j))` are
//!   uniform: the claims part is masked.
//! * **Lemma D (donor V2.4, mask line).** With `mu` sent before `beta` (it must be, or a false
//!   `sigma` is repaired by choosing `mu` afterwards), `mu` is uniform, then `g` is uniform on
//!   `{<g, W'> = sigma + beta mu}`, and the opened `R^(y_j) = (g(y_j) - P_1(y_j)) / beta` and all
//!   later messages are functions of `g` and public data.
//!
//! A simulator samples the openings, the answers, the sumcheck polynomials, `mu` and `g` from
//! these distributions; the view matches exactly on the event `Good`: `z_j notin F_p`,
//! non-conjugate, `gamma != 0`, `beta != 0`, `r_i != w_ji`, `eq(w_ji, r_i) != 0`, the span
//! condition of Lemma C, and `W' != 0`. `Pr[not Good] <= (5 * 2^k0 p + O(k0))/|E| ~ 2^-240`, so
//! the HVZK is statistical with that distance. Unopened leaves are hidden by the salts and nonce
//! (O2H, as in the donor: `2 t sqrt(P / 2^256)` against `t` quantum queries over `P` proofs).
//! Not covered: more than one opening of the same commitment (it reuses `B` and `R`),
//! malicious verifiers, and quantum Fiat–Shamir programming.

use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp};

/// The prover's zero-knowledge coins.
pub struct Blinding {
    pub blinders: Vec<Fp>,
    pub mask: Vec<Ext5>,
    pub tree_nonce: [u8; 32],
    pub salts: Vec<[u8; 32]>,
}

impl Blinding {
    pub fn sample(rng: &mut XofRng, blind_cells: usize, mask_dim: usize, leaves: usize) -> Self {
        let blinders = (0..blind_cells).map(|_| rng.fp()).collect();
        let mask = (0..mask_dim).map(|_| rng.ext5()).collect();
        let mut tree_nonce = [0u8; 32];
        rng.fill(&mut tree_nonce);
        let mut salts = vec![[0u8; 32]; leaves];
        rng.fill(salts.as_flattened_mut());
        Self { blinders, mask, tree_nonce, salts }
    }
}

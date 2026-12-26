// SPDX-License-Identifier: AGPL-3.0-or-later
//! One-hotness of bit rows from two evaluations per field.
//!
//! [`MirrorOneHotCo`] requires exactly one bit per field. It checks all fields in one cubic
//! sum-check over lanes (Hotwire §4, `Dsig.Piop.MirrorOneHot`). The prover and verifier of
//! [`crate::pointer_link`] include these same mirror terms in their lookup rounds at the
//! lookup point. [`FrobeniusOneHotCo`] allows empty fields, as required by inactive selectors.
//!
//! A one-hot field is `2^m` bits of a lane, at most one of them set. Over a field of characteristic
//! two "the bits sum to one" only says that their number is odd, so a protocol checks the collision
//! polynomial `A~(r, j) A~(s, j) - sum_u A(u, j) eq(r, u) eq(s, u)` of Twist and Shout (ePrint
//! 2025/105), which costs evaluations at `r`, at `s` and at a third point for the diagonal. Magnetar
//! (Setty 2026, section 4.4) takes `s = r^2`: the bits are fixed by the Frobenius map, so `A~(r^2, j)
//! = A~(r, j)^2`, and `eq(r, u)^3 = C(r) eq(r', u)` with `c_h = 1 + r_h + r_h^2`, `r'_h = r_h^3 / c_h`,
//! `C(r) = prod_h c_h`. What is left is
//!
//! ```text
//! sum_j eq(rho, j) (A~(r, j)^3 + C(r) A~(r', j)) = 0,
//! ```
//!
//! one sum-check of degree 4 over the lanes and two claims on the committed table. The two roots of
//! `1 + x + x^2` (both challenge fields contain `GF(4)`) are drawn again.
//!
//! One-address Twist reads the whole row at one point, where the mirror test costs no claim
//! ([`dsig_twist::verify_shared`]).
//!
//! Lean: `Dsig.Piop.Twist.FrobOneHot` (`deltaStar_zero_iff_atMostOne`, `frobenius_onehot_sound`).

use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{bind, prove_multivariate_with};

use crate::hidden::{Algebra, Coprocessor, FieldPayload, HiddenShape, Plain, PublicHeader, Tx, verify_rounds};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/frobenius-one-hot";
const LABEL_ROUNDS: &[u8] = b"dsig-spine/frobenius-one-hot/rounds";
const LABEL_EVALS: &[u8] = b"dsig-spine/frobenius-one-hot/evals";

/// Degree of a round: `eq` times a cube.
const DEGREE: usize = 4;

/// `(C(r), r')`; `None` when a coordinate is a root of `1 + x + x^2`.
pub fn frobenius_point<E: ChallengeField>(r: &[E]) -> Option<(E, Vec<E>)> {
    let mut product = E::ONE;
    let mut twisted = Vec::with_capacity(r.len());
    for &x in r {
        let x2 = x.square();
        let c = E::ONE + x + x2;
        if c == E::ZERO {
            return None;
        }
        product *= c;
        twisted.push(x2 * x * c.inverse());
    }
    Some((product, twisted))
}

/// Lanes of `2^word_vars` words in a segment of `6 + word_vars + lane_vars` variables: bit `b` of
/// word `w` of lane `j` is at `b + 64 (w + 2^word_vars j)`, and a *position* in a lane is `b + 64 w`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneHost {
    pub seg: SegId,
    pub word_vars: usize,
    pub lane_vars: usize,
}

impl LaneHost {
    pub(crate) fn fits(&self, layout: &Layout) -> bool {
        self.word_vars < 32
            && self.lane_vars < 40
            && self.seg.0 < layout.segments().len()
            && layout.segment(self.seg).vars == 6 + self.word_vars + self.lane_vars
    }

    pub fn lanes(&self) -> usize {
        1 << self.lane_vars
    }

    /// Whether `2^vars` positions from `at` are a subcube of the lane.
    pub(crate) fn has_field(&self, at: usize, vars: usize) -> bool {
        vars <= 6 + self.word_vars && at.is_multiple_of(1 << vars) && at >> vars < 1 << (6 + self.word_vars - vars)
    }

    /// The table's point for the field at position `at`, its variables at `low`, the lane at `lane`.
    pub(crate) fn lift<E: ChallengeField>(&self, layout: &Layout, at: usize, low: &[E], lane: &[E]) -> Vec<E> {
        let mut z = Vec::with_capacity(6 + self.word_vars + self.lane_vars);
        z.extend_from_slice(low);
        z.extend((low.len()..6 + self.word_vars).map(|i| if (at >> i) & 1 == 1 { E::ONE } else { E::ZERO }));
        z.extend_from_slice(lane);
        layout.lift(self.seg, &z)
    }

    pub(crate) fn describe(&self) -> [u64; 3] {
        [self.seg.0 as u64, self.word_vars as u64, self.lane_vars as u64]
    }

    /// `sum_u [bit at + u of the lane] weights[u]` for every lane.
    pub(crate) fn field_values<E: ChallengeField>(&self, words: &[u64], at: usize, weights: &[E]) -> Vec<E> {
        par::map_range(self.lanes(), 1 << 10, |j| {
            let lane = &words[j << self.word_vars..(j + 1) << self.word_vars];
            field_bits(lane, at, weights.len()).fold(E::ZERO, |acc, u| acc + weights[u])
        })
    }
}

/// The set bits of the field of `len` positions (a power of two) from `at`, ascending.
pub(crate) fn field_bits(lane: &[u64], at: usize, len: usize) -> impl Iterator<Item = usize> + '_ {
    let (first, bit) = (at / 64, at % 64);
    let mask = if len < 64 { (1u64 << len) - 1 } else { u64::MAX };
    (0..len.div_ceil(64)).flat_map(move |i| {
        let mut w = (lane[first + i] >> bit) & mask;
        core::iter::from_fn(move || {
            (w != 0).then(|| {
                let u = w.trailing_zeros() as usize;
                w &= w - 1;
                64 * i + u
            })
        })
    })
}

/// `2^vars` positions of a lane from `at`, a multiple of `2^vars`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OneHotField {
    pub at: usize,
    pub vars: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OneHotError {
    /// The host is not a segment of that shape, or a field is not a subcube of its lane.
    Shape,
    /// The sum-check does not end at the summand computed from the sent values.
    Final,
}

/// "At most one bit of each field is set in each lane" as a coprocessor over the challenge field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrobeniusOneHotCo<E: ChallengeField = BinExt> {
    host: LaneHost,
    fields: Vec<OneHotField>,
    field: core::marker::PhantomData<E>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrobeniusOneHotProof<E: ChallengeField = BinExt> {
    /// `lane_vars` rounds of degree 4.
    pub rounds: Vec<Vec<E>>,
    /// `[A~(r, z), A~(r', z)]` a field.
    pub evals: Vec<[E; 2]>,
}

impl<E: ChallengeField> FrobeniusOneHotProof<E> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.rounds);
        w.count(self.evals.len());
        w.exts(self.evals.as_flattened());
        w.finish()
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let rounds = r.field_rounds()?;
        let n = r.count_within(1 << 16, 2 * E::BYTES)?;
        let flat: Vec<E> = r.fields(2 * n)?;
        r.finish()?;
        Some(Self { rounds, evals: flat.chunks_exact(2).map(|p| [p[0], p[1]]).collect() })
    }
}

/// The verifier's coins before the rounds.
struct Coins<E> {
    /// Per field: the direct point, the scalar (`C(r)` or `pi(r)`), the second point.
    points: Vec<(Vec<E>, E, Vec<E>)>,
    rho: Vec<E>,
    gamma: Vec<E>,
}

impl FrobeniusOneHotCo {
    pub fn new(layout: &Layout, host: LaneHost, fields: Vec<OneHotField>) -> Result<Self, OneHotError> {
        if !host.fits(layout) || fields.is_empty() || fields.iter().any(|f| f.vars == 0 || !host.has_field(f.at, f.vars)) {
            return Err(OneHotError::Shape);
        }
        Ok(Self { host, fields, field: core::marker::PhantomData })
    }
}

impl<E: ChallengeField> FrobeniusOneHotCo<E> {
    /// The same check over the challenge field `F`.
    pub fn over<F: ChallengeField>(self) -> FrobeniusOneHotCo<F> {
        FrobeniusOneHotCo { host: self.host, fields: self.fields, field: core::marker::PhantomData }
    }

    fn bind(&self, h: &mut PublicHeader<'_>) -> Coins<E> {
        let mut words = self.host.describe().to_vec();
        words.extend(self.fields.iter().flat_map(|f| [f.at as u64, f.vars as u64]));
        h.absorb_count(LABEL, words.len());
        h.absorb_words(LABEL, &words);
        let points = self
            .fields
            .iter()
            .map(|f| {
                let r: Vec<E> = (0..f.vars).map(|_| regular_challenge(h)).collect();
                let (c, twisted) = frobenius_point(&r).expect("every coordinate is regular");
                (r, c, twisted)
            })
            .collect();
        Coins { points, rho: h.draw_fields(self.host.lane_vars), gamma: h.draw_fields(self.fields.len()) }
    }

    fn claims<V: Clone>(&self, layout: &Layout, coins: &Coins<E>, z: &[E], evals: &[V]) -> Vec<(Vec<E>, V)> {
        self.fields
            .iter()
            .zip(&coins.points)
            .zip(evals.chunks_exact(2))
            .flat_map(|((f, (r, _, twisted)), v)| {
                [(self.host.lift(layout, f.at, r, z), v[0].clone()), (self.host.lift(layout, f.at, twisted, z), v[1].clone())]
            })
            .collect()
    }
}

/// A challenge that is not a root of `1 + x + x^2`.
fn regular_challenge<E: ChallengeField>(h: &mut PublicHeader<'_>) -> E {
    loop {
        let x: E = h.draw_field();
        if E::ONE + x + x.square() != E::ZERO {
            return x;
        }
    }
}

/// `prod_i (1 + a_i + b_i)`.
pub(crate) fn eq_points<E: ChallengeField>(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(E::ONE, |acc, (&x, &y)| acc * (E::ONE + x + y))
}

impl<E: ChallengeField> Coprocessor<E> for FrobeniusOneHotCo<E> {
    type Proof = FrobeniusOneHotProof<E>;
    type Error = OneHotError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape { sends: DEGREE * self.host.lane_vars + 2 * self.fields.len(), products: 2 * self.fields.len() }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(Self::Proof, Vec<Claim<E>>), OneHotError> {
        if !self.host.fits(table.layout) {
            return Err(OneHotError::Shape);
        }
        let coins = tx.bind_public_header(|h| self.bind(h));
        let words = table.segment(self.host.seg);
        let mut tables = vec![eq_table(&coins.rho)];
        for (f, (r, _, twisted)) in self.fields.iter().zip(&coins.points) {
            tables.push(self.host.field_values(words, f.at, &eq_table(r)));
            tables.push(self.host.field_values(words, f.at, &eq_table(twisted)));
        }
        let weights: Vec<[E; 2]> = coins.gamma.iter().zip(&coins.points).map(|(&g, (_, c, _))| [g, g * *c]).collect();
        let summand = |v: &[E]| {
            v[0] * weights.iter().zip(v[1..].chunks_exact(2)).fold(E::ZERO, |acc, (w, xy)| acc + w[0] * (xy[0].square() * xy[0]) + w[1] * xy[1])
        };
        let mut rounds = Vec::with_capacity(self.host.lane_vars);
        let (z, finals) = prove_multivariate_with(tables, DEGREE, summand, tx.rounds(LABEL_ROUNDS, &mut rounds));
        let evals = tx.send(LABEL_EVALS, &finals[1..]);
        let claims = self.claims(table.layout, &coins, &z, &finals[1..]);
        Ok((FrobeniusOneHotProof { rounds, evals: evals.chunks_exact(2).map(|p| [p[0], p[1]]).collect() }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, OneHotError> {
        if !self.host.fits(layout) || proof.evals.len() != self.fields.len() {
            return Err(OneHotError::Shape);
        }
        let coins = self.bind(&mut PublicHeader::new(t));
        let zero = A::V::from(E::ZERO);
        let (z, last) = verify_rounds(a, t, LABEL_ROUNDS, zero.clone(), &proof.rounds, self.host.lane_vars, DEGREE).ok_or(OneHotError::Shape)?;
        let evals = a.recv(t, LABEL_EVALS, proof.evals.as_flattened());
        let mut sum = zero;
        for ((v, &g), (_, c, _)) in evals.chunks_exact(2).zip(&coins.gamma).zip(&coins.points) {
            sum = sum + collision(a, &v[0], &v[1], *c) * g;
        }
        if !a.zero(last + sum * eq_points(&coins.rho, &z)) {
            return Err(OneHotError::Final);
        }
        Ok(self.claims(layout, &coins, &z, &evals))
    }
}

/// `x^3 + c y`: two products of sent values.
pub(crate) fn collision<E: ChallengeField, A: Algebra<E>>(a: &mut A, x: &A::V, y: &A::V, c: E) -> A::V {
    let square = a.mul(x.clone(), x.clone());
    a.mul(square, x.clone()) + y.clone() * c
}

impl<E: ChallengeField> CoProver<E> for FrobeniusOneHotCo<E> {
    type Proof = FrobeniusOneHotProof<E>;
    type Error = OneHotError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<Claim<E>>), OneHotError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for FrobeniusOneHotCo<E> {
    type Proof = FrobeniusOneHotProof<E>;
    type Error = OneHotError;

    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, OneHotError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// The mirror target `pi_w(x) = prod_h x_h (1 + x_h)`.
pub(crate) fn mirror_pi<E: ChallengeField>(x: &[E]) -> E {
    x.iter().fold(E::ONE, |acc, &v| acc * v * (E::ONE ^ v))
}

/// Complementing every coordinate reverses the Boolean index, including leading zeroes.
pub(crate) fn mirror_tables<E: ChallengeField>(r: &[E]) -> (Vec<E>, Vec<E>) {
    let direct = eq_table(r);
    let reflected = direct.iter().rev().copied().collect();
    (direct, reflected)
}

/// The quadratic part at the final row point. Each chunk contributes one product in
/// either the transparent or the hiding verifier.
pub(crate) fn mirror_product<E: ChallengeField, A: Algebra<E>>(
    a: &mut A, alpha: &[E], direct: &[A::V], reflected: &[A::V],
) -> A::V {
    assert_eq!(direct.len(), alpha.len());
    assert_eq!(reflected.len(), alpha.len());
    alpha.iter().zip(direct).zip(reflected).fold(A::V::from(E::ZERO), |acc, ((&w, x), y)| {
        acc + a.mul(x.clone(), y.clone()) * w
    })
}

const MIRROR: &[u8] = b"dsig-spine/mirror-one-hot";
const MIRROR_DEGREE: usize = 3;

/// Exactly one bit in each designated field, in every lane. With independent chunk
/// challenges `r_i`, weights `alpha_i` and lane point `rho`, the sole sum-check proves
///
/// ```text
/// sum_j eq(rho,j) sum_i alpha_i A_i(r_i,j) A_i(1+r_i,j) = sum_i alpha_i pi(r_i).
/// ```
///
/// There are no Hamming-weight or bit checks. A zero field fails the same identity as
/// a field of weight two. The table commitment precedes all challenges. For true
/// openings and uniform interactive challenges, `Dsig.Piop.MirrorOneHot.batch_sound`
/// bounds acceptance with a malformed width-`w` field by `(2w + 4 lane_vars + 1) / |E|`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirrorOneHotCo<E: ChallengeField = BinExt> {
    host: LaneHost,
    fields: Vec<OneHotField>,
    field: core::marker::PhantomData<E>,
}

/// The public shape fixes the wire order. Each lane round sends three values, followed
/// after all rounds by the direct evaluations and then the reflected evaluations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirrorOneHotProof<E: ChallengeField = BinExt>(pub Vec<E>);

impl<E: ChallengeField> MirrorOneHotProof<E> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.exts(&self.0);
        w.finish()
    }
}

impl MirrorOneHotCo {
    pub fn new(layout: &Layout, host: LaneHost, fields: Vec<OneHotField>) -> Result<Self, OneHotError> {
        if !host.fits(layout) || fields.is_empty() || fields.iter().any(|f| !host.has_field(f.at, f.vars)) {
            return Err(OneHotError::Shape);
        }
        Ok(Self { host, fields, field: core::marker::PhantomData })
    }
}

impl<E: ChallengeField> MirrorOneHotCo<E> {
    pub fn over<F: ChallengeField>(self) -> MirrorOneHotCo<F> {
        MirrorOneHotCo { host: self.host, fields: self.fields, field: core::marker::PhantomData }
    }

    fn sends(&self) -> usize {
        MIRROR_DEGREE * self.host.lane_vars + 2 * self.fields.len()
    }

    pub fn decode(&self, bytes: &[u8]) -> Option<MirrorOneHotProof<E>> {
        let mut reader = Reader::new(bytes);
        let values = reader.fields(self.sends())?;
        reader.finish()?;
        Some(MirrorOneHotProof(values))
    }

    fn bind(&self, h: &mut PublicHeader<'_>) -> Coins<E> {
        // The binary transcript absorbs words, ignoring labels. Bind the protocol explicitly.
        h.absorb_word(MIRROR, u64::from_le_bytes(*b"MIRROR01"));
        h.absorb_words(MIRROR, &self.host.describe());
        h.absorb_count(MIRROR, self.fields.len());
        for f in &self.fields {
            h.absorb_words(MIRROR, &[f.at as u64, f.vars as u64]);
        }
        let points = self.fields.iter().map(|f| {
            let r: Vec<E> = h.draw_fields(f.vars);
            let reflected = r.iter().map(|&x| E::ONE + x).collect();
            let pi = mirror_pi(&r);
            (r, pi, reflected)
        }).collect();
        Coins { points, rho: h.draw_fields(self.host.lane_vars), gamma: h.draw_fields(self.fields.len()) }
    }

    fn claims<V: Clone>(&self, layout: &Layout, coins: &Coins<E>, z: &[E], evals: &[V]) -> Vec<(Vec<E>, V)> {
        let mut claims = Vec::with_capacity(evals.len());
        for (side, values) in evals.chunks_exact(self.fields.len()).enumerate() {
            for ((f, (r, _, reflected)), value) in self.fields.iter().zip(&coins.points).zip(values) {
                let low = if side == 0 { r } else { reflected };
                claims.push((self.host.lift(layout, f.at, low, z), value.clone()));
            }
        }
        claims
    }

    fn prove_batch(&self, table: &Bits<'_>, tx: &mut Tx<'_, E>) -> Result<(Vec<E>, Vec<Claim<E>>), OneHotError> {
        if !self.host.fits(table.layout) || table.words.len() != table.layout.words() {
            return Err(OneHotError::Shape);
        }
        let coins = tx.bind_public_header(|h| self.bind(h));
        let words = table.segment(self.host.seg);
        let d = self.fields.len();
        let mut tables = vec![eq_table(&coins.rho)];
        let mut mirrors = Vec::with_capacity(d);
        for (f, (r, _, _)) in self.fields.iter().zip(&coins.points) {
            let (direct, reflected) = mirror_tables(r);
            tables.push(self.host.field_values(words, f.at, &direct));
            mirrors.push(self.host.field_values(words, f.at, &reflected));
        }
        tables.extend(mirrors);
        let mut sent = Vec::with_capacity(self.sends());
        let mut z = Vec::with_capacity(self.host.lane_vars);
        for _ in 0..self.host.lane_vars {
            let mut msg = [E::ZERO; MIRROR_DEGREE];
            for (i, &w) in coins.gamma.iter().enumerate() {
                let term = E::product3_evals(&tables[0], &tables[1 + i], &tables[1 + d + i]);
                for (sum, x) in msg.iter_mut().zip(term) {
                    *sum += w * x;
                }
            }
            sent.extend(tx.send(MIRROR, &msg));
            let r = tx.draw_challenge();
            bind(&mut tables, r);
            z.push(r);
        }
        let evals: Vec<E> = tables[1..].iter().map(|col| col[0]).collect();
        sent.extend(tx.send(MIRROR, &evals));
        Ok((sent, self.claims(table.layout, &coins, &z, &evals)))
    }

    fn verify_batch<A: Algebra<E>>(
        &self, layout: &Layout, proof: &[E], a: &mut A, t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, OneHotError> {
        if !self.host.fits(layout) || proof.len() != self.sends() {
            return Err(OneHotError::Shape);
        }
        let coins = self.bind(&mut PublicHeader::new(t));
        let target = coins.gamma.iter().zip(&coins.points).fold(E::ZERO, |acc, (&w, (_, pi, _))| acc + w * *pi);
        let (rounds, sent) = proof.split_at(MIRROR_DEGREE * self.host.lane_vars);
        let rounds: Vec<_> = rounds.chunks_exact(MIRROR_DEGREE).map(<[E]>::to_vec).collect();
        let (z, last) = verify_rounds(a, t, MIRROR, A::V::from(target), &rounds, self.host.lane_vars, MIRROR_DEGREE)
            .ok_or(OneHotError::Shape)?;
        let evals = a.recv(t, MIRROR, sent);
        let (direct, reflected) = evals.split_at(self.fields.len());
        let sum = mirror_product(a, &coins.gamma, direct, reflected);
        if !a.zero(last + sum * eq_points(&coins.rho, &z)) {
            return Err(OneHotError::Final);
        }
        Ok(self.claims(layout, &coins, &z, &evals))
    }
}

impl<E: ChallengeField> CoProver<E> for MirrorOneHotCo<E> {
    type Proof = MirrorOneHotProof<E>;
    type Error = OneHotError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<Claim<E>>), OneHotError> {
        let (sent, claims) = self.prove_batch(table, &mut Tx::plain(t))?;
        Ok((MirrorOneHotProof(sent), claims))
    }
}

impl<E: ChallengeField> CoVerifier<E> for MirrorOneHotCo<E> {
    type Proof = MirrorOneHotProof<E>;
    type Error = OneHotError;

    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, OneHotError> {
        self.verify_batch(layout, &proof.0, &mut Plain, t)
    }
}

impl Coprocessor for MirrorOneHotCo {
    type Proof = FieldPayload;
    type Error = OneHotError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape { sends: self.sends(), products: self.fields.len() }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(FieldPayload, Vec<Claim>), OneHotError> {
        let (sent, claims) = self.prove_batch(table, tx)?;
        Ok((FieldPayload::new(sent), claims))
    }

    fn verify_in<A: Algebra>(
        &self, layout: &Layout, proof: &FieldPayload, a: &mut A, t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, OneHotError> {
        self.verify_batch(layout, proof.as_slice(), a, t)
    }
}

#[cfg(test)]
mod tests;

//! The key generation protocol as public data: message types, the broadcast
//! board, and the verdict every validator computes from the board alone.
//!
//! Phases, each one closed before the next opens (the board is the chain):
//!
//! 1. Commit. Each dealer posts one hash over its per-slot Merkle roots. A
//!    leaf is one receiver's shares of one slot.
//! 2. Deal. Each dealer posts its public key contribution t, the projection
//!    v = R x + y that bounds its norm, and two fingerprint polynomials; and
//!    sends each receiver its shares with Merkle paths. R is derived from the
//!    dealer's own slot root; the fingerprint challenge from every dealer's
//!    commitment, a beacon, and the posted (t, v).
//! 3. Complain. A receiver posts the dealers whose shares are missing, and the
//!    openings that are committed but wrong.
//! 4. Answer. A dealer opens, on the board, the shares reported missing.
//!    The qualified set and the public keys are now fixed.
//! 5. ShareCommit. Each validator commits to its summed share of every slot.
//! 6. Fingerprint. Each qualified dealer posts, per slot, the polynomial
//!    <rho, S(Y)> + M(Y) under a challenge rho drawn after phase 5.
//! 7. FpComplain. A receiver posts an opening that contradicts a fingerprint.
//! 8. Reveal. For a dealer whose fingerprint is missing or refuted, every
//!    validator opens its shares from that dealer and the fingerprint is
//!    rebuilt from them.
use crate::field::{Fp, Xof, add, center, fp_add, fp_dot, from_i64, mul};
use crate::params::{
    BV2, FP, KN, N, OFF_E, OFF_MU, OFF_S, OFF_Y, OFF_Z, Q_BITS, ROWS, SLOT_COORDS, Seat, Setup,
};
use crate::ring::{
    Matrix, Poly, PolyVec, all_reduced, expand_a, flat, ntt_transpose, pack_bits, pack_fq,
    packed_len, vec_add,
};
use crate::shamir::{fp_interpolate, fp_poly_add, fp_poly_eval};
use crate::sig::{SIG_LEN, SigningKey};
use pqtr_core::merkle::{Path, Tree};
use pqtr_core::{Hash, Slot, keccak};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    Commit,
    Deal,
    Complain,
    Answer,
    ShareCommit,
    Fingerprint,
    FpComplain,
    Reveal,
}
pub const PHASES: usize = 8;

/// One dealer's shares for one receiver, with the proof that they are the
/// ones the dealer committed to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub dealer: Seat,
    pub to: Seat,
    /// `Setup::coords()` field elements: per slot s, e, y, mu, z.
    pub shares: Vec<u32>,
    pub salts: Vec<[u8; 32]>,
    pub paths: Vec<Path>,
}

#[derive(Clone, Debug)]
pub struct Deal {
    pub slot_roots: Vec<Hash>,
    /// Per slot, A s + e in the transform domain.
    pub t: Vec<PolyVec>,
    /// Per slot, the centered projection R (s, e) + y.
    pub v: Vec<Vec<i32>>,
    /// Degree test: a random functional of every shared coordinate, masked.
    pub g: Vec<Fp>,
    /// Ties (t, v) to the shares: its constant term is public.
    pub w: Vec<Fp>,
}

#[derive(Clone, Debug)]
pub enum Body {
    Commit {
        root: Hash,
    },
    Deal(Deal),
    Complain {
        missing: Vec<Seat>,
        bad: Vec<Opening>,
    },
    Answer {
        openings: Vec<Opening>,
    },
    ShareCommit {
        root: Hash,
    },
    Fingerprint {
        h: Vec<Vec<Fp>>,
    },
    FpComplain {
        bad: Vec<Opening>,
    },
    Reveal {
        openings: Vec<Opening>,
    },
}

#[derive(Clone, Debug)]
pub struct Post {
    pub from: Seat,
    pub body: Body,
    pub sig: Vec<u8>,
}

impl Opening {
    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend(self.dealer.to_le_bytes());
        out.extend(self.to.to_le_bytes());
        out.extend((self.shares.len() as u32).to_le_bytes());
        pack_bits(self.shares.iter().copied(), 32, out);
        for s in &self.salts {
            out.extend(s);
        }
        for p in &self.paths {
            out.extend(p.index.to_le_bytes());
            out.push(p.siblings.len() as u8);
            for h in &p.siblings {
                out.extend(h);
            }
        }
    }

    /// Bytes on the wire with shares packed at 20 bits. Equal to the length
    /// of a canonical encoding of a well-formed opening.
    pub fn wire_len(&self) -> usize {
        8 + packed_len(self.shares.len(), Q_BITS)
            + 32 * self.salts.len()
            + self
                .paths
                .iter()
                .map(|p| 5 + 32 * p.siblings.len())
                .sum::<usize>()
    }
}

impl Body {
    pub fn phase(&self) -> Phase {
        match self {
            Body::Commit { .. } => Phase::Commit,
            Body::Deal(_) => Phase::Deal,
            Body::Complain { .. } => Phase::Complain,
            Body::Answer { .. } => Phase::Answer,
            Body::ShareCommit { .. } => Phase::ShareCommit,
            Body::Fingerprint { .. } => Phase::Fingerprint,
            Body::FpComplain { .. } => Phase::FpComplain,
            Body::Reveal { .. } => Phase::Reveal,
        }
    }

    /// Injective encoding of whatever the sender put in the message, valid or
    /// not: every vector carries its length and values are written in full.
    pub fn encode(&self, out: &mut Vec<u8>) {
        let len = |n: usize, out: &mut Vec<u8>| out.extend((n as u32).to_le_bytes());
        let openings = |os: &[Opening], out: &mut Vec<u8>| {
            len(os.len(), out);
            for o in os {
                len(o.salts.len(), out);
                len(o.paths.len(), out);
                o.encode(out);
            }
        };
        out.push(self.phase() as u8);
        match self {
            Body::Commit { root } | Body::ShareCommit { root } => out.extend(root),
            Body::Deal(d) => {
                len(d.slot_roots.len(), out);
                d.slot_roots.iter().for_each(|r| out.extend(r));
                len(d.t.len(), out);
                for t in &d.t {
                    pack_bits(flat(t), 32, out);
                }
                len(d.v.len(), out);
                for v in &d.v {
                    len(v.len(), out);
                    v.iter().for_each(|x| out.extend(x.to_le_bytes()));
                }
                for p in [&d.g, &d.w] {
                    len(p.len(), out);
                    pack_bits(p.iter().flat_map(|f| f.iter().copied()), 32, out);
                }
            }
            Body::Complain { missing, bad } => {
                len(missing.len(), out);
                missing.iter().for_each(|s| out.extend(s.to_le_bytes()));
                openings(bad, out);
            }
            Body::Answer { openings: os } | Body::Reveal { openings: os } => openings(os, out),
            Body::FpComplain { bad } => openings(bad, out),
            Body::Fingerprint { h } => {
                len(h.len(), out);
                for p in h {
                    len(p.len(), out);
                    pack_bits(p.iter().flat_map(|f| f.iter().copied()), 32, out);
                }
            }
        }
    }

    /// Size of the compact wire form of a well-formed message (field elements
    /// at 20 bits, projection entries at 11 bits), without the signature.
    pub fn wire_len(&self) -> usize {
        let fp_len = |n: usize| packed_len(n * FP, Q_BITS);
        let os = |os: &[Opening]| 4 + os.iter().map(Opening::wire_len).sum::<usize>();
        1 + match self {
            Body::Commit { .. } | Body::ShareCommit { .. } => 32,
            Body::Deal(d) => {
                32 * d.slot_roots.len()
                    + d.t.len() * packed_len(KN, Q_BITS)
                    + d.v.iter().map(|v| packed_len(v.len(), 11)).sum::<usize>()
                    + fp_len(d.g.len())
                    + fp_len(d.w.len())
            }
            Body::Complain { missing, bad } => 4 + 2 * missing.len() + os(bad),
            Body::Answer { openings } | Body::Reveal { openings } => os(openings),
            Body::FpComplain { bad } => os(bad),
            Body::Fingerprint { h } => h.iter().map(|p| fp_len(p.len())).sum(),
        }
    }
}

impl Post {
    pub fn digest(setup: &Setup, from: Seat, body: &Body) -> Hash {
        let mut enc = vec![];
        body.encode(&mut enc);
        keccak(&[b"pqtr/tske/v1/post", &setup.id, &from.to_le_bytes(), &enc])
    }

    pub fn sign(setup: &Setup, from: Seat, key: &SigningKey, body: Body) -> Self {
        let sig = key.sign(&Self::digest(setup, from, &body));
        Self { from, body, sig }
    }

    pub fn wire_len(&self) -> usize {
        2 + self.body.wire_len() + SIG_LEN
    }
}

/// Authenticated broadcast with agreement: every validator sees the same
/// posts. One post per sender per phase; unsigned posts are not admitted.
#[derive(Default, Clone)]
pub struct Board {
    posts: [BTreeMap<Seat, Post>; PHASES],
    digests: [BTreeMap<Seat, Hash>; PHASES],
    /// Published after phase 1 closes.
    pub beacon1: Hash,
    /// Published after phase 5 closes.
    pub beacon2: Hash,
}

impl Board {
    pub fn post(&mut self, setup: &Setup, post: Post) -> bool {
        let phase = post.body.phase() as usize;
        if post.from as usize >= setup.n || self.posts[phase].contains_key(&post.from) {
            return false;
        }
        let digest = Post::digest(setup, post.from, &post.body);
        if !setup.roster[post.from as usize].verify(&digest, &post.sig) {
            return false;
        }
        self.digests[phase].insert(post.from, digest);
        self.posts[phase].insert(post.from, post);
        true
    }

    pub fn get(&self, phase: Phase, seat: Seat) -> Option<&Body> {
        self.posts[phase as usize].get(&seat).map(|p| &p.body)
    }

    pub fn phase(&self, phase: Phase) -> impl Iterator<Item = &Post> {
        self.posts[phase as usize].values()
    }

    /// Hash of every post of the phases up to and including `through`.
    pub fn digest(&self, through: Phase) -> Hash {
        let mut acc = vec![];
        for (p, phase) in self.digests[..=through as usize].iter().enumerate() {
            for (seat, d) in phase {
                acc.push(p as u8);
                acc.extend(seat.to_le_bytes());
                acc.extend(d);
            }
        }
        keccak(&[b"pqtr/tske/v1/board", &acc])
    }

    pub fn wire_bytes(&self, phase: Phase) -> u64 {
        self.posts[phase as usize]
            .values()
            .map(|p| p.wire_len() as u64)
            .sum()
    }
}

/// The matrix for slot `index` of this pool.
pub fn slot_matrix(slot: &Slot) -> Matrix {
    expand_a(&slot_rho(slot))
}

pub fn slot_rho(slot: &Slot) -> [u8; 32] {
    keccak(&[b"pqtr/tske/v1/rho", &slot.encode()])
}

pub fn deal_leaf(
    setup: &Setup,
    dealer: Seat,
    slot: usize,
    to: Seat,
    shares: &[u32],
    salt: &[u8; 32],
) -> Hash {
    let mut packed = Vec::with_capacity(packed_len(shares.len(), Q_BITS));
    pack_fq(shares, &mut packed);
    keccak(&[
        b"pqtr/tske/v1/deal-leaf",
        &setup.id,
        &dealer.to_le_bytes(),
        &(slot as u32).to_le_bytes(),
        &to.to_le_bytes(),
        &packed,
        salt,
    ])
}

pub fn commit_root(setup: &Setup, dealer: Seat, slot_roots: &[Hash]) -> Hash {
    keccak(&[
        b"pqtr/tske/v1/deal-root",
        &setup.id,
        &dealer.to_le_bytes(),
        slot_roots.as_flattened(),
    ])
}

pub fn share_leaf(setup: &Setup, slot: usize, seat: Seat, s: &[u32], mu: &Fp) -> Hash {
    let mut packed = Vec::with_capacity(packed_len(KN + FP, Q_BITS));
    pack_fq(s, &mut packed);
    pack_fq(mu, &mut packed);
    keccak(&[
        b"pqtr/tske/v1/share-leaf",
        &setup.id,
        &(slot as u32).to_le_bytes(),
        &seat.to_le_bytes(),
        &packed,
    ])
}

/// The shortness projection R in {0, +1, -1}^(256 x 2048): an entry is zero
/// with probability 1/2. Derived from the dealer's own commitment to the
/// slot, so it does not exist before the shares are fixed.
pub struct Projection {
    nonzero: Vec<u64>,
    sign: Vec<u64>,
}

const WORDS: usize = 2 * KN / 64;

impl Projection {
    pub fn derive(setup: &Setup, dealer: Seat, slot: usize, slot_root: &Hash) -> Self {
        let mut x = Xof::new(&[
            b"pqtr/tske/v1/projection",
            &setup.id,
            &dealer.to_le_bytes(),
            &(slot as u32).to_le_bytes(),
            slot_root,
        ]);
        let words = |x: &mut Xof| {
            (0..ROWS * WORDS)
                .map(|_| u64::from_le_bytes(x.bytes()))
                .collect()
        };
        let nonzero = words(&mut x);
        let sign = words(&mut x);
        Self { nonzero, sign }
    }

    fn row(&self, r: usize, mut f: impl FnMut(usize, bool)) {
        for w in 0..WORDS {
            let mut nz = self.nonzero[r * WORDS + w];
            let sg = self.sign[r * WORDS + w];
            while nz != 0 {
                let bit = nz.trailing_zeros() as usize;
                f(64 * w + bit, sg >> bit & 1 == 1);
                nz &= nz - 1;
            }
        }
    }

    /// R x mod q for x of 2KN reduced entries.
    pub fn apply(&self, x: &[u32]) -> [u32; ROWS] {
        debug_assert_eq!(x.len(), 2 * KN);
        std::array::from_fn(|r| {
            let (mut plus, mut minus) = (0u64, 0u64);
            self.row(r, |col, negative| {
                if negative {
                    minus += x[col] as u64
                } else {
                    plus += x[col] as u64
                }
            });
            from_i64(plus as i64 - minus as i64)
        })
    }

    /// Adds c^T R, for each of the FP functionals, onto `weights` (FP rows of
    /// 2KN entries are addressed through `at`).
    fn add_transpose(&self, c: &[u32], weights: &mut [u32], at: impl Fn(usize, usize) -> usize) {
        for a in 0..FP {
            for r in 0..ROWS {
                let cr = c[a * ROWS + r];
                self.row(r, |col, negative| {
                    let w = &mut weights[at(a, col)];
                    *w = if negative {
                        crate::field::sub(*w, cr)
                    } else {
                        add(*w, cr)
                    };
                });
            }
        }
    }
}

/// What the board implies about one dealer whose phase-2 post passed the
/// public checks: the weights of its two fingerprint functionals.
pub struct DealerPublic {
    pub deal: Deal,
    /// FP rows of `coords` weights: the degree-test functional.
    pub wg: Vec<u32>,
    /// FP rows of `coords` weights: the functional whose value at the secret
    /// is determined by (t, v).
    pub ww: Vec<u32>,
}

/// The fingerprint challenge of one dealer. It depends on every dealer's
/// commitment and the beacon (through `seed1`) and on the dealer's own posted
/// (t, v): none of the checked values can be chosen after it.
pub fn deal_challenge(setup: &Setup, seed1: &Hash, dealer: Seat, deal: &Deal) -> Hash {
    let mut enc = vec![];
    deal.slot_roots.iter().for_each(|r| enc.extend(r));
    for t in &deal.t {
        pack_bits(flat(t), 32, &mut enc);
    }
    for v in &deal.v {
        v.iter().for_each(|x| enc.extend(x.to_le_bytes()));
    }
    keccak(&[
        b"pqtr/tske/v1/deal-challenge",
        &setup.id,
        seed1,
        &dealer.to_le_bytes(),
        &enc,
    ])
}

/// Weights of the two functionals and the public constant term of `w`.
pub fn deal_weights(
    setup: &Setup,
    dealer: Seat,
    challenge: &Hash,
    deal: &Deal,
) -> (Vec<u32>, Vec<u32>, Fp) {
    let slots = setup.slots.len();
    let coords = setup.coords();
    let mut wg = Xof::new(&[b"pqtr/tske/v1/cx", challenge]).fq_vec(FP * coords);
    for a in 0..FP {
        for b in 0..slots {
            for a2 in 0..FP {
                wg[a * coords + b * SLOT_COORDS + OFF_Z + a2] = (a == a2) as u32;
            }
        }
    }
    let ct = Xof::new(&[b"pqtr/tske/v1/ct", challenge]).fq_vec(FP * slots * KN);
    let cv = Xof::new(&[b"pqtr/tske/v1/cv", challenge]).fq_vec(FP * slots * ROWS);
    let mut ww = vec![0u32; FP * coords];
    let mut w0 = [0u32; FP];
    for b in 0..slots {
        let a_hat = slot_matrix(&setup.slots[b]);
        let base = b * SLOT_COORDS;
        for a in 0..FP {
            let c = &ct[(a * slots + b) * KN..(a * slots + b + 1) * KN];
            let crow = |row: usize| -> Poly { std::array::from_fn(|i| c[row * N + i]) };
            for col in 0..crate::params::K {
                let mut u = [0u32; N];
                for row in 0..crate::params::K {
                    let cr = crow(row);
                    for i in 0..N {
                        u[i] = add(u[i], mul(cr[i], a_hat[row][col][i]));
                    }
                }
                ntt_transpose(&mut u);
                ww[a * coords + base + OFF_S + col * N..][..N].copy_from_slice(&u);
                let mut e = crow(col);
                ntt_transpose(&mut e);
                ww[a * coords + base + OFF_E + col * N..][..N].copy_from_slice(&e);
            }
            let cva = &cv[(a * slots + b) * ROWS..(a * slots + b + 1) * ROWS];
            ww[a * coords + base + OFF_Y..][..ROWS].copy_from_slice(cva);
            let mut acc = 0u64;
            for (x, y) in c.iter().zip(flat(&deal.t[b])) {
                acc += *x as u64 * y as u64 % crate::params::Q as u64;
            }
            for (x, y) in cva.iter().zip(&deal.v[b]) {
                acc += mul(*x, from_i64(*y as i64)) as u64;
            }
            w0[a] = add(w0[a], (acc % crate::params::Q as u64) as u32);
        }
        let proj = Projection::derive(setup, dealer, b, &deal.slot_roots[b]);
        let cvb: Vec<u32> = (0..FP)
            .flat_map(|a| cv[(a * slots + b) * ROWS..][..ROWS].iter().copied())
            .collect();
        proj.add_transpose(&cvb, &mut ww, |a, col| a * coords + base + col);
    }
    (wg, ww, w0)
}

impl Deal {
    fn well_formed(&self, setup: &Setup) -> bool {
        let slots = setup.slots.len();
        self.slot_roots.len() == slots
            && self.t.len() == slots
            && self.t.iter().all(|t| t.iter().all(|p| all_reduced(p)))
            && self.v.len() == slots
            && self
                .v
                .iter()
                .all(|v| v.len() == ROWS && v.iter().all(|x| (-1024..1024).contains(x)))
            && self.g.len() == setup.d + 1
            && self.w.len() == setup.d + 1
            && self.g.iter().chain(&self.w).all(|f| all_reduced(f))
    }
}

pub fn opening_shape_ok(setup: &Setup, o: &Opening) -> bool {
    let slots = setup.slots.len();
    setup.is_dealer(o.dealer)
        && (o.to as usize) < setup.n
        && o.shares.len() == setup.coords()
        && all_reduced(&o.shares)
        && o.salts.len() == slots
        && o.paths.len() == slots
}

/// The opening is what the dealer committed to for this receiver.
pub fn opening_committed(setup: &Setup, deal: &Deal, o: &Opening) -> bool {
    (0..setup.slots.len()).all(|b| {
        let leaf = deal_leaf(
            setup,
            o.dealer,
            b,
            o.to,
            &o.shares[b * SLOT_COORDS..(b + 1) * SLOT_COORDS],
            &o.salts[b],
        );
        o.paths[b].index == o.to as u32
            && o.paths[b].verify(&deal.slot_roots[b], setup.n as u32, leaf)
    })
}

pub fn point(setup: &Setup, seat: Seat) -> u32 {
    setup.domain.points[seat as usize]
}

impl DealerPublic {
    /// The receiver's shares lie on the dealer's degree-2f sharing.
    pub fn degree_ok(&self, setup: &Setup, o: &Opening) -> bool {
        fp_dot(&self.wg, &o.shares) == fp_poly_eval(&self.deal.g, point(setup, o.to))
    }

    /// The receiver's shares are shares of the secret behind (t, v).
    pub fn value_ok(&self, setup: &Setup, o: &Opening) -> bool {
        fp_dot(&self.ww, &o.shares) == fp_poly_eval(&self.deal.w, point(setup, o.to))
    }
}

/// One polynomial of degree at most 2f per slot, with reduced coefficients.
pub fn fingerprint_well_formed(setup: &Setup, h: &[Vec<Fp>]) -> bool {
    h.len() == setup.slots.len()
        && h.iter()
            .all(|p| p.len() == setup.d + 1 && p.iter().all(|f| all_reduced(f)))
}

/// <rho, s> + mu for one slot of an opening.
pub fn opening_fingerprint(rho: &[u32], o: &Opening, slot: usize) -> Fp {
    let base = slot * SLOT_COORDS;
    let mu: Fp = std::array::from_fn(|a| o.shares[base + OFF_MU + a]);
    fp_add(
        &fp_dot(rho, &o.shares[base + OFF_S..base + OFF_S + KN]),
        &mu,
    )
}

/// Misbehaviour that the board proves: the signed posts involved are the
/// evidence, and anyone recomputes the verdict from them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Phase-2 post does not match the commitment, is malformed, has a
    /// projection over the bound, or a fingerprint with the wrong constant.
    BadDeal(&'static str),
    /// Committed shares for `to` contradict the dealer's own fingerprints.
    BadShare {
        to: Seat,
    },
    /// Complaint whose opening is not committed or is in fact correct.
    FalseComplaint {
        dealer: Seat,
    },
    /// Answer to a missing-share complaint that is not a correct opening.
    BadAnswer {
        to: Seat,
    },
    /// Release fingerprint contradicted by a committed, on-polynomial share.
    BadFingerprint {
        to: Seat,
    },
    FalseFpComplaint {
        dealer: Seat,
    },
    MalformedFingerprint,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stall {
    /// Fewer than 2f+1 correct openings were revealed for a dealer under
    /// reconstruction. Cannot happen with at most f corrupt validators.
    Rebuild(Seat),
    NoDealer,
}

/// Everything a validator derives from the board. A pure function of
/// (setup, board): the harness computes it once and shares it.
#[derive(Default)]
pub struct Public {
    pub seed1: Hash,
    /// Dealers whose phase-1 and phase-2 posts pass the public checks.
    pub dealers: BTreeMap<Seat, DealerPublic>,
    pub faults: BTreeMap<Seat, Vec<Fault>>,
    /// Dealers excluded for a post that never appeared. The board shows the
    /// absence; it is not transferable evidence.
    pub absent: BTreeSet<Seat>,
    /// Shares opened on the board in answer to a complaint: (dealer, receiver).
    pub overrides: BTreeMap<(Seat, Seat), Opening>,
    pub qualified: Vec<Seat>,
    /// Per slot, the sum of the qualified dealers' t.
    pub t: Vec<PolyVec>,
    pub seed2: Hash,
    /// Per slot, FP rows of KN weights.
    pub rho2: Vec<Vec<u32>>,
    pub share_roots: BTreeMap<Seat, Hash>,
    /// Qualified dealers whose release fingerprint is rebuilt from openings.
    pub rebuild: BTreeSet<Seat>,
    /// Per slot, the fingerprint polynomial of the summed sharing.
    pub psi: Vec<Vec<Fp>>,
}

impl Public {
    fn fault(&mut self, seat: Seat, f: Fault) {
        self.faults.entry(seat).or_default().push(f);
    }

    pub fn after_commit(setup: &Setup, board: &Board) -> Self {
        let seed1 = keccak(&[
            b"pqtr/tske/v1/seed1",
            &setup.id,
            &board.digest(Phase::Commit),
            &board.beacon1,
        ]);
        Self {
            seed1,
            ..Self::default()
        }
    }

    pub fn after_deal(&mut self, setup: &Setup, board: &Board) {
        for &i in &setup.dealers {
            let Some(Body::Commit { root }) = board.get(Phase::Commit, i) else {
                self.absent.insert(i);
                continue;
            };
            let Some(Body::Deal(deal)) = board.get(Phase::Deal, i) else {
                self.absent.insert(i);
                continue;
            };
            if !deal.well_formed(setup) {
                self.fault(i, Fault::BadDeal("malformed"));
                continue;
            }
            if commit_root(setup, i, &deal.slot_roots) != *root {
                self.fault(i, Fault::BadDeal("slot roots differ from the commitment"));
                continue;
            }
            if deal
                .v
                .iter()
                .any(|v| v.iter().map(|&x| (x as i64 * x as i64) as u64).sum::<u64>() > BV2)
            {
                self.fault(i, Fault::BadDeal("projection over the norm bound"));
                continue;
            }
            let challenge = deal_challenge(setup, &self.seed1, i, deal);
            let (wg, ww, w0) = deal_weights(setup, i, &challenge, deal);
            if deal.w[0] != w0 {
                self.fault(
                    i,
                    Fault::BadDeal("fingerprint constant differs from (t, v)"),
                );
                continue;
            }
            self.dealers.insert(
                i,
                DealerPublic {
                    deal: deal.clone(),
                    wg,
                    ww,
                },
            );
        }
    }

    /// The opening is committed by `dealer` and consistent with its
    /// fingerprints.
    fn opening_correct(&self, setup: &Setup, dealer: Seat, to: Seat, o: &Opening) -> bool {
        let Some(dp) = self.dealers.get(&dealer) else {
            return false;
        };
        opening_shape_ok(setup, o)
            && o.dealer == dealer
            && o.to == to
            && opening_committed(setup, &dp.deal, o)
            && dp.degree_ok(setup, o)
            && dp.value_ok(setup, o)
    }

    pub fn after_answer(&mut self, setup: &Setup, board: &Board) {
        let mut out = BTreeSet::new();
        for post in board.phase(Phase::Complain) {
            let j = post.from;
            let Body::Complain { missing, bad } = &post.body else {
                continue;
            };
            let mut seen = BTreeSet::new();
            for o in bad {
                let Some(dp) = self.dealers.get(&o.dealer) else {
                    continue;
                };
                if !seen.insert(o.dealer) {
                    continue;
                }
                let committed = opening_shape_ok(setup, o)
                    && o.to == j
                    && opening_committed(setup, &dp.deal, o);
                if committed && !(dp.degree_ok(setup, o) && dp.value_ok(setup, o)) {
                    self.fault(o.dealer, Fault::BadShare { to: j });
                    out.insert(o.dealer);
                } else {
                    self.fault(j, Fault::FalseComplaint { dealer: o.dealer });
                }
            }
            for &i in missing {
                if !self.dealers.contains_key(&i) || !seen.insert(i) {
                    continue;
                }
                let answer = match board.get(Phase::Answer, i) {
                    Some(Body::Answer { openings }) => openings.iter().find(|o| o.to == j),
                    _ => None,
                };
                match answer {
                    Some(o) if self.opening_correct(setup, i, j, o) => {
                        self.overrides.insert((i, j), o.clone());
                    }
                    Some(_) => {
                        self.fault(i, Fault::BadAnswer { to: j });
                        out.insert(i);
                    }
                    None => {
                        self.absent.insert(i);
                        out.insert(i);
                    }
                }
            }
        }
        self.qualified = self
            .dealers
            .keys()
            .copied()
            .filter(|i| !out.contains(i))
            .collect();
        self.overrides.retain(|(i, _), _| !out.contains(i));
        self.t = (0..setup.slots.len())
            .map(|b| {
                self.qualified
                    .iter()
                    .fold([[0; N]; crate::params::K], |acc, i| {
                        vec_add(&acc, &self.dealers[i].deal.t[b])
                    })
            })
            .collect();
    }

    pub fn after_share_commit(&mut self, setup: &Setup, board: &Board) {
        for post in board.phase(Phase::ShareCommit) {
            if let Body::ShareCommit { root } = &post.body {
                self.share_roots.insert(post.from, *root);
            }
        }
        self.seed2 = keccak(&[
            b"pqtr/tske/v1/seed2",
            &setup.id,
            &self.seed1,
            &board.digest(Phase::ShareCommit),
            &board.beacon2,
        ]);
        self.rho2 = (0..setup.slots.len())
            .map(|b| {
                Xof::new(&[b"pqtr/tske/v1/rho2", &self.seed2, &(b as u32).to_le_bytes()])
                    .fq_vec(FP * KN)
            })
            .collect();
    }

    fn fingerprint_of<'a>(
        &self,
        setup: &Setup,
        board: &'a Board,
        dealer: Seat,
    ) -> Option<&'a Vec<Vec<Fp>>> {
        match board.get(Phase::Fingerprint, dealer) {
            Some(Body::Fingerprint { h }) if fingerprint_well_formed(setup, h) => Some(h),
            _ => None,
        }
    }

    /// The opening is committed and on the dealer's sharing, and some slot's
    /// fingerprint polynomial disagrees with it.
    fn contradicts(
        &self,
        setup: &Setup,
        h: &[Vec<Fp>],
        dealer: Seat,
        to: Seat,
        o: &Opening,
    ) -> bool {
        let dp = &self.dealers[&dealer];
        opening_shape_ok(setup, o)
            && o.dealer == dealer
            && o.to == to
            && opening_committed(setup, &dp.deal, o)
            && dp.degree_ok(setup, o)
            && (0..setup.slots.len()).any(|b| {
                fp_poly_eval(&h[b], point(setup, to)) != opening_fingerprint(&self.rho2[b], o, b)
            })
    }

    pub fn after_fp_complain(&mut self, setup: &Setup, board: &Board) {
        for i in self.qualified.clone() {
            match board.get(Phase::Fingerprint, i) {
                None => {
                    self.rebuild.insert(i);
                }
                Some(_) if self.fingerprint_of(setup, board, i).is_none() => {
                    self.fault(i, Fault::MalformedFingerprint);
                    self.rebuild.insert(i);
                }
                Some(_) => {}
            }
        }
        for post in board.phase(Phase::FpComplain) {
            let j = post.from;
            let Body::FpComplain { bad } = &post.body else {
                continue;
            };
            let mut seen = BTreeSet::new();
            for o in bad {
                if !self.qualified.contains(&o.dealer) || !seen.insert(o.dealer) {
                    continue;
                }
                let Some(h) = self.fingerprint_of(setup, board, o.dealer) else {
                    continue;
                };
                if self.contradicts(setup, h, o.dealer, j, o) {
                    self.fault(o.dealer, Fault::BadFingerprint { to: j });
                    self.rebuild.insert(o.dealer);
                } else {
                    self.fault(j, Fault::FalseFpComplaint { dealer: o.dealer });
                }
            }
        }
    }

    pub fn after_reveal(&mut self, setup: &Setup, board: &Board) -> Result<(), Stall> {
        if self.qualified.is_empty() {
            return Err(Stall::NoDealer);
        }
        let slots = setup.slots.len();
        let mut psi = vec![vec![[0u32; FP]; setup.d + 1]; slots];
        for &i in &self.qualified {
            if !self.rebuild.contains(&i) {
                let h = self
                    .fingerprint_of(setup, board, i)
                    .expect("checked in after_fp_complain");
                for b in 0..slots {
                    fp_poly_add(&mut psi[b], &h[b]);
                }
                continue;
            }
            // Openings that are committed and on the sharing all lie on one
            // polynomial of degree 2f; any 2f+1 of them give the fingerprint.
            let dp = &self.dealers[&i];
            let mut found: BTreeMap<Seat, &Opening> = BTreeMap::new();
            let revealed = board.phase(Phase::Reveal).filter_map(|p| match &p.body {
                Body::Reveal { openings } => Some((p.from, openings)),
                _ => None,
            });
            for (from, openings) in revealed {
                for o in openings.iter().filter(|o| o.dealer == i && o.to == from) {
                    if opening_shape_ok(setup, o)
                        && opening_committed(setup, &dp.deal, o)
                        && dp.degree_ok(setup, o)
                    {
                        found.entry(from).or_insert(o);
                    }
                }
            }
            for ((_, j), o) in self.overrides.range((i, 0)..=(i, Seat::MAX)) {
                found.entry(*j).or_insert(o);
            }
            if found.len() < setup.d + 1 {
                return Err(Stall::Rebuild(i));
            }
            let chosen: Vec<(&Seat, &&Opening)> = found.iter().take(setup.d + 1).collect();
            let xs: Vec<u32> = chosen.iter().map(|(j, _)| point(setup, **j)).collect();
            for b in 0..slots {
                let ys: Vec<Fp> = chosen
                    .iter()
                    .map(|(_, o)| opening_fingerprint(&self.rho2[b], o, b))
                    .collect();
                fp_poly_add(&mut psi[b], &fp_interpolate(&xs, &ys));
            }
        }
        self.psi = psi;
        Ok(())
    }

    /// Seats the board proves misbehaved.
    pub fn blamed(&self) -> BTreeSet<Seat> {
        self.faults.keys().copied().collect()
    }
}

/// Merkle tree over one validator's leaves, one per slot.
pub fn share_tree(leaves: Vec<Hash>) -> Tree {
    Tree::new(leaves).expect("a pool has at least one slot")
}

pub fn centered(vals: &[u32]) -> Vec<i32> {
    vals.iter().map(|&v| center(v)).collect()
}

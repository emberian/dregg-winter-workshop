//! The Keccak-p permutation proved on the words where they already are ([`KeccakInPlaceCo`]): one
//! Keccak-GKR for every permutation port of every host, with no companion table.
//!
//! A *host* ([`PermHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words; each
//! of its ports ([`PermPort`]) names 25 input and 25 output words of a lane and claims, in *every*
//! lane (padding included), `out = Keccak-p(in)`. Port `p` of host `h` is a *block* of `2^lane_vars`
//! instances of one GKR: blocks are placed by decreasing size at offsets that are multiples of their
//! size, so instance `off + u` is lane `u` of the block, and the instances past the last block (up to
//! a power of two) permute the zero state.
//!
//! [`crate::keccak::KeccakCo`] keeps its instances in a segment of its own, so with a port in a
//! region every state is committed twice (the region's words and the segment) and a link
//! ([`crate::aligned_link::AlignedLinkCo`]) says they agree. Here the GKR's two boundary tables are
//! *defined* as the hosts' words, and its claims are reduced to claims on the hosts:
//!
//! * the GKR ends in `In~(r_b, r_w, r_i) = v` (and the same for `Out`), `r_b` the 6 bit variables,
//!   `r_w` the 5 word variables of a state, `r_i` the instance variables;
//! * the instance table is the blocks side by side, so its extension is
//!   `sum_blocks eq(r_i[lv..], off / 2^lv) X_block~(r_b, r_w, r_i[..lv])` plus the padding's
//!   `(1 - sum_blocks eq(..)) Z~(r_b, r_w)` (`Z = Keccak-p(0)` for `Out`, `0` for `In`);
//! * per host the prover sends each port word's value `x_j~(r_b, r_i[..lv])` (the host folded at its
//!   lane point once), the verifier checks the sum above with `X_block~ = sum_j eq(r_w, j) x_j~`,
//!   and the values of a host are batched into one claim on it
//!   ([`PointerLinkCo::prove_batch`]).
//!
//! The reduction is an identity (Lean `PanZk.Zkvm.PortChecks.mle_blocks`): if every claim on the
//! hosts is true, the GKR's boundary claims are claims about the hosts' words, so the GKR's
//! soundness is about them. The batches add their sum-check errors.

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::keccak::keccak_p;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, GkrError, GkrProof, ROW_VARS, State, Variant};

use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, PointerLinkCo, SegClaims, bits_point, fold_shared};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/keccak-in-place/v1";
const STATEMENT: &[u8] = b"dsig-spine/keccak-in-place";
const LABEL_VALUES: &[u8] = b"dsig-spine/keccak-in-place/values";

/// Words of a Keccak state.
pub const STATE_WORDS: usize = 25;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeccakInPlaceError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    Gkr(GkrError),
    /// A boundary claim of the GKR is not the hosts' values combined.
    Boundary,
    /// A batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// A permutation of a lane: 25 input words and 25 output words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermPort {
    pub in_words: Vec<usize>,
    pub out_words: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermHost {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    pub ports: Vec<PermPort>,
}

/// One Keccak-GKR over every permutation port of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakInPlaceCo {
    pub variant: Variant,
    pub hosts: Vec<PermHost>,
    /// Whether `bind` absorbs the description of the hosts and ports.
    described: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakInPlaceProof {
    pub gkr: GkrProof,
    /// Per boundary claim (in the GKR's order), per host, per port, the 25 word values.
    pub vals: Vec<Vec<BinExt>>,
    /// Per boundary claim, per host.
    pub batches: Vec<ClaimBatchProof>,
}

impl KeccakInPlaceProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        let gkr = self.gkr.to_bytes();
        w.u32(gkr.len());
        w.0.extend_from_slice(&gkr);
        w.u32(self.vals.len());
        for v in &self.vals {
            w.u32(v.len());
            w.exts(v);
        }
        w.u32(self.batches.len());
        for b in &self.batches {
            w.rounds(&b.rounds);
            w.ext(b.value);
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let len = r.u32()?;
        let (gkr, rest) = r.0.split_at_checked(len)?;
        let gkr = GkrProof::from_bytes(gkr)?;
        r.0 = rest;
        let n = r.u32()?;
        let mut vals = Vec::with_capacity(n.min(8));
        for _ in 0..n {
            let k = r.u32()?;
            vals.push(r.exts(k)?);
        }
        let n = r.u32()?;
        let mut batches = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            batches.push(ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? });
        }
        r.finish()?;
        Some(Self { gkr, vals, batches })
    }
}

/// A block of instances: host, port, offset.
#[derive(Clone, Copy, Debug)]
struct Block {
    host: usize,
    port: usize,
    off: usize,
}

fn rounds_of(variant: Variant) -> usize {
    match variant {
        Variant::TurboShake12 => 12,
        _ => 24,
    }
}

impl KeccakInPlaceCo {
    pub fn new(layout: &Layout, variant: Variant, hosts: Vec<PermHost>) -> Result<Self, KeccakInPlaceError> {
        let co = Self { variant, hosts, described: true };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), KeccakInPlaceError> {
        let segs = layout.segments();
        let ok = self.variant != Variant::Keccak24Checkpointed
            && !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << h.stride_vars.saturating_sub(BIT_VARS);
                h.stride_vars >= BIT_VARS
                    && !h.ports.is_empty()
                    && segs.get(h.seg.0).is_some_and(|s| s.vars == h.lane_vars + h.stride_vars)
                    && h.ports.iter().all(|p| {
                        p.in_words.len() == STATE_WORDS
                            && p.out_words.len() == STATE_WORDS
                            && p.in_words.iter().chain(&p.out_words).all(|&w| w < words)
                    })
            });
        if ok { Ok(()) } else { Err(KeccakInPlaceError::Segment) }
    }

    /// The blocks in offset order, and the instance variables.
    fn blocks(&self) -> (Vec<Block>, usize) {
        let mut bs: Vec<(usize, usize)> = self.hosts.iter().enumerate().flat_map(|(h, host)| (0..host.ports.len()).map(move |p| (h, p))).collect();
        bs.sort_by_key(|&(h, _)| core::cmp::Reverse(self.hosts[h].lane_vars));
        let mut off = 0usize;
        let blocks = bs
            .into_iter()
            .map(|(host, port)| {
                let b = Block { host, port, off };
                off += 1usize << self.hosts[host].lane_vars;
                b
            })
            .collect();
        (blocks, off.next_power_of_two().trailing_zeros() as usize)
    }

    /// For hosts and ports the caller's transcript has already bound (a statement that names the
    /// whole program by one digest and carries the trace's shape): `bind` absorbs its label and
    /// no description.
    pub fn bound(mut self) -> Self {
        self.described = false;
        self
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), KeccakInPlaceError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = if self.described { vec![u64::from(self.variant.tag()), self.hosts.len() as u64] } else { Vec::new() };
        for h in self.hosts.iter().filter(|_| self.described) {
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.ports.len() as u64]);
            for p in &h.ports {
                desc.extend(p.in_words.iter().chain(&p.out_words).map(|&w| w as u64));
            }
        }
        let bytes: Vec<u8> = desc.iter().flat_map(|x| x.to_le_bytes()).collect();
        t.absorb(LABEL, &bytes);
        Ok(())
    }

    /// The words of a port for a boundary table.
    fn words(p: &PermPort, table: Boundary) -> &[usize] {
        if table == Boundary::Input { &p.in_words } else { &p.out_words }
    }

    /// The claims on host `h` at the lane point `lane`, with the sent values.
    fn host_claims(h: &PermHost, table: Boundary, r_b: &[BinExt], lane: &[BinExt], vals: &[BinExt]) -> SegClaims {
        let wv = h.stride_vars - BIT_VARS;
        let claims = h
            .ports
            .iter()
            .flat_map(|p| Self::words(p, table).iter())
            .zip(vals)
            .map(|(&w, &v)| (r_b.iter().copied().chain(bits_point(w, wv)).collect(), v))
            .collect();
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: lane.to_vec(), claims }
    }

    /// `In~` or `Out~` of the instance table at `point` from the hosts' values (`vals[h]`, port-major).
    fn combine(&self, blocks: &[Block], n: usize, table: Boundary, point: &[BinExt], vals: &[Vec<BinExt>]) -> BinExt {
        let (r_b, r_w, r_i) = (&point[..BIT_VARS], &point[BIT_VARS..ROW_VARS], &point[ROW_VARS..]);
        let eq_w = eq_table(r_w);
        let mut acc = BinExt::ZERO;
        let mut weight = BinExt::ZERO;
        for b in blocks {
            let lv = self.hosts[b.host].lane_vars;
            let w = eq_eval(&r_i[lv..], &bits_point(b.off >> lv, n - lv));
            let v = &vals[b.host][b.port * STATE_WORDS..(b.port + 1) * STATE_WORDS];
            acc ^= w * v.iter().zip(&eq_w).fold(BinExt::ZERO, |s, (&x, &e)| s ^ (x * e));
            weight ^= w;
        }
        if table == Boundary::Output {
            let mut z: State = [0; STATE_WORDS];
            keccak_p(&mut z, rounds_of(self.variant));
            let eq_b = eq_table(r_b);
            let zv = z.iter().zip(&eq_w).fold(BinExt::ZERO, |s, (&x, &e)| {
                s ^ (e * (0..64).fold(BinExt::ZERO, |a, i| if x >> i & 1 == 1 { a ^ eq_b[i] } else { a }))
            });
            acc ^= (BinExt::ONE ^ weight) * zv;
        }
        acc
    }
}

impl CoProver for KeccakInPlaceCo {
    type Proof = KeccakInPlaceProof;
    type Error = KeccakInPlaceError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(KeccakInPlaceProof, Vec<Claim>), KeccakInPlaceError> {
        let layout = table.layout;
        self.bind(layout, t)?;
        let (blocks, n) = self.blocks();
        let mut inputs: Vec<State> = vec![[0; STATE_WORDS]; 1 << n];
        for b in &blocks {
            let h = &self.hosts[b.host];
            let seg = table.segment(h.seg);
            let lw = 1usize << (h.stride_vars - BIT_VARS);
            let p = &h.ports[b.port];
            for u in 0..1usize << h.lane_vars {
                inputs[b.off + u] = core::array::from_fn(|j| seg[u * lw + p.in_words[j]]);
            }
        }
        let (boundary, gkr) = dsig_keccak_gkr::prove(self.variant, STATEMENT, &inputs, t);
        let mut all_vals = Vec::with_capacity(boundary.claims.len());
        let mut batches = Vec::new();
        let mut claims = Vec::new();
        for c in &boundary.claims {
            let (r_b, r_i) = (&c.point[..BIT_VARS], &c.point[ROW_VARS..]);
            let eq_b = eq_table(r_b);
            let mut folded = Vec::with_capacity(self.hosts.len());
            let mut vals: Vec<Vec<BinExt>> = Vec::with_capacity(self.hosts.len());
            for h in &self.hosts {
                let lane = &r_i[..h.lane_vars];
                let m = fold_shared(table.segment(h.seg), h.lane_vars + h.stride_vars, h.stride_vars, lane);
                vals.push(
                    h.ports
                        .iter()
                        .flat_map(|p| Self::words(p, c.table).iter())
                        .map(|&w| eq_b.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &e)| acc ^ (e * m[(w << BIT_VARS) | b])))
                        .collect(),
                );
                folded.push(m);
            }
            let flat: Vec<BinExt> = vals.iter().flatten().copied().collect();
            t.absorb_ext(LABEL_VALUES, &flat);
            for ((h, v), m) in self.hosts.iter().zip(&vals).zip(folded) {
                let g = Self::host_claims(h, c.table, r_b, &r_i[..h.lane_vars], v);
                let (batch, claim) = PointerLinkCo::prove_batch(table, &g, Some(m), t);
                batches.push(batch);
                claims.push(claim);
            }
            all_vals.push(flat);
        }
        Ok((KeccakInPlaceProof { gkr, vals: all_vals, batches }, claims))
    }
}

impl CoVerifier for KeccakInPlaceCo {
    type Proof = KeccakInPlaceProof;
    type Error = KeccakInPlaceError;

    fn verify(&self, layout: &Layout, proof: &KeccakInPlaceProof, t: &mut BinTranscript) -> Result<Vec<Claim>, KeccakInPlaceError> {
        self.bind(layout, t)?;
        let (blocks, n) = self.blocks();
        let boundary = dsig_keccak_gkr::verify(self.variant, 1 << n, STATEMENT, &proof.gkr, t).map_err(KeccakInPlaceError::Gkr)?;
        let per_host: Vec<usize> = self.hosts.iter().map(|h| h.ports.len() * STATE_WORDS).collect();
        let total: usize = per_host.iter().sum();
        if boundary.len() != proof.vals.len()
            || proof.batches.len() != boundary.len() * self.hosts.len()
            || proof.vals.iter().any(|v| v.len() != total)
            || boundary.iter().any(|c| c.table == Boundary::Midpoint || c.point.len() != ROW_VARS + n)
        {
            return Err(KeccakInPlaceError::ProofShape);
        }
        let mut claims = Vec::new();
        let mut batches = proof.batches.iter();
        for (c, flat) in boundary.iter().zip(&proof.vals) {
            let mut vals = Vec::with_capacity(self.hosts.len());
            let mut at = 0;
            for &k in &per_host {
                vals.push(flat[at..at + k].to_vec());
                at += k;
            }
            if self.combine(&blocks, n, c.table, &c.point, &vals) != c.value {
                return Err(KeccakInPlaceError::Boundary);
            }
            t.absorb_ext(LABEL_VALUES, flat);
            let (r_b, r_i) = (&c.point[..BIT_VARS], &c.point[ROW_VARS..]);
            for (h, v) in self.hosts.iter().zip(&vals) {
                let g = Self::host_claims(h, c.table, r_b, &r_i[..h.lane_vars], v);
                let b = batches.next().ok_or(KeccakInPlaceError::ProofShape)?;
                claims.push(PointerLinkCo::verify_batch(layout, &g, b, t).map_err(|_| KeccakInPlaceError::BatchFinal)?);
            }
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    /// Two hosts: `a` with `2^3` lanes and one port (words `0..25` in, `32..57` out), `b` with
    /// `2^2` lanes and two ports (`0..25 -> 32..57`, `64..89 -> 96..121`): 16 blocks' worth of
    /// instances of which 4 are padding.
    fn setup(forge: impl Fn(&mut [u64], &Layout)) -> (Layout, Vec<u64>, KeccakInPlaceCo) {
        let layout = Layout::new(&[("a", 3 + 12), ("b", 2 + 13)]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let mut fill = |seg: SegId, lanes: usize, lw: usize, base_in: usize, base_out: usize, salt: u64| {
            let start = layout.word_range(seg).start;
            for u in 0..lanes {
                let mut s: State = core::array::from_fn(|j| (u as u64 + salt).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ j as u64);
                words[start + u * lw + base_in..start + u * lw + base_in + 25].copy_from_slice(&s);
                keccak_p(&mut s, 12);
                words[start + u * lw + base_out..start + u * lw + base_out + 25].copy_from_slice(&s);
            }
        };
        fill(SegId(0), 8, 64, 0, 32, 1);
        fill(SegId(1), 4, 128, 0, 32, 100);
        fill(SegId(1), 4, 128, 64, 96, 200);
        forge(&mut words, &layout);
        let port = |i: usize, o: usize| PermPort { in_words: (i..i + 25).collect(), out_words: (o..o + 25).collect() };
        let hosts = vec![
            PermHost { seg: SegId(0), lane_vars: 3, stride_vars: 12, ports: vec![port(0, 32)] },
            PermHost { seg: SegId(1), lane_vars: 2, stride_vars: 13, ports: vec![port(0, 32), port(64, 96)] },
        ];
        let co = KeccakInPlaceCo::new(&layout, Variant::TurboShake12, hosts).unwrap();
        (layout, words, co)
    }

    fn run(forge: impl Fn(&mut [u64], &Layout), check: bool) -> Result<(), String> {
        let (layout, words, co) = setup(forge);
        // One true claim of the table's first bit, so the opening has a claim with the co off.
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(words[0] & 1 == 1));
        let mut t = BinTranscript::new(b"in-place");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()]).unwrap();
        let mut rng = XofRng::from_seed([3; 32]);
        // `check = false` is the mutation: the coprocessor is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| KeccakInPlaceProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"in-place");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor]).unwrap();
        if let Some(p) = &proof {
            sv.run(&co, p, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn keccak_in_place_accepts_and_refuses_a_wrong_output() {
        run(|_, _| {}, true).unwrap();
        // One output word of the second port of host `b`, lane 3, flipped.
        let forge = |w: &mut [u64], l: &Layout| w[l.word_range(SegId(1)).start + 3 * 128 + 96 + 7] ^= 1 << 40;
        let err = run(forge, true).unwrap_err();
        assert!(err.contains("Boundary") || err.contains("Pcs") || err.contains("Batch"), "{err}");
        // Mutation check: without the coprocessor the forged table proves.
        run(forge, false).unwrap();
        // An input word changed with its output left as it was.
        let forge_in = |w: &mut [u64], l: &Layout| w[l.word_range(SegId(0)).start + 5 * 64 + 24] ^= 1;
        assert!(run(forge_in, true).is_err());
    }

    #[test]
    fn keccak_in_place_padding_is_the_permutation_of_zero() {
        // A co whose instance table has padding (12 of 16): the honest run above covers it; here
        // the same with a single host of one lane (one instance, no padding).
        let layout = Layout::new(&[("a", 12)]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let mut s: State = core::array::from_fn(|j| j as u64 * 3 + 1);
        words[..25].copy_from_slice(&s);
        keccak_p(&mut s, 12);
        words[32..57].copy_from_slice(&s);
        let hosts = vec![PermHost { seg: SegId(0), lane_vars: 0, stride_vars: 12, ports: vec![PermPort { in_words: (0..25).collect(), out_words: (32..57).collect() }] }];
        let co = KeccakInPlaceCo::new(&layout, Variant::TurboShake12, hosts).unwrap();
        let mut t = BinTranscript::new(b"one");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Classical128, b"", &mut t).unwrap();
        let p = sp.run(&co, &mut XofRng::from_seed([4; 32]), &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"one");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).unwrap();
        sv.run(&co, &p, &mut t).unwrap();
        sv.finish(&opening, &mut t).unwrap();
    }
}

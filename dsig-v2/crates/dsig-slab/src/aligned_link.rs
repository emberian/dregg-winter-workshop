//! Aligned link ([`AlignedLinkCo`]): a port of lane `u` equals entry `u` of a companion table,
//! with nothing committed beside the table and no sum-check over the rows.
//!
//! A *host* ([`AlignedHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words.
//! Each of its ports ([`AlignedPort`]) names `C` value words of a lane and a companion
//! [`TargetPart`] of exactly `2^lane_vars` entries with `C` columns; the port claims, for *every*
//! lane `u`, that its words are the columns of entry `u`. There is no enable: the companion holds
//! an entry for every lane, the disabled and padding lanes included (for the semantic zkVM's
//! Keccak port, the permutation of whatever those lanes hold). This is a public linear relation
//! between two committed tables (the idea of [`crate::wiring::Wiring`]), with a verifier that does
//! not grow with the lanes.
//!
//! Protocol, after the commitment. A row point `rho` per host and `tau_b` (6 bit variables). For
//! every port and column the prover sends `v = x_tau~(rho)`, the column's compressed word at
//! `rho`; it is two evaluation claims, one on the host at `(tau_b, word, rho)` and one on the
//! companion at `(tau_b, column, rho)`. The host's claims share the lane point and are batched
//! into one claim, and each companion's likewise ([`PointerLinkCo::prove_batch`]).
//!
//! If every claim is true, every lane's words are its entry's, up to `(6 + lane_vars) / |E|`
//! for the evaluation point (the difference of one column is a nonzero multilinear in the bit and
//! lane variables) and the batches' sum-check errors (Lean `PanZk.Zkvm.PortChecks`).

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::poly::eq_table;
use dsig_field::rng::XofRng;

use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{
    BIT_VARS, ClaimBatchProof, PointerLinkCo, SegClaims, TargetPart, bits_point, fold_shared, part_lanes,
};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/aligned-link/v1";
const LABEL_VALUES: &[u8] = b"dsig-spine/aligned-link/values";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlignedLinkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// A batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// One port: value words of a lane, and the companion whose entry `u` they equal in lane `u`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignedPort {
    pub val_words: Vec<usize>,
    /// `entry_vars` equal to the host's `lane_vars`, one column per value word.
    pub target: TargetPart,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignedHost {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    pub ports: Vec<AlignedPort>,
}

/// Aligned links of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignedLinkCo<E: ChallengeField = BinExt> {
    pub hosts: Vec<AlignedHost>,
    /// Whether `bind` absorbs the description of the hosts and ports.
    described: bool,
    field: core::marker::PhantomData<E>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignedHostProof<E: ChallengeField = BinExt> {
    /// Per port and column (port-major): the compressed word at `rho`.
    pub vals: Vec<E>,
    pub host_batch: ClaimBatchProof<E>,
    /// One per port.
    pub target_batches: Vec<ClaimBatchProof<E>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignedLinkProof<E: ChallengeField = BinExt> {
    pub hosts: Vec<AlignedHostProof<E>>,
}

fn batch_byte_len<E: ChallengeField>(b: &ClaimBatchProof<E>) -> usize {
    let rounds_elems: usize = b.rounds.iter().map(Vec::len).sum();
    2 * COUNT_BYTES + (rounds_elems + 1) * E::BYTES
}

fn write_batch<E: ChallengeField>(w: &mut Writer, b: &ClaimBatchProof<E>) {
    w.rounds(&b.rounds);
    w.ext(b.value);
}

fn read_batch<E: ChallengeField>(r: &mut Reader<'_>) -> Option<ClaimBatchProof<E>> {
    Some(ClaimBatchProof { rounds: r.field_rounds()?, value: r.field()? })
}

fn target_part_fits(target: &TargetPart, layout: &Layout) -> bool {
    let (s, w) = (target.slot_vars, target.entry_vars);
    let Some(sw) = s.checked_add(w) else {
        return false;
    };
    if s < BIT_VARS || w > 32 || target.columns.is_empty() {
        return false;
    }
    let Some(seg) = layout.segments().get(target.seg.0) else {
        return false;
    };
    if seg.vars < sw || seg.vars >= usize::BITS as usize {
        return false;
    }
    let seg_bits = 1usize << seg.vars;
    let slot_bits = 1usize << s;
    let entry_mask = (1usize << w) - 1;
    target.columns.iter().all(|&base| {
        base.is_multiple_of(64)
            && base < seg_bits
            && (base & (slot_bits - 1)).checked_add(64).is_some_and(|end| end <= slot_bits)
            && ((base >> s) & entry_mask) == 0
    })
}

fn describe_single_record_target(target: &TargetPart, desc: &mut Vec<u64>) {
    desc.extend([
        0,
        1,
        target.columns.len() as u64,
        target.seg.0 as u64,
        target.entry_vars as u64,
        target.slot_vars as u64,
    ]);
    desc.extend(target.columns.iter().map(|&c| c as u64));
}

impl<E: ChallengeField> AlignedLinkProof<E> {
    pub fn byte_len(&self) -> usize {
        let mut bytes = COUNT_BYTES;
        for h in &self.hosts {
            bytes += COUNT_BYTES
                + h.vals.len() * E::BYTES
                + batch_byte_len(&h.host_batch)
                + COUNT_BYTES;
            for b in &h.target_batches {
                bytes += batch_byte_len(b);
            }
        }
        bytes
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.count(self.hosts.len());
        for h in &self.hosts {
            w.count(h.vals.len());
            w.exts(&h.vals);
            write_batch(&mut w, &h.host_batch);
            w.count(h.target_batches.len());
            for b in &h.target_batches {
                write_batch(&mut w, b);
            }
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`AlignedLinkProof::from_bytes`] is its form at
    /// `GF(2^320)`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let k = r.count()?;
            let vals = r.fields(k)?;
            let host_batch = read_batch(&mut r)?;
            let nb = r.count()?;
            let mut target_batches = Vec::with_capacity(nb.min(64));
            for _ in 0..nb {
                target_batches.push(read_batch(&mut r)?);
            }
            hosts.push(AlignedHostProof { vals, host_batch, target_batches });
        }
        r.finish()?;
        Some(Self { hosts })
    }
}

impl AlignedLinkProof {
    /// [`AlignedLinkProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

impl AlignedLinkCo {
    pub fn new(layout: &Layout, hosts: Vec<AlignedHost>) -> Result<Self, AlignedLinkError> {
        let co = Self { hosts, described: true, field: core::marker::PhantomData };
        co.check(layout)?;
        Ok(co)
    }
}

impl<E: ChallengeField> AlignedLinkCo<E> {
    /// This link over the challenge field `F`: the same hosts and ports.
    pub fn over<F: ChallengeField>(self) -> AlignedLinkCo<F> {
        AlignedLinkCo { hosts: self.hosts, described: self.described, field: core::marker::PhantomData }
    }

    fn check(&self, layout: &Layout) -> Result<(), AlignedLinkError> {
        let segs = layout.segments();
        let ok = !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                if h.stride_vars < BIT_VARS || h.lane_vars > 32 || h.ports.is_empty() {
                    return false;
                }
                let word_vars = h.stride_vars - BIT_VARS;
                let Some(total_vars) = h.lane_vars.checked_add(h.stride_vars) else {
                    return false;
                };
                if total_vars >= usize::BITS as usize || word_vars >= usize::BITS as usize {
                    return false;
                }
                let words = 1usize << word_vars;
                segs.get(h.seg.0).is_some_and(|s| s.vars == total_vars)
                    && h.ports.iter().all(|p| {
                        !p.val_words.is_empty()
                            && p.val_words.iter().all(|&w| w < words)
                            && p.target.entry_vars == h.lane_vars
                            && p.target.columns.len() == p.val_words.len()
                            && p.target.seg != h.seg
                            && target_part_fits(&p.target, layout)
                    })
            });
        if ok { Ok(()) } else { Err(AlignedLinkError::Segment) }
    }

    /// For hosts and ports the caller's transcript has already bound (a statement that names the
    /// whole program by one digest and carries the trace's shape): `bind` absorbs its label and
    /// no description.
    pub fn bound(mut self) -> Self {
        self.described = false;
        self
    }

    /// The shape a transparent verifier of this link reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentHash.parseAligned` takes; `None` for a link whose `bind` absorbs its
    /// description (not [`Self::bound`]). A segment is `vars sel`, with `sel = offset >> vars` the
    /// bits [`Layout::lift`] appends; a port's target has `entry_vars = lane_vars`:
    ///
    /// ```text
    /// bit_vars hosts
    ///   per host: seg lane_vars stride_vars ports
    ///     per port: columns val_word.. target_seg slot_vars column..
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.described {
            return None;
        }
        let seg = |id: SegId| {
            let s = &layout.segments()[id.0];
            [s.vars as u64, (s.offset >> s.vars) as u64]
        };
        let mut out = vec![layout.bit_vars() as u64, self.hosts.len() as u64];
        for h in &self.hosts {
            out.extend(seg(h.seg));
            out.extend([h.lane_vars as u64, h.stride_vars as u64, h.ports.len() as u64]);
            for p in &h.ports {
                out.push(p.val_words.len() as u64);
                out.extend(p.val_words.iter().map(|&w| w as u64));
                out.extend(seg(p.target.seg));
                out.push(p.target.slot_vars as u64);
                out.extend(p.target.columns.iter().map(|&c| c as u64));
            }
        }
        Some(out)
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<E>, Vec<Vec<E>>), AlignedLinkError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = if self.described { vec![self.hosts.len() as u64] } else { Vec::new() };
        for h in self.hosts.iter().filter(|_| self.described) {
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.ports.len() as u64]);
            for p in &h.ports {
                desc.push(p.val_words.len() as u64);
                desc.extend(p.val_words.iter().map(|&w| w as u64));
                describe_single_record_target(&p.target, &mut desc);
            }
        }
        t.absorb_words(LABEL, &desc);
        let tau_b = t.draw_fields(BIT_VARS);
        let rho = self.hosts.iter().map(|h| t.draw_fields(h.lane_vars)).collect();
        Ok((tau_b, rho))
    }

    /// The claims on the host and on each companion, all with the sent values.
    fn seg_claims<V: Val<E>>(layout: &Layout, h: &AlignedHost, tau_b: &[E], rho: &[E], vals: &[V]) -> (SegClaims<V, Vec<E>, E>, Vec<SegClaims<V, Vec<E>, E>>) {
        let wv = h.stride_vars - BIT_VARS;
        let mut host = Vec::new();
        let mut targets = Vec::with_capacity(h.ports.len());
        let mut i = 0;
        for p in &h.ports {
            let vars = layout.segment(p.target.seg).vars;
            let mut tc = Vec::with_capacity(p.val_words.len());
            for (c, &w) in p.val_words.iter().enumerate() {
                host.push((tau_b.iter().copied().chain(bits_point(w, wv)).collect(), vals[i].clone()));
                tc.push((p.target.column_point(vars, c, tau_b, &[]), vals[i].clone()));
                i += 1;
            }
            targets.push(SegClaims { seg: p.target.seg, vars, lo: p.target.slot_vars, shared: rho.to_vec(), claims: tc });
        }
        (SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims: host }, targets)
    }
}

impl<E: ChallengeField> CoProver<E> for AlignedLinkCo<E> {
    type Proof = AlignedLinkProof<E>;
    type Error = AlignedLinkError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(AlignedLinkProof<E>, Vec<Claim<E>>), AlignedLinkError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for AlignedLinkCo<E> {
    type Proof = AlignedLinkProof<E>;
    type Error = AlignedLinkError;

    fn verify(&self, layout: &Layout, proof: &AlignedLinkProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, AlignedLinkError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

impl<E: ChallengeField> Coprocessor<E> for AlignedLinkCo<E> {
    type Proof = AlignedLinkProof<E>;
    type Error = AlignedLinkError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let batch = |free_vars: usize| 2 * free_vars + 1;
        let mut sends = 0usize;
        for h in &self.hosts {
            let n_vals: usize = h.ports.iter().map(|p| p.val_words.len()).sum();
            sends += n_vals + batch(h.stride_vars);
            for p in &h.ports {
                let tvars = layout.segments().get(p.target.seg.0).map_or(0, |s| s.vars);
                sends += batch(tvars.saturating_sub(h.lane_vars));
            }
        }
        HiddenShape { sends, products: 0 }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(AlignedLinkProof<E>, Vec<Claim<E>>), AlignedLinkError> {
        let layout = table.layout;
        let (tau_b, rhos) = tx.bind_public_header(|h| self.bind(layout, h))?;
        let eq_b = eq_table(&tau_b);
        let mut hosts = Vec::with_capacity(self.hosts.len());
        let mut claims = Vec::new();
        let mut phase = crate::slab::PhaseTimer::start();
        for (h, rho) in self.hosts.iter().zip(&rhos) {
            let m = fold_shared(table.segment(h.seg), h.lane_vars + h.stride_vars, h.stride_vars, rho);
            phase.lap("aligned: host folded at the lane point");
            let true_vals: Vec<E> = h
                .ports
                .iter()
                .flat_map(|p| p.val_words.iter().map(|&w| eq_b.iter().enumerate().fold(E::ZERO, |acc, (b, &e)| acc ^ (e * m[(w << BIT_VARS) | b]))))
                .collect();
            let sent_vals = tx.send(LABEL_VALUES, &true_vals);
            let (host_g, target_gs) = Self::seg_claims(layout, h, &tau_b, rho, &true_vals);
            let (host_batch, c) = PointerLinkCo::prove_batch_in(table, &host_g, Some(m), tx);
            phase.lap("aligned: host batch");
            claims.push(c);
            let mut target_batches = Vec::with_capacity(h.ports.len());
            for (p, g) in h.ports.iter().zip(&target_gs) {
                let lanes = part_lanes(layout, table.words, &p.target, rho);
                let (b, c) = PointerLinkCo::prove_batch_in(table, g, Some(lanes), tx);
                target_batches.push(b);
                claims.push(c);
            }
            phase.lap("aligned: companion folds and batches");
            hosts.push(AlignedHostProof { vals: sent_vals, host_batch, target_batches });
        }
        Ok((AlignedLinkProof { hosts }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &AlignedLinkProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, AlignedLinkError> {
        let (tau_b, rhos) = self.bind(layout, &mut PublicHeader::new(t))?;
        if proof.hosts.len() != self.hosts.len() {
            return Err(AlignedLinkError::ProofShape);
        }
        let mut claims = Vec::new();
        for ((h, hp), rho) in self.hosts.iter().zip(&proof.hosts).zip(&rhos) {
            let n: usize = h.ports.iter().map(|p| p.val_words.len()).sum();
            if hp.vals.len() != n || hp.target_batches.len() != h.ports.len() {
                return Err(AlignedLinkError::ProofShape);
            }
            let hv = a.recv(t, LABEL_VALUES, &hp.vals);
            let (host_g, target_gs) = Self::seg_claims(layout, h, &tau_b, rho, &hv);
            claims.push(PointerLinkCo::verify_batch_in(a, layout, &host_g, &hp.host_batch, t).map_err(|_| AlignedLinkError::BatchFinal)?);
            for (g, b) in target_gs.iter().zip(&hp.target_batches) {
                claims.push(PointerLinkCo::verify_batch_in(a, layout, g, b, t).map_err(|_| AlignedLinkError::BatchFinal)?);
            }
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intmul::MulField;
    use crate::keccak::{GkrField, KeccakCo, Variant};
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::{BinExt192, BinTarget};
    use dsig_field::keccak::keccak_p;

    /// A host of `2^lv` lanes of 64 words whose words `0..25` are a state and `32..57` its
    /// permutation, and a [`KeccakCo`] companion of `2^lv` instances; returns the layout, the
    /// table and the link (the 50 columns of each lane against its instance).
    fn setup(lv: usize, forge: impl Fn(&mut [u64])) -> (Layout, Vec<u64>, AlignedLinkCo, KeccakCo) {
        let kvars = KeccakCo::vars(1 << lv);
        let layout = Layout::new(&[("host", lv + 12), ("perm", kvars)]).unwrap();
        let (host, perm) = (SegId(0), SegId(1));
        let mut words = vec![0u64; layout.words()];
        let hw = layout.word_range(host).start;
        let kw = layout.word_range(perm).start;
        let half = 32usize << lv;
        for u in 0..1usize << lv {
            let mut s = [0u64; 25];
            for (j, x) in s.iter_mut().enumerate() {
                *x = (u as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ j as u64;
            }
            words[hw + 64 * u..hw + 64 * u + 25].copy_from_slice(&s);
            words[kw + 32 * u..kw + 32 * u + 25].copy_from_slice(&s);
            keccak_p(&mut s, 12);
            words[hw + 64 * u + 32..hw + 64 * u + 57].copy_from_slice(&s);
            words[kw + half + 32 * u..kw + half + 32 * u + 25].copy_from_slice(&s);
        }
        forge(&mut words[..]);
        let slot_vars = KeccakCo::vars(1) - 1;
        let upper = 1usize << (slot_vars + lv);
        let target = TargetPart {
            seg: perm,
            entry_vars: lv,
            slot_vars,
            columns: (0..25).map(|j| j << 6).chain((0..25).map(|j| upper + (j << 6))).collect(),
        };
        let port = AlignedPort { val_words: (0..25).chain(32..57).collect(), target };
        let co = AlignedLinkCo::new(&layout, vec![AlignedHost { seg: host, lane_vars: lv, stride_vars: 12, ports: vec![port] }]).unwrap();
        let kco = KeccakCo { variant: Variant::TurboShake12, seg: perm, instances: 1 << lv };
        (layout, words, co, kco)
    }

    fn run<E: GkrField + MulField>(lv: usize, forge: impl Fn(&mut [u64]), check: bool) -> Result<(), String> {
        let (layout, words, co, kco) = setup(lv, forge);
        let co = co.over::<E>();
        let mut t = BinTranscript::new(b"aligned");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        let mut rng = XofRng::from_seed([2; 32]);
        let kp = sp.run(&kco, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
        // `check = false` is the mutation: the aligned link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AlignedLinkProof::<E>::decode(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"aligned");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sv.run(&kco, &kp, &mut t).map_err(|e| format!("{e:?}"))?;
        if let Some(proof) = &proof {
            sv.run(&co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn aligned_link_accepts_and_refuses_another_rows_instance() {
        accepts_and_refuses_another_rows_instance::<BinExt>();
        accepts_and_refuses_another_rows_instance::<BinExt192>();
    }

    fn accepts_and_refuses_another_rows_instance<E: GkrField + MulField>() {
        run::<E>(3, |_| {}, true).unwrap();
        // A hash row whose instance belongs to another row: lane 2 holds lane 5's state and
        // permutation, and the companion is unchanged (so the permutation itself holds).
        let forge = |w: &mut [u64]| {
            let (a, b) = (64 * 2, 64 * 5);
            for j in 0..64 {
                w[a + j] = w[b + j];
            }
        };
        let err = run::<E>(3, forge, true).unwrap_err();
        assert!(err.contains("Pcs") || err.contains("Batch"), "{err}");
        // Mutation check: without the aligned link the forged table proves.
        run::<E>(3, forge, false).unwrap();
    }

    #[test]
    fn aligned_link_hiding_mode_accepts_simulates_and_refuses_lie() {
        use crate::hidden::harness::{Variant, one_view_two_witnesses, false_table_outcomes, run as run_hid};

        let (layout, wa, co, _) = setup(3, |_| {});
        let (_, wb, _, _) = setup(3, |w| {
            let hw = layout.word_range(SegId(0)).start;
            let kw = layout.word_range(SegId(1)).start;
            let half = 32usize << 3;
            let mut s = [0x1234_5678_9ABC_DEF0u64; 25];
            w[hw..hw + 25].copy_from_slice(&s);
            w[kw..kw + 25].copy_from_slice(&s);
            keccak_p(&mut s, 12);
            w[hw + 32..hw + 57].copy_from_slice(&s);
            w[kw + half..kw + half + 25].copy_from_slice(&s);
        });
        run_hid(&layout, &wa, &co, Variant::default()).unwrap();
        one_view_two_witnesses(&layout, &co, &wa, &wb, &|pf| {
            let mut out = Vec::new();
            for h in &pf.hosts {
                out.extend_from_slice(&h.vals);
                for r in &h.host_batch.rounds {
                    out.extend_from_slice(r);
                }
                out.push(h.host_batch.value);
                for b in &h.target_batches {
                    for r in &b.rounds {
                        out.extend_from_slice(r);
                    }
                    out.push(b.value);
                }
            }
            out
        });

        let mut forged = wa;
        forged[64 * 2] ^= 1;
        // Companion target batch final check (check 1) catches the forged host word while companion is untouched.
        false_table_outcomes(&layout, &forged, &co, 1);
    }

    #[test]
    fn aligned_link_byte_len_exact_and_overflow_shapes_rejected() {
        let (layout, words, co, _) = setup(2, |_| {});
        let bits = Bits { layout: &layout, words: &words };
        let mut rng = XofRng::from_seed([7; 32]);
        let (proof, _) = co.prove(&bits, &mut rng, &mut BinTranscript::new(b"len")).unwrap();
        let encoded = proof.to_bytes();
        assert_eq!(proof.byte_len(), encoded.len());

        let empty_proof = AlignedLinkProof {
            hosts: vec![AlignedHostProof {
                vals: Vec::new(),
                host_batch: ClaimBatchProof { rounds: Vec::new(), value: BinExt::ZERO },
                target_batches: vec![ClaimBatchProof { rounds: Vec::new(), value: BinExt::ONE }],
            }],
        };
        assert_eq!(empty_proof.byte_len(), empty_proof.to_bytes().len());

        // Extreme geometry values must return `Err(AlignedLinkError::Segment)` without overflow panic.
        let bad_stride = AlignedHost {
            seg: SegId(0),
            lane_vars: 2,
            stride_vars: usize::MAX,
            ports: co.hosts[0].ports.clone(),
        };
        assert_eq!(AlignedLinkCo::new(&layout, vec![bad_stride]), Err(AlignedLinkError::Segment));

        let bad_lane = AlignedHost {
            seg: SegId(0),
            lane_vars: usize::MAX,
            stride_vars: 12,
            ports: co.hosts[0].ports.clone(),
        };
        assert_eq!(AlignedLinkCo::new(&layout, vec![bad_lane]), Err(AlignedLinkError::Segment));
    }
}

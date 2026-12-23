// SPDX-License-Identifier: AGPL-3.0-or-later
//! A publisher commits a group of named matrices. The verifier pins the 32-byte
//! group digest independently of the proof. A group may include unused experts,
//! or be a registered active set (a different set then needs its own pin).
//!
//! Split both dimensions at the set bits of their lengths. Each rectangle is an
//! aligned Boolean subcube, so its MLE is one WHIR claim with a Boolean suffix.
//! The high bits of the projection point weight the rectangles back together.
//! This pays padding once for the group, not once per axis per matrix. The
//! source still serves at most one row tile per read. WHIR holds the group code.
//! All projection sumchecks precede the one WHIR claim batch.
//!
//! The group is committed as rows ([`dsig_whir::lift`]) and every batch is opened
//! by reference: an opening encodes and hashes nothing of the group's size. The
//! digest a verifier pins covers the root and the rows' out-of-domain values.

use dsig_field::transcript::Transcript as WhirTranscript;
use dsig_whir::lift::{self, LiftCommitment, LiftParams, LiftProof, LiftState};

use super::release::{BlockSource, ExpertOutput, MatrixId, MatrixShape, MoeBlock, Projection, check_activations, dot, shape, verify_rounds};
use super::{
    ACTIVATION_COMMIT_DOMAIN, B61Ext5, Fp, MAX_WHIR_TABLE_VARS, Result, SumcheckVerifyError, TableLayout, Tile, Transcript,
    TurboShake256, WeightFormat, bind_x_rows, chained_whir_transcript, commit_fp_matrix, eq_evals, log2_ceil, prove_inner_sumcheck,
};

type Claim = (Vec<B61Ext5>, B61Ext5);
const DOMAIN: &[u8] = b"dww/4r-folded/v2";
/// The channel a group's commitment phase runs on: the publisher's and every verifier's.
const COMMIT_DOMAIN: &[u8] = b"dww/4r-folded/commit/v2";

/// The lifted plan of a group table.
fn group_params(num_vars: usize) -> Result<LiftParams> {
    LiftParams::new(num_vars)
        .map_err(|e| SumcheckVerifyError::InvalidShape(format!("no shipped lifted WHIR plan for 2^{num_vars}: {e:?}")))
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Header {
    matrices: Vec<(MatrixShape, u64)>,
    commitment: LiftCommitment,
}

impl Header {
    fn new(matrices: &[MatrixShape]) -> Self {
        let mut header = Header {
            matrices: matrices.iter().map(|m| (*m, 0)).collect(),
            commitment: LiftCommitment { root: [0; dsig_whir::merkle::DIGEST_BYTES], deep: Vec::new() },
        };
        header.matrices.sort_by_key(|(m, _)| m.id);
        header
    }

    fn encode(&self) -> Vec<u8> {
        let mut b = self.commitment.root.to_vec();
        b.extend_from_slice(&(self.commitment.deep.len() as u64).to_le_bytes());
        for v in &self.commitment.deep {
            b.extend_from_slice(&v.to_bytes());
        }
        b.extend_from_slice(&(self.matrices.len() as u64).to_le_bytes());
        for (m, max) in &self.matrices {
            for x in [m.id.layer, m.id.slot, m.id.expert] {
                b.extend_from_slice(&x.to_le_bytes());
            }
            for x in [m.rows as u64, m.cols as u64, m.tile_rows as u64, *max] {
                b.extend_from_slice(&x.to_le_bytes());
            }
        }
        b
    }

    fn digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(DOMAIN).absorb(&self.encode());
        h.digest32()
    }

    fn find(&self, id: MatrixId) -> Result<usize> {
        self.matrices
            .binary_search_by_key(&id, |(m, _)| m.id)
            .map_err(|_| shape("matrix outside group"))
    }
}

#[derive(Clone, Copy)]
struct Axis {
    start: usize,
    len: usize,
}

fn split(mut len: usize) -> Vec<Axis> {
    let mut a = Vec::new();
    let mut start = 0;
    while len > 0 {
        let n = 1 << len.ilog2();
        a.push(Axis { start, len: n });
        start += n;
        len -= n;
    }
    a
}

impl Axis {
    fn vars(self) -> usize {
        self.len.ilog2() as usize
    }

    fn high(self, r: &[B61Ext5]) -> B61Ext5 {
        r.iter()
            .enumerate()
            .skip(self.vars())
            .fold(B61Ext5::ONE, |s, (i, &x)| {
                s * if self.start >> i & 1 == 1 {
                    x
                } else {
                    B61Ext5::ONE - x
                }
            })
    }

    fn read<S: BlockSource>(
        self,
        src: &S,
        m: &MatrixShape,
        mut f: impl FnMut(usize, &<S::Format as WeightFormat>::Tile),
    ) -> Result<()> {
        let n = m.tile_rows.min(self.len);
        for off in (0..self.len).step_by(n) {
            let raw = src.read_rows(m, self.start + off, n)?;
            let w = S::Format::decode(n, m.cols, &raw)?;
            f(off, &w);
        }
        Ok(())
    }
}

struct Grid {
    rows: Vec<Axis>,
    cols: Vec<Axis>,
    first: usize,
}

struct Plan {
    grids: Vec<Grid>,
    layout: TableLayout,
}

impl Plan {
    fn new(h: &Header) -> Result<Self> {
        let mut shapes = Vec::new();
        let mut grids = Vec::new();
        let mut cells = 0u64;
        for (i, (m, _)) in h.matrices.iter().enumerate() {
            if !m.valid() || m.tile_rows > 1 << 24 || (i > 0 && h.matrices[i - 1].0.id >= m.id) {
                return Err(shape("invalid group roster"));
            }
            cells += m.rows as u64 * m.cols as u64;
            if cells > 1 << MAX_WHIR_TABLE_VARS {
                return Err(shape("group exceeds WHIR capacity"));
            }
            let grid = Grid {
                rows: split(m.rows),
                cols: split(m.cols),
                first: shapes.len(),
            };
            for a in &grid.rows {
                for b in &grid.cols {
                    shapes.push((a.len, b.len));
                }
            }
            grids.push(grid);
        }
        // Cells outside every slot are zero, so a small group is laid in the smallest table
        // that has a lifted plan.
        let mut layout = TableLayout::plan(&shapes)?;
        layout.num_vars = layout.num_vars.max(lift::MIN_VARS);
        Ok(Self { grids, layout })
    }

    fn bind(
        &self,
        tr: &mut Transcript,
        h: &Header,
        ps: &[Projection<'_>],
    ) -> Result<Vec<usize>> {
        if ps.is_empty() {
            return Err(shape("empty group opening"));
        }
        tr.absorb_bytes(b"group", &h.digest());
        tr.absorb_u64(b"projections", ps.len() as u64);
        let mut count = 0;
        ps.iter()
            .map(|p| {
                let j = h.find(p.id)?;
                let m = h.matrices[j].0;
                check_activations(&m, p)?;
                count += self.grids[j].rows.len() * self.grids[j].cols.len();
                if count > dsig_whir::schedule::MAX_CLAIMS {
                    return Err(shape("too many subcube claims"));
                }
                tr.absorb_u64(b"matrix", j as u64);
                tr.absorb_u64(b"tokens", p.t_tok as u64);
                for (width, v) in [(m.cols, p.x), (m.rows, p.y)] {
                    tr.absorb_bytes(
                        b"activation",
                        &commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, p.t_tok, width, v),
                    );
                }
                Ok(j)
            })
            .collect()
    }

    fn claims(
        &self,
        tr: &mut Transcript,
        j: usize,
        rn: &[B61Ext5],
        rk: &[B61Ext5],
        vals: &[B61Ext5],
        out: &mut Vec<Claim>,
    ) -> Result<B61Ext5> {
        let g = &self.grids[j];
        if vals.len() != g.rows.len() * g.cols.len() {
            return Err(shape("subcube count"));
        }
        let mut total = B61Ext5::ZERO;
        for (i, &v) in vals.iter().enumerate() {
            let a = g.rows[i / g.cols.len()];
            let b = g.cols[i % g.cols.len()];
            total += a.high(rn) * b.high(rk) * v;
            tr.absorb_ext5(b"subcube", v);
            out.push((
                self.layout
                    .point(g.first + i, &rn[..a.vars()], &rk[..b.vars()]),
                v,
            ));
        }
        Ok(total)
    }
}

/// Upper bound on [`FoldedProof::to_bytes`] for a group and an ordered list of
/// projected matrices, before allocating any weights. Includes the full roster
/// and WHIR's worst-case sibling count. Activations are public inputs.
pub fn proof_bytes_bound(matrices: &[MatrixShape], ids: &[MatrixId]) -> Result<usize> {
    if ids.is_empty() {
        return Err(shape("empty group opening"));
    }
    let header = Header::new(matrices);
    let plan = Plan::new(&header)?;
    let params = group_params(plan.layout.num_vars)?;
    let mut bytes = header.encode().len() + 40 * params.deep_points() * params.rows() + 8;
    let mut count = 0;
    for &id in ids {
        let j = header.find(id)?;
        let g = &plan.grids[j];
        let claims = g.rows.len() * g.cols.len();
        count += claims;
        if count > dsig_whir::schedule::MAX_CLAIMS {
            return Err(shape("too many subcube claims"));
        }
        bytes += 16 + 120 * log2_ceil(header.matrices[j].0.cols) + 40 * claims;
    }
    Ok(bytes + params.proof_bytes_bound(count))
}

/// A group committed once, without blinding, and opened by reference for every batch.
pub struct FoldedCheckpoint {
    header: Header,
    plan: Plan,
    params: LiftParams,
    state: LiftState,
}

impl FoldedCheckpoint {
    pub fn build(src: &impl BlockSource, matrices: &[MatrixShape]) -> Result<Self> {
        let mut header = Header::new(matrices);
        let plan = Plan::new(&header)?;
        let params = group_params(plan.layout.num_vars)?;
        let mut table = vec![Fp::ZERO; 1 << plan.layout.num_vars];
        for ((m, max), grid) in header.matrices.iter_mut().zip(&plan.grids) {
            for (i, a) in grid.rows.iter().enumerate() {
                a.read(src, m, |off, w| {
                    *max = (*max).max(w.magnitude());
                    let k = log2_ceil(m.cols);
                    let mut tile = vec![Fp::ZERO; w.rows() << k];
                    w.fill(&mut tile, k);
                    for (j, b) in grid.cols.iter().enumerate() {
                        let slot = plan.layout.slots[grid.first + i * grid.cols.len() + j];
                        for (r, row) in tile.chunks_exact(1 << k).enumerate() {
                            let dst = slot.offset + (off + r) * b.len;
                            table[dst..dst + b.len].copy_from_slice(&row[b.start..b.start + b.len]);
                        }
                    }
                })?;
            }
        }
        let (commitment, state) = lift::commit_owned(&params, table, &mut WhirTranscript::new(COMMIT_DOMAIN));
        header.commitment = commitment;
        Ok(Self {
            header,
            plan,
            params,
            state,
        })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.header.digest()
    }

    pub fn num_vars(&self) -> usize {
        self.plan.layout.num_vars
    }

    fn sumchecks(
        &self,
        tr: &mut Transcript,
        src: &impl BlockSource,
        ps: &[Projection<'_>],
    ) -> Result<(Vec<ProjectionProof>, Vec<Claim>)> {
        let ids = self.plan.bind(tr, &self.header, ps)?;
        let mut claims = Vec::new();
        let mut projections = Vec::new();
        for (p, j) in ps.iter().zip(ids) {
            let m = self.header.matrices[j].0;
            let grid = &self.plan.grids[j];
            let k = log2_ceil(m.cols);
            let rt = tr.challenge_vec(b"r_t", log2_ceil(p.t_tok));
            let rn = tr.challenge_vec(b"r_n", log2_ceil(m.rows));
            let mut g = vec![B61Ext5::ZERO; 1 << k];
            let mut partials = Vec::new();
            for a in &grid.rows {
                let eq = eq_evals(&rn[..a.vars()]);
                let mut part = vec![B61Ext5::ZERO; m.cols];
                a.read(src, &m, |off, w| {
                    for (o, v) in part
                        .iter_mut()
                        .zip(w.bind_rows(&eq[off..off + w.rows()]))
                    {
                        *o += v;
                    }
                })?;
                let hi = a.high(&rn);
                for (o, &v) in g.iter_mut().zip(&part) {
                    *o += hi * v;
                }
                partials.push(part);
            }
            let f = bind_x_rows(p.x, p.t_tok, m.cols, &rt);
            let (rounds, rk, _, w) = prove_inner_sumcheck(tr, f, g, k);
            let mut values = Vec::new();
            for part in partials {
                for b in &grid.cols {
                    values.push(dot(
                        &part[b.start..b.start + b.len],
                        &eq_evals(&rk[..b.vars()]),
                    ));
                }
            }
            let v = self.plan.claims(tr, j, &rn, &rk, &values, &mut claims)?;
            if w != v {
                return Err(SumcheckVerifyError::FinalEvaluationMismatch);
            }
            projections.push(ProjectionProof { rounds, values });
        }
        Ok((projections, claims))
    }

    /// Open a batch. The committed group is neither copied nor encoded again: the rounds run
    /// on one combination of its rows, an eighth of its size.
    pub fn prove(
        &self,
        tr: &mut Transcript,
        src: &impl BlockSource,
        ps: &[Projection<'_>],
    ) -> Result<FoldedProof> {
        let (projections, claims) = self.sumchecks(tr, src, ps)?;
        let mut wt = chained_whir_transcript(tr, DOMAIN);
        let opening = lift::open(&self.params, &self.state, &claims, &mut wt)
            .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
        tr.absorb_bytes(b"group-done", &wt.challenge_bytes32());
        Ok(FoldedProof {
            header: self.header.clone(),
            projections,
            opening,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ProjectionProof {
    rounds: Vec<(B61Ext5, B61Ext5, B61Ext5)>,
    values: Vec<B61Ext5>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedProof {
    header: Header,
    projections: Vec<ProjectionProof>,
    pub opening: LiftProof,
}

impl FoldedProof {
    /// The digest of the group it opens: what a verifier compares with its pin.
    pub fn digest(&self) -> [u8; 32] {
        self.header.digest()
    }

    /// The bound the group names for a matrix's weights, if it has that matrix in the shape `(rows, cols)`.
    pub fn magnitude(&self, id: MatrixId, (rows, cols): (usize, usize)) -> Option<u64> {
        let (m, max) = self.header.matrices[self.header.find(id).ok()?];
        (m.rows == rows && m.cols == cols).then_some(max)
    }

    /// Public X and Y are inputs and do not travel in this proof.
    pub fn verify(
        &self,
        tr: &mut Transcript,
        pin: &[u8; 32],
        ps: &[Projection<'_>],
    ) -> Result<()> {
        if self.header.digest() != *pin {
            return Err(SumcheckVerifyError::WeightCommitmentMismatch);
        }
        self.verify_pinned(tr, ps)
    }

    fn verify_pinned(&self, tr: &mut Transcript, ps: &[Projection<'_>]) -> Result<()> {
        if ps.len() != self.projections.len() {
            return Err(shape("projection count"));
        }
        let plan = Plan::new(&self.header)?;
        let ids = plan.bind(tr, &self.header, ps)?;
        let mut claims = Vec::new();
        for ((p, j), pf) in ps.iter().zip(ids).zip(&self.projections) {
            let m = self.header.matrices[j].0;
            let (rn, rk, claim, eval_x) = verify_rounds(tr, &m, p, &pf.rounds)?;
            let w = plan.claims(tr, j, &rn, &rk, &pf.values, &mut claims)?;
            if claim != eval_x * w {
                return Err(SumcheckVerifyError::FinalEvaluationMismatch);
            }
        }
        let params = group_params(plan.layout.num_vars)?;
        // The out-of-domain points follow from the root on the publisher's channel; the values
        // there are in the header, under the pinned digest.
        let pinned = self
            .header
            .commitment
            .pin(&params, &mut WhirTranscript::new(COMMIT_DOMAIN))
            .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
        let mut wt = chained_whir_transcript(tr, DOMAIN);
        lift::verify(&params, &pinned, &claims, &self.opening, &mut wt)
            .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
        tr.absorb_bytes(b"group-done", &wt.challenge_bytes32());
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.header.encode();
        b.extend_from_slice(&(self.projections.len() as u64).to_le_bytes());
        for p in &self.projections {
            b.extend_from_slice(&(p.rounds.len() as u64).to_le_bytes());
            for (a, c, d) in &p.rounds {
                for v in [a, c, d] {
                    b.extend_from_slice(&v.to_bytes());
                }
            }
            b.extend_from_slice(&(p.values.len() as u64).to_le_bytes());
            for v in &p.values {
                b.extend_from_slice(&v.to_bytes());
            }
        }
        b.extend(self.opening.to_bytes());
        b
    }

    /// Lengths are checked against the remaining input before allocation.
    pub fn from_bytes(mut b: &[u8]) -> Result<Self> {
        fn take<const N: usize>(b: &mut &[u8]) -> Result<[u8; N]> {
            let (a, rest) = b
                .split_first_chunk()
                .ok_or_else(|| shape("short group proof"))?;
            *b = rest;
            Ok(*a)
        }
        fn number(b: &mut &[u8]) -> Result<usize> {
            usize::try_from(u64::from_le_bytes(take(b)?)).map_err(|_| shape("integer overflow"))
        }
        fn count(b: &mut &[u8], width: usize) -> Result<usize> {
            let n = number(b)?;
            if n > b.len() / width {
                return Err(shape("group vector length"));
            }
            Ok(n)
        }
        fn ext(b: &mut &[u8]) -> Result<B61Ext5> {
            B61Ext5::from_bytes(&take(b)?).ok_or_else(|| shape("noncanonical group element"))
        }
        let root = take(&mut b)?;
        let deep = (0..count(&mut b, 40)?).map(|_| ext(&mut b)).collect::<Result<_>>()?;
        let matrices = (0..count(&mut b, 44)?)
            .map(|_| {
                let [layer, slot, expert] = [
                    u32::from_le_bytes(take(&mut b)?),
                    u32::from_le_bytes(take(&mut b)?),
                    u32::from_le_bytes(take(&mut b)?),
                ];
                let id = MatrixId {
                    layer,
                    slot,
                    expert,
                };
                let m = MatrixShape {
                    id,
                    rows: number(&mut b)?,
                    cols: number(&mut b)?,
                    tile_rows: number(&mut b)?,
                };
                Ok((m, u64::from_le_bytes(take(&mut b)?)))
            })
            .collect::<Result<_>>()?;
        let projections = (0..count(&mut b, 16)?)
            .map(|_| {
                let rounds = (0..count(&mut b, 120)?)
                    .map(|_| Ok((ext(&mut b)?, ext(&mut b)?, ext(&mut b)?)))
                    .collect::<Result<_>>()?;
                let values = (0..count(&mut b, 40)?)
                    .map(|_| ext(&mut b))
                    .collect::<Result<_>>()?;
                Ok(ProjectionProof { rounds, values })
            })
            .collect::<Result<_>>()?;
        let opening: LiftProof = LiftProof::decode(b).map_err(|_| shape("WHIR encoding"))?;
        // The general codec also represents schedules without grinding.
        // Every shipped group schedule carries a nonce for every round.
        if opening.inner.rounds.is_empty() || opening.inner.pow_nonces.len() != opening.inner.rounds.len() {
            return Err(shape("WHIR nonce count"));
        }
        Ok(Self {
            header: Header { matrices, commitment: LiftCommitment { root, deep } },
            projections,
            opening,
        })
    }
}

/// Router, input-side projections in expert/slot order, and optionally one down
/// projection per used expert. Down inputs are public, just like other activations.
/// This does not certify a nonlinear function between the up and down projections.
pub struct Routed<'a> {
    pub block: MoeBlock<'a>,
    pub outputs: &'a [ExpertOutput],
    pub down: Option<(u32, &'a [Projection<'a>])>,
}

impl Routed<'_> {
    // Recompute routes from the public logits. No route witness on the wire.
    fn projections<T>(
        &self,
        tr: &mut Transcript,
        h: &Header,
        f: impl FnOnce(&mut Transcript, &[Projection<'_>]) -> Result<T>,
    ) -> Result<T> {
        let b = &self.block;
        b.check()?;
        b.check_magnitude(h.matrices[h.find(b.router)?].1)?;
        let routes = b.routes().ok_or_else(|| shape("top k"))?;
        b.absorb(tr, &routes);
        let inputs = b.expert_inputs(&routes);
        if inputs.len() != self.outputs.len() {
            return Err(shape("routed output count"));
        }
        let mut ps = vec![b.router_projection()];
        for ((id, t, x), o) in inputs.iter().zip(self.outputs) {
            if *id != o.id {
                return Err(shape("routed output order"));
            }
            ps.push(Projection {
                id: *id,
                t_tok: *t,
                x,
                y: &o.y,
            });
        }
        if let Some((slot, down)) = self.down {
            if b.slots.contains(&slot) || down.len() != inputs.len() / b.slots.len() {
                return Err(shape("down projection count or slot"));
            }
            for (p, (id, t, _)) in down.iter().zip(inputs.iter().step_by(b.slots.len())) {
                if p.id != (MatrixId { slot, ..*id }) || p.t_tok != *t {
                    return Err(shape("routed down projection order"));
                }
                ps.push(*p);
            }
        }
        f(tr, &ps)
    }

    pub fn prove(
        &self,
        tr: &mut Transcript,
        cp: &FoldedCheckpoint,
        src: &impl BlockSource,
    ) -> Result<FoldedProof> {
        self.projections(tr, &cp.header, |tr, ps| cp.prove(tr, src, ps))
    }

    pub fn verify(
        &self,
        tr: &mut Transcript,
        pin: &[u8; 32],
        pf: &FoldedProof,
    ) -> Result<()> {
        // Authenticate the scale bound before using it to interpret the logits.
        if pf.header.digest() != *pin {
            return Err(SumcheckVerifyError::WeightCommitmentMismatch);
        }
        self.projections(tr, &pf.header, |tr, ps| pf.verify_pinned(tr, ps))
    }
}

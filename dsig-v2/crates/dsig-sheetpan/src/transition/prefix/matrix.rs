//! Static copy and XOR incidence. Each address contributes at one
//! (selector,pair,lane,rule,word) Boolean point, low axis first.
//! Range addresses appear at both selector values, so their weight is
//! one. Triple addresses appear only at one, giving the beta_t factor.
//! Pin values, low bit weighting, and the link scale stay outside.
use super::{query::Query, sparse_fold};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{
    BinDigest, BinExt as E, BinTranscript,
    poly::eq_table,
    wire::{Reader, Writer},
};
use dsig_field::keccak::turboshake256;
use dsig_slab::{
    Layout,
    carried_public::{
        PublicMatrixClaim, PublicMatrixFoldProof, PublicMatrixKind, PublicMatrixOracle,
        decide_public_matrix_claim, fold_public_matrix_claims, prove_fold_public_matrix_claims,
    },
};
use std::collections::BTreeMap;

struct Links<'a> {
    layout: &'a Layout,
    spec: &'a UnifiedStepSpec,
    id: BinDigest,
    n: usize,
}

impl<'a> Links<'a> {
    fn new(layout: &'a Layout, spec: &'a UnifiedStepSpec) -> Result<Self, String> {
        let (r, l, p) = spec.link_dims();
        let n = 1 + p + l + r + layout.bit_vars() - 6;
        if n > 63 {
            return Err("link matrix exceeds 63 axes".into());
        }
        // The matrix ID describes absolute addresses, extents, strides
        // and operand order. Programs can share these while using
        // different endpoints, constants or other registered equations.
        let mut w = Writer::new();
        w.part(b"dsig-sheetpan/link-matrix/v1");
        for x in [
            p,
            l,
            r,
            layout.bit_vars() - 6,
            spec.link_ranges.len(),
            spec.link_triples.len(),
        ] {
            w.count(x);
        }
        for row in &spec.link_ranges {
            for x in [
                layout.word_range(row.src_seg).start + row.src_word_base,
                row.src_stride_log,
                layout.word_range(row.dst_seg).start + row.dst_word_base,
                row.dst_stride_log,
                row.count,
                row.word_pairs.len(),
            ] {
                w.count(x);
            }
            for &(a, b) in &row.word_pairs {
                w.count(a);
                w.count(b);
            }
        }
        for row in &spec.link_triples {
            for x in [
                layout.word_range(row.a_seg).start + row.a_word_base,
                row.a_stride_log,
                layout.word_range(row.b_seg).start + row.b_word_base,
                row.b_stride_log,
                layout.word_range(row.c_seg).start + row.c_word_base,
                row.c_stride_log,
                row.count,
                row.word_triples.len(),
            ] {
                w.count(x);
            }
            for &(a, b, c) in &row.word_triples {
                w.count(a);
                w.count(b);
                w.count(c);
            }
        }
        let mut id = [0; 48];
        turboshake256(&w.finish(), 0x2f, &mut id);
        Ok(Self {
            layout,
            spec,
            id,
            n,
        })
    }

    fn support(&self) -> Vec<u64> {
        let (r, l, p) = self.spec.link_dims();
        let index = |word: usize, row: usize, lane: usize, pair: usize| {
            (((((((word as u64) << r) | row as u64) << l) | lane as u64) << p) | pair as u64) << 1
        };
        let pairs: usize = self
            .spec
            .link_ranges
            .iter()
            .map(|a| a.count * a.word_pairs.len())
            .sum();
        let triples: usize = self
            .spec
            .link_triples
            .iter()
            .map(|a| a.count * a.word_triples.len())
            .sum();
        let mut support = Vec::with_capacity(pairs * 4 + triples * 3);
        for (row, a) in self.spec.link_ranges.iter().enumerate() {
            let src = self.layout.word_range(a.src_seg).start + a.src_word_base;
            let dst = self.layout.word_range(a.dst_seg).start + a.dst_word_base;
            for j in 0..a.count {
                for (i, &(x, y)) in a.word_pairs.iter().enumerate() {
                    for word in [
                        src + x + (j << a.src_stride_log),
                        dst + y + (j << a.dst_stride_log),
                    ] {
                        let at = index(word, row, j, i);
                        support.extend([at, at + 1]);
                    }
                }
            }
        }
        for (row, a) in self.spec.link_triples.iter().enumerate() {
            let starts = [
                (a.a_seg, a.a_word_base, a.a_stride_log),
                (a.b_seg, a.b_word_base, a.b_stride_log),
                (a.c_seg, a.c_word_base, a.c_stride_log),
            ]
            .map(|(seg, start, stride)| (self.layout.word_range(seg).start + start, stride));
            for j in 0..a.count {
                for (i, &(x, y, z)) in a.word_triples.iter().enumerate() {
                    for ((base, stride), offset) in starts.into_iter().zip([x, y, z]) {
                        support.push(index(base + offset + (j << stride), row, j, i) + 1);
                    }
                }
            }
        }
        support
    }
}

impl PublicMatrixOracle for Links<'_> {
    fn matrix_id(&self) -> BinDigest {
        self.id
    }
    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::Custom { num_vars: self.n }
    }
    fn eval(&self, point: &[E]) -> E {
        assert_eq!(point.len(), self.n);
        let (r, l, p) = self.spec.link_dims();
        let (pairs, tail) = point[1..].split_at(p);
        let (lanes, tail) = tail.split_at(l);
        let (rows, words) = tail.split_at(r);
        self.spec
            .link_weight(self.layout, &eq_table(rows), lanes, pairs, point[0], words)
    }
    fn prove_fold_sumcheck(
        &self,
        points: &[&[E]],
        alphas: &[E],
        t: &mut BinTranscript,
    ) -> (Vec<[E; 2]>, Vec<E>, E) {
        sparse_fold::prove(self.n, self.support(), points, alphas, t)
    }
}

struct Group<'a> {
    matrix: Links<'a>,
    positions: Vec<usize>,
}

/// Ordering is (leaf, projection level). Groups with one occurrence
/// cost no advice bytes: the receiver uses the direct oracle on them.
pub(super) struct Plan<'a> {
    queries: Vec<&'a Query>,
    groups: BTreeMap<BinDigest, Group<'a>>,
}
const DOMAIN: &[u8] = b"dsig-sheetpan/forest-link-fold/v1";

impl<'a> Plan<'a> {
    pub fn new(
        keys: impl Iterator<Item = (&'a Layout, &'a UnifiedStepSpec, &'a Query)>,
    ) -> Result<Self, String> {
        let mut groups = BTreeMap::new();
        let mut queries = vec![];
        for (layout, spec, q) in keys {
            let oracle = Links::new(layout, spec)?;
            if q.link_width() != oracle.n {
                return Err("registered matrix and query widths differ".into());
            }
            let group = groups.entry(oracle.id).or_insert_with(|| Group {
                matrix: oracle,
                positions: vec![],
            });
            group.positions.push(queries.len());
            queries.push(q);
        }
        Ok(Self { queries, groups })
    }
    pub fn summary(&self) -> Vec<(usize, usize)> {
        self.groups
            .values()
            .map(|g| (g.matrix.n, g.positions.len()))
            .collect()
    }
    pub fn bytes(&self) -> usize {
        self.groups
            .values()
            .filter(|g| g.positions.len() > 1)
            .map(|g| 40 * (g.positions.len() + 2 * g.matrix.n + 1) + 8)
            .sum()
    }
    fn claims(&self, coords: &[E]) -> Result<Vec<Vec<E>>, String> {
        let mut rest = coords;
        let mut points = Vec::with_capacity(self.queries.len());
        for q in &self.queries {
            if rest.len() < q.len() {
                return Err("truncated query".into());
            }
            let (next, tail) = rest.split_at(q.len());
            points.push(q.link_point(next)?);
            rest = tail;
        }
        if !rest.is_empty() {
            return Err("trailing coordinates".into());
        }
        Ok(points)
    }
    fn start(&self, statement: &[u8], source: &[u8]) -> BinTranscript {
        let mut tx = BinTranscript::new(DOMAIN);
        tx.absorb_header(b"tree", statement);
        tx.absorb_header(b"source", source);
        tx.absorb_count(b"groups", self.groups.len());
        for (id, g) in &self.groups {
            tx.absorb_digest(b"matrix", id);
            tx.absorb_count(b"size", g.positions.len());
            for &i in &g.positions {
                tx.absorb_count(b"index", i);
            }
        }
        tx
    }
    pub fn issue(&self, statement: &[u8], source: &[u8], coords: &[E]) -> Result<Vec<u8>, String> {
        let points = self.claims(coords)?;
        let mut t = self.start(statement, source);
        let mut w = Writer::new();
        for group in self.groups.values() {
            if group.positions.len() == 1 {
                continue;
            }
            let matrix = &group.matrix;
            let mut claims = vec![];
            for &i in &group.positions {
                let point = points[i].clone();
                let claimed_val = matrix.eval(&point);
                w.ext(claimed_val);
                claims.push(PublicMatrixClaim {
                    matrix_id: matrix.id,
                    kind: matrix.kind(),
                    point,
                    claimed_val,
                });
            }
            let (proof, _) = prove_fold_public_matrix_claims(matrix, &claims, &mut t)
                .map_err(|e| format!("{e:?}"))?;
            w.part(&proof.to_bytes());
        }
        let bytes = w.finish();
        if bytes.len() != self.bytes() {
            return Err("matrix wire length".into());
        }
        Ok(bytes)
    }

    /// No response is returned to the tree until every group has been
    /// decided at its registered root, including groups of size one.
    pub fn decide(
        &self,
        statement: &[u8],
        source: &[u8],
        coords: &[E],
        advice: &[u8],
    ) -> Result<Vec<E>, String> {
        let points = self.claims(coords)?;
        let mut t = self.start(statement, source);
        let mut values = vec![E::ZERO; points.len()];
        let mut r = Reader::new(advice);
        for group in self.groups.values() {
            let matrix = &group.matrix;
            if let [i] = group.positions.as_slice() {
                values[*i] = matrix.eval(&points[*i]);
                continue;
            }
            let mut claims = vec![];
            for &i in &group.positions {
                values[i] = r.ext().ok_or("missing link scalar")?;
                claims.push(PublicMatrixClaim {
                    matrix_id: matrix.id,
                    kind: matrix.kind(),
                    point: points[i].clone(),
                    claimed_val: values[i],
                });
            }
            let size = 8 + 40 * (2 * matrix.n + 1);
            let proof = PublicMatrixFoldProof::from_bytes(r.part(size).ok_or("missing link fold")?)
                .ok_or("link fold codec")?;
            let root = fold_public_matrix_claims(&claims, &proof, &mut t)
                .map_err(|e| format!("link sumcheck {e:?}"))?;
            decide_public_matrix_claim(matrix, &root).map_err(|e| format!("link root {e:?}"))?;
        }
        r.finish().ok_or("trailing link evidence")?;
        Ok(values)
    }
}

/// Independent differential, deliberately enumerating the sparse
/// incidence list without strided sums or the prover's contraction.
fn literal(point: &[E], addresses: &[u64]) -> E {
    let chunks: Vec<_> = point.chunks(16).map(eq_table).collect();
    let mut sum = E::ZERO;
    for &i in addresses {
        let mut value = chunks[0][(i & 65535) as usize];
        for (k, tbl) in chunks.iter().enumerate().skip(1) {
            value *= tbl[((i >> (16 * k)) & 65535) as usize];
        }
        sum ^= value;
    }
    sum
}
impl Plan<'_> {
    pub fn audit(&self, coords: &[E]) -> Result<(Vec<E>, Vec<(usize, usize)>), String> {
        let points = self.claims(coords)?;
        let mut values = vec![E::ZERO; self.queries.len()];
        let mut counts = vec![(0, 0); values.len()];
        for group in self.groups.values() {
            let ix = group.matrix.support();
            for &pos in &group.positions {
                counts[pos] = (group.matrix.n, ix.len());
                let v = literal(&points[pos], &ix);
                if v != group.matrix.eval(&points[pos]) {
                    return Err(format!("matrix differential at query {pos}"));
                }
                values[pos] = v;
            }
        }
        Ok((values, counts))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{LinkRangeRule, LinkTripleRule};
    use crate::transition::join::wrap::opening::empty;

    #[test]
    fn link_matrix_identity_and_root() {
        let layout = Layout::new(&[("a", 10), ("b", 10)]).unwrap();
        let a = layout.id("a").unwrap();
        let b = layout.id("b").unwrap();
        let mut spec = empty();
        spec.link_ranges.push(LinkRangeRule {
            src_seg: a,
            src_word_base: 0,
            src_stride_log: 1,
            dst_seg: b,
            dst_word_base: 2,
            dst_stride_log: 2,
            count: 3,
            word_pairs: vec![(0, 1), (0, 1), (1, 0)],
        });
        spec.link_ranges.push(LinkRangeRule {
            src_seg: b,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: b,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: vec![(3, 3)],
        });
        spec.link_triples.push(LinkTripleRule {
            a_seg: a,
            a_word_base: 2,
            a_stride_log: 1,
            b_seg: a,
            b_word_base: 2,
            b_stride_log: 1,
            c_seg: b,
            c_word_base: 0,
            c_stride_log: 2,
            count: 4,
            word_triples: vec![(1, 1, 0), (1, 0, 1)],
        });
        spec.validate(&layout).unwrap();
        let m = Links::new(&layout, &spec).unwrap();
        let mut changed = spec.clone();
        changed.link_ranges[0].src_stride_log = 2;
        let other = Links::new(&layout, &changed).unwrap();
        assert_ne!(m.id, other.id);
        let cells = m.support();
        for i in 0..1u64 << m.n {
            let p: Vec<_> = (0..m.n).map(|j| E::from_bit((i >> j) & 1 != 0)).collect();
            assert_eq!(
                m.eval(&p),
                E::from_bit(cells.iter().filter(|v| **v == i).count() % 2 == 1)
            );
        }
        let mut rng = BinTranscript::new(b"query-differential");
        let mut cs: Vec<_> = (0..2)
            .map(|_| {
                let point = rng.challenge_exts(m.n);
                PublicMatrixClaim {
                    matrix_id: m.id,
                    kind: m.kind(),
                    claimed_val: literal(&point, &cells),
                    point,
                }
            })
            .collect();
        cs.push(cs[0].clone());
        let (proof, expected) = prove_fold_public_matrix_claims(&m, &cs, &mut rng.clone()).unwrap();
        let mut root = fold_public_matrix_claims(&cs, &proof, &mut rng.clone()).unwrap();
        assert_eq!(root, expected);
        decide_public_matrix_claim(&m, &root).unwrap();
        assert!(decide_public_matrix_claim(&other, &root).is_err());
        root.claimed_val ^= E::ONE;
        assert!(decide_public_matrix_claim(&m, &root).is_err());
        cs[1].point[2] ^= E::ONE;
        assert!(fold_public_matrix_claims(&cs, &proof, &mut rng.clone()).is_err());
        cs[1].matrix_id = other.id;
        assert!(fold_public_matrix_claims(&cs, &proof, &mut rng).is_err());
    }
}

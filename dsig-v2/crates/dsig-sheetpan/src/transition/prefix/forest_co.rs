//! One commitment and one opening for ordered compact verifier tables.
//! Keccak shares a view axis. Each lookup and equation set stays local.
//! One joint inner sumcheck and one opening cover all live slices.
use super::wrap::opening::Key;
use super::{part, reason};
use crate::structured::verify_quad_inner;
use crate::unified::{
    LABEL_UNI_INNER, LABEL_UNI_VAL, UnifiedStepCo, UnifiedStepProof, inner_stream,
};
use dsig_binfield::{
    BinExt, BinTarget, BinTranscript,
    poly::eq_eval,
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, BoundaryClaim, GkrProof, Variant, WORDS_PER_STATE};
use dsig_slab::{
    Bits, Claim, CoProver, CoVerifier, Layout, SelfShoutProof, SlabOpening, SlabProver,
    SlabVerifier,
};

const LABEL: &[u8] = b"dsig-sheetpan/projected-forest/v1";
const HASH: &[u8] = b"dsig-sheetpan/projected-forest/trees/v1";
const BAD: &str = "invalid forest reduction";
const WIDTH: usize = 27;
const INSTANCES: usize = 8192;

type View<'a> = (&'a Key, &'a [u64]);

struct Forest<'a> {
    views: &'a [View<'a>],
    bits: usize,
    digests: Vec<[u8; 50]>,
}

#[path = "forest_cycle.rs"]
pub(super) mod forest_cycle;
#[path = "forest_hash.rs"]
mod forest_hash;
#[path = "forest_input.rs"]
pub mod forest_input;
#[path = "forest_local.rs"]
mod forest_local;
#[path = "forest_wrap.rs"]
pub(super) mod forest_wrap;
use forest_input::Reduction;

impl<'a> Forest<'a> {
    fn register(
        views: &'a [View<'a>],
        statement: &[u8],
    ) -> Result<(Self, Layout, Vec<u8>), String> {
        let first = views.first().ok_or(BAD)?.0;
        let bits = views.len().checked_next_power_of_two().ok_or(BAD)?.ilog2() as usize;
        let layout = Layout::new(&[("projected", WIDTH + bits)]).map_err(reason)?;
        let mut w = Writer::new();
        w.count(views.len());
        w.count(statement.len());
        w.part(statement);
        let mut digests = Vec::with_capacity(views.len());
        for &(key, values) in views {
            let [kg] = key.keccak.as_slice() else {
                return Err(BAD.into());
            };
            if key.layout.bit_vars() != WIDTH
                || key.layout.is_tiled()
                || kg.variant != Variant::TurboShake12
                || kg.instances != INSTANCES
                || key
                    .layout
                    .segments()
                    .get(kg.seg.0)
                    .is_none_or(|s| s.vars != 25)
                || key.layout.word_range(kg.seg) != first.layout.word_range(first.keccak[0].seg)
                || key.spec.dynamic_positions.len() != values.len()
            {
                return Err(BAD.into());
            }
            let descriptor = key.layout.descriptor_words();
            w.count(descriptor.len());
            for x in descriptor {
                w.word(x);
            }
            let digest = key.spec.spec_digest();
            digests.push(digest);
            let header = key.statement_for(&digest, values);
            w.count(header.len());
            w.part(&header);
        }
        Ok((
            Self {
                views,
                bits,
                digests,
            },
            layout,
            w.finish(),
        ))
    }

    fn local<'b>(&self, words: &'b [u64], i: usize) -> Bits<'b>
    where
        'a: 'b,
    {
        let layout = &self.views[i].0.layout;
        let n = layout.words();
        Bits {
            layout,
            words: &words[i * n..(i + 1) * n],
        }
    }

    fn co<'b>(&self, i: usize, prior: &'b [Claim]) -> UnifiedStepCo<'b>
    where
        'a: 'b,
    {
        let (key, dynamic_values) = self.views[i];
        UnifiedStepCo {
            spec: &key.spec,
            vk_digest: self.digests[i],
            dynamic_values,
            prior_claims: prior,
        }
    }

    // GKR orders the view bits just above the instance index. The
    // commitment places the I/O and local segment bits before the view.
    fn boundary(&self, claims: Vec<BoundaryClaim>) -> Result<Vec<Claim>, String> {
        let key = self.views[0].0;
        let seg = key.keccak[0].seg;
        let vars = key.layout.segment(seg).vars - 1;
        claims
            .into_iter()
            .map(|c| {
                if c.point.len() != vars + self.bits {
                    return Err(BAD.into());
                }
                let mut z = c.point;
                let selector = z.split_off(vars);
                z.push(match c.table {
                    Boundary::Input => BinExt::ZERO,
                    Boundary::Output => BinExt::ONE,
                    Boundary::Midpoint => return Err(BAD.into()),
                });
                let mut point = key.layout.lift(seg, &z);
                point.extend(selector);
                Ok((point, c.value))
            })
            .collect()
    }

    #[cfg(test)]
    fn lift(&self, i: usize, local: Vec<Claim>, out: &mut Vec<Claim>) {
        for (mut z, v) in local {
            z.extend((0..self.bits).map(|bit| BinExt::from_bit((i >> bit) & 1 != 0)));
            out.push((z, v));
        }
    }
}

fn mix(t: &mut BinTranscript, claims: &[Claim], count: usize) -> (Vec<BinExt>, Vec<BinExt>) {
    t.absorb_count(b"forest/boundary", claims.len());
    for (z, v) in claims {
        t.absorb_ext(b"forest/point", z);
        t.absorb_ext(b"forest/value", &[*v]);
    }
    let mut scales = vec![BinExt::ONE];
    scales.extend(t.challenge_exts(count - 1));
    (scales, t.challenge_exts(claims.len()))
}

impl CoProver for Forest<'_> {
    type Proof = Reduction;
    type Error = String;
    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(Reduction, Vec<Claim>), String> {
        let key = self.views[0].0;
        let tree = key.layout.word_range(key.keccak[0].seg);
        let mut states = Vec::with_capacity(INSTANCES << self.bits);
        for row in table.words.chunks_exact(key.layout.words()) {
            states.extend(
                row[tree.clone()]
                    .chunks_exact(WORDS_PER_STATE)
                    .take(INSTANCES)
                    .map(|s| core::array::from_fn(|j| s[j])),
            );
        }
        let (bounds, hash) = dsig_keccak_gkr::prove(Variant::TurboShake12, HASH, &states, t);
        let mut claims = self.boundary(bounds.claims)?;
        let mut reads = Vec::new();
        let mut prior = Vec::new();
        for (i, (k, _)) in self.views.iter().enumerate() {
            let (proof, local) = k
                .lookup
                .prove(&self.local(table.words, i), rng, t)
                .map_err(reason)?;
            reads.push(proof);
            prior.push(local);
        }
        let views: Vec<_> = prior
            .iter()
            .enumerate()
            .map(|(i, c)| (self.co(i, c), &self.views[i].0.layout))
            .collect();
        let (mut proofs, (rounds, z, v)) =
            inner_stream::many_inner(table.words, &claims, t, &views, |tx| {
                mix(tx, &claims, views.len())
            })
            .map_err(reason)?;
        t.absorb_ext(LABEL_UNI_VAL, &[v]);
        proofs[0].inner = rounds;
        proofs[0].table_val = v;
        claims = vec![(z, v)];
        Ok((
            Reduction {
                hash,
                reads,
                proofs,
            },
            claims,
        ))
    }
}

impl CoVerifier for Forest<'_> {
    type Proof = Reduction;
    type Error = String;
    fn verify(
        &self,
        layout: &Layout,
        p: &Reduction,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, String> {
        if p.reads.len() != self.views.len() || p.proofs.len() != self.views.len() {
            return Err(BAD.into());
        }
        let boundary = dsig_keccak_gkr::verify(
            Variant::TurboShake12,
            INSTANCES << self.bits,
            HASH,
            &p.hash,
            t,
        )
        .map_err(reason)?;
        let claims = self.boundary(boundary)?;
        let mut prior = Vec::new();
        for ((key, _), read) in self.views.iter().zip(&p.reads) {
            prior.push(key.lookup.verify(&key.layout, read, t).map_err(reason)?);
        }
        forest_input::shape(&p.proofs, layout.bit_vars())?;
        let views: Vec<_> = prior
            .iter()
            .enumerate()
            .map(|(i, c)| self.co(i, c))
            .collect();
        let reductions = views
            .iter()
            .enumerate()
            .map(|(i, v)| {
                v.verify_prefix(&self.views[i].0.layout, &p.proofs[i], t)
                    .map_err(reason)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (scales, coeffs) = mix(t, &claims, views.len());
        let mut target = BinExt::ZERO;
        for ((x, _), m) in reductions.iter().zip(&scales) {
            target ^= *x * *m;
        }
        for ((_, v), c) in claims.iter().zip(&coeffs) {
            target ^= *v * *c;
        }
        let first = &p.proofs[0];
        let (rho, last) =
            verify_quad_inner(target, &first.inner, layout.bit_vars(), LABEL_UNI_INNER, t)
                .ok_or(BAD)?;
        t.absorb_ext(LABEL_UNI_VAL, &[first.table_val]);
        let (low, selector) = rho.split_at(WIDTH);
        let mut weight = BinExt::ZERO;
        for (i, ((_, w), m)) in reductions.into_iter().zip(scales).enumerate() {
            weight ^= dsig_binfield::poly::eq_at_index(selector, i) * m * w(low);
        }
        for ((z, _), c) in claims.iter().zip(coeffs) {
            weight ^= eq_eval(z, &rho) * c;
        }
        if last != weight * first.table_val {
            return Err("forest joint inner equation".into());
        }
        Ok(vec![(rho, first.table_val)])
    }
}

pub(super) fn prove(
    views: &[View<'_>],
    mut words: Vec<u64>,
    statement: &[u8],
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let (co, layout, header) = Forest::register(views, statement)?;
    if words.len() != layout.words() {
        return Err(BAD.into());
    }
    // A padding slice has no local equations, but is still covered by
    // the shared hash argument. Repeat a full valid permutation table.
    let width = views[0].0.layout.words();
    let tree = views[0].0.layout.word_range(views[0].0.keccak[0].seg);
    for i in views.len()..1 << co.bits {
        words.copy_within(tree.clone(), i * width + tree.start);
    }
    let mut tx = BinTranscript::new(LABEL);
    let mut rng = XofRng::from_seed(seed);
    let mut sp = SlabProver::commit(layout, words, BinTarget::Classical128, &header, &mut tx)
        .map_err(reason)?;
    let r = sp.run(&co, &mut rng, &mut tx).map_err(reason)?;
    let opening = sp.open(&mut tx).map_err(reason)?;
    let mut w = Writer::new();
    w.tag(b"SFF1");
    let mut emit = |bytes: Vec<u8>| {
        w.count(bytes.len());
        w.part(&bytes);
    };
    emit(r.hash.to_bytes());
    for read in r.reads {
        emit(read.to_bytes());
    }
    for proof in r.proofs {
        emit(proof.to_bytes());
    }
    emit(opening.to_bytes());
    Ok(w.finish())
}

pub(super) fn verify(views: &[View<'_>], statement: &[u8], packet: &[u8]) -> Result<(), String> {
    let (co, layout, header) = Forest::register(views, statement)?;
    let (p, opening) = Reduction::decode(views.len(), packet)?;
    let mut tx = BinTranscript::new(LABEL);
    let mut sv = SlabVerifier::new(
        layout,
        &opening.commitment,
        BinTarget::Classical128,
        &header,
        &mut tx,
    )
    .map_err(reason)?;
    sv.run(&co, &p, &mut tx).map_err(reason)?;
    sv.finish(&opening, &mut tx).map_err(reason)
}

pub(super) fn check_joint(
    views: &[View<'_>],
    statement: &[u8],
    packet: &[u8],
) -> Result<String, String> {
    let (co, layout, header) = Forest::register(views, statement)?;
    let (p, opening) = Reduction::decode(views.len(), packet)?;
    let mut tx = BinTranscript::new(LABEL);
    let mut sv = SlabVerifier::new(
        layout,
        &opening.commitment,
        BinTarget::Classical128,
        &header,
        &mut tx,
    )
    .map_err(reason)?;
    let input = forest_hash::compile(
        &co,
        sv.layout(),
        &header,
        &opening.commitment.root,
        &p,
        None,
    )?;
    input.check()?;
    let report = input.report();
    sv.run_custom(&mut tx, |_, t| {
        *t = BinTranscript::from_aligned_state(input.tape.state);
        Ok::<_, String>(vec![(input.ports.point, input.ports.value)])
    })
    .map_err(reason)?;
    sv.finish(&opening, &mut tx).map_err(reason)?;
    Ok(report)
}

#[test]
fn forest_selector_preserves_address_order() {
    use super::wrap::{
        compact_params,
        opening::{Protocol, empty},
    };
    use dsig_slab::{KeccakCo, SelfShoutCo, ShoutDigitBase};
    let layout = Layout::new(&[("pad", 26), ("tree", 25), ("tuples", 22), ("reads", 16)]).unwrap();
    let tree = layout.id("tree").unwrap();
    let key = Key {
        protocol: Protocol::Projected,
        pcs: compact_params().unwrap(),
        keccak: vec![KeccakCo {
            seg: tree,
            instances: INSTANCES,
            variant: Variant::TurboShake12,
        }],
        lookup: SelfShoutCo::new_tuple(
            &layout,
            "tuples",
            "reads",
            13,
            7,
            6,
            5,
            ShoutDigitBase::Base2,
        )
        .unwrap(),
        spec: empty(),
        layout,
    };
    assert!(Forest::register(&[], b"forest").is_err());
    let mut t = BinTranscript::new(b"forest-selector-test");
    for n in [1, 2, 3, 4, 5] {
        let views = vec![(&key, &[] as &[u64]); n];
        let (co, outer, header) = Forest::register(&views, b"forest").unwrap();
        assert_eq!(outer.words(), n.next_power_of_two() * key.layout.words());
        assert_ne!(header, Forest::register(&views, b"other").unwrap().2);
        let point = t.challenge_exts(24 + co.bits);
        let mut expected = point[..24].to_vec();
        expected.push(BinExt::ONE);
        let mut lifted = key.layout.lift(tree, &expected);
        lifted.extend_from_slice(&point[24..]);
        let claim = BoundaryClaim {
            table: Boundary::Output,
            point,
            value: BinExt::ONE,
        };
        assert_eq!(
            co.boundary(vec![claim]).unwrap(),
            vec![(lifted, BinExt::ONE)]
        );
        for i in 0..n {
            let mut out = vec![];
            co.lift(i, vec![(vec![BinExt::ZERO; WIDTH], BinExt::ONE)], &mut out);
            let selector = &out[0].0[WIDTH..];
            assert_eq!(selector.len(), co.bits);
            for j in 0..n.next_power_of_two() {
                assert_eq!(
                    dsig_binfield::poly::eq_at_index(selector, j),
                    BinExt::from_bit(i == j)
                );
            }
        }
    }
}

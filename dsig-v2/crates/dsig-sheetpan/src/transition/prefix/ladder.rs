//! Repeated projected verification. Each round consumes a previous
//! proof directly. Only the public coordinate vectors accumulate.
use super::*;
const LAYERED: &[u8; 4] = b"SFL1";

struct Level {
    key: Key,
    query: Query,
    digest: [u8; 50],
}
pub struct LayeredVerifier<'g, 'a> {
    base: ProjectedVerifier<'g, 'a>,
    levels: Vec<Level>,
}

pub(in crate::transition::join::prefix) struct Parent {
    pub outputs: Vec<State>,
    pub coordinates: Vec<BinExt>,
    pub public: Vec<u64>,
    pub words: Vec<u64>,
    pub calls: usize,
    state: [u64; 25],
    claim: Claim,
}

impl<'a> Graph<'a> {
    /// Depth one is SFR2 to SFQ1. Every further layer checks the
    /// previous projected proof under the receiver-selected key.
    pub fn register_layered(&self, depth: usize) -> Result<LayeredVerifier<'_, 'a>, StepError> {
        if depth == 0 {
            return Err(StepError::BadStatement("empty projection chain"));
        }
        let mut result = LayeredVerifier {
            base: self.register_projected()?,
            levels: vec![],
        };
        for _ in 1..depth {
            let child = result.key();
            let n = child.spec.dynamic_positions.len();
            if n > 9600 {
                return Err(StepError::BadStatement("projected statement exceeds arena"));
            }
            let digest = child.spec.spec_digest();
            let dummy = Input::dummy(child).map_err(StepError::Verifier)?;
            let assembled =
                compile(child, digest, &vec![0; n], &dummy, true).map_err(StepError::Verifier)?;
            result.levels.push(Level {
                key: assembled.assembly.key,
                query: assembled.query,
                digest,
            });
        }
        Ok(result)
    }
}
impl LayeredVerifier<'_, '_> {
    pub(in crate::transition::join::prefix) fn key(&self) -> &Key {
        self.levels
            .last()
            .map_or(&self.base.key, |layer| &layer.key)
    }
    pub fn depth(&self) -> usize {
        1 + self.levels.len()
    }
    pub fn query_count(&self) -> usize {
        self.base.query.len() + self.levels.iter().map(|l| l.query.len()).sum::<usize>()
    }
    pub fn public_words(&self) -> usize {
        self.key().spec.dynamic_positions.len()
    }

    fn read_frame(
        &self,
        depth: usize,
        tip: State,
        r: &mut Reader<'_>,
    ) -> Result<Vec<State>, StepError> {
        if depth == 1 {
            r.tag(TAG).ok_or(StepError::Codec)?;
        } else {
            r.tag(LAYERED).ok_or(StepError::Codec)?;
            if r.count() != Some(depth) {
                return Err(StepError::Codec);
            }
        }
        read_outputs(r, self.base.child.graph.nodes.len(), tip)
    }

    // The public input at every step is derived only from the previous
    // public input, a registered matrix and proof-bound coordinates.
    fn evaluate(
        &self,
        outputs: &[State],
        coords: &[BinExt],
        extra: usize,
        links: Option<&[BinExt]>,
    ) -> Result<Vec<u64>, StepError> {
        if links.is_some_and(|v| v.len() != extra + 1) {
            return Err(StepError::Codec);
        }
        let mut start = 0;
        let mut take = |n: usize| {
            let slice = coords.get(start..start + n).ok_or(StepError::Codec);
            start += n;
            slice
        };
        let child = &self.base.child.key;
        let pins = self.base.child.values(outputs)?;
        let q = take(self.base.query.len())?;
        let result = self
            .base
            .query
            .with_link(
                &child.layout,
                &child.spec,
                self.base.digest,
                &pins,
                q,
                links.map(|v| v[0]),
            )
            .map_err(StepError::Verifier)?;
        let (_, mut public) = packed_header(child, &self.base.digest, &pins);
        public.extend(pins);
        append_query(&mut public, q, result);
        let mut previous = &self.base.key;
        for (i, layer) in self.levels.iter().take(extra).enumerate() {
            let q = take(layer.query.len())?;
            let result = layer
                .query
                .with_link(
                    &previous.layout,
                    &previous.spec,
                    layer.digest,
                    &public,
                    q,
                    links.map(|v| v[i + 1]),
                )
                .map_err(StepError::Verifier)?;
            append_query(&mut public, q, result);
            previous = &layer.key;
        }
        if start != coords.len() || public.len() != previous.spec.dynamic_positions.len() {
            return Err(StepError::Codec);
        }
        Ok(public)
    }
    pub(in crate::transition::join::prefix) fn values(
        &self,
        outputs: &[State],
        coords: &[BinExt],
    ) -> Result<Vec<u64>, StepError> {
        self.evaluate(outputs, coords, self.levels.len(), None)
    }

    pub(in crate::transition::join::prefix) fn link_sources(
        &self,
    ) -> impl Iterator<Item = (&Layout, &UnifiedStepSpec, &Query)> {
        let child = &self.base.child.key;
        std::iter::once((&child.layout, &child.spec, &self.base.query)).chain(
            std::iter::once(&self.base.key)
                .chain(self.levels.iter().map(|l| &l.key))
                .zip(&self.levels)
                .map(|(k, l)| (&k.layout, &k.spec, &l.query)),
        )
    }
    pub(in crate::transition::join::prefix) fn folded_values(
        &self,
        outputs: &[State],
        coords: &[BinExt],
        links: &[BinExt],
    ) -> Result<Vec<u64>, StepError> {
        self.evaluate(outputs, coords, self.levels.len(), Some(links))
    }
    pub(in crate::transition::join::prefix) fn parent(
        &self,
        tip: State,
        bytes: &[u8],
    ) -> Result<Parent, StepError> {
        let Some(level) = self.levels.last() else {
            return Err(StepError::BadStatement("expected a projected child"));
        };
        let mut r = Reader::new(bytes);
        let outputs = self.read_frame(self.depth() - 1, tip, &mut r)?;
        let mut coordinates = r
            .exts(self.query_count() - level.query.len())
            .ok_or(StepError::Codec)?;
        let pins = self.evaluate(&outputs, &coordinates, self.levels.len() - 1, None)?;
        let input = Input::read(&mut r, true)?;
        let child = self
            .levels
            .iter()
            .rev()
            .nth(1)
            .map_or(&self.base.key, |l| &l.key);
        let c = compile(child, level.digest, &pins, &input, false).map_err(StepError::Prover)?;
        if !level.key.same_registration(&c.assembly.key) || level.query != c.query {
            return Err(StepError::BadStatement("projected successor drift"));
        }
        coordinates.extend(c.coords);
        Ok(Parent {
            outputs,
            coordinates,
            public: c.public,
            words: c.assembly.words,
            calls: c.calls,
            state: c.state,
            claim: c.claim,
        })
    }

    pub fn prove(&self, tip: State, source: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        if self.levels.is_empty() {
            return self.base.prove(tip, source, seed);
        }
        let p = self.parent(tip, source)?;
        let proof = self
            .key()
            .prove_values(&p.public, p.words, seed)
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(LAYERED);
        w.count(self.depth());
        for output in &p.outputs[..p.outputs.len() - 1] {
            for &x in output {
                w.word(x);
            }
        }
        w.exts(&p.coordinates);
        w.part(&proof);
        Ok(w.finish())
    }

    /// Compare literal incidence against strided evaluation at every
    /// inherited query and the full public vector. Diagnostic only.
    pub fn audit_links(&self, tip: State, packet: &[u8]) -> Result<Vec<(usize, usize)>, StepError> {
        let mut r = Reader::new(packet);
        let outputs = self.read_frame(self.depth(), tip, &mut r)?;
        let coords = r.exts(self.query_count()).ok_or(StepError::Codec)?;
        let plan =
            super::super::matrix::Plan::new(self.link_sources()).map_err(StepError::Verifier)?;
        let (values, census) = plan.audit(&coords).map_err(StepError::Verifier)?;
        let pins = self.folded_values(&outputs, &coords, &values)?;
        if pins != self.values(&outputs, &coords)? {
            return Err(StepError::BadStatement("link query drift"));
        }
        self.key()
            .verify_values(&pins, r.rest())
            .map_err(StepError::Verifier)?;
        Ok(census)
    }

    pub fn link_groups(&self) -> Result<Vec<(usize, usize)>, StepError> {
        super::super::matrix::Plan::new(self.link_sources())
            .map(|p| p.summary())
            .map_err(StepError::Verifier)
    }

    pub fn verify(&self, tip: State, packet: &[u8]) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        let outputs = self.read_frame(self.depth(), tip, &mut r)?;
        let coords = r.exts(self.query_count()).ok_or(StepError::Codec)?;
        let pins = self.values(&outputs, &coords)?;
        self.key()
            .verify_values(&pins, r.rest())
            .map_err(StepError::Verifier)
    }
    /// Diagnostic only. Neither proving nor verifying calls this.
    pub fn check_wiring(&self, tip: State, source: &[u8]) -> Result<usize, StepError> {
        let p = self.parent(tip, source)?;
        if p.public != self.values(&p.outputs, &p.coordinates)? {
            return Err(StepError::BadStatement("query mismatch"));
        }
        let mut r = Reader::new(source);
        let outputs = self.read_frame(self.depth() - 1, tip, &mut r)?;
        let n = self.levels.len() - 1;
        let coords = r
            .exts(self.query_count() - self.levels[n].query.len())
            .ok_or(StepError::Codec)?;
        let pins = self.evaluate(&outputs, &coords, n, None)?;
        let child = if n == 0 {
            &self.base.key
        } else {
            &self.levels[n - 1].key
        };
        let (state, claim, _) = child
            .inspect(&pins, r.rest())
            .map_err(StepError::Verifier)?;
        if state != p.state || claim != p.claim {
            return Err(StepError::Verifier("projected opening differential".into()));
        }
        self.key()
            .spec
            .check_witness(
                &Bits {
                    layout: &self.key().layout,
                    words: &p.words,
                },
                &p.public,
            )
            .map_err(StepError::Verifier)?;
        Ok(p.calls)
    }
}

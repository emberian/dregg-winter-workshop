//! One Slab decision over a topological graph of independent SSP1 receipts.
//! Every sealed input is witness to a full Sheetpan verifier. A separate
//! high coordinate selects its verifier table inside the joint commitment.
//! Internal node values are carried once and constrained at every use.
//! This terminal proof is distinct from an extendible SSP1.
use super::*;
use crate::circuit_layout::{RECEIPT_PERMS, STEP_KECCAK_INSTANCES, SW_PARENT_WORDS_LANE};
use crate::unified::{UnifiedStepCo, UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::{
    BinExt, BinTarget, BinTranscript,
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::GkrProof;
use dsig_slab::{
    Bits, Claim, CoProver, CoVerifier, Layout, SelfShoutProof, SlabOpening, SlabProver,
    SlabVerifier,
};

#[path = "axis.rs"]
mod axis;
#[path = "pair.rs"]
mod binary;
#[path = "prefix.rs"]
pub mod prefix;
#[path = "wrap.rs"]
pub mod wrap;

const LABEL: &[u8] = b"dsig-sheetpan/terminal-dag/v1";
const MAGIC: &[u8; 4] = b"SDG1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Literal(State),
    Node(usize),
}

/// Receiver's graph, in topological order. Seal consumes the next
/// supplied SSP1. Pair hashes two earlier outputs, preserving order.
/// Shared references denote reusable evidence and confer no spend rights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Seal { from: Source, steps: u64 },
    Pair(Source, Source),
}

impl Source {
    fn encode(self, w: &mut Writer) {
        match self {
            Self::Literal(g) => {
                w.word(0);
                for x in g {
                    w.word(x);
                }
            }
            Self::Node(i) => {
                w.word(1);
                w.count(i);
            }
        }
    }
    fn value(self, outputs: &[State]) -> State {
        match self {
            Self::Literal(g) => g,
            Self::Node(k) => outputs[k],
        }
    }
}

// Use exactly the same one-block construction as a registered hash port.
fn preimage(a: State, b: State) -> [u64; 25] {
    HashPort::padded([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}
fn permutation(a: State, b: State) -> ([u64; 25], [u64; 25]) {
    let input = preimage(a, b);
    let mut result = input;
    dsig_field::keccak::keccak_p(&mut result, 12);
    (input, result)
}
pub fn pair(a: State, b: State) -> State {
    permutation(a, b).1[..4].try_into().unwrap()
}

struct Row {
    keccak: GkrProof,
    canopy: SelfShoutProof,
    unified: UnifiedStepProof,
}

struct View<'a> {
    vk: &'a StepVk,
    index: usize,
    spec: UnifiedStepSpec,
    pins: Vec<u64>,
    joins: Vec<(State, State)>,
}

impl View<'_> {
    fn lift(&self, layout: &Layout, mut claims: Vec<Claim>) -> Vec<Claim> {
        for (z, _) in &mut claims {
            for k in 0..layout.bit_vars() - self.vk.layout.bit_vars() {
                z.push(BinExt::from_bit((self.index >> k) & 1 != 0));
            }
        }
        claims
    }
    fn unified<'a>(&'a self, claims: &'a [Claim]) -> UnifiedStepCo<'a> {
        UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.vk.step_vk_digest,
            dynamic_values: &self.pins,
            prior_claims: claims,
        }
    }
}

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

impl CoProver for View<'_> {
    type Error = String;
    type Proof = Row;
    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(Row, Vec<Claim>), String> {
        let layout = &self.vk.layout;
        let start = self.index * layout.words();
        let local = Bits {
            layout,
            words: &table.words[start..start + layout.words()],
        };
        let (keccak, mut claims) = self.vk.keccak_co.prove(&local, rng, t).map_err(reason)?;
        let (canopy, rest) = self.vk.canopy_co.prove(&local, rng, t).map_err(reason)?;
        claims.extend(rest);
        let (unified, final_claims) = self
            .unified(&claims)
            .prove(&local, rng, t)
            .map_err(reason)?;
        Ok((
            Row {
                keccak,
                canopy,
                unified,
            },
            self.lift(table.layout, final_claims),
        ))
    }
}
impl CoVerifier for View<'_> {
    type Error = String;
    type Proof = Row;
    fn verify(
        &self,
        outer: &Layout,
        row: &Row,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, String> {
        let layout = &self.vk.layout;
        let mut claims = self
            .vk
            .keccak_co
            .verify(layout, &row.keccak, t)
            .map_err(reason)?;
        claims.extend(
            self.vk
                .canopy_co
                .verify(layout, &row.canopy, t)
                .map_err(reason)?,
        );
        let final_claims = self
            .unified(&claims)
            .verify(layout, &row.unified, t)
            .map_err(reason)?;
        Ok(self.lift(outer, final_claims))
    }
}

pub struct Graph<'a> {
    relations: Vec<&'a Transition>,
    nodes: Vec<Node>,
    count: usize,
    layout: Layout,
    shared: Option<axis::Shared<'a>>,
    bridge: bool,
    fold_profile: prefix::FoldProfile,
}
// Keep the historical SDW1 transcript for the common prefix. Only the
// terminal evidence and framing differ. The receiver selects its route.
const COMPACT: &[u8; 4] = b"SDC1";

enum Tail<'a> {
    Native,
    Trace,
    Reduce {
        seed: [u8; 32],
        output: &'a mut Vec<u8>,
    },
    Check(&'a wrap::opening::Key),
}

impl<'a> Graph<'a> {
    pub fn new(relation: &'a Transition, nodes: &[Node]) -> Result<Self, StepError> {
        let n = nodes
            .iter()
            .filter(|node| matches!(node, Node::Seal { .. }))
            .count();
        Self::with_keys(&vec![relation; n], nodes)
    }

    /// One verifier-selected relation per Seal, in its occurrence order.
    /// A new key may consume an earlier key's output commitment.
    pub fn with_keys(relations: &[&'a Transition], nodes: &[Node]) -> Result<Self, StepError> {
        let bad = StepError::BadStatement("invalid terminal proof graph");
        let mut used = vec![false; nodes.len()];
        let mut count = 0usize;
        for (i, node) in nodes.iter().enumerate() {
            let mut use_edge = |source: Source| -> Result<(), StepError> {
                let Source::Node(parent) = source else {
                    return Ok(());
                };
                if parent >= i {
                    return Err(bad.clone());
                }
                used[parent] = true;
                Ok(())
            };
            match *node {
                Node::Seal { from, steps } => {
                    let rel = relations.get(count).ok_or_else(|| bad.clone())?;
                    let successor = steps
                        .checked_add(rel.ports.lanes as u64)
                        .ok_or_else(|| bad.clone())?;
                    rel.statement([0; 4], steps, [0; 4])?;
                    rel.statement([0; 4], successor, [0; 4])?;
                    use_edge(from)?;
                    count += 1;
                }
                Node::Pair(l, r) => {
                    use_edge(l)?;
                    use_edge(r)?;
                }
            }
        }
        let slots = RECEIPT_PERMS;
        if count != relations.len()
            || count < 2
            || used[..nodes.len() - 1].contains(&false)
            || nodes.len() - count > count * slots
        {
            return Err(bad);
        }
        let bits =
            relations[0].vk.layout.bit_vars() + count.next_power_of_two().trailing_zeros() as usize;
        dsig_binfield::pcs::BinPcsParams::for_target(bits, BinTarget::Classical128)
            .map_err(|_| bad.clone())?;
        let layout = Layout::new(&[("verifiers", bits)]).map_err(|_| bad)?;
        Ok(Self {
            relations: relations.to_vec(),
            nodes: nodes.to_vec(),
            count,
            layout,
            shared: None,
            bridge: false,
            fold_profile: prefix::FoldProfile::Standard,
        })
    }

    /// Register SDG2, with one common Keccak proof and one common canopy
    /// lookup argument for the entire graph. Both sides choose this mode.
    pub fn packed(mut self) -> Result<Self, StepError> {
        let shared = axis::Shared::new(&self.relations[0].vk, self.count)?;
        self.shared = Some(shared);
        Ok(self)
    }

    /// Freeze the two-seal transcript under the two-stage extension
    /// schedule. This issues the input to the proposed wrap verifier.
    pub fn bridge(self) -> Result<Self, StepError> {
        if self.count != 2 {
            return Err(StepError::BadStatement("wrap requires exactly two seals"));
        }
        let mut graph = self.packed()?;
        graph.bridge = true;
        Ok(graph)
    }

    fn params(&self) -> Result<dsig_binfield::pcs::BinPcsParams, StepError> {
        if self.bridge {
            wrap::params()
        } else {
            dsig_binfield::pcs::BinPcsParams::for_target(
                self.layout.bit_vars(),
                BinTarget::Classical128,
            )
            .map_err(|_| StepError::Codec)
        }
    }

    fn protocol(&self) -> (&'static [u8], &'static [u8; 4]) {
        if self.bridge {
            (wrap::LABEL, wrap::MAGIC)
        } else if self.shared.is_some() {
            (axis::LABEL, axis::MAGIC)
        } else {
            (LABEL, MAGIC)
        }
    }

    fn prepare(
        &self,
        outputs: &[State],
    ) -> Result<(Vec<u8>, Vec<View<'a>>, Vec<StepStmt>), StepError> {
        if outputs.len() != self.nodes.len() {
            return Err(StepError::Codec);
        }
        let mut views = Vec::new();
        let mut headers = Vec::new();
        let mut statement = Writer::new();
        statement.count(self.nodes.len());
        for (i, &node) in self.nodes.iter().enumerate() {
            let out = outputs[i];
            for x in out {
                statement.word(x);
            }
            match node {
                Node::Seal { from, steps } => {
                    let relation = self.relations[views.len()];
                    let vk = &relation.vk;
                    statement.word(0);
                    statement.part(&vk.step_vk_digest);
                    from.encode(&mut statement);
                    statement.word(steps);
                    let initial = from.value(outputs);
                    let parent = relation.statement(initial, steps, out)?;
                    let header =
                        relation.statement(initial, steps + relation.ports.lanes as u64, out)?;
                    let mut spec = vk.spec.clone();
                    // No extra application step. Keep every predecessor
                    // equation, and pin its entire 17-word statement.
                    spec.link_ranges
                        .retain(|r| r.src_seg != vk.segs.batch && r.dst_seg != vk.segs.batch);
                    let base =
                        vk.layout.word_range(vk.segs.words).start + SW_PARENT_WORDS_LANE * 32;
                    spec.dynamic_positions.extend(base..base + 17);
                    let mut pins = header.to_words().to_vec();
                    pins.extend(parent.to_words());
                    views.push(View {
                        vk,
                        index: views.len(),
                        spec,
                        pins,
                        joins: Vec::new(),
                    });
                    headers.push(header);
                }
                Node::Pair(l, r) => {
                    statement.word(1);
                    l.encode(&mut statement);
                    r.encode(&mut statement);
                }
            }
        }
        let mut ordinal = 0;
        for (i, node) in self.nodes.iter().enumerate() {
            if let Node::Pair(l, r) = *node {
                let view = &mut views[ordinal % self.count];
                let vk = view.vk;
                let at = vk.layout.word_range(vk.segs.keccak).start
                    + (vk.keccak_plan.k_rcpt_b0 + view.joins.len()) * 32;
                let dst = at + STEP_KECCAK_INSTANCES * 32;
                let inputs = (l.value(outputs), r.value(outputs));
                view.spec.dynamic_positions.extend(at..at + 25);
                view.spec.dynamic_positions.extend(dst..dst + 4);
                view.pins.extend(preimage(inputs.0, inputs.1));
                view.pins.extend(outputs[i]);
                view.joins.push(inputs);
                ordinal += 1;
            }
        }
        if self.shared.is_some() {
            for view in &mut views {
                axis::Shared::register(view)?;
            }
        }
        Ok((statement.finish(), views, headers))
    }

    /// Consume opaque sealed receipts, without verifying them natively.
    /// The caller must independently choose the expected root on verification.
    pub fn prove(&self, children: &[&[u8]], seed: [u8; 32]) -> Result<(State, Vec<u8>), StepError> {
        if children.len() != self.count {
            return Err(StepError::BadStatement("wrong seal count"));
        }
        let mut parents = Vec::new();
        let mut outputs = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let y = match *node {
                Node::Seal { .. } => {
                    let child = Transition::decode(children[parents.len()])?;
                    let state = state_to_words(&child.stmt.current_state);
                    parents.push(child.to_parent_input());
                    state
                }
                Node::Pair(l, r) => pair(l.value(&outputs), r.value(&outputs)),
            };
            outputs.push(y);
        }
        let (stmt, views, headers) = self.prepare(&outputs)?;
        let mut words = Vec::with_capacity(self.layout.words());
        for ((view, header), parent) in views.iter().zip(&headers).zip(&parents) {
            let vk = view.vk;
            let mut local = synthesize_application(
                vk,
                header,
                &parent.stmt.current_state,
                &[0; BATCH_WORDS],
                None,
                Some(parent),
            )?;
            for (k, (l, r)) in view.joins.iter().enumerate() {
                let base = vk.layout.word_range(vk.segs.keccak).start
                    + (vk.keccak_plan.k_rcpt_b0 + k) * 32;
                let dest = base + STEP_KECCAK_INSTANCES * 32;
                let (input, result) = permutation(*l, *r);
                local[base..base + 25].copy_from_slice(&input);
                local[dest..dest + 25].copy_from_slice(&result);
            }
            words.extend(local);
        }
        if let Some(axis) = &self.shared {
            axis.populate(&mut words, self.count);
        } else {
            words.resize(self.layout.words(), 0);
        }
        let mut tx = BinTranscript::new(self.protocol().0);
        let mut rng = XofRng::from_seed(seed);
        let mut prover = SlabProver::commit_with_params(
            self.layout.clone(),
            words,
            self.params()?,
            &stmt,
            &mut tx,
        )
        .map_err(|e| StepError::Prover(reason(e)))?;
        let mut w = Writer::new();
        w.tag(self.protocol().1);
        for output in &outputs[..outputs.len() - 1] {
            for &x in output {
                w.word(x);
            }
        }
        if let Some(shared) = &self.shared {
            let (hash, lookup) = prover
                .run(shared, &mut rng, &mut tx)
                .map_err(|e| StepError::Prover(reason(e)))?;
            for bytes in [hash.to_bytes(), lookup.to_bytes()] {
                w.count(bytes.len());
                w.part(&bytes);
            }
            let proofs = if self.count == 2 {
                let fold = binary::Binary {
                    views: &views,
                    boundary: prover.take_claims(),
                };
                prover
                    .run(&fold, &mut rng, &mut tx)
                    .map_err(|e| StepError::Prover(reason(e)))?
            } else {
                views
                    .iter()
                    .map(|view| {
                        prover
                            .run(&axis::Local(view), &mut rng, &mut tx)
                            .map_err(|e| StepError::Prover(reason(e)))
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            for proof in proofs {
                let p = proof.to_bytes();
                w.count(p.len());
                w.part(&p);
            }
        } else {
            for view in &views {
                let row = prover
                    .run(view, &mut rng, &mut tx)
                    .map_err(|e| StepError::Prover(reason(e)))?;
                for part in [
                    row.keccak.to_bytes(),
                    row.canopy.to_bytes(),
                    row.unified.to_bytes(),
                ] {
                    w.count(part.len());
                    w.part(&part);
                }
            }
        }
        let (opening, canopies) = if self.bridge {
            prover
                .open_with_canopy(crate::circuit_layout::CANOPY_DEPTH, &mut tx)
                .map_err(|e| StepError::Prover(reason(e)))?
        } else {
            (
                prover
                    .open(&mut tx)
                    .map_err(|e| StepError::Prover(reason(e)))?,
                vec![],
            )
        };
        let opening = opening.to_bytes();
        w.count(opening.len());
        w.part(&opening);
        for canopy in canopies {
            w.digests(&canopy);
        }
        Ok((*outputs.last().unwrap(), w.finish()))
    }

    pub fn verify(&self, expected: State, bytes: &[u8]) -> Result<(), StepError> {
        self.inspect(expected, bytes, Tail::Native).map(drop)
    }

    /// Verify SDW1 before exposing its public PCS replay for differential
    /// testing. Issuers must not treat a replay as a recursive verdict.
    pub fn inspect_bridge(&self, expected: State, bytes: &[u8]) -> Result<wrap::Replay, StepError> {
        if !self.bridge {
            return Err(StepError::Codec);
        }
        self.inspect(expected, bytes, Tail::Trace)?
            .ok_or(StepError::Codec)
    }

    /// Replace the large SDW1 opening by one SDO1 proof. This needs only
    /// the join receipt. There is no native opening-acceptance premise.
    /// As with `prove`, successful issuance does not imply acceptance.
    pub fn compact(
        &self,
        expected: State,
        bytes: &[u8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let mut output = Vec::new();
        self.inspect(
            expected,
            bytes,
            Tail::Reduce {
                seed,
                output: &mut output,
            },
        )?;
        Ok(output)
    }

    /// Verify the original outer reductions, then bind the resulting
    /// transcript, roots and claim directly to the sampled opening proof.
    /// This remains a terminal join: the prefix is still verified here.
    pub fn verify_compact(
        &self,
        expected: State,
        bytes: &[u8],
        key: &wrap::opening::Key,
    ) -> Result<(), StepError> {
        self.inspect(expected, bytes, Tail::Check(key)).map(drop)
    }

    fn inspect(
        &self,
        expected: State,
        bytes: &[u8],
        tail: Tail<'_>,
    ) -> Result<Option<wrap::Replay>, StepError> {
        let trace = matches!(tail, Tail::Trace);
        let compact = matches!(tail, Tail::Check(_));
        if !self.bridge && !matches!(tail, Tail::Native) {
            return Err(StepError::BadStatement("expected a two-seal bridge"));
        }
        let mut r = Reader::new(bytes);
        r.tag(if compact { COMPACT } else { self.protocol().1 })
            .ok_or(StepError::Codec)?;
        let mut outputs = Vec::with_capacity(self.nodes.len());
        for _ in 1..self.nodes.len() {
            outputs.push([
                r.word().ok_or(StepError::Codec)?,
                r.word().ok_or(StepError::Codec)?,
                r.word().ok_or(StepError::Codec)?,
                r.word().ok_or(StepError::Codec)?,
            ]);
        }
        outputs.push(expected);
        let (statement, views, _) = self.prepare(&outputs)?;
        let mut rows = Vec::new();
        let mut unified = Vec::new();
        let mut final_claim = None;
        let mut combined = None;
        if self.shared.is_some() {
            combined = Some((
                GkrProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?,
                SelfShoutProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?,
            ));
            for _ in 0..self.count {
                unified.push(UnifiedStepProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?);
            }
        } else {
            for _ in 0..self.count {
                rows.push(Row {
                    keccak: GkrProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?,
                    canopy: SelfShoutProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?,
                    unified: UnifiedStepProof::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?,
                });
            }
        }
        let prefix_len = bytes.len() - r.remaining();
        let (commitment, original, suffix) = if compact {
            let root = r.digest().ok_or(StepError::Codec)?;
            let inner = r.digest().ok_or(StepError::Codec)?;
            (
                dsig_binfield::BinCommitment { root },
                None,
                Some((inner, r.rest())),
            )
        } else {
            let opening = SlabOpening::from_bytes(part(&mut r)?).ok_or(StepError::Codec)?;
            let canopies = if self.bridge {
                Some(wrap::read(&mut r, &opening)?)
            } else {
                None
            };
            (opening.commitment.clone(), Some((opening, canopies)), None)
        };
        r.finish().ok_or(StepError::Codec)?;
        let mut tx = BinTranscript::new(self.protocol().0);
        let mut v = SlabVerifier::new_with_params(
            self.layout.clone(),
            &commitment,
            self.params()?,
            &statement,
            &mut tx,
        )
        .map_err(|e| StepError::Verifier(reason(e)))?;
        if trace {
            let mut rec = crate::transcript_tape::TranscriptRecorder::new(wrap::LABEL);
            rec.absorb_const_words(&self.params()?.descriptor_words());
            rec.absorb_const_words(&self.layout.descriptor_words());
            rec.absorb_const_header(&statement);
            rec.absorb_const_digest(&commitment.root);
            rec.absorb_const_word(0);
            let mut native = tx.clone();
            native.absorb_word(b"run", 0);
            let gkr = &combined.as_ref().ok_or(StepError::Codec)?.0;
            crate::keccak_gkr::packed::check_recording(rec, native, gkr)
                .map_err(StepError::Verifier)?;
        }
        if let Some(shared) = &self.shared {
            v.run(shared, &combined.ok_or(StepError::Codec)?, &mut tx)
                .map_err(|e| StepError::Verifier(reason(e)))?;
            if self.count == 2 {
                let fold = binary::Binary {
                    views: &views,
                    boundary: v.take_claims(),
                };
                v.run_custom(&mut tx, |layout, t| {
                    let claims = fold.verify(layout, &unified, t)?;
                    if trace {
                        let [claim] = claims.as_slice() else {
                            return Err("wrong number of joint claims".to_owned());
                        };
                        final_claim = Some(claim.clone());
                    }
                    Ok::<_, String>(claims)
                })
                .map_err(|e| StepError::Verifier(reason(e)))?;
            } else {
                for (view, p) in views.iter().zip(&unified) {
                    v.run(&axis::Local(view), p, &mut tx)
                        .map_err(|e| StepError::Verifier(reason(e)))?;
                }
            }
        } else {
            for (view, row) in views.iter().zip(&rows) {
                v.run(view, row, &mut tx)
                    .map_err(|e| StepError::Verifier(reason(e)))?;
            }
        }
        // SDW1 has exactly one dense-table claim. There is no tiling or
        // claim-batch transcript step between this point and PCS alignment.
        if let Tail::Check(key) = tail {
            let claims = v.take_claims();
            let [claim] = claims.as_slice() else {
                return Err(StepError::Codec);
            };
            let (inner, proof) = suffix.ok_or(StepError::Codec)?;
            tx.align();
            key.verify(tx.state(), &[commitment.root, inner], claim, proof)
                .map_err(StepError::Verifier)?;
            return Ok(None);
        }
        let (opening, canopies) = original.ok_or(StepError::Codec)?;
        if let Tail::Reduce { seed, output } = tail {
            let claims = v.take_claims();
            let [claim] = claims.as_slice() else {
                return Err(StepError::Codec);
            };
            tx.align();
            let state = *tx.state();
            let roots = [commitment.root, opening.pcs.inner_roots[0]];
            let (key, words) =
                wrap::opening::compile(state, claim, &opening, &canopies.ok_or(StepError::Codec)?)
                    .map_err(StepError::Prover)?;
            let proof = key
                .prove(&state, &roots, claim, words, seed)
                .map_err(StepError::Prover)?;
            output.extend_from_slice(&bytes[..prefix_len]);
            output[..4].copy_from_slice(COMPACT);
            for root in roots {
                output.extend(root);
            }
            output.extend(proof);
            return Ok(None);
        }
        let before = trace.then(|| tx.clone());
        v.finish(&opening, &mut tx)
            .map_err(|e| StepError::Verifier(reason(e)))?;
        match (before, canopies) {
            (Some(prefix), Some(c)) => {
                wrap::replay(prefix, tx, opening, c, final_claim.ok_or(StepError::Codec)?).map(Some)
            }
            _ => Ok(None),
        }
    }
}

fn part<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], StepError> {
    let n = r.count().ok_or(StepError::Codec)?;
    r.part(n).ok_or(StepError::Codec)
}

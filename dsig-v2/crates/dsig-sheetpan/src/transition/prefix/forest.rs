//! Collapse independently issued projected histories into one ordered
//! commitment. The receiver chooses the DAG and every state boundary.
//! An evidence edge checks an additional ancestor without executing it.
use super::standard::LayeredVerifier;
use super::*;
const TAG: &[u8; 4] = b"SFT2";

/// One registered segment comprises two consecutive seals. The receipt
/// must be a projection at exactly the requested (positive) depth.
#[derive(Clone, Copy)]
pub struct Segment<'g, 'a> {
    pub graph: &'g Graph<'a>,
    pub depth: usize,
    pub middle: State,
    pub tip: State,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeNode {
    Leaf,
    Join(usize, usize),
    Read(usize, usize),
}
#[derive(Clone, Copy)]
struct Span {
    start: State,
    tip: State,
    steps: u64,
}
struct Branch<'g, 'a> {
    cycle: LayeredVerifier<'g, 'a>,
    outputs: [State; 2],
}
pub struct ProofTree<'g, 'a> {
    branches: Vec<Branch<'g, 'a>>,
    statement: Vec<u8>,
    root: Span,
}

impl<'g, 'a> ProofTree<'g, 'a> {
    /// Every node must be reachable from the last. Each distinct leaf
    /// consumes one proof in node order. Join checks the common frontier
    /// and adds both counts. Read preserves the left execution.
    pub fn register(leaves: &[Segment<'g, 'a>], plan: &[TreeNode]) -> Result<Self, StepError> {
        let bad = || StepError::BadStatement("invalid projected tree");
        if leaves.is_empty() || plan.is_empty() {
            return Err(bad());
        }
        let mut used = vec![false; plan.len()];
        let mut spans: Vec<Span> = Vec::with_capacity(plan.len());
        let mut next = leaves.iter();
        let mut w = Writer::new();
        w.tag(TAG);
        w.count(plan.len());
        for &node in plan {
            let span = match node {
                TreeNode::Leaf => {
                    let leaf = next.next().ok_or_else(bad)?;
                    let [
                        Node::Seal {
                            from: Source::Literal(start),
                            steps: a,
                        },
                        Node::Seal {
                            from: Source::Node(0),
                            steps: b,
                        },
                    ] = leaf.graph.nodes.as_slice()
                    else {
                        return Err(bad());
                    };
                    if leaf.depth == 0 || *a == 0 || *b == 0 {
                        return Err(bad());
                    }
                    w.word(0);
                    w.count(leaf.depth);
                    for state in [*start, leaf.middle, leaf.tip] {
                        for word in state {
                            w.word(word);
                        }
                    }
                    w.word(*a);
                    w.word(*b);
                    Span {
                        start: *start,
                        tip: leaf.tip,
                        steps: a.checked_add(*b).ok_or_else(bad)?,
                    }
                }
                TreeNode::Join(i, j) | TreeNode::Read(i, j) => {
                    let a = *spans.get(i).ok_or_else(bad)?;
                    let b = *spans.get(j).ok_or_else(bad)?;
                    used[i] = true;
                    used[j] = true;
                    let join = matches!(node, TreeNode::Join(..));
                    w.word(if join { 1 } else { 2 });
                    w.count(i);
                    w.count(j);
                    if join {
                        if a.tip != b.start {
                            return Err(bad());
                        }
                        Span {
                            start: a.start,
                            tip: b.tip,
                            steps: a.steps.checked_add(b.steps).ok_or_else(bad)?,
                        }
                    } else {
                        a
                    }
                }
            };
            spans.push(span);
        }
        if next.next().is_some() || used[..plan.len() - 1].contains(&false) {
            return Err(bad());
        }
        let mut branches = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let depth = leaf.depth.checked_add(1).ok_or_else(bad)?;
            branches.push(Branch {
                cycle: leaf.graph.register_layered(depth)?,
                outputs: [leaf.middle, leaf.tip],
            });
        }
        Ok(Self {
            branches,
            statement: w.finish(),
            root: spans.pop().unwrap(),
        })
    }
    pub fn start(&self) -> State {
        self.root.start
    }
    pub fn tip(&self) -> State {
        self.root.tip
    }
    pub fn steps(&self) -> u64 {
        self.root.steps
    }

    /// Synthesize each child verifier independently. No native child
    /// verification or external acceptance bit is used for issuance.
    pub fn prove(&self, children: &[&[u8]], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        if children.len() != self.branches.len() {
            return Err(StepError::BadStatement("tree leaf count"));
        }
        let n = self.branches[0].cycle.key().layout.words();
        let capacity = n
            .checked_mul(
                children
                    .len()
                    .checked_next_power_of_two()
                    .ok_or(StepError::Codec)?,
            )
            .ok_or(StepError::Codec)?;
        let mut words = Vec::with_capacity(capacity);
        let mut public = vec![];
        let mut w = Writer::new();
        w.tag(TAG);
        for (branch, &source) in self.branches.iter().zip(children) {
            let p = branch.cycle.parent(branch.outputs[1], source)?;
            if p.outputs != branch.outputs || p.words.len() != n {
                return Err(StepError::BadStatement("tree branch statement"));
            }
            w.exts(&p.coordinates);
            words.extend(p.words);
            public.push(p.public);
        }
        words.resize(capacity, 0);
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        let proof =
            forest_co::prove(&views, words, &self.statement, seed).map_err(StepError::Prover)?;
        w.part(&proof);
        Ok(w.finish())
    }

    /// Register a different transport for the same tree. Each group
    /// of equal wiring matrices is checked at one sumcheck endpoint.
    pub fn fold_links(&self) -> Result<FoldedLinks<'_, 'g, 'a>, StepError> {
        let plan =
            super::matrix::Plan::new(self.branches.iter().flat_map(|b| b.cycle.link_sources()))
                .map_err(StepError::Verifier)?;
        Ok(FoldedLinks { tree: self, plan })
    }

    pub fn verify(&self, packet: &[u8]) -> Result<(), StepError> {
        self.decide(packet, None)
    }

    fn read_public<'p>(
        &self,
        packet: &'p [u8],
        mut links: Option<&[BinExt]>,
    ) -> Result<(Vec<Vec<u64>>, &'p [u8]), StepError> {
        let mut r = Reader::new(packet);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let mut public = Vec::with_capacity(self.branches.len());
        for branch in &self.branches {
            let coords = r.exts(branch.cycle.query_count()).ok_or(StepError::Codec)?;
            let values = match links {
                Some(all) => {
                    let n = branch.cycle.depth();
                    let (group, rest) = all.split_at_checked(n).ok_or(StepError::Codec)?;
                    links = Some(rest);
                    branch
                        .cycle
                        .folded_values(&branch.outputs, &coords, group)?
                }
                None => branch.cycle.values(&branch.outputs, &coords)?,
            };
            public.push(values);
        }
        if links.is_some_and(|s| !s.is_empty()) {
            return Err(StepError::Codec);
        }
        Ok((public, r.rest()))
    }

    fn decide(&self, packet: &[u8], links: Option<&[BinExt]>) -> Result<(), StepError> {
        let (public, wire) = self.read_public(packet, links)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        forest_co::verify(&views, &self.statement, wire).map_err(StepError::Verifier)
    }

    /// Replace SFF1 arithmetic with a Slab proof over its compiled
    /// verifier. The original PCS opening and public query coordinates
    /// travel with this receipt. No original GKR or sumcheck proof does.
    pub fn wrap_joint(&self, packet: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let (public, wire) = self.read_public(packet, None)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        let proof = forest_co::forest_wrap::issue(&views, &self.statement, wire, seed)
            .map_err(StepError::Prover)?;
        let mut out = packet[..packet.len() - wire.len()].to_vec();
        out.extend(proof);
        Ok(out)
    }

    /// Verify a wrapped forest without access to the source SFF1 proof.
    /// The receiver evaluates the registered matrix queries and both
    /// PCS openings. This is a local wrap, not an induction rule.
    pub fn verify_joint(&self, packet: &[u8]) -> Result<(), StepError> {
        let (public, wire) = self.read_public(packet, None)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        forest_co::forest_wrap::verify(&views, &self.statement, wire).map_err(StepError::Verifier)
    }

    /// Prove the SFJ1 outer PCS verification under an independently
    /// registered terminal key. The SFJ1 source and inner PCS remain.
    pub fn wrap_outer(&self, packet: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let (public, wire) = self.read_public(packet, None)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        let proof = forest_co::forest_cycle::issue(&views, &self.statement, wire, seed)
            .map_err(StepError::Prover)?;
        let mut out = packet[..packet.len() - wire.len()].to_vec();
        out.extend(proof);
        Ok(out)
    }

    /// Check the outer PCS through its recursive component. Native prefix
    /// replay and the retained inner PCS are explicit remaining work.
    pub fn verify_outer(&self, packet: &[u8]) -> Result<(), StepError> {
        let (public, wire) = self.read_public(packet, None)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        forest_co::forest_cycle::verify(&views, &self.statement, wire).map_err(StepError::Verifier)
    }

    /// Diagnostic for a real SFT2 receipt. Compile the complete SFF1
    /// transcript and arithmetic, check the witness and continue the PCS
    /// at its single terminal claim. Public matrix queries and the final
    /// PCS are evaluated directly. This method does not issue a new proof.
    pub fn check_joint(&self, packet: &[u8]) -> Result<String, StepError> {
        let (public, wire) = self.read_public(packet, None)?;
        let views: Vec<_> = self
            .branches
            .iter()
            .zip(&public)
            .map(|(b, p)| (b.cycle.key(), p.as_slice()))
            .collect();
        forest_co::check_joint(&views, &self.statement, wire).map_err(StepError::Verifier)
    }
}

/// Carries the same public coordinates and forest proof, plus a
/// separately decided sumcheck over each repeated link matrix.
pub struct FoldedLinks<'t, 'g, 'a> {
    tree: &'t ProofTree<'g, 'a>,
    plan: super::matrix::Plan<'t>,
}
const LINK_TAG: &[u8; 4] = b"SFM1";

impl FoldedLinks<'_, '_, '_> {
    /// Matrix dimension and live occurrences, in canonical ID order.
    pub fn groups(&self) -> Vec<(usize, usize)> {
        self.plan.summary()
    }
    pub fn overhead(&self) -> usize {
        8 + self.plan.bytes()
    }

    fn coords(&self, source: &[u8]) -> Result<Vec<BinExt>, StepError> {
        let mut r = Reader::new(source);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let n = self
            .tree
            .branches
            .iter()
            .map(|b| b.cycle.query_count())
            .sum();
        let coords = r.exts(n).ok_or(StepError::Codec)?;
        r.tag(b"SFF1").ok_or(StepError::Codec)?;
        Ok(coords)
    }

    /// Anyone holding the receipt can issue this alternative encoding.
    /// Issuance neither needs a witness archive nor decides the receipt.
    pub fn prove(&self, source: &[u8]) -> Result<Vec<u8>, StepError> {
        let coords = self.coords(source)?;
        let advice = self
            .plan
            .issue(&self.tree.statement, source, &coords)
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(LINK_TAG);
        w.part(&advice);
        w.part(source);
        Ok(w.finish())
    }

    pub fn verify(&self, packet: &[u8]) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        r.tag(LINK_TAG).ok_or(StepError::Codec)?;
        let advice = r.part(self.plan.bytes()).ok_or(StepError::Codec)?;
        let source = r.rest();
        let coords = self.coords(source)?;
        let links = self
            .plan
            .decide(&self.tree.statement, source, &coords, advice)
            .map_err(StepError::Verifier)?;
        self.tree.decide(source, Some(&links))
    }
}

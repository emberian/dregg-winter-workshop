//! Catena open-hypergraph kernels mounted on [`PrefixRadixUmem`] frames, and continual learning
//! whose committed weights persist across episodes in one prefix of the tree.
//!
//! **Kernel steps.** A [`CatenaMount`] places each page of a [`UmemProgram`] (a Catena region
//! kernel with coeffect-typed ports, `dsig_hypergraph::umem_ports`) at a prefix of the tree: ROM
//! pages are `RoShoutPage` leaves, RAM pages `RwTwistPage` leaves, each committing to its page
//! image ([`page_commit`]). A [`CatenaFrameStep`] opens exactly those leaves and carries every
//! other maximal subtree as a `50 B` `BlindSibling` ([`frame_view`]); [`verify_frame_step`]
//! checks the opened images against the leaves and the view against the pre-root, verifies the
//! `Optic + Shout` step (bound to the mount, the pre-root and the caller's context), rewrites the
//! RAM leaves and returns the post-root. The program's port typing (no write to a ROM page, one
//! reader and one writer per RAM cell, no copy of a one-shot value) was checked when the program
//! was built, so an ill-typed kernel has no mount.
//!
//! **Learning episodes.** A [`ContinualLearner`] pins a chain kernel (`K` committed SGD steps,
//! `dsig_hypergraph::kernel_receipt::ChainedLearningReceipt`) to one prefix. The leaf there is an
//! `RwTwistPage` whose commitment binds the kernel, the episode number, a salt and the weights
//! ([`weights_commit`]). Episode `e` proves `W_e -> W_{e+1}` with both ends revealed to its
//! verifier ([`Reveal`] `initial` and `last`): [`verify_episode`] accepts only if the revealed
//! `W_e` with the episode's pre-salt is the commitment in the pre-root's leaf (continuity), the
//! receipt names the pinned kernel, and the proof verifies for a context binding the prefix, the
//! episode number and the pre-root; the post-root holds `W_{e+1}` under the post-salt at episode
//! `e + 1`. A receipt cannot start from an older leaf (the leaf has moved on, and the episode
//! number is in the commitment, so even equal weights do not collide), cannot be replayed on
//! another root (the context names it), and cannot name another kernel.
//!
//! A [`UmemTimeline`] is a verifier's running state: the current root and episode. It accepts
//! kernel steps and learning episodes in any interleaving, each from the root the previous one
//! produced.
//!
//! What a verifier sees: the opened page images of a kernel step (they are public inputs of the
//! `Optic + Shout` receipt anyway) and, at an episode boundary, the weights that end one episode
//! and start the next. The weights between the ends of an episode stay committed. The tree's
//! roots reveal neither (every page commitment of a learning leaf is salted). Keeping the
//! boundary weights hidden as well needs a commitment that one chain proof can open for the
//! next, which `ChainedLearningReceipt` does not offer: each chain commits its own `W_0`.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_hypergraph::chained_training::{Example, Reveal};
use dsig_hypergraph::kernel_receipt::{
    ChainKernel, ChainedLearningReceipt, KernelDigest, prove_chained_learning, verify_chained_learning,
};
use dsig_hypergraph::umem_ports::{
    PageDecl, PageKind, PortError, UmemProgram, UmemStepReceipt, prove_umem_step, verify_umem_step,
};

use crate::bushel_host::{Digest50, digest50, words_bytes};
use crate::prefix_umem::{BitPrefix, BlindSiblingOpening, PrefixRadixUmem, PrefixUmemError, UmemRegionSlot};

/// Why a mount, a step or an episode was refused. Nothing changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatenaUmemError {
    Umem(PrefixUmemError),
    Port(PortError),
    /// The mount does not give one prefix per page, or two of its prefixes overlap.
    Mount(&'static str),
    /// A root, a view or a leaf is not the one the statement needs.
    Frame(&'static str),
    /// The episode is not the next one.
    Episode { expected: u64, found: u64 },
    /// The receipt names another kernel than the learner pins.
    KernelPin,
    /// The episode does not start from the weights committed in the pre-root.
    WeightContinuity,
    /// The chain does not reveal both end weights, or they have the wrong length.
    Reveal,
    /// The chain proof was refused or could not be made.
    Learning(String),
}

impl core::fmt::Display for CatenaUmemError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Umem(e) => write!(f, "umem: {e}"),
            Self::Port(e) => write!(f, "ports: {e}"),
            Self::Mount(m) => write!(f, "mount: {m}"),
            Self::Frame(m) => write!(f, "frame: {m}"),
            Self::Episode { expected, found } => write!(f, "episode {found}, expected {expected}"),
            Self::KernelPin => write!(f, "the receipt names another kernel than the pinned one"),
            Self::WeightContinuity => write!(f, "the episode does not start from the committed weights"),
            Self::Reveal => write!(f, "the chain must reveal both end weights"),
            Self::Learning(e) => write!(f, "learning: {e}"),
        }
    }
}

impl std::error::Error for CatenaUmemError {}

impl From<PrefixUmemError> for CatenaUmemError {
    fn from(e: PrefixUmemError) -> Self {
        Self::Umem(e)
    }
}

impl From<PortError> for CatenaUmemError {
    fn from(e: PortError) -> Self {
        Self::Port(e)
    }
}

// ---------------------------------------------------------------------------------------------
// Frames
// ---------------------------------------------------------------------------------------------

/// The commitment of a page image of a kernel step.
pub fn page_commit(decl: PageDecl, words: &[u64]) -> Digest50 {
    let kind = match decl.kind {
        PageKind::Rom => 0u8,
        PageKind::Ram => 1u8,
    };
    digest50(b"bushel.umem.catena.page.v1", &[&[kind, decl.log_words], &words_bytes(words)])
}

/// The leaf a page image occupies: `RoShoutPage` for ROM, `RwTwistPage` (no Twist root: the
/// image is opened, not Twist-committed) for RAM.
pub fn page_slot(decl: PageDecl, words: &[u64]) -> UmemRegionSlot {
    let commit = page_commit(decl, words);
    match decl.kind {
        PageKind::Rom => UmemRegionSlot::RoShoutPage { log_words: decl.log_words, table_commit: commit },
        PageKind::Ram => UmemRegionSlot::RwTwistPage { log_words: decl.log_words, page_commit: commit, twist_root: None },
    }
}

fn check_disjoint(prefixes: &[BitPrefix]) -> Result<(), PrefixUmemError> {
    for (i, a) in prefixes.iter().enumerate() {
        if prefixes[i + 1..].iter().any(|b| !a.is_disjoint_from(b)) {
            return Err(PrefixUmemError::PrefixesNotDisjoint);
        }
    }
    Ok(())
}

/// The view of `tree` that opens the leaves at `active` (pairwise disjoint) and blinds every
/// maximal subtree holding none of them. Same root as `tree`.
pub fn frame_view(
    tree: &PrefixRadixUmem,
    active: &[BitPrefix],
) -> Result<(PrefixRadixUmem, Vec<BlindSiblingOpening>), PrefixUmemError> {
    fn go(
        node: &PrefixRadixUmem,
        path: &mut Vec<bool>,
        active: &[BitPrefix],
        siblings: &mut Vec<BlindSiblingOpening>,
    ) -> Result<PrefixRadixUmem, PrefixUmemError> {
        let here = BitPrefix(path.clone());
        if active.contains(&here) {
            return match node {
                PrefixRadixUmem::Leaf(_) => Ok(node.clone()),
                _ => Err(PrefixUmemError::UnexpectedSlotKind("an active prefix must hold a page leaf")),
            };
        }
        if !active.iter().any(|a| here.is_prefix_of(a)) {
            let h = node.root();
            siblings.push(BlindSiblingOpening { sibling_prefix: here, sibling_root: h });
            return Ok(PrefixRadixUmem::BlindSibling(h));
        }
        let PrefixRadixUmem::Branch { left, right } = node else {
            return Err(PrefixUmemError::PrefixNotResolvable);
        };
        path.push(false);
        let l = go(left, path, active, siblings)?;
        path.pop();
        path.push(true);
        let r = go(right, path, active, siblings)?;
        path.pop();
        Ok(PrefixRadixUmem::branch(l, r))
    }
    check_disjoint(active)?;
    let mut siblings = Vec::new();
    let view = go(tree, &mut Vec::new(), active, &mut siblings)?;
    Ok((view, siblings))
}

/// The number of `BlindSibling` nodes of a view.
pub fn blind_siblings(view: &PrefixRadixUmem) -> usize {
    match view {
        PrefixRadixUmem::BlindSibling(_) => 1,
        PrefixRadixUmem::Branch { left, right } => blind_siblings(left) + blind_siblings(right),
        PrefixRadixUmem::Empty | PrefixRadixUmem::Leaf(_) => 0,
    }
}

/// `view` must be exactly the minimal frame of `active` over itself: nothing outside the active
/// leaves is opened.
fn check_minimal(view: &PrefixRadixUmem, active: &[BitPrefix]) -> Result<(), CatenaUmemError> {
    let (again, _) = frame_view(view, active)?;
    if again != *view {
        return Err(CatenaUmemError::Frame("the view opens more than the active leaves"));
    }
    Ok(())
}

/// A [`UmemProgram`] with the prefix of each of its pages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaMount {
    pub program: UmemProgram,
    pub prefixes: Vec<BitPrefix>,
}

impl CatenaMount {
    pub fn new(program: UmemProgram, prefixes: Vec<BitPrefix>) -> Result<Self, CatenaUmemError> {
        if prefixes.len() != program.ports.pages.len() {
            return Err(CatenaUmemError::Mount("one prefix per page"));
        }
        check_disjoint(&prefixes).map_err(|_| CatenaUmemError::Mount("page prefixes overlap"))?;
        Ok(Self { program, prefixes })
    }

    /// The program and where its pages are.
    pub fn digest(&self) -> Digest50 {
        let pfx: Vec<u8> = self.prefixes.iter().flat_map(BitPrefix::canonical_bytes).collect();
        digest50(b"bushel.umem.catena.mount.v1", &[&self.program.digest(), &pfx])
    }

    /// `tree` with the page images `pages` installed at the mount's prefixes.
    pub fn install(&self, tree: &PrefixRadixUmem, pages: &[Vec<u64>]) -> Result<PrefixRadixUmem, CatenaUmemError> {
        if pages.len() != self.prefixes.len() {
            return Err(CatenaUmemError::Mount("one image per page"));
        }
        let mut t = tree.clone();
        for ((p, decl), img) in self.prefixes.iter().zip(&self.program.ports.pages).zip(pages) {
            if img.len() != decl.words() {
                return Err(CatenaUmemError::Mount("page image length"));
            }
            t = t.set_at(p, PrefixRadixUmem::Leaf(page_slot(*decl, img)))?;
        }
        Ok(t)
    }

    fn check_leaves(&self, tree: &PrefixRadixUmem, pages: &[Vec<u64>]) -> Result<(), CatenaUmemError> {
        if pages.len() != self.prefixes.len() {
            return Err(CatenaUmemError::Frame("one image per page"));
        }
        for ((p, decl), img) in self.prefixes.iter().zip(&self.program.ports.pages).zip(pages) {
            match tree.get_at(p) {
                Some(PrefixRadixUmem::Leaf(slot)) if *slot == page_slot(*decl, img) => {}
                _ => return Err(CatenaUmemError::Frame("a page image is not the leaf at its prefix")),
            }
        }
        Ok(())
    }
}

/// One proved kernel step on a frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaFrameStep {
    pub pre_root: Digest50,
    pub post_root: Digest50,
    /// The pre-state with the mount's leaves open and every other subtree blind.
    pub view: PrefixRadixUmem,
    /// The opened page images, in the program's page order.
    pub pages: Vec<Vec<u64>>,
    pub receipt: UmemStepReceipt,
}

fn step_context(mount: &CatenaMount, pre_root: &Digest50, context: &[u8]) -> Digest50 {
    digest50(b"bushel.umem.catena.step.context.v1", &[&mount.digest(), pre_root, context])
}

/// Run the mounted kernel on the pages at its prefixes in `tree` and prove the step for
/// `context`. Returns the post-tree.
pub fn prove_frame_step(
    mount: &CatenaMount,
    tree: &PrefixRadixUmem,
    pages: &[Vec<u64>],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(PrefixRadixUmem, CatenaFrameStep), CatenaUmemError> {
    mount.check_leaves(tree, pages)?;
    let pre_root = tree.root();
    let (view, _) = frame_view(tree, &mount.prefixes)?;
    let (post_pages, receipt) =
        prove_umem_step(&mount.program, pages, &step_context(mount, &pre_root, context), rng)?;
    let post = mount.install(tree, &post_pages)?;
    let step = CatenaFrameStep { pre_root, post_root: post.root(), view, pages: pages.to_vec(), receipt };
    Ok((post, step))
}

/// Accept iff `step` is a proved run of the mounted kernel on the state `pre_root` for
/// `context`. Returns the post-root and the post-view.
pub fn verify_frame_step(
    mount: &CatenaMount,
    pre_root: &Digest50,
    step: &CatenaFrameStep,
    context: &[u8],
) -> Result<(Digest50, PrefixRadixUmem), CatenaUmemError> {
    if step.pre_root != *pre_root || step.view.root() != *pre_root {
        return Err(CatenaUmemError::Frame("the view is not of the pre-root"));
    }
    check_minimal(&step.view, &mount.prefixes)?;
    mount.check_leaves(&step.view, &step.pages)?;
    let post_pages = verify_umem_step(&mount.program, &step.pages, &step.receipt, &step_context(mount, pre_root, context))?;
    let post_view = mount.install(&step.view, &post_pages)?;
    if post_view.root() != step.post_root {
        return Err(CatenaUmemError::Frame("the post-root is not the step's"));
    }
    Ok((step.post_root, post_view))
}

// ---------------------------------------------------------------------------------------------
// Continual learning across episodes
// ---------------------------------------------------------------------------------------------

/// A chain kernel pinned to the prefix that holds its weights.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinualLearner {
    pub prefix: BitPrefix,
    pub kernel: ChainKernel,
}

/// The commitment of the weights a learning leaf holds before episode `episode`.
pub fn weights_commit(kernel: &KernelDigest, episode: u64, salt: &[u8; 32], weights: &[Fp]) -> Digest50 {
    let w: Vec<u8> = weights.iter().flat_map(|x| x.to_bytes()).collect();
    digest50(b"bushel.umem.catena.weights.v1", &[kernel, &episode.to_le_bytes(), salt, &w])
}

fn log_words(n: usize) -> u8 {
    if n <= 1 { 0 } else { (usize::BITS - (n - 1).leading_zeros()) as u8 }
}

/// One learning episode `W_e -> W_{e+1}` on a frame that opens only the learner's leaf.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LearningEpisode {
    pub episode: u64,
    pub pre_root: Digest50,
    pub post_root: Digest50,
    pub view: PrefixRadixUmem,
    pub pre_salt: [u8; 32],
    pub post_salt: [u8; 32],
    pub receipt: ChainedLearningReceipt,
}

impl ContinualLearner {
    pub fn kernel_digest(&self) -> KernelDigest {
        self.kernel.digest()
    }

    /// The leaf holding `weights` under `salt` before episode `episode`.
    pub fn leaf(&self, episode: u64, salt: &[u8; 32], weights: &[Fp]) -> PrefixRadixUmem {
        PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage {
            log_words: log_words(self.kernel.step.n_params()),
            page_commit: weights_commit(&self.kernel_digest(), episode, salt, weights),
            twist_root: None,
        })
    }

    /// `tree` with `w0` installed at the learner's prefix as the weights before episode 0.
    pub fn install(&self, tree: &PrefixRadixUmem, w0: &[Fp], salt: &[u8; 32]) -> Result<PrefixRadixUmem, CatenaUmemError> {
        if w0.len() != self.kernel.step.n_params() {
            return Err(CatenaUmemError::Reveal);
        }
        Ok(tree.set_at(&self.prefix, self.leaf(0, salt, w0))?)
    }

    fn context(&self, episode: u64, pre_root: &Digest50) -> Digest50 {
        digest50(
            b"bushel.umem.catena.episode.context.v1",
            &[&self.prefix.canonical_bytes(), &self.kernel_digest(), &episode.to_le_bytes(), pre_root],
        )
    }
}

/// Run episode `episode` (`examples.len()` SGD steps) from `w_pre` (held under `pre_salt`) on
/// `tree` and prove it. Returns the post-tree, the episode and the new weights with their salt.
/// The prover does not check that `w_pre` is what `tree` holds; the verifier does.
pub fn prove_episode(
    learner: &ContinualLearner,
    tree: &PrefixRadixUmem,
    episode: u64,
    w_pre: &[Fp],
    pre_salt: [u8; 32],
    examples: &[Example],
    rng: &mut XofRng,
) -> Result<(PrefixRadixUmem, LearningEpisode, Vec<Fp>, [u8; 32]), CatenaUmemError> {
    let pre_root = tree.root();
    let (view, _) = frame_view(tree, core::slice::from_ref(&learner.prefix))?;
    let reveal = Reveal { initial: true, last: true };
    let (weights, receipt) =
        prove_chained_learning(&learner.kernel, w_pre, examples, reveal, &learner.context(episode, &pre_root), rng)
            .map_err(|e| CatenaUmemError::Learning(e.to_string()))?;
    let w_post = weights.last().cloned().ok_or(CatenaUmemError::Reveal)?;
    let mut post_salt = [0u8; 32];
    rng.fill(&mut post_salt);
    let post = tree.set_at(&learner.prefix, learner.leaf(episode + 1, &post_salt, &w_post))?;
    let ep = LearningEpisode { episode, pre_root, post_root: post.root(), view, pre_salt, post_salt, receipt };
    Ok((post, ep, w_post, post_salt))
}

/// Accept iff `ep` is episode `expected` of `learner` from `pre_root`: it starts from the weights
/// the pre-root commits at the learner's prefix, its chain of the pinned kernel verifies, and
/// its post-root commits the weights the chain ends with at episode `expected + 1`. Returns the
/// post-root.
pub fn verify_episode(
    learner: &ContinualLearner,
    pre_root: &Digest50,
    expected: u64,
    ep: &LearningEpisode,
) -> Result<Digest50, CatenaUmemError> {
    if ep.episode != expected {
        return Err(CatenaUmemError::Episode { expected, found: ep.episode });
    }
    if ep.pre_root != *pre_root || ep.view.root() != *pre_root {
        return Err(CatenaUmemError::Frame("the view is not of the pre-root"));
    }
    check_minimal(&ep.view, core::slice::from_ref(&learner.prefix))?;
    if ep.receipt.kernel != learner.kernel_digest() {
        return Err(CatenaUmemError::KernelPin);
    }
    let n = learner.kernel.step.n_params();
    let (Some(w_pre), Some(w_post)) = (&ep.receipt.proof.initial, &ep.receipt.proof.last) else {
        return Err(CatenaUmemError::Reveal);
    };
    if w_pre.len() != n || w_post.len() != n {
        return Err(CatenaUmemError::Reveal);
    }
    if ep.view.get_at(&learner.prefix) != Some(&learner.leaf(expected, &ep.pre_salt, w_pre)) {
        return Err(CatenaUmemError::WeightContinuity);
    }
    verify_chained_learning(&learner.kernel, &ep.receipt, &learner.context(expected, pre_root))
        .map_err(|e| CatenaUmemError::Learning(e.to_string()))?;
    let post_view = ep.view.set_at(&learner.prefix, learner.leaf(expected + 1, &ep.post_salt, w_post))?;
    if post_view.root() != ep.post_root {
        return Err(CatenaUmemError::Frame("the post-root is not the episode's"));
    }
    Ok(ep.post_root)
}

/// A verifier's running state over one tree: its current root and the next learning episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTimeline {
    pub learner: ContinualLearner,
    pub root: Digest50,
    pub episode: u64,
}

impl UmemTimeline {
    pub fn new(learner: ContinualLearner, genesis: Digest50) -> Self {
        Self { learner, root: genesis, episode: 0 }
    }

    /// Advance by a learning episode.
    pub fn accept_episode(&mut self, ep: &LearningEpisode) -> Result<(), CatenaUmemError> {
        self.root = verify_episode(&self.learner, &self.root, self.episode, ep)?;
        self.episode += 1;
        Ok(())
    }

    /// Advance by a kernel step. The mount may not touch the learner's prefix.
    pub fn accept_step(&mut self, mount: &CatenaMount, step: &CatenaFrameStep, context: &[u8]) -> Result<(), CatenaUmemError> {
        if mount.prefixes.iter().any(|p| !p.is_disjoint_from(&self.learner.prefix)) {
            return Err(CatenaUmemError::Mount("the mount overlaps the learner's prefix"));
        }
        self.root = verify_frame_step(mount, &self.root, step, context)?.0;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use dsig_hypergraph::kernel_receipt::pinned;
    use dsig_hypergraph::umem_ports::{Cell, InPort, group_delta};

    use super::*;

    const ARGS: [u64; 18] = [7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];

    fn p(bits: &[u8]) -> BitPrefix {
        BitPrefix::from_bits(bits.iter().map(|&b| b == 1).collect::<Vec<_>>())
    }

    /// `[0,0]` sensory ROM, `[0,1]` weight ROM, `[1,0]` learned weights, `[1,1,0]` state RAM,
    /// `[1,1,1,0]` inbox RAM, `[1,1,1,1]` the vault.
    fn skeleton() -> PrefixRadixUmem {
        let e = || PrefixRadixUmem::Empty;
        let b = PrefixRadixUmem::branch;
        let vault = PrefixRadixUmem::Leaf(UmemRegionSlot::SaltedSparseMap { map_root: [9; 50] });
        b(b(e(), e()), b(e(), b(e(), b(e(), vault))))
    }

    fn mount() -> CatenaMount {
        let program = UmemProgram::new(pinned::catena_group_delta().unwrap(), group_delta::ports()).unwrap();
        CatenaMount::new(program, vec![p(&[0, 0]), p(&[0, 1]), p(&[1, 1, 0]), p(&[1, 1, 1, 0])]).unwrap()
    }

    fn learner() -> ContinualLearner {
        ContinualLearner { prefix: p(&[1, 0]), kernel: pinned::lora_memory().unwrap() }
    }

    fn examples(k: u64, learner: &ContinualLearner) -> Vec<Example> {
        let s = &learner.kernel.step.step;
        (0..2u64)
            .map(|j| Example {
                x: (0..s.n_data as u64).map(|i| Fp::new(2 + i + j + k)).collect(),
                target: (0..s.n_out as u64).map(|i| Fp::new(40 + 3 * i + j + 5 * k)).collect(),
            })
            .collect()
    }

    #[test]
    fn a_kernel_step_and_two_learning_episodes_advance_one_root() {
        let (m, l) = (mount(), learner());
        let mut rng = XofRng::from_seed([3; 32]);
        let w0: Vec<Fp> = (0..l.kernel.step.n_params() as u64).map(|i| Fp::new(1 + i % 5)).collect();
        let salt0 = [7u8; 32];
        let pages = group_delta::pages(&ARGS);
        let tree0 = l.install(&m.install(&skeleton(), &pages).unwrap(), &w0, &salt0).unwrap();
        let mut timeline = UmemTimeline::new(l.clone(), tree0.root());

        // Episode 0: W_0 -> W_1, framed by the two blinded siblings [0] and [1,1].
        let (tree1, ep0, w1, salt1) = prove_episode(&l, &tree0, 0, &w0, salt0, &examples(0, &l), &mut rng).unwrap();
        assert_eq!(blind_siblings(&ep0.view), 2);
        assert_ne!(w1, w0);
        let mut replayed = timeline.clone();
        timeline.accept_episode(&ep0).unwrap();
        assert_eq!(timeline.root, tree1.root());

        // The Catena kernel reads sensory and weight ROM, rewrites its state, burns its inbox;
        // the learned weights and the vault are blind.
        let (tree2, step) = prove_frame_step(&m, &tree1, &pages, b"turn", &mut rng).unwrap();
        assert_eq!(blind_siblings(&step.view), 2);
        timeline.accept_step(&m, &step, b"turn").unwrap();
        assert_eq!(timeline.root, tree2.root());
        assert_eq!(tree2.get_at(&l.prefix), tree1.get_at(&l.prefix));

        // Episode 1 resumes from the committed W_1 (not from the receipt of episode 0).
        let (tree3, ep1, w2, _) = prove_episode(&l, &tree2, 1, &w1, salt1, &examples(1, &l), &mut rng).unwrap();
        assert_ne!(w2, w1);
        let at2 = timeline.clone();
        timeline.accept_episode(&ep1).unwrap();
        assert_eq!((timeline.root, timeline.episode), (tree3.root(), 2));

        // Rollback: episode 1 trained from W_0 instead of the committed W_1.
        let (_, rollback, _, _) = prove_episode(&l, &tree2, 1, &w0, salt0, &examples(1, &l), &mut rng).unwrap();
        assert_eq!(at2.clone().accept_episode(&rollback), Err(CatenaUmemError::WeightContinuity));
        // The right weights under the wrong salt are another commitment.
        let (_, salted, _, _) = prove_episode(&l, &tree2, 1, &w1, salt0, &examples(1, &l), &mut rng).unwrap();
        assert_eq!(at2.clone().accept_episode(&salted), Err(CatenaUmemError::WeightContinuity));
        // Replays: episode 0 again after it was accepted, and episode 1 on a stale root.
        assert_eq!(at2.clone().accept_episode(&ep0), Err(CatenaUmemError::Episode { expected: 1, found: 0 }));
        assert!(matches!(replayed.clone().accept_episode(&ep1), Err(CatenaUmemError::Episode { .. })));
        let mut renumbered = ep0.clone();
        renumbered.episode = 1;
        assert!(matches!(at2.clone().accept_episode(&renumbered), Err(CatenaUmemError::Frame(_))));
        // A receipt naming another kernel, a receipt that hides its end weights.
        let mut other_kernel = ep1.clone();
        other_kernel.receipt.kernel[0] ^= 1;
        assert_eq!(at2.clone().accept_episode(&other_kernel), Err(CatenaUmemError::KernelPin));
        let mut hidden = ep1.clone();
        hidden.receipt.proof.last = None;
        assert_eq!(at2.clone().accept_episode(&hidden), Err(CatenaUmemError::Reveal));
        // Claiming other post weights than the chain ended with.
        let mut wrong_post = ep1.clone();
        wrong_post.post_salt[0] ^= 1;
        assert!(matches!(at2.clone().accept_episode(&wrong_post), Err(CatenaUmemError::Frame(_))));
        // An episode whose view opens the vault too.
        let mut nosy = ep1.clone();
        nosy.view = frame_view(&tree2, &[l.prefix.clone(), p(&[1, 1, 1, 1])]).unwrap().0;
        assert!(matches!(at2.clone().accept_episode(&nosy), Err(CatenaUmemError::Frame(_))));

        // The kernel step replayed on a later root, or for another context.
        assert!(matches!(timeline.clone().accept_step(&m, &step, b"turn"), Err(CatenaUmemError::Frame(_))));
        let mut at1 = UmemTimeline { learner: l.clone(), root: tree1.root(), episode: 1 };
        assert!(matches!(at1.clone().accept_step(&m, &step, b"other turn"), Err(CatenaUmemError::Port(_))));
        // Opened images that are not the leaves.
        let mut forged = step.clone();
        forged.pages[group_delta::WEIGHTS as usize][0] += 1;
        assert!(matches!(at1.clone().accept_step(&m, &forged, b"turn"), Err(CatenaUmemError::Frame(_))));
        at1.accept_step(&m, &step, b"turn").unwrap();
        // A mount over the learner's prefix.
        let over = CatenaMount::new(m.program.clone(), vec![p(&[0, 0]), p(&[0, 1]), p(&[1, 0]), p(&[1, 1, 1, 0])]).unwrap();
        assert_eq!(replayed.accept_step(&over, &step, b"turn"), Err(CatenaUmemError::Mount("the mount overlaps the learner's prefix")));
    }

    #[test]
    fn an_ill_typed_kernel_has_no_mount() {
        // The Gated-DeltaNet state fans out inside the kernel: as a one-shot RAM port it is
        // refused before any page is touched.
        let mut ports = group_delta::ports();
        ports.inputs[10] = InPort::RamOnce(Cell::new(group_delta::STATE, 0));
        assert_eq!(
            UmemProgram::new(pinned::catena_group_delta().unwrap(), ports).unwrap_err(),
            PortError::Fanout { input: 10, uses: 2 }
        );
        // Overlapping page prefixes.
        let program = mount().program;
        assert!(matches!(
            CatenaMount::new(program, vec![p(&[0]), p(&[0, 1]), p(&[1, 1, 0]), p(&[1, 1, 1, 0])]),
            Err(CatenaUmemError::Mount(_))
        ));
    }
}

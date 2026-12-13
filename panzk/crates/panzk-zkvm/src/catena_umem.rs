//! Catena open-hypergraph kernels mounted on [`PrefixRadixUmem`] frames, and continual learning
//! whose committed weights persist across episodes in one prefix of the tree.
//!
//! **Kernel steps.** A [`CatenaMount`] places each page of a [`UmemProgram`] (a Catena region
//! kernel with coeffect-typed ports, `dsig_hypergraph::umem_ports`) at a prefix of the tree: ROM
//! pages are `RoShoutPage` leaves, RAM pages `RwTwistPage` leaves. A [`CatenaFrameStep`] opens
//! exactly those leaves and carries every other maximal subtree as a `50 B` `BlindSibling`
//! ([`frame_view`]); [`verify_frame_step`] checks the openings against the leaves and the view
//! against the pre-root, verifies the `Optic + Shout` step (bound to the mount, the pre-root and
//! the caller's context), rewrites the RAM leaves and returns the post-root. The program's port
//! typing (no write to a ROM page, one reader and one writer per RAM cell, no copy of a one-shot
//! value) was checked when the program was built, so an ill-typed kernel has no mount.
//!
//! **Page modes.** A page is mounted [`PageMode::Open`], [`PageMode::Anchored`] or
//! [`PageMode::Veiled`].
//!
//! * An open page's leaf commits its whole image ([`page_commit`]) and a step shows the image.
//! * A veiled page's leaf commits a *carried commitment* of the page's words: a zero-knowledge
//!   WHIR commitment and the claims its one opening must include
//!   (`dsig_hypergraph::veiled_region`). A step shows no word of a veiled page, ported or not,
//!   before or after: the kernel is proved by the masked region prover over the committed
//!   cells, the step opens each pre-commitment once and hands on a fresh commitment of each
//!   post-page. The outputs a kernel emits, and the ported words of the step's open and
//!   anchored pages, stay public. A veiled step costs time linear in the size of its veiled
//!   pages, read-only ones included (each is re-committed).
//! * An anchored page's leaf commits a Merkle tree with one *cell anchor* per word
//!   ([`cell_anchor`]): `TurboSHAKE256("BLIND_PORT_V1" || word || salt_256)[..50]`, the one-word
//!   blinded-port anchor of `dsig_slab::blinded_port`. A step opens only the cells its ports
//!   name (word, salt, and the Merkle siblings of the rest); every other cell of the page stays
//!   behind its salted anchor, on ROM and RAM pages alike. Each RAM cell a step touches is
//!   re-anchored under a fresh salt, and the post salts are bound into the proof's context, so
//!   whoever relays a step cannot re-salt the page under salts its owner does not hold.
//!
//!   The anchor is the format the Lean leg circuit `Dsig.Category.BlindedPortSlabEmit.blindedPortLeg`
//!   enforces inside a `GF(2)^64` `ZkSlab` proof, so a binary-field proof (a `UmemTwistZk` turn
//!   whose port word is wired to a leg) can make statements about an anchored cell without opening
//!   it, and the `F_p` kernel step and that proof meet at one `50 B` value.
//!
//!   What an anchored page does not hide: the words at the ported cells, before and after the
//!   step, from that step's verifier. The anchor is a hash, so no proof over `F_p` speaks about
//!   the word behind it; a page whose ported words must stay hidden is mounted veiled.
//!
//! **Learning episodes.** A [`ContinualLearner`] pins a chain kernel (`K` committed SGD steps)
//! to one prefix. The leaf there is an `RwTwistPage` whose commitment binds the kernel, the
//! episode number and the *carried commitment* of the weights ([`weights_commit`]): a hiding WHIR
//! commitment of `W_e` with the claims its one opening must include
//! (`dsig_hypergraph::chained_training::SegmentCarry`, with its lineage). Episode `e` is a
//! `CarriedLearningReceipt`: it opens the carried commitment as its `C(W_0)`, proves `K` SGD
//! steps, and hands on a fresh commitment of `W_{e+1}`, proved equal to the chain's last at a
//! Fiat–Shamir point. [`verify_episode`] accepts only if the leaf of the pre-root is the
//! commitment the receipt starts from (continuity), the receipt names the pinned kernel, and the
//! proof verifies for a context binding the prefix, the episode number and the pre-root; the
//! post-root holds the commitment the proof hands on, at episode `e + 1`. No weight vector is
//! shown at any boundary: a verifier of the whole timeline sees commitments, the public examples
//! and the public losses. A receipt cannot start from an older leaf (the leaf has moved on, and
//! each commitment is opened once), cannot be replayed on another root (the context names it),
//! and cannot name another kernel. The holder may end the hiding with a [`WeightsDisclosure`].
//!
//! A [`UmemTimeline`] is a verifier's running state: the current root and episode. It accepts
//! kernel steps and learning episodes in any interleaving, each from the root the previous one
//! produced.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_hypergraph::chained_training::{
    CarriedCommitment, CarriedReveal, CarriedWeights, DischargedEpisodeCount, Example, SegmentCarry,
};
use dsig_hypergraph::kernel_receipt::{
    CarriedLearningReceipt, ChainKernel, KernelDigest, prove_carried_learning, prove_weights_reveal, verify_carried_learning,
    verify_weights_reveal,
};
use dsig_hypergraph::pancake_catena_weld::Val;
use dsig_hypergraph::umem_ports::{
    Cell, InPort, OutPort, PageDecl, PageKind, PortError, UmemProgram, UmemStepReceipt, prove_umem_step, verify_umem_step_at_ports,
};
use dsig_hypergraph::veiled_region::{StepPage, VeiledPage, VeiledStepReceipt, prove_umem_step_veiled, verify_umem_step_veiled};
use dsig_slab::blinded_port::{PortSalt256, compute_blinded_port_anchor};

use crate::bushel_host::{Digest50, digest50};
use crate::prefix_umem::{BitPrefix, BlindSiblingOpening, PrefixRadixUmem, PrefixUmemError, UmemRegionSlot};

/// Why a mount, a step or an episode was refused. Nothing changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatenaUmemError {
    Umem(PrefixUmemError),
    Port(PortError),
    /// The mount does not give one prefix and one mode per page, or two of its prefixes overlap.
    Mount(&'static str),
    /// A root, a view, a leaf or an opening is not the one the statement needs.
    Frame(&'static str),
    /// The episode is not the next one.
    Episode { expected: u64, found: u64 },
    /// The receipt names another kernel than the learner pins.
    KernelPin,
    /// The episode does not start from the weights committed in the pre-root.
    WeightContinuity,
    /// The disclosed weights are not the committed ones.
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
            Self::Reveal => write!(f, "the disclosed weights are not the committed ones"),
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
// Pages
// ---------------------------------------------------------------------------------------------

/// How a mounted page is held in the tree and shown to a step's verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PageMode {
    /// The leaf commits the image; a step shows the image.
    Open,
    /// The leaf commits salted cell anchors; a step shows the ported cells.
    Anchored,
    /// The leaf commits a hiding commitment of the words; a step shows no word.
    Veiled,
}

fn kind_byte(decl: PageDecl) -> u8 {
    match decl.kind {
        PageKind::Rom => 0,
        PageKind::Ram => 1,
    }
}

fn words_le(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The commitment of an open page image.
pub fn page_commit(decl: PageDecl, words: &[u64]) -> Digest50 {
    digest50(b"bushel.umem.catena.page.v1", &[&[kind_byte(decl), decl.log_words], &words_le(words)])
}

fn slot(decl: PageDecl, commit: Digest50) -> UmemRegionSlot {
    match decl.kind {
        PageKind::Rom => UmemRegionSlot::RoShoutPage { log_words: decl.log_words, table_commit: commit },
        PageKind::Ram => UmemRegionSlot::RwTwistPage { log_words: decl.log_words, page_commit: commit, twist_root: None },
    }
}

/// The leaf an open page image occupies: `RoShoutPage` for ROM, `RwTwistPage` for RAM.
pub fn page_slot(decl: PageDecl, words: &[u64]) -> UmemRegionSlot {
    slot(decl, page_commit(decl, words))
}

/// The anchor of one anchored cell: the one-word blinded-port anchor of `word` under `salt`.
pub fn cell_anchor(word: u64, salt: &PortSalt256) -> Digest50 {
    compute_blinded_port_anchor(&[word], salt)
}

fn veil_node(left: &Digest50, right: &Digest50) -> Digest50 {
    digest50(b"bushel.umem.catena.veil.node.v1", &[left, right])
}

/// The root of the anchors of an anchored page (a power of two of them).
fn veil_root(anchors: &[Digest50]) -> Digest50 {
    if anchors.len() == 1 {
        return anchors[0];
    }
    let (l, r) = anchors.split_at(anchors.len() / 2);
    veil_node(&veil_root(l), &veil_root(r))
}

/// The roots of the maximal subtrees holding none of the `opened` cells (ascending), in the
/// order [`veil_fold`] reads them.
fn veil_siblings(anchors: &[Digest50], base: u32, opened: &[u32], out: &mut Vec<Digest50>) {
    if opened.is_empty() {
        out.push(veil_root(anchors));
        return;
    }
    if anchors.len() == 1 {
        return;
    }
    let half = anchors.len() / 2;
    let k = opened.partition_point(|c| *c < base + half as u32);
    veil_siblings(&anchors[..half], base, &opened[..k], out);
    veil_siblings(&anchors[half..], base + half as u32, &opened[k..], out);
}

/// The root of a page of `2^log` cells from the anchors of its `opened` cells (ascending by
/// cell) and the roots of the subtrees holding none of them.
fn veil_fold(log: u8, base: u32, opened: &[(u32, Digest50)], siblings: &mut core::slice::Iter<'_, Digest50>) -> Option<Digest50> {
    if opened.is_empty() {
        return siblings.next().copied();
    }
    if log == 0 {
        return (opened.len() == 1 && opened[0].0 == base).then_some(opened[0].1);
    }
    let half = 1u32 << (log - 1);
    let k = opened.partition_point(|(c, _)| *c < base + half);
    let l = veil_fold(log - 1, base, &opened[..k], siblings)?;
    let r = veil_fold(log - 1, base + half, &opened[k..], siblings)?;
    Some(veil_node(&l, &r))
}

/// [`veil_fold`] over all of `siblings`: `None` if any is left over.
fn veil_fold_all(log: u8, opened: &[(u32, Digest50)], siblings: &[Digest50]) -> Option<Digest50> {
    let mut it = siblings.iter();
    let root = veil_fold(log, 0, opened, &mut it)?;
    it.next().is_none().then_some(root)
}

/// The leaf a veiled page with carried commitment `carried` occupies.
pub fn veiled_slot(decl: PageDecl, carried: &CarriedCommitment) -> UmemRegionSlot {
    slot(decl, digest50(b"bushel.umem.catena.veil.zk.page.v1", &[&[kind_byte(decl), decl.log_words], &carried.canonical_bytes()]))
}

/// The leaf an anchored page with anchor root `root` occupies.
pub fn anchored_slot(decl: PageDecl, root: &Digest50) -> UmemRegionSlot {
    slot(decl, digest50(b"bushel.umem.catena.veil.page.v1", &[&[kind_byte(decl), decl.log_words], root]))
}

/// An anchored page as its holder keeps it: every word with its salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnchoredPage {
    pub words: Vec<u64>,
    pub salts: Vec<PortSalt256>,
}

fn fresh_salt(rng: &mut XofRng) -> PortSalt256 {
    let mut salt = [0u8; 32];
    rng.fill(&mut salt);
    salt
}

impl AnchoredPage {
    /// `words` under fresh salts.
    pub fn seal(words: Vec<u64>, rng: &mut XofRng) -> Self {
        let salts = words.iter().map(|_| fresh_salt(rng)).collect();
        Self { words, salts }
    }

    fn anchors(&self) -> Vec<Digest50> {
        self.words.iter().zip(&self.salts).map(|(w, s)| cell_anchor(*w, s)).collect()
    }
}

/// A mounted page as the prover holds it. A veiled page is used once: a step consumes it and
/// returns the page it left.
#[derive(Debug)]
pub enum PageState {
    Open(Vec<u64>),
    Anchored(AnchoredPage),
    Veiled(VeiledPage),
}

impl PageState {
    pub fn words(&self) -> &[u64] {
        match self {
            Self::Open(w) => w,
            Self::Anchored(p) => &p.words,
            Self::Veiled(p) => p.words(),
        }
    }

    pub fn mode(&self) -> PageMode {
        match self {
            Self::Open(_) => PageMode::Open,
            Self::Anchored(_) => PageMode::Anchored,
            Self::Veiled(_) => PageMode::Veiled,
        }
    }

    /// The leaf of this page declared `decl`, or `None` if it has another shape.
    fn leaf(&self, decl: PageDecl) -> Option<UmemRegionSlot> {
        match self {
            _ if self.words().len() != decl.words() => None,
            Self::Open(w) => Some(page_slot(decl, w)),
            Self::Anchored(p) if p.salts.len() == p.words.len() => Some(anchored_slot(decl, &veil_root(&p.anchors()))),
            Self::Anchored(_) => None,
            Self::Veiled(p) => Some(veiled_slot(decl, p.public())),
        }
    }
}

/// One opened cell of an anchored page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchoredCell {
    pub cell: u32,
    pub word: u64,
    pub salt: PortSalt256,
    /// The salt the cell is re-anchored under after the step: on RAM pages, absent on ROM.
    pub post_salt: Option<PortSalt256>,
}

/// What a step shows of one page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PageOpening {
    /// The whole image of an open page.
    Image(Vec<u64>),
    /// The ported cells of an anchored page (ascending) and the roots of the subtrees holding none.
    Anchored { cells: Vec<AnchoredCell>, siblings: Vec<Digest50> },
    /// The carried commitment of a veiled page: no word.
    Veiled(CarriedCommitment),
}

fn check_disjoint(prefixes: &[BitPrefix]) -> Result<(), PrefixUmemError> {
    for (i, a) in prefixes.iter().enumerate() {
        if prefixes[i + 1..].iter().any(|b| !a.is_disjoint_from(b)) {
            return Err(PrefixUmemError::PrefixesNotDisjoint);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Frames
// ---------------------------------------------------------------------------------------------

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
        let PrefixRadixUmem::Branch { left, right, .. } = node else {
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
        PrefixRadixUmem::Branch { left, right, .. } => blind_siblings(left) + blind_siblings(right),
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

/// A [`UmemProgram`] with the prefix and the mode of each of its pages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaMount {
    pub program: UmemProgram,
    pub prefixes: Vec<BitPrefix>,
    pub modes: Vec<PageMode>,
}

impl CatenaMount {
    /// Every page open.
    pub fn new(program: UmemProgram, prefixes: Vec<BitPrefix>) -> Result<Self, CatenaUmemError> {
        let modes = vec![PageMode::Open; prefixes.len()];
        Self::with_modes(program, prefixes, modes)
    }

    pub fn with_modes(program: UmemProgram, prefixes: Vec<BitPrefix>, modes: Vec<PageMode>) -> Result<Self, CatenaUmemError> {
        if prefixes.len() != program.ports.pages.len() || modes.len() != prefixes.len() {
            return Err(CatenaUmemError::Mount("one prefix and one mode per page"));
        }
        check_disjoint(&prefixes).map_err(|_| CatenaUmemError::Mount("page prefixes overlap"))?;
        Ok(Self { program, prefixes, modes })
    }

    /// The program, where its pages are and how they are held.
    pub fn digest(&self) -> Digest50 {
        let pfx: Vec<u8> = self.prefixes.iter().flat_map(BitPrefix::canonical_bytes).collect();
        let modes: Vec<u8> = self.modes.iter().map(|m| *m as u8).collect();
        digest50(b"bushel.umem.catena.mount.v2", &[&self.program.digest(), &pfx, &modes])
    }

    fn decls(&self) -> impl Iterator<Item = (usize, &BitPrefix, PageDecl, PageMode)> {
        self.prefixes.iter().zip(&self.program.ports.pages).zip(&self.modes).enumerate().map(|(i, ((p, d), m))| (i, p, *d, *m))
    }

    /// Open pages hold `images` as they are, anchored pages under fresh salts, veiled pages
    /// under fresh hiding commitments.
    pub fn seal(&self, images: &[Vec<u64>], rng: &mut XofRng) -> Result<Vec<PageState>, CatenaUmemError> {
        if images.len() != self.prefixes.len() {
            return Err(CatenaUmemError::Mount("one image per page"));
        }
        images
            .iter()
            .zip(&self.modes)
            .map(|(img, mode)| match mode {
                PageMode::Open => Ok(PageState::Open(img.clone())),
                PageMode::Anchored => Ok(PageState::Anchored(AnchoredPage::seal(img.clone(), rng))),
                PageMode::Veiled => VeiledPage::seal(img.clone(), rng).map(PageState::Veiled).map_err(|e| CatenaUmemError::Port(PortError::Veil(e))),
            })
            .collect()
    }

    fn any_veiled(&self) -> bool {
        self.modes.contains(&PageMode::Veiled)
    }

    /// The leaves of `pages` at the mount's prefixes.
    fn leaves(&self, pages: &[PageState]) -> Result<Vec<UmemRegionSlot>, CatenaUmemError> {
        if pages.len() != self.prefixes.len() {
            return Err(CatenaUmemError::Mount("one page per prefix"));
        }
        self.decls()
            .map(|(i, _, decl, mode)| {
                if pages[i].mode() != mode {
                    return Err(CatenaUmemError::Mount("a page is not held in its mounted mode"));
                }
                pages[i].leaf(decl).ok_or(CatenaUmemError::Mount("page shape"))
            })
            .collect()
    }

    fn set_leaves(&self, tree: &PrefixRadixUmem, leaves: Vec<UmemRegionSlot>) -> Result<PrefixRadixUmem, CatenaUmemError> {
        let mut t = tree.clone();
        for (p, leaf) in self.prefixes.iter().zip(leaves) {
            t = t.set_at(p, PrefixRadixUmem::Leaf(leaf))?;
        }
        Ok(t)
    }

    /// `tree` with `pages` installed at the mount's prefixes.
    pub fn install(&self, tree: &PrefixRadixUmem, pages: &[PageState]) -> Result<PrefixRadixUmem, CatenaUmemError> {
        self.set_leaves(tree, self.leaves(pages)?)
    }

    fn check_leaves(&self, tree: &PrefixRadixUmem, leaves: &[UmemRegionSlot]) -> Result<(), CatenaUmemError> {
        for (p, leaf) in self.prefixes.iter().zip(leaves) {
            match tree.get_at(p) {
                Some(PrefixRadixUmem::Leaf(slot)) if slot == leaf => {}
                _ => return Err(CatenaUmemError::Frame("a page opening is not the leaf at its prefix")),
            }
        }
        Ok(())
    }

    /// The cells of page `page` the program's ports name, ascending.
    fn touched(&self, page: usize) -> Vec<u32> {
        self.program.touched().into_iter().filter(|c| c.page as usize == page).map(|c| c.cell).collect()
    }
}

/// One proved kernel step on a frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaFrameStep {
    pub pre_root: Digest50,
    pub post_root: Digest50,
    /// The pre-state with the mount's leaves open and every other subtree blind.
    pub view: PrefixRadixUmem,
    /// What the step shows of each page, in the program's page order.
    pub pages: Vec<PageOpening>,
    pub receipt: StepReceipt,
}

/// The proof of a kernel step: `Optic + Shout` on public port words when the mount has no veiled
/// page, the masked region proof over committed cells when it has one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepReceipt {
    Ported(UmemStepReceipt),
    Veiled(VeiledStepReceipt),
}

impl CatenaFrameStep {
    /// The kernel's outputs the step shows: all of them without a veiled page, otherwise those
    /// emitted or written to an open or anchored page.
    pub fn shown_outputs(&self) -> Vec<Option<Val>> {
        match &self.receipt {
            StepReceipt::Ported(r) => r.compute.outputs.iter().copied().map(Some).collect(),
            StepReceipt::Veiled(r) => r.outputs.clone(),
        }
    }
}

/// The post salts of a step, in page and cell order: bound into the proof's context.
fn post_salts_digest(pages: &[PageOpening]) -> Digest50 {
    let mut bytes = Vec::new();
    for (i, page) in pages.iter().enumerate() {
        if let PageOpening::Anchored { cells, .. } = page {
            for c in cells.iter().filter(|c| c.post_salt.is_some()) {
                bytes.extend_from_slice(&(i as u32).to_le_bytes());
                bytes.extend_from_slice(&c.cell.to_le_bytes());
                bytes.extend_from_slice(&c.post_salt.unwrap_or_default());
            }
        }
    }
    digest50(b"bushel.umem.catena.step.post-salts.v1", &[&bytes])
}

fn step_context(mount: &CatenaMount, pre_root: &Digest50, pages: &[PageOpening], context: &[u8]) -> Digest50 {
    digest50(b"bushel.umem.catena.step.context.v2", &[&mount.digest(), pre_root, &post_salts_digest(pages), context])
}

/// Run the mounted kernel on `pages` (the pages at its prefixes in `tree`) and prove the step
/// for `context`. Returns the post-tree, the post-pages and the step.
pub fn prove_frame_step(
    mount: &CatenaMount,
    tree: &PrefixRadixUmem,
    pages: Vec<PageState>,
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(PrefixRadixUmem, Vec<PageState>, CatenaFrameStep), CatenaUmemError> {
    mount.check_leaves(tree, &mount.leaves(&pages)?)?;
    let pre_root = tree.root();
    let (view, _) = frame_view(tree, &mount.prefixes)?;
    let openings: Vec<PageOpening> = mount
        .decls()
        .map(|(i, _, decl, _)| match &pages[i] {
            PageState::Open(img) => PageOpening::Image(img.clone()),
            PageState::Anchored(p) => {
                let touched = mount.touched(i);
                let mut siblings = Vec::new();
                veil_siblings(&p.anchors(), 0, &touched, &mut siblings);
                let cells = touched
                    .iter()
                    .map(|&cell| AnchoredCell {
                        cell,
                        word: p.words[cell as usize],
                        salt: p.salts[cell as usize],
                        post_salt: (decl.kind == PageKind::Ram).then(|| fresh_salt(rng)),
                    })
                    .collect();
                PageOpening::Anchored { cells, siblings }
            }
            PageState::Veiled(p) => PageOpening::Veiled(p.public().clone()),
        })
        .collect();
    let step_context = step_context(mount, &pre_root, &openings, context);
    // The salts an anchored page keeps: its pre-page's, with every touched RAM cell re-salted.
    let post_salts: Vec<Option<Vec<PortSalt256>>> = pages
        .iter()
        .zip(&openings)
        .map(|(pre, opening)| match (pre, opening) {
            (PageState::Anchored(p), PageOpening::Anchored { cells, .. }) => {
                let mut salts = p.salts.clone();
                for c in cells {
                    if let Some(s) = c.post_salt {
                        salts[c.cell as usize] = s;
                    }
                }
                Some(salts)
            }
            _ => None,
        })
        .collect();
    let shown = |words: Vec<u64>, salts: Option<Vec<PortSalt256>>| match salts {
        Some(salts) => PageState::Anchored(AnchoredPage { words, salts }),
        None => PageState::Open(words),
    };
    let (post_pages, receipt): (Vec<PageState>, StepReceipt) = if mount.any_veiled() {
        let held = pages
            .into_iter()
            .map(|p| match p {
                PageState::Open(words) => StepPage::Public(words),
                PageState::Anchored(p) => StepPage::Public(p.words),
                PageState::Veiled(p) => StepPage::Veiled(p),
            })
            .collect();
        let (post, receipt) = prove_umem_step_veiled(&mount.program, held, &step_context, rng)?;
        let post = post
            .into_iter()
            .zip(post_salts)
            .map(|(page, salts)| match page {
                StepPage::Veiled(p) => PageState::Veiled(p),
                StepPage::Public(words) => shown(words, salts),
            })
            .collect();
        (post, StepReceipt::Veiled(receipt))
    } else {
        let images: Vec<Vec<u64>> = pages.iter().map(|p| p.words().to_vec()).collect();
        let (post_images, receipt) = prove_umem_step(&mount.program, &images, &step_context, rng)?;
        (post_images.into_iter().zip(post_salts).map(|(words, salts)| shown(words, salts)).collect(), StepReceipt::Ported(receipt))
    };
    let post = mount.install(tree, &post_pages)?;
    let step = CatenaFrameStep { pre_root, post_root: post.root(), view, pages: openings, receipt };
    Ok((post, post_pages, step))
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
    if step.pages.len() != mount.prefixes.len() {
        return Err(CatenaUmemError::Frame("one opening per page"));
    }
    // The pre-leaves the openings commit to.
    let mut pre_leaves = Vec::with_capacity(step.pages.len());
    for (i, _, decl, mode) in mount.decls() {
        let leaf = match (&step.pages[i], mode) {
            (PageOpening::Image(img), PageMode::Open) if img.len() == decl.words() => page_slot(decl, img),
            (PageOpening::Veiled(carried), PageMode::Veiled) => veiled_slot(decl, carried),
            (PageOpening::Anchored { cells, siblings }, PageMode::Anchored) => {
                let ram = decl.kind == PageKind::Ram;
                if !cells.iter().map(|c| c.cell).eq(mount.touched(i)) || cells.iter().any(|c| c.post_salt.is_some() != ram) {
                    return Err(CatenaUmemError::Frame("an anchored page opens other cells than its ports name"));
                }
                let anchors: Vec<(u32, Digest50)> = cells.iter().map(|c| (c.cell, cell_anchor(c.word, &c.salt))).collect();
                let root = veil_fold_all(decl.log_words, &anchors, siblings)
                    .ok_or(CatenaUmemError::Frame("an anchored opening does not fold to a root"))?;
                anchored_slot(decl, &root)
            }
            _ => return Err(CatenaUmemError::Frame("a page opening is not in the mounted mode")),
        };
        pre_leaves.push(leaf);
    }
    mount.check_leaves(&step.view, &pre_leaves)?;

    // The ported words the step shows: none of a veiled page.
    let read = |c: Cell| match step.pages.get(c.page as usize)? {
        PageOpening::Image(img) => img.get(c.cell as usize).copied(),
        PageOpening::Anchored { cells, .. } => cells.iter().find(|v| v.cell == c.cell).map(|v| v.word),
        PageOpening::Veiled(_) => None,
    };
    let context = step_context(mount, pre_root, &step.pages, context);
    let (outputs, mut carried): (Vec<Option<Val>>, Vec<Option<CarriedCommitment>>) = match &step.receipt {
        StepReceipt::Ported(receipt) if !mount.any_veiled() => {
            let outputs = verify_umem_step_at_ports(&mount.program, read, receipt, &context)?;
            (outputs.into_iter().map(Some).collect(), vec![None; step.pages.len()])
        }
        StepReceipt::Veiled(receipt) if mount.any_veiled() => {
            let veiled: Vec<Option<&CarriedCommitment>> = step
                .pages
                .iter()
                .map(|p| match p {
                    PageOpening::Veiled(c) => Some(c),
                    _ => None,
                })
                .collect();
            verify_umem_step_veiled(&mount.program, &veiled, read, receipt, &context)?
        }
        _ => return Err(CatenaUmemError::Frame("the receipt is not of the kind the mount's modes need")),
    };
    // The word of a shown cell after the step, as `UmemProgram::post_cell` gives it.
    let post_word = |c: Cell, pre: u64| -> Result<u64, CatenaUmemError> {
        let ports = &mount.program.ports;
        if let Some(j) = ports.outputs.iter().position(|p| *p == OutPort::Ram(c)) {
            return match outputs.get(j) {
                Some(Some(Val::W(w))) => Ok(*w),
                _ => Err(CatenaUmemError::Frame("the step does not show the output written to a shown cell")),
            };
        }
        Ok(if ports.inputs.contains(&InPort::RamOnce(c)) { 0 } else { pre })
    };

    let mut post_leaves = Vec::with_capacity(step.pages.len());
    for (i, _, decl, _) in mount.decls() {
        let page = i as u32;
        let leaf = match &step.pages[i] {
            PageOpening::Image(img) => {
                let mut post = img.clone();
                for cell in mount.touched(i) {
                    post[cell as usize] = post_word(Cell::new(page, cell), img[cell as usize])?;
                }
                page_slot(decl, &post)
            }
            PageOpening::Anchored { cells, siblings } => {
                let mut anchors = Vec::with_capacity(cells.len());
                for c in cells {
                    let word = post_word(Cell::new(page, c.cell), c.word)?;
                    anchors.push((c.cell, cell_anchor(word, &c.post_salt.unwrap_or(c.salt))));
                }
                let root = veil_fold_all(decl.log_words, &anchors, siblings)
                    .ok_or(CatenaUmemError::Frame("an anchored opening does not fold to a root"))?;
                anchored_slot(decl, &root)
            }
            PageOpening::Veiled(_) => {
                let post = carried[i].take().ok_or(CatenaUmemError::Frame("a veiled page has no carried post-commitment"))?;
                veiled_slot(decl, &post)
            }
        };
        post_leaves.push(leaf);
    }
    let post_view = mount.set_leaves(&step.view, post_leaves)?;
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

/// The commitment of the weights a learning leaf holds before episode `episode`: the kernel,
/// the episode and the carried commitment with its pending claims and its lineage (segment index
/// and parent digest).
pub fn weights_commit(kernel: &KernelDigest, episode: u64, carried: &SegmentCarry) -> Digest50 {
    digest50(b"bushel.umem.catena.weights.v3", &[kernel, &episode.to_le_bytes(), &carried.canonical_bytes()])
}

fn log_words(n: usize) -> u8 {
    if n <= 1 { 0 } else { (usize::BITS - (n - 1).leading_zeros()) as u8 }
}

/// One learning episode `W_e -> W_{e+1}` on a frame that opens only the learner's leaf. It
/// carries no weights: `start` is the carried commitment of `W_e` the leaf holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LearningEpisode {
    pub episode: u64,
    pub pre_root: Digest50,
    pub post_root: Digest50,
    pub view: PrefixRadixUmem,
    pub start: SegmentCarry,
    pub receipt: CarriedLearningReceipt,
}

/// The weights before episode `episode`, published by their holder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightsDisclosure {
    pub episode: u64,
    pub root: Digest50,
    pub view: PrefixRadixUmem,
    pub carried: SegmentCarry,
    pub reveal: CarriedReveal,
}

impl ContinualLearner {
    pub fn kernel_digest(&self) -> KernelDigest {
        self.kernel.digest()
    }

    /// Commit `w0` as the weights before episode 0. The result is the holder's secret.
    pub fn genesis(&self, w0: &[Fp], rng: &mut XofRng) -> Result<CarriedWeights, CatenaUmemError> {
        CarriedWeights::genesis(&self.kernel.step, w0, rng).map_err(|e| CatenaUmemError::Learning(format!("{e:?}")))
    }

    /// The leaf holding the weights `carried` commits before episode `episode`.
    pub fn leaf(&self, episode: u64, carried: &SegmentCarry) -> PrefixRadixUmem {
        PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage {
            log_words: log_words(self.kernel.step.n_params()),
            page_commit: weights_commit(&self.kernel_digest(), episode, carried),
            twist_root: None,
        })
    }

    /// `tree` with the weights `genesis` commits installed at the learner's prefix, before
    /// episode 0. Only a genesis carry (segment `0`, nothing pending) can be installed, so the
    /// carry before episode `e` is always segment `e` of one chain.
    pub fn install(&self, tree: &PrefixRadixUmem, genesis: &SegmentCarry) -> Result<PrefixRadixUmem, CatenaUmemError> {
        if genesis.segment_index != 0 || genesis.check_lineage().is_err() {
            return Err(CatenaUmemError::WeightContinuity);
        }
        Ok(tree.set_at(&self.prefix, self.leaf(0, genesis))?)
    }

    fn context(&self, label: &[u8], episode: u64, root: &Digest50) -> Digest50 {
        digest50(label, &[&self.prefix.canonical_bytes(), &self.kernel_digest(), &episode.to_le_bytes(), root])
    }
}

const EPISODE_CONTEXT: &[u8] = b"bushel.umem.catena.episode.context.v2";
const DISCLOSURE_CONTEXT: &[u8] = b"bushel.umem.catena.disclosure.context.v1";

/// Run episode `episode` (`examples.len()` SGD steps) from the carried weights `start` on `tree`
/// and prove it. Returns the post-tree, the episode and the carried new weights. The prover
/// does not check that `start` is what `tree` holds; the verifier does.
pub fn prove_episode(
    learner: &ContinualLearner,
    tree: &PrefixRadixUmem,
    episode: u64,
    start: CarriedWeights,
    examples: &[Example],
    rng: &mut XofRng,
) -> Result<(PrefixRadixUmem, LearningEpisode, CarriedWeights), CatenaUmemError> {
    let pre_root = tree.root();
    let (view, _) = frame_view(tree, core::slice::from_ref(&learner.prefix))?;
    let start_public = start.public().clone();
    let (receipt, end) = prove_carried_learning(&learner.kernel, start, examples, &learner.context(EPISODE_CONTEXT, episode, &pre_root), rng)
        .map_err(|e| CatenaUmemError::Learning(e.to_string()))?;
    let post = tree.set_at(&learner.prefix, learner.leaf(episode + 1, end.public()))?;
    let ep = LearningEpisode { episode, pre_root, post_root: post.root(), view, start: start_public, receipt };
    Ok((post, ep, end))
}

/// Accept iff `ep` is episode `expected` of `learner` from `pre_root`: it starts from the
/// commitment the pre-root holds at the learner's prefix, its chain of the pinned kernel
/// verifies, and its post-root holds the commitment the chain hands on, at episode
/// `expected + 1`. Returns the post-root and the carry it holds.
///
/// Acceptance discharges the carry the episode starts from, not the one it hands on: the
/// returned carry's [`SegmentCarry::discharged_episodes`] is `expected`, and episode `expected`
/// itself is pending until episode `expected + 1` or a disclosure opens its carry (`GLM T2-2`).
pub fn verify_episode(
    learner: &ContinualLearner,
    pre_root: &Digest50,
    expected: u64,
    ep: &LearningEpisode,
) -> Result<(Digest50, SegmentCarry), CatenaUmemError> {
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
    if ep.view.get_at(&learner.prefix) != Some(&learner.leaf(expected, &ep.start)) || ep.start.segment_index != expected {
        return Err(CatenaUmemError::WeightContinuity);
    }
    let end = verify_carried_learning(&learner.kernel, &ep.start, &ep.receipt, &learner.context(EPISODE_CONTEXT, expected, pre_root))
        .map_err(|e| CatenaUmemError::Learning(e.to_string()))?;
    let post_view = ep.view.set_at(&learner.prefix, learner.leaf(expected + 1, &end))?;
    if post_view.root() != ep.post_root {
        return Err(CatenaUmemError::Frame("the post-root is not the episode's"));
    }
    Ok((ep.post_root, end))
}

/// Publish the weights `carried` (those `tree` holds before episode `episode`). This spends the
/// commitment: no episode can start from it afterwards.
pub fn prove_disclosure(
    learner: &ContinualLearner,
    tree: &PrefixRadixUmem,
    episode: u64,
    carried: CarriedWeights,
) -> Result<WeightsDisclosure, CatenaUmemError> {
    let root = tree.root();
    let (view, _) = frame_view(tree, core::slice::from_ref(&learner.prefix))?;
    let public = carried.public().clone();
    let reveal = prove_weights_reveal(&learner.kernel, carried, &learner.context(DISCLOSURE_CONTEXT, episode, &root))
        .map_err(|e| CatenaUmemError::Learning(e.to_string()))?;
    Ok(WeightsDisclosure { episode, root, view, carried: public, reveal })
}

/// Accept iff `d` discloses the weights `root` holds at the learner's prefix before episode
/// `episode`. Returns them.
pub fn verify_disclosure<'a>(
    learner: &ContinualLearner,
    root: &Digest50,
    episode: u64,
    d: &'a WeightsDisclosure,
) -> Result<&'a [Fp], CatenaUmemError> {
    if d.episode != episode {
        return Err(CatenaUmemError::Episode { expected: episode, found: d.episode });
    }
    if d.root != *root || d.view.root() != *root {
        return Err(CatenaUmemError::Frame("the view is not of the root"));
    }
    check_minimal(&d.view, core::slice::from_ref(&learner.prefix))?;
    if d.view.get_at(&learner.prefix) != Some(&learner.leaf(episode, &d.carried)) {
        return Err(CatenaUmemError::WeightContinuity);
    }
    verify_weights_reveal(&learner.kernel, &d.carried, &d.reveal, &learner.context(DISCLOSURE_CONTEXT, episode, root))
        .map_err(|_| CatenaUmemError::Reveal)?;
    Ok(&d.reveal.weights)
}

/// A verifier's running state over one tree: its current root, the next learning episode, and
/// how many episodes are discharged.
///
/// `episode` counts accepted episodes, the last of which may still carry a commitment to weights
/// the chain never reached. Anything that pays for or attests to trained episodes counts
/// [`UmemTimeline::discharged_episodes`] instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTimeline {
    pub learner: ContinualLearner,
    pub root: Digest50,
    pub episode: u64,
    discharged: DischargedEpisodeCount,
}

impl UmemTimeline {
    pub fn new(learner: ContinualLearner, genesis: Digest50) -> Self {
        Self { learner, root: genesis, episode: 0, discharged: DischargedEpisodeCount(0) }
    }

    /// Episodes whose carried weights have been opened (by the next episode or a disclosure).
    pub fn discharged_episodes(&self) -> DischargedEpisodeCount {
        self.discharged
    }

    /// Advance by a learning episode.
    pub fn accept_episode(&mut self, ep: &LearningEpisode) -> Result<(), CatenaUmemError> {
        let (root, end) = verify_episode(&self.learner, &self.root, self.episode, ep)?;
        self.root = root;
        self.episode += 1;
        self.discharged = end.discharged_episodes();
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

    /// The weights the current root holds, as their holder discloses them.
    pub fn check_disclosure<'a>(&self, d: &'a WeightsDisclosure) -> Result<&'a [Fp], CatenaUmemError> {
        verify_disclosure(&self.learner, &self.root, self.episode, d)
    }

    /// [`Self::check_disclosure`], recording that every accepted episode is now discharged.
    pub fn accept_disclosure<'a>(&mut self, d: &'a WeightsDisclosure) -> Result<&'a [Fp], CatenaUmemError> {
        let weights = verify_disclosure(&self.learner, &self.root, self.episode, d)?;
        self.discharged = DischargedEpisodeCount(self.episode);
        Ok(weights)
    }
}

#[cfg(test)]
mod tests {
    use dsig_hypergraph::kernel_receipt::pinned;
    use dsig_hypergraph::umem_ports::group_delta;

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

    fn prefixes() -> Vec<BitPrefix> {
        vec![p(&[0, 0]), p(&[0, 1]), p(&[1, 1, 0]), p(&[1, 1, 1, 0])]
    }

    fn program() -> UmemProgram {
        UmemProgram::new(pinned::catena_group_delta().unwrap(), group_delta::ports()).unwrap()
    }

    /// The weight ROM open; the sensory ROM, the state and the inbox anchored.
    fn mount() -> CatenaMount {
        use PageMode::{Anchored, Open};
        CatenaMount::with_modes(program(), prefixes(), vec![Anchored, Open, Anchored, Anchored]).unwrap()
    }

    /// The sensory ROM, the weight ROM and the state veiled; the inbox open (its writer refills it).
    fn veiled_mount() -> CatenaMount {
        use PageMode::{Open, Veiled};
        CatenaMount::with_modes(program(), prefixes(), vec![Veiled, Veiled, Veiled, Open]).unwrap()
    }

    fn outputs(step: &CatenaFrameStep) -> Vec<Val> {
        step.shown_outputs().into_iter().map(Option::unwrap).collect()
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

    fn w0(l: &ContinualLearner) -> Vec<Fp> {
        (0..l.kernel.step.n_params() as u64).map(|i| Fp::new(1 + i % 5)).collect()
    }

    #[test]
    fn hidden_weights_persist_across_episodes_and_an_anchored_kernel_step() {
        let (m, l) = (mount(), learner());
        let mut rng = XofRng::from_seed([3; 32]);
        let w0 = w0(&l);
        let genesis = l.genesis(&w0, &mut rng).unwrap();
        let pages = m.seal(&group_delta::pages(&ARGS), &mut rng).unwrap();
        let tree0 = l.install(&m.install(&skeleton(), &pages).unwrap(), genesis.public()).unwrap();
        let mut timeline = UmemTimeline::new(l.clone(), tree0.root());

        // Episode 0: W_0 -> W_1, framed by the two blinded siblings [0] and [1,1]. Neither end
        // is in the message.
        let (tree1, ep0, carried1) = prove_episode(&l, &tree0, 0, genesis, &examples(0, &l), &mut rng).unwrap();
        assert_eq!(blind_siblings(&ep0.view), 2);
        assert!(ep0.receipt.proof.chain.initial.is_none() && ep0.receipt.proof.chain.last.is_none());
        assert!(ep0.start.carried.pending.is_empty());
        assert_ne!(carried1.weights, w0);
        let replayed = timeline.clone();
        timeline.accept_episode(&ep0).unwrap();
        assert_eq!(timeline.root, tree1.root());
        // T2-2: episode 0 is accepted but its carry is not opened yet.
        assert_eq!((timeline.episode, timeline.discharged_episodes()), (1, DischargedEpisodeCount(0)));

        // The kernel step in between leaves the learned weights and the vault blind.
        let (tree2, _, step) = prove_frame_step(&m, &tree1, pages, b"turn", &mut rng).unwrap();
        timeline.accept_step(&m, &step, b"turn").unwrap();
        assert_eq!(timeline.root, tree2.root());
        assert_eq!(tree2.get_at(&l.prefix), tree1.get_at(&l.prefix));

        // Rollback: an episode 1 trained from a fresh commitment of W_0, and one from a fresh
        // commitment of the right W_1, are both another leaf than the one the root holds.
        let at2 = timeline.clone();
        let w1 = carried1.weights.clone();
        for w in [&w0, &w1] {
            let other = l.genesis(w, &mut rng).unwrap();
            let (_, forged, _) = prove_episode(&l, &tree2, 1, other, &examples(1, &l), &mut rng).unwrap();
            assert_eq!(at2.clone().accept_episode(&forged), Err(CatenaUmemError::WeightContinuity));
        }

        // Episode 1 resumes from the carried commitment of W_1 and discharges its pending claim.
        assert_eq!(carried1.public().carried.pending.len(), 1);
        let (tree3, ep1, carried2) = prove_episode(&l, &tree2, 1, carried1, &examples(1, &l), &mut rng).unwrap();
        assert_ne!(carried2.weights, w1);
        timeline.accept_episode(&ep1).unwrap();
        assert_eq!((timeline.root, timeline.episode), (tree3.root(), 2));
        assert_eq!(timeline.discharged_episodes(), DischargedEpisodeCount(1));

        // Replays: episode 0 again after it was accepted, and episode 1 on a stale root.
        assert_eq!(at2.clone().accept_episode(&ep0), Err(CatenaUmemError::Episode { expected: 1, found: 0 }));
        assert!(matches!(replayed.clone().accept_episode(&ep1), Err(CatenaUmemError::Episode { .. })));
        let mut renumbered = ep0.clone();
        renumbered.episode = 1;
        assert!(matches!(at2.clone().accept_episode(&renumbered), Err(CatenaUmemError::Frame(_))));
        // A receipt naming another kernel.
        let mut other_kernel = ep1.clone();
        other_kernel.receipt.kernel[0] ^= 1;
        assert_eq!(at2.clone().accept_episode(&other_kernel), Err(CatenaUmemError::KernelPin));
        // Dropping or altering the pending claim of the start is another leaf.
        let mut no_pending = ep1.clone();
        no_pending.start.carried.pending.clear();
        assert_eq!(at2.clone().accept_episode(&no_pending), Err(CatenaUmemError::WeightContinuity));
        let mut bent = ep1.clone();
        let v = &mut bent.start.carried.pending[0].1.0[0];
        *v = *v + Fp::new(1);
        assert_eq!(at2.clone().accept_episode(&bent), Err(CatenaUmemError::WeightContinuity));
        // Handing on another commitment than the one the proof was made for.
        let mut other_carry = ep1.clone();
        other_carry.receipt.proof.carry = ep0.receipt.proof.carry;
        assert!(matches!(at2.clone().accept_episode(&other_carry), Err(CatenaUmemError::Learning(_))));
        // An episode whose view opens the vault too.
        let mut nosy = ep1.clone();
        nosy.view = frame_view(&tree2, &[l.prefix.clone(), p(&[1, 1, 1, 1])]).unwrap().0;
        assert!(matches!(at2.clone().accept_episode(&nosy), Err(CatenaUmemError::Frame(_))));
        // The start relabelled as a genesis commitment (pending claim dropped, segment 0) is
        // another leaf, and a non-genesis carry cannot be installed as genesis.
        let mut relabelled = ep1.clone();
        relabelled.start.carried.pending.clear();
        relabelled.start.segment_index = 0;
        relabelled.start.parent_digest = dsig_hypergraph::chained_training::GENESIS_PARENT;
        assert_eq!(at2.clone().accept_episode(&relabelled), Err(CatenaUmemError::WeightContinuity));
        assert_eq!(l.install(&tree2, &ep1.start), Err(CatenaUmemError::WeightContinuity));

        // The holder ends the hiding: the disclosed weights are the ones episode 1 ended with.
        let w2 = carried2.weights.clone();
        let d = prove_disclosure(&l, &tree3, 2, carried2).unwrap();
        assert_eq!(timeline.check_disclosure(&d).unwrap(), &w2[..]);
        assert_eq!(timeline.discharged_episodes(), DischargedEpisodeCount(1), "checking does not record");
        let mut lie = d.clone();
        lie.reveal.weights[0] = lie.reveal.weights[0] + Fp::new(1);
        assert_eq!(timeline.check_disclosure(&lie), Err(CatenaUmemError::Reveal));
        assert!(matches!(at2.check_disclosure(&d), Err(CatenaUmemError::Episode { .. })));
        assert_eq!(timeline.accept_disclosure(&d).unwrap(), &w2[..]);
        assert_eq!(timeline.discharged_episodes(), DischargedEpisodeCount(2));
    }

    #[test]
    fn an_anchored_step_opens_its_ported_cells_and_nothing_else() {
        let m = mount();
        let mut rng = XofRng::from_seed([5; 32]);
        let images = group_delta::pages(&ARGS);
        let pages = m.seal(&images, &mut rng).unwrap();
        let tree = m.install(&skeleton(), &pages).unwrap();
        let root = tree.root();
        let PageState::Anchored(pre) = &pages[group_delta::STATE as usize] else { panic!() };
        let pre = pre.clone();
        let (post_tree, post_pages, step) = prove_frame_step(&m, &tree, pages, b"turn", &mut rng).unwrap();
        let check = |s: &CatenaFrameStep, ctx: &[u8]| verify_frame_step(&m, &root, s, ctx).map(|(r, _)| r);
        assert_eq!(check(&step, b"turn"), Ok(post_tree.root()));

        // The step agrees with the open-page semantics, and shows exactly the ported cells.
        let post_images = m.program.apply(&images, &outputs(&step)).unwrap();
        for (i, ((post, image), opening)) in post_pages.iter().zip(&post_images).zip(&step.pages).enumerate() {
            assert_eq!(post.words(), &image[..]);
            match opening {
                PageOpening::Anchored { cells, .. } => assert!(cells.iter().map(|c| c.cell).eq(m.touched(i))),
                PageOpening::Image(_) => assert_eq!(m.modes[i], PageMode::Open),
                PageOpening::Veiled(_) => panic!("no page of this mount is veiled"),
            }
        }
        // The sensory page has two cells no port names: they stay behind one sibling.
        let sensory = group_delta::SENSORY as usize;
        let PageOpening::Anchored { cells, siblings } = &step.pages[sensory] else { panic!() };
        assert_eq!((cells.len(), siblings.len()), (6, 1));
        // A touched RAM cell is under a fresh salt afterwards.
        let state = group_delta::STATE as usize;
        let PageState::Anchored(post) = &post_pages[state] else { panic!() };
        for cell in m.touched(state) {
            assert_ne!(pre.salts[cell as usize], post.salts[cell as usize]);
        }
        // The next step runs from the post pages, once the inbox writer has put new tokens
        // there (the kernel has no run on a consumed inbox).
        let mut next_pages = post_pages;
        next_pages[group_delta::INBOX as usize] = PageState::Anchored(AnchoredPage::seal(images[group_delta::INBOX as usize].clone(), &mut rng));
        let next_tree = m.install(&post_tree, &next_pages).unwrap();
        let (_, _, next) = prove_frame_step(&m, &next_tree, next_pages, b"turn 2", &mut rng).unwrap();
        verify_frame_step(&m, &next_tree.root(), &next, b"turn 2").unwrap();

        let anchored = |s: &mut CatenaFrameStep, page: usize, f: &dyn Fn(&mut Vec<AnchoredCell>, &mut Vec<Digest50>)| {
            let PageOpening::Anchored { cells, siblings } = &mut s.pages[page] else { panic!() };
            f(cells, siblings);
        };
        // A forged word, a forged salt: the anchor is another one.
        for f in [(|c: &mut Vec<AnchoredCell>, _: &mut Vec<Digest50>| c[0].word += 1) as fn(&mut Vec<AnchoredCell>, &mut Vec<Digest50>), |c, _| c[0].salt[0] ^= 1] {
            let mut s = step.clone();
            anchored(&mut s, sensory, &f);
            assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Frame(_))));
        }
        // An opening that drops a ported cell, or a ROM cell given a post salt.
        let mut s = step.clone();
        anchored(&mut s, sensory, &|c, _| c.truncate(c.len() - 1));
        assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Frame(_))));
        let mut s = step.clone();
        anchored(&mut s, sensory, &|c, _| c[0].post_salt = Some([1; 32]));
        assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Frame(_))));
        // A forged, a missing and an extra sibling.
        for f in [
            (|_: &mut Vec<AnchoredCell>, s: &mut Vec<Digest50>| s[0][0] ^= 1) as fn(&mut Vec<AnchoredCell>, &mut Vec<Digest50>),
            |_, s| s.truncate(s.len() - 1),
            |_, s| s.push([0; 50]),
        ] {
            let mut s = step.clone();
            anchored(&mut s, sensory, &f);
            assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Frame(_))));
        }
        // A relay re-salting a RAM cell: the proof was made for the holder's post salts.
        let mut s = step.clone();
        anchored(&mut s, state, &|c, _| c[0].post_salt = Some([2; 32]));
        assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Port(_))));
        // An anchored page shown as an image, another context, a replay on the post-root.
        let mut s = step.clone();
        s.pages[sensory] = PageOpening::Image(images[sensory].clone());
        assert!(matches!(check(&s, b"turn"), Err(CatenaUmemError::Frame(_))));
        assert!(matches!(check(&step, b"other turn"), Err(CatenaUmemError::Port(_))));
        assert!(matches!(verify_frame_step(&m, &post_tree.root(), &step, b"turn"), Err(CatenaUmemError::Frame(_))));
        // The same pages mounted open are another mount: the step does not verify for it.
        let open = CatenaMount::new(program(), prefixes()).unwrap();
        assert!(matches!(verify_frame_step(&open, &root, &step, b"turn"), Err(CatenaUmemError::Frame(_))));
    }

    #[test]
    fn open_pages_step_as_whole_images() {
        let m = CatenaMount::new(program(), prefixes()).unwrap();
        let mut rng = XofRng::from_seed([6; 32]);
        let images = group_delta::pages(&ARGS);
        let pages = m.seal(&images, &mut rng).unwrap();
        let tree = m.install(&skeleton(), &pages).unwrap();
        let (post, post_pages, step) = prove_frame_step(&m, &tree, pages, b"turn", &mut rng).unwrap();
        assert_eq!(blind_siblings(&step.view), 2);
        assert_eq!(verify_frame_step(&m, &tree.root(), &step, b"turn").unwrap().0, post.root());
        let post_images = m.program.apply(&images, &outputs(&step)).unwrap();
        assert!(post_pages.iter().zip(&post_images).all(|(p, i)| p.words() == &i[..]));
        let mut forged = step.clone();
        let PageOpening::Image(img) = &mut forged.pages[group_delta::WEIGHTS as usize] else { panic!() };
        img[0] += 1;
        assert!(matches!(verify_frame_step(&m, &tree.root(), &forged, b"turn"), Err(CatenaUmemError::Frame(_))));
        // A mount over the learner's prefix.
        let l = learner();
        let over = CatenaMount::new(program(), vec![p(&[0, 0]), p(&[0, 1]), p(&[1, 0]), p(&[1, 1, 1, 0])]).unwrap();
        let mut timeline = UmemTimeline::new(l, tree.root());
        assert_eq!(timeline.accept_step(&over, &step, b"turn"), Err(CatenaUmemError::Mount("the mount overlaps the learner's prefix")));
    }

    /// One veiled step on the state word `s0` (kernel input 10), from freshly sealed pages.
    fn veiled_step(s0: u64, seed: u8) -> (CatenaMount, PrefixRadixUmem, PrefixRadixUmem, Vec<PageState>, CatenaFrameStep) {
        let m = veiled_mount();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut args = ARGS;
        args[10] = s0;
        let pages = m.seal(&group_delta::pages(&args), &mut rng).unwrap();
        let tree = m.install(&skeleton(), &pages).unwrap();
        let (post_tree, post_pages, step) = prove_frame_step(&m, &tree, pages, b"turn", &mut rng).unwrap();
        (m, tree, post_tree, post_pages, step)
    }

    /// Every field element a veiled step carries besides commitments, Merkle paths and public
    /// outputs: the sumcheck messages, the layer claims, the table values, the link values and
    /// the pending claims of the pages it starts from.
    fn veiled_messages(step: &CatenaFrameStep) -> Vec<dsig_field::Ext5> {
        let StepReceipt::Veiled(r) = &step.receipt else { panic!() };
        let mut m = Vec::new();
        for l in &r.proof.adjoint.levels {
            m.extend([l.h, l.a, l.b]);
            m.extend(l.sumcheck.rounds.iter().flatten().copied());
            m.extend(l.sumcheck.mask_evals.iter().copied());
        }
        m.extend(r.proof.adjoint.inputs.rounds.iter().flatten().copied());
        m.extend(r.proof.adjoint.inputs.mask_evals.iter().copied());
        m.extend(r.proof.adjoint.table_values.iter().copied());
        m.extend(r.link_values.iter().copied());
        for page in &step.pages {
            if let PageOpening::Veiled(c) = page {
                m.extend(c.pending.iter().flat_map(|(point, value)| point.iter().copied().chain([*value])));
            }
        }
        m
    }

    /// Two secret state words `w != w'` under fresh commitments: both steps verify, and what the
    /// verifier is given has no place for a ported word of a veiled page: a veiled page's opening
    /// is a commitment, every output written to a veiled page is absent from the receipt, and no
    /// prover message is a base-field element. The messages of two proofs of the same word are
    /// as different as those of two words.
    #[test]
    fn a_veiled_step_shows_no_ported_word() {
        let (m, tree_a, post_a, pages_a, a) = veiled_step(2, 11);
        let (_, tree_a2, _, _, a2) = veiled_step(2, 12);
        let (_, tree_b, post_b, pages_b, b) = veiled_step(1, 13);
        for (tree, post, step) in [(&tree_a, &post_a, &a), (&tree_b, &post_b, &b)] {
            assert_eq!(verify_frame_step(&m, &tree.root(), step, b"turn").unwrap().0, post.root());
        }
        verify_frame_step(&m, &tree_a2.root(), &a2, b"turn").unwrap();
        // The two runs computed different things.
        assert_ne!(pages_a[group_delta::STATE as usize].words(), pages_b[group_delta::STATE as usize].words());

        let inbox = group_delta::INBOX as usize;
        for step in [&a, &a2, &b] {
            // Page openings: a commitment for each veiled page, the image of the open inbox.
            for (i, page) in step.pages.iter().enumerate() {
                match page {
                    PageOpening::Veiled(c) => assert!(i != inbox && c.pending.is_empty()),
                    PageOpening::Image(img) => assert!(i == inbox && img[..] == [ARGS[4], ARGS[5]]),
                    PageOpening::Anchored { .. } => panic!("no page of this mount is anchored"),
                }
            }
            // Every output of this kernel is written to the veiled state page: none is shown.
            assert!(step.shown_outputs().iter().all(Option::is_none));
            let StepReceipt::Veiled(r) = &step.receipt else { panic!() };
            assert_eq!((r.post.len(), r.carry.len(), r.link_values.len()), (3, 3, 3));
        }
        // Same shape whatever the words; no message repeats across fresh randomness or across
        // words; none lies in the base field, where a word in the clear would.
        let (ma, ma2, mb) = (veiled_messages(&a), veiled_messages(&a2), veiled_messages(&b));
        assert!(ma.len() > 100 && ma.len() == ma2.len() && ma.len() == mb.len());
        assert!(ma.iter().zip(&ma2).all(|(x, y)| x != y));
        assert!(ma.iter().zip(&mb).all(|(x, y)| x != y));
        assert!(!ma.iter().chain(&ma2).chain(&mb).any(|x| x.0[1..].iter().all(|c| *c == Fp::new(0))));
        assert_ne!(a.post_root, a2.post_root);

        // The step of one sealing does not verify on the root of another sealing of the same
        // words, nor with a page's commitment exchanged for that sealing's.
        assert!(matches!(verify_frame_step(&m, &tree_a2.root(), &a, b"turn"), Err(CatenaUmemError::Frame(_))));
        let mut swapped = a.clone();
        swapped.pages[group_delta::STATE as usize] = a2.pages[group_delta::STATE as usize].clone();
        assert!(matches!(verify_frame_step(&m, &tree_a.root(), &swapped, b"turn"), Err(CatenaUmemError::Frame(_))));
        // Another context, a claimed post-root, a veiled page shown as an image, the receipt of
        // the other run, and the same pages under an anchored mount.
        assert!(matches!(verify_frame_step(&m, &tree_a.root(), &a, b"other turn"), Err(CatenaUmemError::Port(PortError::Veil(_)))));
        let mut moved = a.clone();
        moved.post_root = b.post_root;
        assert!(matches!(verify_frame_step(&m, &tree_a.root(), &moved, b"turn"), Err(CatenaUmemError::Frame(_))));
        let mut shown = a.clone();
        shown.pages[group_delta::STATE as usize] = PageOpening::Image(vec![2, 3, 0, 0]);
        assert!(matches!(verify_frame_step(&m, &tree_a.root(), &shown, b"turn"), Err(CatenaUmemError::Frame(_))));
        let mut crossed = a.clone();
        crossed.receipt = b.receipt.clone();
        assert!(matches!(verify_frame_step(&m, &tree_a.root(), &crossed, b"turn"), Err(CatenaUmemError::Port(PortError::Veil(_)))));
        assert!(matches!(verify_frame_step(&mount(), &tree_a.root(), &a, b"turn"), Err(CatenaUmemError::Frame(_))));
    }

    /// Veiled pages persist: the next step starts from the carried commitments in the post-root
    /// and discharges their pending claims; a replay and a step from a re-sealed page do not.
    #[test]
    fn veiled_pages_carry_across_steps() {
        let (m, tree0, tree1, mut pages1, step0) = veiled_step(2, 21);
        let mut rng = XofRng::from_seed([22; 32]);
        let mut timeline = UmemTimeline::new(learner(), tree0.root());
        // The learner's prefix is outside this mount; the timeline only follows roots here.
        timeline.accept_step(&m, &step0, b"turn").unwrap();
        assert_eq!(timeline.root, tree1.root());

        // The inbox writer refills the consumed tokens.
        let inbox = group_delta::INBOX as usize;
        assert_eq!(pages1[inbox].words(), &[0, 0]);
        pages1[inbox] = PageState::Open(vec![ARGS[4], ARGS[5]]);
        let tree1 = m.install(&tree1, &pages1).unwrap();
        timeline.root = tree1.root();

        let state_words = pages1[group_delta::STATE as usize].words().to_vec();
        let (tree2, pages2, step1) = prove_frame_step(&m, &tree1, pages1, b"turn 2", &mut rng).unwrap();
        for page in &step1.pages {
            if let PageOpening::Veiled(c) = page {
                assert_eq!(c.pending.len(), 1);
            }
        }
        let before = timeline.clone();
        timeline.accept_step(&m, &step1, b"turn 2").unwrap();
        assert_eq!(timeline.root, tree2.root());
        // The state is at the kernel's fixed point for these inputs; its leaf is a fresh commitment.
        assert_eq!(pages2[group_delta::STATE as usize].words(), &state_words[..]);
        assert_ne!(tree2.get_at(&m.prefixes[group_delta::STATE as usize]), tree1.get_at(&m.prefixes[group_delta::STATE as usize]));
        // The first step again, on the root it produced.
        assert!(matches!(before.clone().accept_step(&m, &step0, b"turn"), Err(CatenaUmemError::Frame(_))));
        // A pending claim dropped from a page's opening is another leaf.
        let mut dropped = step1.clone();
        let PageOpening::Veiled(c) = &mut dropped.pages[group_delta::STATE as usize] else { panic!() };
        c.pending.clear();
        assert!(matches!(before.clone().accept_step(&m, &dropped, b"turn 2"), Err(CatenaUmemError::Frame(_))));
        // The state page re-sealed by its holder to the right words is another leaf too: a
        // veiled page moves only by a proved step.
        let mut resealed = m.seal(&[vec![0; 8], vec![0; 8], state_words, vec![0, 0]], &mut rng).unwrap();
        let PageState::Veiled(p) = resealed.swap_remove(group_delta::STATE as usize) else { panic!() };
        let mut forged = step1.clone();
        forged.pages[group_delta::STATE as usize] = PageOpening::Veiled(p.public().clone());
        assert!(matches!(before.clone().accept_step(&m, &forged, b"turn 2"), Err(CatenaUmemError::Frame(_))));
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
        assert!(matches!(
            CatenaMount::new(program(), vec![p(&[0]), p(&[0, 1]), p(&[1, 1, 0]), p(&[1, 1, 1, 0])]),
            Err(CatenaUmemError::Mount(_))
        ));
    }
}

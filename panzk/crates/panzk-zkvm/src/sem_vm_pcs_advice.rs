//! Production witness advice for a receiver-registered uniform PCS opening book.
use super::*;
use dsig_binfield::merkle::{DigestWidth, bin_hash_field_leaf, bin_hash_node};
use dsig_binfield::pcs::{dual_x_frob_tables, dual_y_frob_tables, final_codeword, powers_alpha, OpenedFibers, OpeningEncoding, RingFrobCoeffs, Subspaces};
#[cfg(test)]
use dsig_binfield::pcs::TreeOpening;
use dsig_binfield::transcript::FORMAT_WORD;
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinExt, BinPcsParams, BinPcsProof, GF2_64};
use dsig_field::keccak::DOMAIN_DUPLEX;
use std::path::{Path, PathBuf};

/// Witness advice is selected before issuance. The two plan files are
/// rechecked from the same bytes later parsed by the advice compiler.
pub(crate) struct PcsAdviceSelection {
    pub(crate) dir: PathBuf,
    pins: Option<([u8; 32], [u8; 32])>,
}

fn plan_hash(label: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut input = b"panzk-zkvm/registered-pcs-advice/v1".to_vec();
    input.extend_from_slice(label);
    input.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    input.extend_from_slice(bytes);
    let mut digest = [0; 32];
    dsig_field::keccak::turboshake256(
        &input, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut digest,
    );
    digest
}

impl PcsAdviceSelection {
    pub(crate) fn registered(dir: &Path) -> Result<Self, SemVmError> {
        let read = |name: &str| std::fs::read(dir.join(name))
            .map_err(|e| SemVmError::InvalidProgram(format!("registered {name}: {e}")));
        let tx = read("q22.txplan")?;
        let qp = read("q22.qpplan")?;
        if tx.len() < 14 * 8 || qp.len() < 5 * 8
            || tx.len() % 8 != 0 || qp.len() % 8 != 0 {
            return Err(SemVmError::InvalidProgram("invalid q22 advice plan framing".into()));
        }
        Ok(Self { dir: dir.to_owned(), pins: Some((
            plan_hash(b"q22.txplan", &tx), plan_hash(b"q22.qpplan", &qp),
        )) })
    }

    #[cfg(test)]
    pub(crate) fn test_dir(dir: &Path) -> Self {
        Self { dir: dir.to_owned(), pins: None }
    }

    pub(crate) fn accepts(&self, tx: &[u8], qp: &[u8]) -> bool {
        self.pins.is_none_or(|(a, b)|
            a == plan_hash(b"q22.txplan", tx) && b == plan_hash(b"q22.qpplan", qp))
    }
}
#[cfg(test)]
const KAT: &str = include_str!("../../../../dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean");
#[cfg(test)]
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// A known-answer case: protocol label, descriptor words (as LE bytes), the root at the
/// descriptor's digest width (`BinPcsParams::digest_width`, 32 or 48 bytes), claims
/// `(z, v)` as bytes, proof bytes; and, for an opening inside a longer proof (`Binding::InProof`),
/// the aligned 25-word `DuplexState` it resumes from instead of a fresh transcript on `proto`.
#[derive(Clone)]
pub(super) struct Kat {
    pub(super) proto: Vec<u8>,
    pub(super) desc: Vec<u8>,
    pub(super) root: Vec<u8>,
    pub(super) claims: Vec<(Vec<u8>, Vec<u8>)>,
    pub(super) proof: Vec<u8>,
    pub(super) bound_state: Option<[u64; 25]>,
}

#[cfg(test)]
impl Kat {
    /// The root as a [`BinDigest`]: its bytes, zero past its width.
    pub(super) fn root_digest(&self) -> BinDigest {
        let mut d = [0; BIN_DIGEST_BYTES];
        d[..self.root.len()].copy_from_slice(&self.root);
        d
    }
}

#[cfg(test)]
pub(super) fn kat(name: &str) -> Kat {
    kat_case(name, "honest")
}

#[cfg(test)]
pub(super) fn kat_case(name: &str, case: &str) -> Kat {
    let key = format!("\"case {name}/{case} ");
    let line = KAT.lines().find(|l| l.trim_start().starts_with(&key)).expect("the case");
    let line = line.trim().trim_end_matches(',').trim_matches('"');
    let f: Vec<&str> = line.split(' ').collect();
    let claims = if f[5] == "-" {
        Vec::new()
    } else {
        f[5].split(',').map(|c| {
            let (z, v) = c.split_once(':').unwrap();
            (unhex(z), unhex(v))
        }).collect()
    };
    Kat { proto: unhex(f[2]), desc: unhex(f[3]), root: unhex(f[4]), claims, proof: unhex(f[6]), bound_state: None }
}

/// Recorded word-duplex transcript: flat absorbed words `A` and per-squeezing-call 17-word outputs `O`.
pub(super) struct ReplayOut {
    pub(super) absorbed: Vec<u64>,
    pub(super) squeezed: Vec<[u64; 17]>,
}

/// The `0x30` word duplex of `dsig_field::Duplex`, recording `A` and `O`.
struct WordDuplex {
    st: [u64; 25],
    pending: Vec<u64>,
    squeezing: bool,
    pos: usize,
    absorbed: Vec<u64>,
    squeezed: Vec<[u64; 17]>,
}

impl WordDuplex {
    fn new(proto: &[u8]) -> Self {
        let mut d = WordDuplex {
            st: [0; 25],
            pending: Vec::with_capacity(16),
            squeezing: false,
            pos: 0,
            absorbed: Vec::new(),
            squeezed: Vec::new(),
        };
        d.absorb_word(FORMAT_WORD);
        d.absorb_bytes(proto);
        d
    }

    fn from_aligned(st: [u64; 25]) -> Self {
        WordDuplex {
            st,
            pending: Vec::with_capacity(16),
            squeezing: false,
            pos: 0,
            absorbed: Vec::new(),
            squeezed: Vec::new(),
        }
    }

    fn call(&mut self, sigma: &[u64]) {
        debug_assert!(sigma.len() <= 16);
        for (s, &w) in self.st.iter_mut().zip(sigma) {
            *s ^= w;
        }
        self.st[sigma.len()] ^= DOMAIN_DUPLEX as u64;
        self.st[16] ^= 0x80u64 << 56;
        keccak_p(&mut self.st, 12);
    }

    fn absorb_word(&mut self, w: u64) {
        self.absorbed.push(w);
        if self.squeezing {
            self.squeezing = false;
            self.pending.clear();
            self.pos = 0;
        }
        if self.pending.len() == 16 {
            let p = core::mem::take(&mut self.pending);
            self.call(&p);
        }
        self.pending.push(w);
    }

    fn absorb_words(&mut self, ws: &[u64]) {
        for &w in ws {
            self.absorb_word(w);
        }
    }

    fn absorb_bytes(&mut self, bs: &[u8]) {
        self.absorb_word(bs.len() as u64);
        for c in bs.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            self.absorb_word(u64::from_le_bytes(b));
        }
    }

    fn absorb_le_bytes(&mut self, bs: &[u8]) {
        debug_assert_eq!(bs.len() % 8, 0);
        for c in bs.chunks_exact(8) {
            self.absorb_word(u64::from_le_bytes(c.try_into().unwrap()));
        }
    }

    fn absorb_exts(&mut self, xs: &[BinExt]) {
        for x in xs {
            for limb in x.0 {
                self.absorb_word(limb.0);
            }
        }
    }

    fn draw_word(&mut self) -> u64 {
        if !self.squeezing {
            let p = core::mem::take(&mut self.pending);
            self.call(&p);
            self.squeezed.push(self.st[..17].try_into().unwrap());
            self.squeezing = true;
            self.pos = 0;
        } else if self.pos == 17 {
            self.call(&[]);
            self.squeezed.push(self.st[..17].try_into().unwrap());
            self.pos = 0;
        }
        let w = self.st[self.pos];
        self.pos += 1;
        w
    }

    fn ext(&mut self) -> [u64; 5] {
        core::array::from_fn(|_| self.draw_word())
    }
}

/// `coins`, replayed natively over the `0x30` word duplex: returns `(ReplayOut, challenges)` where
/// `challenges` holds `eta`, `alpha`, fold `(alpha_j, beta_j)`, tail `r_j`, `pow`, and `queries`.
pub(super) fn replay(k: &Kat, params: &BinPcsParams) -> (ReplayOut, Vec<Vec<u64>>) {
    replay_impl(k, params)
}

fn replay_impl(k: &Kat, params: &BinPcsParams) -> (ReplayOut, Vec<Vec<u64>>) {
    let width = params.digest_width();
    let pf = BinPcsProof::from_bytes(&k.proof, width).expect("a proof");
    assert_eq!(k.root.len(), width.bytes(), "the root takes the parameters' digest width");
    let mut d = match k.bound_state {
        Some(st) => WordDuplex::from_aligned(st),
        None => WordDuplex::new(&k.proto),
    };
    let mut out = Vec::new();
    if k.bound_state.is_none() {
        let desc_words: Vec<u64> = k.desc.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        d.absorb_words(&desc_words);
        d.absorb_word(k.claims.len() as u64);
        for (z, v) in &k.claims {
            d.absorb_le_bytes(z);
            d.absorb_le_bytes(v);
        }
        d.absorb_le_bytes(&k.root);
    }
    for s in &pf.lane_evals {
        d.absorb_exts(s);
    }
    out.push(d.ext().to_vec());
    out.push(d.ext().to_vec());
    let mut i = 0;
    for (s, &kf) in params.fold_schedule.iter().enumerate() {
        for _ in 0..kf {
            d.absorb_exts(&pf.sumcheck[i]);
            d.absorb_exts(&pf.fold_terms[i]);
            out.push(d.ext().to_vec());
            out.push(d.ext().to_vec());
            i += 1;
        }
        if s + 1 < params.fold_schedule.len() {
            d.absorb_le_bytes(&pf.inner_roots[s][..width.bytes()]);
        }
    }
    d.absorb_exts(&pf.final_coeffs);
    for _ in 0..params.final_vars {
        d.absorb_exts(&pf.sumcheck[i]);
        out.push(d.ext().to_vec());
        i += 1;
    }
    d.absorb_word(pf.pow_nonce);
    out.push(vec![d.draw_word()]);
    let bits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    for _ in 0..params.queries {
        out.push(vec![if bits == 0 { 0 } else { d.draw_word() & ((1u64 << bits) - 1) }]);
    }
    (ReplayOut { absorbed: d.absorbed, squeezed: d.squeezed }, out)
}

/// The model's coins for `name` (Lean `Dsig.Spine.BinPcsVerify.coins`), including `pow` word.
pub(super) struct TxPlan {
    pub(super) a_words: usize,
    pub(super) o_base: usize,
    pub(super) n_squeeze: usize,
    pub(super) q_w: usize,
    p_cell: usize,
    s_cell: usize,
    pub(super) k_cell: usize,
    pub(super) end_cell: usize,
    bits: usize,
    pub(super) nq: usize,
    pub(super) enc_tag: usize,
    pub(super) is_bound: bool,
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) lanes: usize,
}

pub(super) fn tx_plan(bytes: &[u8]) -> TxPlan {
    let w: Vec<u64> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let h: Vec<usize> = w[..14].iter().map(|&x| x as usize).collect();
    TxPlan {
        a_words: h[0],
        o_base: h[1],
        n_squeeze: h[2],
        q_w: h[3],
        p_cell: h[4],
        s_cell: h[5],
        k_cell: h[6],
        end_cell: h[7],
        bits: h[8],
        nq: h[9],
        enc_tag: h[10],
        is_bound: h[11] != 0,
        lanes: h[12],
    }
}

/// The query list's advice (`OpeningEncoding::Merged`): sampled `q`, position `p_i` in sorted
/// deduplicated list `s`, and witness index `r_j` with `q_{r_j} = s_j`.
pub(super) struct Queries {
    pub(super) q: Vec<u64>,
    p: Vec<u64>,
    pub(super) s: Vec<u64>,
    r: Vec<u64>,
}

pub(super) fn queries(q: &[u64]) -> Queries {
    let mut s = q.to_vec();
    s.sort_unstable();
    s.dedup();
    let p = q.iter().map(|x| s.binary_search(x).unwrap() as u64).collect();
    let r = s.iter().map(|x| q.iter().position(|y| y == x).unwrap() as u64).collect();
    Queries { q: q.to_vec(), p, s, r }
}

/// The transcript arena: absorbed words `A`, squeezing outputs `O`, sampled `q`, and (for
/// `OpeningEncoding::Merged`) the sorted query list cells (`SemVmTranscript.TxArena`).
pub(super) fn arena(rep: &ReplayOut, plan: &TxPlan, qs: &Queries) -> Vec<u64> {
    assert!(rep.absorbed.len() <= plan.a_words, "absorbed words fit in aWords");
    assert_eq!(rep.squeezed.len(), plan.n_squeeze, "squeezed call count");
    let mut a = vec![0u64; 2 * plan.end_cell];
    a[..rep.absorbed.len()].copy_from_slice(&rep.absorbed);
    for (k, blk) in rep.squeezed.iter().enumerate() {
        a[plan.o_base + 18 * k..plan.o_base + 18 * k + 17].copy_from_slice(blk);
    }
    a[plan.q_w..plan.q_w + qs.q.len()].copy_from_slice(&qs.q);
    if plan.enc_tag == OpeningEncoding::Merged.descriptor_tag() as usize {
        for (i, &p) in qs.p.iter().enumerate() {
            a[2 * (plan.p_cell + i)] = p;
        }
        for (j, (&x, &r)) in qs.s.iter().zip(&qs.r).enumerate() {
            a[2 * (plan.s_cell + j)] = x;
            a[2 * (plan.s_cell + j) + 1] = r;
        }
        a[2 * plan.k_cell] = qs.s.len() as u64;
    }
    a
}

/// The query words of a replay's coins (its last `nq`), reduced to their bits.
pub(super) fn sampled(native: &[Vec<u64>], plan: &TxPlan) -> Vec<u64> {
    native[native.len() - plan.nq..].iter().map(|w| w[0] & ((1u64 << plan.bits) - 1)).collect()
}

/// One stage of a query-phase plan (`SemVmQueryPhase.QpStage`): fold arity `k`, tree height `h`,
/// canopy depth and the digest's words `dw` (the plan's `rootPos`, the root's word in the
/// transcript's absorbed stream, is the program's own and the layout does not read it).
struct QpStage {
    k: usize,
    h: usize,
    canopy: usize,
    dw: usize,
}

struct QpPlan {
    hdr: usize,
    pow_bits: usize,
    encoding: OpeningEncoding,
    is_bound: bool,
    stages: Vec<QpStage>,
}

impl QpPlan {
    /// Whether every stage's digests take `width` (the opening's `BinPcsParams::digest_width`).
    fn has_width(&self, width: DigestWidth) -> bool {
        self.stages.iter().all(|st| st.dw == width.words())
    }
}

/// `SemVmQueryPhase.encodeQpPlan`: `[qpHdr, powBits, encTag, isBound, nStages]`, then per stage
/// `(k, h, canopy, rootPos, dw)`. `None` when the bytes are not such a plan.
fn qp_plan(b: &[u8]) -> Option<QpPlan> {
    if b.len() % 8 != 0 {
        return None;
    }
    let w: Vec<usize> = b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()) as usize).collect();
    let encoding = match *w.get(2)? {
        0 => OpeningEncoding::Merged,
        1 => OpeningEncoding::CanopyPaths,
        _ => return None,
    };
    let n = w[4];
    if w.len() != 5 + 5 * n {
        return None;
    }
    let stages = w[5..]
        .chunks_exact(5)
        .map(|s| QpStage { k: s[0], h: s[1], canopy: s[2], dw: s[4] })
        .collect();
    Some(QpPlan { hdr: w[0], pow_bits: w[1], encoding, is_bound: w[3] != 0, stages })
}

fn kat_of(
    proto: Vec<u8>,
    p: &BinPcsParams,
    root: &BinDigest,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &BinPcsProof,
    bound_state: Option<[u64; 25]>,
) -> Kat {
    Kat {
        proto,
        desc: p.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect(),
        root: root[..p.digest_width().bytes()].to_vec(),
        claims: claims.iter().map(|(z, v)| (z.iter().flat_map(|e| e.to_bytes()).collect(), v.to_bytes().to_vec())).collect(),
        proof: proof.to_bytes(),
        bound_state,
    }
}

/// A digest's three-cell slot in the arena: its words, zero from its width on (a [`BinDigest`] is
/// zero past its width). The program reads the first `dw` (`SemVmQueryPhase.dCells`).
fn slot(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_of(w: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|i| GF2_64(w[i])))
}

/// The addressed merged climb in the program's queue order.
fn queue_climb(width: DigestWidth, tree: u64, h: usize, leaves: &[(u64, BinDigest)], sibs: &[BinDigest]) -> (Vec<(u64, BinDigest)>, bool) {
    let mut q: Vec<(u64, BinDigest)> = leaves.iter().map(|&(i, d)| ((1u64 << h) + i, d)).collect();
    let (mut hp, mut sp) = (0, 0);
    while hp < q.len() {
        let (n, d) = q[hp];
        let parent = n >> 1;
        let depth_from_root = (63 - parent.leading_zeros()) as usize;
        let level = (h - depth_from_root) as u32;
        let index = parent - (1u64 << depth_from_root);
        let node = if hp + 1 < q.len() && q[hp + 1].0 == n ^ 1 {
            hp += 2;
            bin_hash_node(width, tree, level, index, &d, &q[hp - 1].1)
        } else {
            let Some(s) = sibs.get(sp) else { break };
            sp += 1;
            hp += 1;
            if n % 2 == 0 { bin_hash_node(width, tree, level, index, &d, s) } else { bin_hash_node(width, tree, level, index, s, &d) }
        };
        q.push((parent, node));
        if parent == 1 {
            return (q, sp == sibs.len());
        }
    }
    (q, false)
}

/// Build the `2^(c + 1)`-slot addressed canopy heap (`heap[2^c + i] = canopy[i]`, `heap[1] = root`,
/// `heap[node] = bin_hash_node(width, tree, h - depth, idx, heap[2*node], heap[2*node+1])`), each
/// node in its six-word slot.
fn build_canopy_heap(width: DigestWidth, tree: u64, h: usize, c: usize, canopy: &[BinDigest]) -> Vec<[u64; 6]> {
    let mut heap = vec![[0u8; BIN_DIGEST_BYTES]; 1usize << (c + 1)];
    let base = 1usize << c;
    let take = canopy.len().min(base);
    heap[base..base + take].copy_from_slice(&canopy[..take]);
    for d in (0..c).rev() {
        let lvl = (h - d) as u32;
        let start = 1usize << d;
        for idx in 0..start {
            let node = start + idx;
            heap[node] = bin_hash_node(width, tree, lvl, idx as u64, &heap[2 * node], &heap[2 * node + 1]);
        }
    }
    heap.iter().map(slot).collect()
}

/// One stage's advice (covers both `Merged` and `CanopyPaths`).
#[derive(Clone)]
struct StageAdvice {
    nbase: u64,
    next: u64,
    nsib: u64,
    ncan: u64,
    syms: Vec<u64>,
    sibs: Vec<[u64; 6]>,
    queue: Vec<(u64, [u64; 6])>,
    canopy_heap: Vec<[u64; 6]>,
    list: Vec<u64>,
    folds: Vec<[u64; 5]>,
}

#[derive(Clone)]
struct Advice {
    stages: Vec<StageAdvice>,
    fcw: Vec<[u64; 5]>,
    field: Vec<[u64; 5]>,
    stmt: [u64; 4],
    sponge: Option<[u64; 25]>,
    /// The bound root's slot: the root's words, then (when the caller knows the parent's
    /// absorbed stream) the words after it up to five (`TransparentOpening.rootOffs`), zero past.
    bound_root: Option<[u64; 6]>,
    bound_claims: Vec<u64>,
}

fn stmt_cell(qp: &QpPlan) -> usize {
    (qp.hdr + 4 * qp.stages.len() + 2) / 2 * 2
}

fn sp_cell(qp: &QpPlan) -> usize {
    stmt_cell(qp) + 2
}

fn bound_root_cell(qp: &QpPlan) -> usize {
    sp_cell(qp) + 13
}

fn bound_claims_cell(qp: &QpPlan) -> usize {
    bound_root_cell(qp) + 3
}

/// `SemVmQueryPhase.stmtDigest`: TurboSHAKE256 (domain `0x2E`, 32 bytes) of the 32-byte
/// `paramsDigest` (`0x2D` hash of `k.desc`), the aligned 25-word starting state (for `.bound`
/// openings), the root's `dw` words (`8 dw` bytes, no padding), and each claim's `(z, v)` bytes.
fn stmt_digest(k: &Kat) -> [u64; 4] {
    let mut pd = [0u8; 32];
    dsig_field::keccak::turboshake256(&k.desc, DOMAIN_BINPCS_PARAMS, &mut pd);
    let mut m: Vec<u8> = pd.to_vec();
    if let Some(st) = k.bound_state {
        m.extend(st.iter().flat_map(|w| w.to_le_bytes()));
    }
    m.extend_from_slice(&k.root);
    for (z, v) in &k.claims {
        m.extend_from_slice(z);
        m.extend_from_slice(v);
    }
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&m, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

fn encodable(pf: &BinPcsProof, p: &BinPcsParams, k: &Kat, n_claims: usize) -> bool {
    k.claims.len() == n_claims
        && pf.digest_width == p.digest_width()
        && k.claims.iter().all(|(z, _)| z.len() == 40 * p.bit_vars)
        && pf.lane_evals.len() == n_claims
        && pf.sumcheck.len() == p.word_vars
        && pf.fold_terms.len() == p.total_folds()
        && pf.inner_roots.len() + 1 == p.fold_schedule.len()
        && pf.final_coeffs.len() == (1 << p.final_vars) + 1
        && pf.openings.len() == p.fold_schedule.len()
        && match p.encoding {
            OpeningEncoding::Merged => pf.canopies.is_empty(),
            OpeningEncoding::CanopyPaths => pf.canopies.len() == p.fold_schedule.len(),
        }
}

fn fold_challenges(native: &[Vec<u64>], p: &BinPcsParams) -> Vec<(BinExt, BinExt)> {
    (0..p.total_folds()).map(|i| (ext_of(&native[2 + 2 * i]), ext_of(&native[3 + 2 * i]))).collect()
}

/// Per stage, the folds of its fibers for `OpeningEncoding::Merged`.
fn stage_folds_merged(p: &BinPcsParams, pf: &BinPcsProof, qs: &[u64], fc: &[(BinExt, BinExt)]) -> Option<Vec<Vec<BinExt>>> {
    let d0 = p.word_vars + p.log_inv_rate;
    let subs = Subspaces::coset(d0, p.word_vars + 1);
    let of = OpenedFibers::rebuild(p, pf, qs.iter().map(|&q| q as usize).collect(), fc, &subs).ok()?;
    let mut out = Vec::new();
    for s in 0..of.stages.len() {
        if s + 1 < of.stages.len() {
            let k = p.fold_schedule[s + 1];
            let nx = &of.stages[s + 1];
            out.push(of.stages[s].queries.iter().map(|&q| {
                let j = nx.queries.iter().position(|&x| x == q >> k).unwrap();
                nx.fibers[(j << k) + (q & ((1 << k) - 1))]
            }).collect());
        } else {
            out.push(of.last_folds.iter().map(|&(_, f)| f).collect());
        }
    }
    Some(out)
}

/// Per stage, the folds of all `nq` drawn queries for `OpeningEncoding::CanopyPaths`.
#[cfg(test)]
fn stage_folds_canopy(p: &BinPcsParams, pf: &BinPcsProof, drawn: &[u64], fc: &[(BinExt, BinExt)]) -> Option<Vec<Vec<BinExt>>> {
    let d0 = p.word_vars + p.log_inv_rate;
    let subs = Subspaces::coset(d0, p.word_vars + 1);
    let n_stages = p.fold_schedule.len();
    let n = drawn.len();
    let mut out = vec![Vec::with_capacity(n); n_stages];
    for (j, &q) in drawn.iter().enumerate() {
        let mut one = Vec::with_capacity(n_stages);
        for (s, &k) in p.fold_schedule.iter().enumerate() {
            let op = &pf.openings[s];
            let len = if s == 0 { 1usize << k } else { (1usize << k) - 1 };
            if s == 0 {
                let slice = op.base_fibers.get(j * len..(j + 1) * len)?;
                one.push(TreeOpening { base_fibers: slice.to_vec(), ext_fibers: Vec::new(), siblings: Vec::new() });
            } else {
                let slice = op.ext_fibers.get(j * len..(j + 1) * len)?;
                one.push(TreeOpening { base_fibers: Vec::new(), ext_fibers: slice.to_vec(), siblings: Vec::new() });
            }
        }
        let of = OpenedFibers::rebuild_openings(p, &one, vec![q as usize], fc, &subs).ok()?;
        for s in 0..n_stages {
            if s + 1 < n_stages {
                let k_next = p.fold_schedule[s + 1];
                let q_s = of.stages[s].queries[0];
                let off = q_s & ((1 << k_next) - 1);
                out[s].push(of.stages[s + 1].fibers[off]);
            } else {
                out[s].push(of.last_folds[0].1);
            }
        }
    }
    Some(out)
}

fn ext_words(f: &BinExt) -> [u64; 5] {
    core::array::from_fn(|i| f.0[i].0)
}

fn bytes_to_words(b: &[u8]) -> Vec<u64> {
    assert_eq!(b.len() % 8, 0);
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Build honest prover advice for either `OpeningEncoding::Merged` or `OpeningEncoding::CanopyPaths`.
fn advice(
    qp: &QpPlan,
    pf: &BinPcsProof,
    qs_sorted: &[u64],
    folds: &[Vec<BinExt>],
    fcw: &[BinExt],
    field: Vec<[u64; 5]>,
    k: &Kat,
) -> Advice {
    let width = pf.digest_width;
    let mut stages = Vec::new();
    let fw = |f: &BinExt| -> [u64; 5] { core::array::from_fn(|i| f.0[i].0) };
    match qp.encoding {
        OpeningEncoding::Merged => {
            let mut prev: Vec<u64> = qs_sorted.to_vec();
            for (s, &QpStage { k: kf, h, .. }) in qp.stages.iter().enumerate() {
                let op = &pf.openings[s];
                let w = 1usize << kf;
                let (syms, list, leaves): (Vec<u64>, Vec<u64>, Vec<(u64, BinDigest)>) = if s == 0 {
                    let base: Vec<u64> = op.base_fibers.iter().map(|x| x.0).collect();
                    let leaves = qs_sorted
                        .iter()
                        .enumerate()
                        .map(|(j, &q)| {
                            let f: Vec<GF2_64> = (0..w).map(|t| GF2_64(base.get(j * w + t).copied().unwrap_or(0))).collect();
                            (q, bin_hash_field_leaf(width, 0, q, &f))
                        })
                        .collect();
                    (base, Vec::new(), leaves)
                } else {
                    let mut nq: Vec<u64> = prev.iter().map(|&x| x >> kf).collect();
                    nq.dedup();
                    let (mut pp, mut ep) = (0, 0);
                    let leaves = nq
                        .iter()
                        .map(|&q| {
                            let f: Vec<BinExt> = (0..w as u64)
                                .map(|t| {
                                    if pp < prev.len() && prev[pp] == (q << kf) + t {
                                        pp += 1;
                                        folds[s - 1].get(pp - 1).copied().unwrap_or(BinExt::ZERO)
                                    } else {
                                        ep += 1;
                                        op.ext_fibers.get(ep - 1).copied().unwrap_or(BinExt::ZERO)
                                    }
                                })
                                .collect();
                            (q, bin_hash_field_leaf(width, s as u64, q, &f))
                        })
                        .collect();
                    (op.ext_fibers.iter().flat_map(|e| e.0.map(|x| x.0)).collect(), nq, leaves)
                };
                let (queue, _) = queue_climb(width, s as u64, h, &leaves, &op.siblings);
                if s > 0 {
                    prev = list.clone();
                }
                stages.push(StageAdvice {
                    nbase: op.base_fibers.len() as u64,
                    next: op.ext_fibers.len() as u64,
                    nsib: op.siblings.len() as u64,
                    ncan: 0,
                    syms,
                    sibs: op.siblings.iter().map(slot).collect(),
                    queue: queue.iter().map(|(n, d)| (*n, slot(d))).collect(),
                    canopy_heap: Vec::new(),
                    list,
                    folds: folds[s].iter().map(fw).collect(),
                });
            }
        }
        OpeningEncoding::CanopyPaths => {
            for (s, &QpStage { h, canopy: c, .. }) in qp.stages.iter().enumerate() {
                let op = &pf.openings[s];
                let can = &pf.canopies[s];
                let syms = if s == 0 {
                    op.base_fibers.iter().map(|x| x.0).collect()
                } else {
                    op.ext_fibers.iter().flat_map(|e| e.0.map(|x| x.0)).collect()
                };
                stages.push(StageAdvice {
                    nbase: op.base_fibers.len() as u64,
                    next: op.ext_fibers.len() as u64,
                    nsib: op.siblings.len() as u64,
                    ncan: can.len() as u64,
                    syms,
                    sibs: op.siblings.iter().map(slot).collect(),
                    queue: Vec::new(),
                    canopy_heap: build_canopy_heap(width, s as u64, h, c, can),
                    list: Vec::new(),
                    folds: folds[s].iter().map(fw).collect(),
                });
            }
        }
    }
    let (bound_root, bound_claims) = if qp.is_bound {
        let mut root = [0u64; 6];
        root[..k.root.len() / 8].copy_from_slice(&bytes_to_words(&k.root));
        let mut cw = Vec::new();
        for (z, v) in &k.claims {
            cw.extend(bytes_to_words(z));
            cw.extend(bytes_to_words(v));
        }
        (Some(root), cw)
    } else {
        (None, Vec::new())
    };
    Advice {
        stages,
        fcw: fcw.iter().map(ext_words).collect(),
        field,
        stmt: stmt_digest(k),
        sponge: k.bound_state,
        bound_root,
        bound_claims,
    }
}

/// Lay out the full arena: transcript arena, header cells, statement cell, bound inputs (when
/// `.bound`), per-stage opening arrays, and final codeword + field advice.
fn lay_out(mut a: Vec<u64>, qp: &QpPlan, adv: &Advice) -> Vec<u64> {
    let n = qp.stages.len();
    assert_eq!(a.len(), 2 * qp.hdr, "the header follows the transcript's arena");
    let dc = stmt_cell(qp);
    a.resize(2 * (dc + 2), 0);
    a[2 * dc..2 * dc + 4].copy_from_slice(&adv.stmt);
    if qp.is_bound {
        let sc = sp_cell(qp);
        a.resize(2 * (sc + 13), 0);
        a[2 * sc..2 * sc + 25].copy_from_slice(&adv.sponge.expect("bound sponge"));
        let rc = bound_root_cell(qp);
        a.resize(2 * (rc + 3), 0);
        a[2 * rc..2 * rc + 6].copy_from_slice(&adv.bound_root.expect("bound root"));
        let cc = bound_claims_cell(qp);
        let ccells = adv.bound_claims.len().div_ceil(2);
        a.resize(2 * (cc + ccells), 0);
        a[2 * cc..2 * cc + adv.bound_claims.len()].copy_from_slice(&adv.bound_claims);
    }
    let alloc = |a: &mut Vec<u64>, ws: &[u64]| -> u64 {
        let c = a.len() / 2;
        a.extend_from_slice(ws);
        if a.len() % 2 == 1 {
            a.push(0);
        }
        c as u64
    };
    for (s, st) in adv.stages.iter().enumerate() {
        let p_sym = alloc(&mut a, &st.syms);
        let p_sib = alloc(&mut a, &st.sibs.iter().flat_map(|d| d.iter().copied()).collect::<Vec<_>>());
        let p_f = alloc(&mut a, &st.folds.iter().flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
        let h = 2 * (qp.hdr + 4 * s);
        match qp.encoding {
            OpeningEncoding::Merged => {
                let p_q = alloc(
                    &mut a,
                    &st.queue.iter().flat_map(|(n, d)| [*n].into_iter().chain(d.iter().copied()).chain([0])).collect::<Vec<_>>(),
                );
                let p_l = if st.list.is_empty() { 0 } else { alloc(&mut a, &st.list.iter().flat_map(|&q| [q, 0]).collect::<Vec<_>>()) };
                a[h..h + 8].copy_from_slice(&[st.nbase, st.next, st.nsib, p_sib, p_sym, p_q, p_l, p_f]);
            }
            OpeningEncoding::CanopyPaths => {
                let p_can = alloc(&mut a, &st.canopy_heap.iter().flat_map(|d| d.iter().copied()).collect::<Vec<_>>());
                a[h..h + 8].copy_from_slice(&[st.nbase, st.next, st.nsib, p_sib, p_sym, p_can, st.ncan, p_f]);
            }
        }
    }
    let p_fc = alloc(&mut a, &adv.fcw.iter().chain(&adv.field).flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
    a[2 * (qp.hdr + 4 * n)] = 0;
    a[2 * (qp.hdr + 4 * n) + 1] = p_fc;
    a.resize(a.len() + 64, 0);
    a
}

/// The arena of a bound one-claim `BinPcs` opening under `OpeningEncoding::Merged`
/// (`SemVmQueryPhase.vpBook` of `txPlan r (.bound .merged) 1`), laid out from the plans the Lean
/// emitter writes for it (`tx_bytes` from `encodeTxPlan`, `qp_bytes` from `encodeQpPlan`): its
/// transcript words, the sorted query list, the statement digest, the aligned start `state`, the
/// `root` and the claim `(point, value)`, each stage's opening, the final codeword and the field
/// half's advice, then 64 zero words. Every digest takes `p.digest_width()`.
///
/// The root's slot holds `root`'s `dw` words and then `after_root`: the parent's binding
/// (`TransparentOpening.bindPairs`) compares five-word blocks of the slot with the parent's
/// absorbed stream from the root's first word (`rootOffs`), so below five words the slot carries
/// the `5 - dw` absorbed words after the root (one at 32 bytes; none at 48). An opening no parent
/// binds passes zeros: the opening program reads only the root's words. `None` when the plans are
/// not a bound merged opening of `p`, `after_root` is not `5 - dw` words long, or the proof does
/// not have the plans' shape.
pub(crate) struct BoundArena {
    pub(crate) words: Vec<u64>,
    /// The statement digest at the arena's statement cell.
    pub(crate) stmt: [u64; 4],
    /// The challenges the opening's transcript draws (`replay`).
    pub(crate) native: Vec<Vec<u64>>,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn bound_opening_arena(
    tx_bytes: &[u8],
    qp_bytes: &[u8],
    p: &BinPcsParams,
    root: &BinDigest,
    after_root: &[u64],
    point: &[BinExt],
    value: BinExt,
    pf: &BinPcsProof,
    state: [u64; 25],
) -> Option<BoundArena> {
    if tx_bytes.len() < 14 * 8 || qp_bytes.len() < 5 * 8 || tx_bytes.len() % 8 != 0 || qp_bytes.len() % 8 != 0 {
        return None;
    }
    let tx = tx_plan(tx_bytes);
    let qp = qp_plan(qp_bytes)?;
    if !(tx.is_bound && qp.is_bound && qp.encoding == OpeningEncoding::Merged)
        || !qp.has_width(p.digest_width()) || qp.stages.len() != p.fold_schedule.len()
        || p.queries != tx.nq || p.pow_bits as usize != qp.pow_bits
        || !p.digest_width().holds(root) || after_root.len() != 5usize.saturating_sub(p.digest_width().words()) {
        return None;
    }
    let k = kat_of(Vec::new(), p, root, &[(point.to_vec(), value)], pf, Some(state));
    if !encodable(pf, p, &k, 1) { return None; }
    let (rep, native) = replay(&k, p);
    let qs = queries(&sampled(&native, &tx));
    let folds = stage_folds_merged(p, pf, &qs.s, &fold_challenges(&native, p))?;
    let subs = Subspaces::coset(p.word_vars + p.log_inv_rate, p.word_vars + 1);
    let fcw = final_codeword(p, &pf.final_coeffs, &subs);
    let field = field_advice(p, pf, &k, &native, &subs);
    let mut adv = advice(&qp, pf, &qs.s, &folds, &fcw, field, &k);
    let dw = p.digest_width().words();
    adv.bound_root.as_mut().expect("a bound opening's root")[dw..dw + after_root.len()].copy_from_slice(after_root);
    let words = lay_out(arena(&rep, &tx, &qs), &qp, &adv);
    Some(BoundArena { words, stmt: adv.stmt, native })
}

fn bitrev(x: usize, bits: usize) -> usize {
    (0..bits).fold(0, |acc, i| if (x >> i) & 1 == 1 { acc | 1 << (bits - 1 - i) } else { acc })
}

fn fc_mid(p: &BinPcsParams, fin: &[BinExt], subs: &Subspaces) -> Vec<BinExt> {
    let vars = p.final_vars + 1;
    let df = p.final_vars + p.log_inv_rate;
    let r = df - vars;
    let (a, b) = (vars / 2, vars - vars / 2);
    let n = 1usize << df;
    let mut cur: Vec<BinExt> = (0..n).map(|i| fin.get(bitrev(i >> r, vars)).copied().unwrap_or(BinExt::ZERO)).collect();
    for li in 0..a {
        let s = vars - 1 - li;
        let step = p.total_folds() + s;
        let half = 1usize << (df - s - 1);
        let mut nxt = cur.clone();
        for (i, x) in nxt.iter_mut().enumerate() {
            let (base, pp) = (i / (2 * half) * (2 * half), i % (2 * half));
            let j = pp / 2;
            let o = cur[base + half + j];
            let lo = cur[base + j] ^ (o * BinExt::from_gf64(subs.twiddle(step, j)));
            *x = if pp % 2 == 0 { lo } else { lo ^ o };
        }
        cur = nxt;
    }
    let mut out = vec![BinExt::ZERO; n];
    for (arr, &v) in cur.iter().enumerate() {
        let (tpp, beta, g) = (arr & ((1 << a) - 1), (arr >> a) & ((1 << r) - 1), arr >> (a + r));
        out[(((beta << a) + tpp) << b) | bitrev(g, b)] = v;
    }
    out
}

fn field_advice(p: &BinPcsParams, pf: &BinPcsProof, k: &Kat, native: &[Vec<u64>], subs: &Subspaces) -> Vec<[u64; 5]> {
    let ext40 = |b: &[u8]| BinExt::from_bytes(b.try_into().unwrap());
    let tf = p.total_folds();
    let eta = ext_of(&native[0]);
    let alpha = ext_of(&native[1]);
    let rp: Vec<BinExt> = (0..p.word_vars)
        .map(|t| if t < tf { ext_of(&native[2 + 2 * t]) } else { ext_of(&native[2 + 2 * tf + (t - tf)]) })
        .collect();
    let mut out: Vec<BinExt> = fc_mid(p, &pf.final_coeffs, subs);
    let mut c = [BinExt::ZERO; 64];
    let mut ep = BinExt::ONE;
    for lanes in &pf.lane_evals {
        for u in 0..64 {
            c[u] ^= ep * lanes[u];
        }
        out.extend_from_slice(&c);
        ep *= eta;
    }
    let pows = powers_alpha(alpha);
    let dx = dual_x_frob_tables();
    let s_tab: Vec<BinExt> = (0..64)
        .map(|a| (0..64).fold(BinExt::ZERO, |acc, u| acc ^ (pows[u] * BinExt::from_gf64(dx[a][u]))))
        .collect();
    let dy = dual_y_frob_tables();
    let t_tab: Vec<BinExt> = (0..5)
        .map(|b| {
            let mut acc = BinExt::ZERO;
            for v in 0..5 {
                let mut cur = pows[64 * v];
                for d in 0..5 {
                    if (dy[b][v] >> d) & 1 == 1 {
                        acc ^= cur;
                    }
                    cur = cur.mul_y();
                }
            }
            acc
        })
        .collect();
    out.extend_from_slice(&s_tab);
    out.extend((0..12).map(|j| t_tab[j % 5]));
    let fc = RingFrobCoeffs::new(&pows);
    let mut ep = BinExt::ONE;
    for (z, _) in &k.claims {
        let zs: Vec<BinExt> = z.chunks_exact(40).map(ext40).collect();
        out.push(fc.eval(&rp, &zs[6..], ep));
        ep *= eta;
    }
    let mut sig = BinExt::ZERO;
    let mut ap = BinExt::ONE;
    for kk in 0..320 {
        let row = (0..64).fold(0u64, |w, u| w | (((c[u].0[kk / 64].0 >> (kk % 64)) & 1) << u));
        sig ^= ap * BinExt::from_gf64(GF2_64(row));
        ap *= alpha;
    }
    out.push(sig);
    let mut v: Vec<BinExt> = pf.final_coeffs[..1 << p.final_vars].to_vec();
    for t in 0..p.final_vars {
        v = (0..v.len() / 2).map(|j| v[2 * j] ^ (rp[tf + t] * v[2 * j + 1])).collect();
    }
    out.push(v[0]);
    out.iter().map(ext_words).collect()
}

#[cfg(test)]
fn field_lanes(p: &BinPcsParams, k_claims: usize) -> [usize; 8] {
    let vars = p.final_vars + 1;
    let r = p.log_inv_rate - 1;
    let (a, b) = (vars / 2, vars - vars / 2);
    [1 << (r + b), 1 << (r + a), k_claims, 40 * k_claims, 1, 5, 1 << (p.final_vars - p.final_vars.min(4)), 1]
}

/// Expected fixed activation counts for `OpeningEncoding::CanopyPaths` (independent of sampled
/// queries!).
#[cfg(test)]
fn canopy_expected_activations(plan: &TxPlan, qp: &QpPlan, p: &BinPcsParams, k_claims: usize) -> Vec<usize> {
    let mut want = vec![1, plan.lanes];
    for &QpStage { h, canopy: c, .. } in &qp.stages {
        want.push(plan.nq);
        if c > 0 {
            want.push((1usize << c) - 1);
        }
        if h > c {
            want.push(plan.nq * (h - c));
        }
    }
    want.extend(field_lanes(p, k_claims));
    want
}

#[cfg(test)]
struct Run {
    prog: SemVmProgram,
    plan: TxPlan,
    qp: QpPlan,
    tx_arena: Vec<u64>,
    adv: Advice,
}

#[path = "fp_pcs.rs"]
pub(crate) mod fp_pcs;

#[cfg(test)]
fn exec(prog: &SemVmProgram, arena: Vec<u64>) -> SemExecution {
    prog.execute(0, 0, 0, 1 << 30, [0; 4], arena).unwrap()
}

#[cfg(test)]
#[path = "sem_vm_query_tests.rs"]
mod query_tests;

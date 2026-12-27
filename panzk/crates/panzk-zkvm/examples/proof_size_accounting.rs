// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every byte of the proofs a wallet, a node and Solana's program are sent, by what it is.
//!
//! One real proof of each kind is made, checked by its verifier, and taken apart by the fields its writer writes. The seeds
//! are fixed; the provers of a passkey and of a certificate take the machine's entropy beside them, so in those two the
//! queries, and with them how many nodes the paths share, are others in each run. A part's bytes are counted from those
//! fields (so many values of so many bytes), its framing from the writer's counts and tags, and a table whose parts do not
//! sum to the length of the proof's own bytes stops the run (`Sheet::close`). The tables are in
//! `docs/notes/proof-size-accounting.md`.
//!
//! ```text
//! cargo run -p panzk-zkvm --example proof_size_accounting [spend] [flow] [vc] [passkey] [zolean] [l1]
//! ```

use std::sync::Arc;

use dreggference_wire::pool5::{DrgPool5Note, SparsePool5Tree};
use dsig_binfield::{BinZkProfile, ChallengeField};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{GkrProof, LayerProof};
use dsig_realcrypto::sha256::sha256;
use dsig_sidecar::linked::{LinkProof as SidecarLink, SidecarLinkedProof};
use dsig_sidecar::p256::P256LinkedProof;
use dsig_sidecar::{PrimeField, Scalar};
use dsig_slab::pointer_link::ClaimBatchProof;
use dsig_slab::hidden::{FieldPayload, HiddenProof};
use dsig_slab::keccak_in_place::KeccakInPlaceProof;
use dsig_slab::slab_circuit::{CallProof, SlabCircuitProof};
use dsig_slab::zk::{ZkSlabOpening, ZkUniformOpening};
use dsig_slab::{AdjacentLinkProof, IntMulProof, PointerLinkProof, WiringProof};
use dsig_solana_wire::pcs::{BaseFoldParams, SolanaSecurityTier};
use dsig_solana_wire::wprg::VkView;
use panzk_passkey::delegation::{
    ChannelDelegationScope, DEFAULT_STATEMENT_BASE, FAST_POOL_DEPTH, PoolDelegationBundle, delegation_challenge, derive_nullifier_key,
    es256_cose_key, pool_id_leaf, pool_merkle_root, spend_ticket_nonce,
};
use panzk_passkey::statement::{Assertion, PoolWitness, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkSpinePasskeyProof};
use panzk_zkvm::sem_vm::SemVmZkProof;
use panzk_zkvm::solana_squared::flow_curve::{FLOW_RANK, FlowKeyDeal, FlowOrderCiphertext, FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_note::{Owned, Spending, flow_order_binding, owner_of};
use panzk_zkvm::solana_squared::shielded_spend::{Proven, Spend, l1_spend_key};
use panzk_zkvm::solana_squared::slot_encrypt::Setup;
use panzk_zkvm::solana_squared::slot_encrypt::ggm_envelope::{
    GGM_AEAD_TAG_BYTES, GGM_SHARED_C1_BYTES, GgmTicketMaster, PreFetchedTicket, SealedPayload, SingleUseTicketEnvelope, TicketSlabTree,
    seal_single_use_ticket, verify_all_ticket_columns,
};
use panzk_zkvm::solana_squared::step::l1::{Opening1, ROOMS};
use panzk_zkvm::standard_vc::{
    DovetailBlindPresentation, DovetailPresentation, HolderMessage, MLDSA_VC_CTX, Pending, Presentation, base64url, mldsa65_issuer_pair, verify,
    verify_dovetail, verify_dovetail_blind,
};
use panzk_zkvm::wire::WireWriter;
use panzk_zkvm::zolean::{ZoleanCert, ZoleanCertDag, ZoleanProof};
use panzk_zkvm::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};

#[path = "../tests/issuers/mod.rs"]
mod issuers;

/// What a byte of a proof is for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Kind {
    Commitments,
    Rounds,
    Values,
    Paths,
    Opened,
    Hiding,
    Lattice,
    Cipher,
    Public,
    Framing,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Commitments => "commitments",
            Kind::Rounds => "sum-check rounds",
            Kind::Values => "values between them",
            Kind::Paths => "Merkle paths",
            Kind::Opened => "opened codeword symbols",
            Kind::Hiding => "hiding",
            Kind::Lattice => "lattice opening",
            Kind::Cipher => "ciphertext",
            Kind::Public => "public inputs",
            Kind::Framing => "tags, counts, padding",
        }
    }
}

/// The parts of one proof, in the order they were counted.
#[derive(Default)]
struct Sheet {
    parts: Vec<(String, Kind, usize)>,
}

impl Sheet {
    fn add(&mut self, part: &str, kind: Kind, bytes: usize) {
        if bytes == 0 {
            return;
        }
        match self.parts.iter_mut().find(|p| p.0 == part && p.1 == kind) {
            Some(p) => p.2 += bytes,
            None => self.parts.push((part.into(), kind, bytes)),
        }
    }

    fn total(&self) -> usize {
        self.parts.iter().map(|p| p.2).sum()
    }

    /// Print the table of `name`, whose bytes are `wire`.
    fn close(self, name: &str, wire: &[u8]) {
        let of = |n: usize| 100.0 * n as f64 / wire.len() as f64;
        assert_eq!(self.total(), wire.len(), "{name}: the parts are not the proof: {:?}", self.parts);
        println!("\n## {name}: {} bytes\n\n| Part | What | Bytes | Share |\n|---|---|---|---|", wire.len());
        for (part, kind, n) in &self.parts {
            println!("| {part} | {} | {n} | {:.1}% |", kind.name(), of(*n));
        }
        let mut kinds: Vec<Kind> = self.parts.iter().map(|p| p.1).collect();
        kinds.sort_unstable();
        kinds.dedup();
        let all: Vec<String> = kinds
            .iter()
            .map(|k| {
                let n = self.parts.iter().filter(|p| p.1 == *k).map(|p| p.2).sum();
                format!("{} {n} ({:.1}%)", k.name(), of(n))
            })
            .collect();
        println!("\nBY KIND {name}: {}", all.join("; "));
    }
}

/// A count, a flag or a tag of the binary system's proofs.
const WORD: usize = dsig_binfield::wire::COUNT_BYTES;
const E: usize = dsig_binfield::BIN_EXT_BYTES;

// --- The binary system ---

fn rounds<T>(r: &[Vec<T>]) -> usize {
    E * r.iter().map(Vec::len).sum::<usize>()
}

/// What a hiding run writes about a coprocessor's proof of `inner` bytes: its length, its padding and the products.
fn hidden<P>(s: &mut Sheet, part: &str, p: &HiddenProof<P>, inner: usize) {
    s.add(part, Kind::Hiding, p.added_bytes());
    s.add(part, Kind::Framing, 2 * WORD + inner.next_multiple_of(8) - inner);
}

/// A batch of claims with its rounds counted.
fn batch(s: &mut Sheet, part: &str, b: &ClaimBatchProof) {
    s.add(part, Kind::Rounds, rounds(&b.rounds));
    s.add(part, Kind::Values, E);
    s.add(part, Kind::Framing, 2 * WORD);
}

fn link(s: &mut Sheet, part: &str, p: &HiddenProof<PointerLinkProof>) {
    let l = p.inner();
    hidden(s, part, p, l.to_bytes().len());
    s.add(part, Kind::Rounds, rounds(&l.index_rounds));
    s.add(part, Kind::Values, E * (2 + l.t_vals.len()));
    s.add(part, Kind::Framing, 5 * WORD);
    let finals: usize = l.hosts.iter().map(|h| 2 + h.chunk.len() + h.mirror.len()).sum();
    s.add(part, Kind::Values, E * finals);
    s.add(part, Kind::Framing, 2 * WORD * l.hosts.len());
    match &l.shared {
        Some(shared) => {
            s.add(part, Kind::Rounds, rounds(&shared.row) + rounds(&shared.batch));
            s.add(part, Kind::Framing, 4 * WORD);
            s.add(part, Kind::Values, E * (l.target_batches.len() + 2 * l.hosts.len()));
        }
        None => {
            l.target_batches.iter().for_each(|b| batch(s, part, b));
            for h in &l.hosts {
                s.add(part, Kind::Rounds, rounds(&h.row_rounds));
                s.add(part, Kind::Values, 2 * E);
                s.add(part, Kind::Framing, 2 * WORD);
                batch(s, part, &h.host_batch);
                batch(s, part, &h.ptr_batch);
            }
        }
    }
}

fn int_mul(s: &mut Sheet, part: &str, p: &HiddenProof<IntMulProof>) {
    let m = p.inner();
    hidden(s, part, p, m.to_bytes().len());
    let layers = || m.trees.layers.iter().chain(&m.base_trees.layers);
    let sent = 3 * layers().map(|l| l.rounds.len()).sum::<usize>() + 3 * m.twist.len() + 2 * (m.bit_rounds.len() + m.gather.len() + m.mask_gather.len());
    s.add(part, Kind::Rounds, E * sent);
    let values = m.roots.len() + m.columns.len() + m.base_evals.len() + m.b_sums.len() + 2 * layers().map(|l| l.children.len()).sum::<usize>() + 4;
    s.add(part, Kind::Values, E * values);
    s.add(part, Kind::Framing, WORD * (10 + 2 * layers().count()));
}

fn gkr<F: ChallengeField>(s: &mut Sheet, part: &str, g: &GkrProof<F>) {
    let of = |f: fn(&LayerProof<F>) -> usize| g.layers().iter().map(f).sum::<usize>();
    s.add(part, Kind::Rounds, F::BYTES * (of(|l| l.product.len() + l.packs.len() + l.positions.len()) + g.bottom().len()));
    s.add(part, Kind::Values, F::BYTES * (of(|l| l.values.len()) + g.top().len() + g.below().len()));
    s.add(part, Kind::Framing, 2 * WORD);
}

fn keccak(s: &mut Sheet, part: &str, p: &HiddenProof<KeccakInPlaceProof>) {
    let k = p.inner();
    hidden(s, part, p, k.to_bytes().len());
    gkr(s, part, &k.gkr);
    s.add(part, Kind::Values, E * k.vals.iter().map(Vec::len).sum::<usize>());
    s.add(part, Kind::Framing, WORD * (3 + k.vals.len()));
    k.batches.iter().for_each(|b| batch(s, part, b));
}

fn wiring(s: &mut Sheet, part: &str, p: &HiddenProof<WiringProof>) {
    let w = p.inner();
    hidden(s, part, p, w.to_bytes().len());
    s.add(part, Kind::Rounds, 2 * E * w.parts.iter().map(|p| p.rounds.len()).sum::<usize>());
    s.add(part, Kind::Values, 2 * E * w.parts.len());
    s.add(part, Kind::Framing, WORD * (1 + w.parts.len()));
}

fn adjacent(s: &mut Sheet, part: &str, p: &HiddenProof<AdjacentLinkProof>) {
    let a = p.inner();
    hidden(s, part, p, a.to_bytes().len());
    s.add(part, Kind::Framing, WORD);
    for g in &a.groups {
        s.add(part, Kind::Rounds, rounds(&g.shift_rounds) + rounds(&g.lane_rounds));
        s.add(part, Kind::Values, E * g.shift_vals.len());
        s.add(part, Kind::Framing, 6 * WORD);
        batch(s, part, &g.batch);
        for from in &g.sources {
            s.add(part, Kind::Rounds, rounds(&from.lane_rounds));
            s.add(part, Kind::Framing, 2 * WORD);
            batch(s, part, &from.batch);
        }
    }
}

/// A coprocessor whose proof is one flat run of values, of which `finals` are none of its rounds'.
fn flat(s: &mut Sheet, part: &str, p: &HiddenProof<FieldPayload>, finals: usize) {
    let n = p.inner().len();
    hidden(s, part, p, p.inner().wire_len());
    s.add(part, Kind::Rounds, E * (n - finals));
    s.add(part, Kind::Values, E * finals);
    s.add(part, Kind::Framing, WORD);
}

fn uniform(s: &mut Sheet, o: &ZkUniformOpening) {
    let (p, d) = (&o.pcs, o.pcs.digest_width.bytes());
    let part = "Table: claim batch";
    s.add(part, Kind::Rounds, 2 * E * o.batch.rounds.len());
    s.add(part, Kind::Values, E);
    let part = "Table: opening";
    s.add(part, Kind::Commitments, d * (1 + p.inner_roots.len()));
    s.add(part, Kind::Rounds, 2 * E * (p.sumcheck.len() + p.fold_terms.len()));
    s.add(part, Kind::Values, E * (64 * p.lane_evals.len() + p.final_coeffs.len()));
    for (i, t) in p.openings.iter().enumerate() {
        let part = format!("Table: tree {i}");
        s.add(&part, Kind::Opened, 8 * t.base_fibers.len() + E * t.ext_fibers.len());
        s.add(&part, Kind::Paths, d * t.siblings.len());
    }
    s.add("Table: canopies", Kind::Paths, d * p.canopies.iter().map(Vec::len).sum::<usize>());
    // Three words of the opening; the counts of six lists, three a tree and one a canopy; and the grinding nonce.
    s.add(part, Kind::Framing, WORD * (3 + 6 + 3 * p.openings.len() + p.canopies.len() + 1 + 1));
}

fn opening(s: &mut Sheet, o: &ZkSlabOpening) {
    let ZkSlabOpening::Uniform(o) = o;
    uniform(s, o);
}

fn slab_circuit(s: &mut Sheet, p: &SlabCircuitProof) {
    let part = "Rows A & B = C";
    let w = p.and_proof.inner();
    hidden(s, part, &p.and_proof, w.to_bytes().len());
    s.add(part, Kind::Rounds, rounds(&w.outer) + 2 * E * w.inner.len());
    s.add(part, Kind::Values, 4 * E);
    s.add(part, Kind::Framing, 3 * WORD);
    p.mul_proofs.iter().for_each(|m| int_mul(s, "Multiplications", m));
    p.shout_proofs.iter().for_each(|l| link(s, "Table lookups", l));
    for a in &p.arx_proofs {
        let (part, x) = ("SHA-256 rounds", a.inner());
        hidden(s, part, a, x.to_bytes().len());
        s.add(part, Kind::Rounds, E * x.skip.skip.len() + rounds(&x.skip.rows) + rounds(&x.positions));
        s.add(part, Kind::Values, E * (3 * x.finals.len() + x.values.len()));
        s.add(part, Kind::Framing, 7 * WORD);
    }
    for c in &p.call_proofs {
        match c {
            CallProof::KeccakF(k) => keccak(s, "Keccak calls", k),
            CallProof::Mem(_) => unreachable!("none of these circuits calls a memory"),
        }
    }
    wiring(s, "Wiring", &p.wiring_proof);
    opening(s, &p.opening);
    // The tag; the counts of three lists, of the calls and a kind for each; the opening's length.
    let calls = if p.call_proofs.is_empty() { 0 } else { 1 + p.call_proofs.len() };
    s.add("Proof", Kind::Framing, WORD * (1 + 3 + calls + 1));
}

// --- The P-256 half ---

fn sidecar<S: Scalar>(s: &mut Sheet, name: &str, p: &SidecarLinkedProof<S>) {
    let part = format!("{name}: circuit");
    for l in &p.gkr.layers {
        for ph in [&l.phase1, &l.phase2] {
            s.add(&part, Kind::Rounds, S::BYTES * (2 * ph.deg2_rounds.len() + usize::from(ph.last_cubic.is_some())));
        }
        s.add(&part, Kind::Values, 4 * S::BYTES);
        s.add(&part, Kind::Framing, 4);
    }
    // The magic, the profile, and three counts.
    s.add(&part, Kind::Framing, 5 + 2 + 4);
    let part = format!("{name}: link to the table");
    let SidecarLink::Product(m) = &p.link else { unreachable!("one hidden signature is linked by products") };
    let mut layer = |rounds: usize, sent: usize, children: usize| {
        s.add(&part, Kind::Rounds, S::BYTES * sent);
        s.add(&part, Kind::Values, S::BYTES * (1 + children));
        s.add(&part, Kind::Framing, 1 + rounds);
    };
    macro_rules! layers { ($($l:expr),*) => { $({
        let l = $l;
        layer(l.rounds.len(), l.rounds.iter().map(|r| 1 + r.high.len()).sum(), l.children.len());
    })* } }
    layers!(&m.quartic[0], &m.quartic[1], &m.quartic[2], &m.leaf, &m.t6, &m.t3, &m.t2, &m.bits);
    s.add(&part, Kind::Framing, 4);
    let (part, b) = (format!("{name}: opening"), &p.basefold);
    assert!(b.rounds.is_empty(), "one signature is opened in one round");
    s.add(&part, Kind::Commitments, p.commitment.root.len());
    s.add(&part, Kind::Rounds, 2 * S::BYTES * b.fold_sumcheck.len());
    s.add(&part, Kind::Values, S::BYTES * (1 + b.final_poly.len()));
    s.add(&part, Kind::Opened, <S::Base as PrimeField>::BYTES * b.opened_fibers.len());
    s.add(&part, Kind::Hiding, b.opened_salts.len());
    s.add(&part, Kind::Paths, b.merkle_siblings.len());
    s.add(&part, Kind::Framing, 8 + 8 + 4);
}

fn p256(s: &mut Sheet, name: &str, p: &P256LinkedProof) {
    match p {
        P256LinkedProof::Everyday80(p) => sidecar(s, name, p),
        P256LinkedProof::Standard128(p) => sidecar(s, name, p),
    }
}

// --- The proof that Solana's program checks ---

/// A proof of one statement under `key`, whose circuit reads no table. How its last part divides between symbols and paths
/// depends on which queries met, which the bytes do not say.
fn solana_slab(s: &mut Sheet, key: &[u8], p: &[u8]) {
    let vk = VkView::parse(key).expect("a key");
    assert!(!vk.shout.enabled(), "a circuit without lookups");
    let tier = SolanaSecurityTier::from_tag(p[5]).expect("a tier");
    let (words, rows, public) = (p[6] as usize, p[7] as usize, u16::from_le_bytes([p[10], p[11]]) as usize);
    assert_eq!(p[8], 0, "one statement");
    let o = BaseFoldParams::for_tier(tier, words).expect("a row of the tier");
    let (f, d) = (tier.ext_bytes(), tier.digest_bytes());
    s.add("Proof", Kind::Framing, 12);
    s.add("Statement again", Kind::Public, public);
    let part = "Rows A & B = C";
    s.add(part, Kind::Rounds, f * (3 * (6 + rows + 1) + 2 * (6 + words + 1)));
    s.add(part, Kind::Values, 4 * f);
    s.add(part, Kind::Hiding, 4 * f);
    let part = "Table: opening";
    s.add(part, Kind::Commitments, d * o.num_trees);
    s.add(part, Kind::Values, f * (64 + (1 << o.final_vars) + 1));
    s.add(part, Kind::Hiding, 2 * f);
    s.add(part, Kind::Rounds, 4 * f * o.total_folds());
    s.add(part, Kind::Framing, 8);
    let left = p.len() - s.total();
    s.add(&format!("Table: {} queries in {} trees, symbols and paths", o.queries, o.num_trees), Kind::Opened, left);
}

// --- One proof of each kind ---

const POOL: [u8; 32] = [0x51; 32];
const MONEY: [u8; 32] = [0x11; 32];
const GOODS: [u8; 32] = [0x22; 32];

/// A note of 5,000 among others in a pool's tree.
fn a_note() -> (Owned, u32, SparsePool5Tree) {
    let (key, guard) = ([0x31; 32], [0x32; 32]);
    let owned = Owned { note: DrgPool5Note::standard(MONEY, 5_000, owner_of(&key, &guard), [0x33; 24]), key, guard };
    let mut tree = SparsePool5Tree::new(dreggference_wire::pool5::POOL5_QUAD_DEPTH).expect("a tree");
    for i in 0..9 {
        tree.insert([0x60 + i; 32]).expect("room");
    }
    let (at, _) = tree.insert(owned.note.commitment()).expect("room");
    (owned, at, tree)
}

fn spend_sheet(name: &str, spend: &Spend) {
    let wire = spend.to_bytes();
    let mut s = Sheet::default();
    s.add("Root, two nullifiers, three commitments", Kind::Public, 192);
    match &spend.proof {
        Proven::Here(p) => slab_circuit(&mut s, p),
        Proven::Machine(p) => {
            s.add("Recursive spend tag", Kind::Framing, 8);
            s.add("Common128 hiding slab", Kind::Hiding, p.to_bytes().len());
        }
        Proven::OnL1(p) => {
            let mut inner = Sheet::default();
            solana_slab(&mut inner, l1_spend_key().0, p);
            inner.parts.into_iter().for_each(|(part, kind, n)| s.add(&part, kind, n));
        }
    }
    s.close(name, &wire);
}

fn spends() {
    let (owned, at, tree) = a_note();
    let made = [2_000, 3_000, 0].map(|n| DrgPool5Note::standard(MONEY, n, [0x44; 32], [n as u8; 24]));
    let spending = Spending::new(POOL, [0x77; 32], &owned, at, &tree, made, 0).expect("the note is in the tree");
    for (tier, profile) in [("Everyday80", BinZkProfile::Everyday80), ("Standard128", BinZkProfile::Standard128)] {
        for (whom, l1) in [("a receiver", false), ("Solana", true)] {
            let spend = spending.prove_for(profile, [0x55; 32], l1).expect("a spend");
            spend.check_for(&POOL, 0, &[0x77; 32], profile, l1).expect("it checks");
            assert_eq!(Spend::from_bytes(&spend.to_bytes()).expect("it is read back").to_bytes(), spend.to_bytes());
            spend_sheet(&format!("DRGPOOL5 spend, {tier}, for {whom}"), &spend);
        }
    }
}

fn flow() {
    // The order: its ciphertext, and the spend that funds its escrow.
    let deal = FlowKeyDeal::deal_seeded([0x21; 32], 4, 3, 0, 1).expect("a key");
    let payee = FlowPayee { money_owner: [0x41; 32], goods_owner: [0x42; 32], salt: [0x43; 24] };
    let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 4, limit_tick: 70 };
    let cap = KeeperFillCap { venue_id: [9; 32], spec, collateral_per_lot: 500, amount: 2_000, owner: [0x45; 32], salt: [0x46; 24], to: payee };
    let escrow = cap.escrow(&MONEY, &GOODS);
    let (ciphertext, _) = encrypt_flow_limit_order(&deal.epoch_key, cap.venue_id, spec, 500, escrow, payee, &[0x47; 32]).expect("an order");
    let ct = ciphertext.to_bytes();
    assert_eq!(FlowOrderCiphertext::from_bytes(&ct).expect("it is read back"), ciphertext);
    let (owned, at, tree) = a_note();
    let binding = flow_order_binding(&POOL, &cap.venue_id, 1_000, &ct);
    let rest = [3_000, 0].map(|n| DrgPool5Note::standard(MONEY, n, [0x44; 32], [n as u8; 24]));
    let spend = Spending::new(POOL, binding, &owned, at, &tree, [escrow, rest[0], rest[1]], 0)
        .expect("the note is in the tree")
        .prove(BinZkProfile::Everyday80, [0x56; 32])
        .expect("a spend");
    spend.check(&POOL, 0, &binding, BinZkProfile::Everyday80).expect("it checks");

    let sealed = |s: &mut Sheet| {
        s.add("Tag of the ciphertext", Kind::Framing, 8);
        s.add("Escrow commitment and venue, as the spend and the order have them", Kind::Public, 64);
        s.add(&format!("u: {FLOW_RANK} x 256 coefficients of 106 bits"), Kind::Cipher, ciphertext.u_compressed.len());
        s.add("w: 256 coefficients of 104 bits", Kind::Cipher, ciphertext.w_compressed.len());
    };
    let mut s = Sheet::default();
    sealed(&mut s);
    s.close("FlowCurve order, its ciphertext", &ct);

    let wire = [&ct[..], &spend.to_bytes(), &cap.to_bytes()].concat();
    let mut s = Sheet::default();
    sealed(&mut s);
    s.add("Spend: root, two nullifiers, three commitments", Kind::Public, 192);
    let Proven::Here(p) = &spend.proof else { unreachable!("proved for a receiver") };
    slab_circuit(&mut s, p);
    s.add("The keeper's capability", Kind::Public, KeeperFillCap::WIRE_BYTES);
    s.close("FlowCurve order: ciphertext, Everyday80 spend, keeper's capability", &wire);
    println!("As the node's JSON has it, in hex: {} characters", 2 * wire.len());

    // A sealed ticket: at 27 seats with a token, and an order of one leg in it.
    let (n, t, epoch, slab, ticket) = (27, 19, 7, 3, 2);
    let setup = Setup::new_single_use([0x51; 32], n).expect("a setup");
    let trees: Vec<TicketSlabTree> = (0..n)
        .map(|i| GgmTicketMaster::from_seed(i, epoch, [i as u8 + 1; 32]).build_slab_tree(&setup, slab, 4).expect("a slab"))
        .collect();
    let roots: Vec<_> = trees.iter().map(TicketSlabTree::root).collect();
    let columns: Vec<_> = trees.iter().map(|t| t.open_column(ticket).expect("a column")).collect();
    let keys = verify_all_ticket_columns(&setup, epoch, slab, ticket, 4, &roots, &columns).expect("the seats' columns");
    let order = SealedPayload::ObliviousHandleClaim { handle_commitment: [1; 32], owner_root: [2; 32], lease_epochs: 4, claim_witness: vec![3; 96] }.to_bytes();
    let (envelope, _) = seal_single_use_ticket(&setup, epoch, slab, ticket, t, &keys, None, &order, &[0x77; 32]).expect("an envelope");
    let wire = envelope.to_bytes();
    assert_eq!(SingleUseTicketEnvelope::from_bytes(&wire).expect("it is read back"), envelope);
    let header = SingleUseTicketEnvelope::header_bytes_for(n, t);
    let mut s = Sheet::default();
    s.add("Tag, whether there is a token, the length", Kind::Framing, 8 + 1 + 4);
    s.add("Epoch, slab and ticket", Kind::Public, 16);
    s.add("c1: 4 x 256 coefficients of 14 bits", Kind::Cipher, GGM_SHARED_C1_BYTES);
    s.add("A wrapped share for each of 27 seats", Kind::Cipher, header - GGM_SHARED_C1_BYTES);
    s.add("The entry, sealed", Kind::Cipher, order.len());
    s.add("The seal's tag", Kind::Cipher, GGM_AEAD_TAG_BYTES);
    s.close("Sealed ticket, 27 seats", &wire);
    let most = dsig_solana_wire::sealed::MAX_DIRECT_SEAL_ENVELOPE;
    println!(
        "A cell of {most} bytes: {} left for an entry at 27 seats, {} at 64; a token takes {} more",
        most - 29 - header - GGM_AEAD_TAG_BYTES,
        most as i64 - 29 - SingleUseTicketEnvelope::header_bytes_for(64, 43) as i64 - GGM_AEAD_TAG_BYTES as i64,
        PreFetchedTicket::WIRE_BYTES
    );
}

/// The parts all three presentations have: what the holder signed, the circuit, its link, and the MACs.
fn presented(s: &mut Sheet, holder: &HolderMessage, proof: &SlabCircuitProof, link: &HiddenProof<FieldPayload>) {
    let mut w = WireWriter::new();
    holder.put_wire(&mut w);
    s.add("What the holder signed", Kind::Public, w.finish().len());
    slab_circuit(s, proof);
    flat(s, "Link to the signatures", link, 1);
    s.add("MACs of the signatures' inputs", Kind::Values, 2 * 3 * 16);
    s.add("Presentation", Kind::Framing, 4 + 1 + 4 * 4);
}

/// `$o` is an `OuterLab71Proof`, whose crate this one does not name.
macro_rules! outer_lab {
    ($s:expr, $part:expr, $o:expr) => {{
        let (s, part, o): (&mut Sheet, &str, _) = ($s, $part, $o);
        let l = &o.outer_lab;
        s.add(part, Kind::Rounds, o.sumcheck_msgs.wire_bytes());
        s.add(part, Kind::Values, 40 * (1 + o.row_evals.len()));
        let ring = l.rounds[0].jl.trace_elems[0].to_wire_bytes().len();
        s.add(part, Kind::Lattice, ring * o.u_v.len());
        s.add(&format!("{part}: is it bits"), Kind::Lattice, 16 + o.fastbool_proj.as_ref().map_or(0, |f| f.to_bytes().len()));
        s.add(part, Kind::Framing, 2 + l.rounds.len());
        let projected: usize = l.rounds.iter().map(|r| r.jl.projection.len()).sum();
        let traces = ring * l.rounds.iter().map(|r| r.jl.trace_elems.len()).sum::<usize>();
        s.add(&format!("{part}: projections"), Kind::Lattice, projected + traces);
        s.add(&format!("{part}: last witness"), Kind::Lattice, l.final_witness.len());
        s.add(&format!("{part}: commitments and cross terms of {} rounds", l.rounds.len()), Kind::Lattice, l.wire_bytes() - projected - traces - l.final_witness.len() - l.rounds.len());
    }};
}

fn credentials() {
    use issuers::{ADA, Key, sd_jwt};
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    let mut rng = XofRng::from_seed([0x91; 32]);
    let issuer = Key::new(&mut rng);
    let (profile, request, credential, holder) = sd_jwt(&mut rng, &issuer, ADA);
    let message = HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 };
    for (name, tier) in [("Everyday80", BinZkProfile::Everyday80), ("Standard128", BinZkProfile::Standard128)] {
        let pending = Pending::new(&profile, &request, &credential, &mut rng).expect("a credential that meets the request");
        let sig = holder.sign(&message.digest(&pending.challenge()).expect("a message"), &mut rng);
        let p = pending.prove(message.clone(), &sig, tier, &mut rng).expect("a presentation");
        verify(&profile, &request, tier, &p).expect("it checks");
        let wire = p.to_bytes();
        assert_eq!(Presentation::from_bytes(&wire, p.scope_tag, p.bus_port_commit).expect("it is read back"), p);
        let mut s = Sheet::default();
        presented(&mut s, &p.holder, &p.proof, &p.link);
        p256(&mut s, "Issuer's ES256", &p.signatures[0]);
        p256(&mut s, "Holder's ES256", &p.signatures[1]);
        s.close(&format!("SVP1 presentation, {name}"), &wire);
    }

    // The same credential from an issuer who signs with ML-DSA-65.
    let tier = BinZkProfile::Everyday80;
    let secret = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x7B; 32]));
    let public = secret.verifying_key().encode().as_slice().to_vec();
    let key: Arc<_> = dsig_realcrypto::mldsa65_dovetail::KeyData::new(&public).expect("a key");
    let mut profile = profile;
    profile.issuer = mldsa65_issuer_pair(&public);
    let e = sha256(&[&profile.header[..], base64url(&credential.doc).as_bytes()].concat());
    let issued = secret.sign_deterministic(&e, MLDSA_VC_CTX).expect("a signature").encode().as_slice().to_vec();
    let mut pending = || {
        let pending = Pending::new(&profile, &request, &credential, &mut rng).expect("a credential that meets the request");
        let sig = holder.sign(&message.digest(&pending.challenge()).expect("a message"), &mut rng);
        (pending, sig)
    };
    let (shown, sig) = pending();
    let (blind, blind_sig) = pending();

    let p = shown.prove_dovetail(&key, &issued, message.clone(), &sig, tier, &mut rng).expect("a presentation");
    verify_dovetail(&profile, &key, &request, tier, &p).expect("it checks");
    let wire = p.to_bytes();
    assert_eq!(DovetailPresentation::from_bytes(&wire, p.scope_tag, p.bus_port_commit).expect("it is read back"), p);
    let mut s = Sheet::default();
    presented(&mut s, &p.holder, &p.proof, &p.link);
    let (part, i) = ("Issuer's ML-DSA-65", &p.issuer_sig);
    s.add(part, Kind::Public, i.c_tilde.len());
    s.add(part, Kind::Commitments, i.root.to_wire_bytes().len());
    s.add(part, Kind::Framing, 5 + 1 + 4 + 4);
    gkr(&mut s, "Issuer's ML-DSA-65: Keccak", &i.batch.gkr);
    let r = &i.batch.reduction;
    s.add("Issuer's ML-DSA-65: Keccak", Kind::Rounds, 2 * E * (r.records.len() + r.cells.len()));
    s.add("Issuer's ML-DSA-65: Keccak", Kind::Values, E * (r.values.len() + 1));
    s.add("Issuer's ML-DSA-65: lift", Kind::Values, i.batch.bytes().quotients + i.batch.bytes().lift);
    outer_lab!(&mut s, "Issuer's ML-DSA-65: opening", &i.batch.opening);
    p256(&mut s, "Holder's ES256", &p.holder_sig);
    s.close("SVP2 presentation, Everyday80", &wire);

    let p = blind.prove_dovetail_blind(&key, &issued, message.clone(), &blind_sig, tier, &mut rng).expect("a presentation");
    verify_dovetail_blind(&profile, &key, &request, tier, &p).expect("it checks");
    let wire = p.to_bytes();
    assert_eq!(DovetailBlindPresentation::from_bytes(&wire, p.scope_tag, p.bus_port_commit).expect("it is read back"), p);
    let mut s = Sheet::default();
    presented(&mut s, &p.holder, &p.proof, &p.link);
    // The issuer proof is the zero-knowledge Dovetail (`MLDZ1`): a hidden tape and masked messages.
    let i = p.issuer_sig.bytes();
    s.add("Issuer's ML-DSA-65", Kind::Framing, i.framing);
    s.add("Issuer's ML-DSA-65: masked Keccak", Kind::Rounds, i.gkr);
    s.add("Issuer's ML-DSA-65: Keccak's mask bank", Kind::Commitments, i.bank_root);
    s.add("Issuer's ML-DSA-65: Keccak's mask bank", Kind::Hiding, i.bank_opening);
    s.add("Issuer's ML-DSA-65: lift", Kind::Values, i.lift);
    s.add("Issuer's ML-DSA-65: module equations", Kind::Values, i.module);
    s.add("Issuer's ML-DSA-65: hidden products", Kind::Rounds, i.gate_rounds);
    s.add("Issuer's ML-DSA-65: hidden products", Kind::Values, i.gate_values);
    s.add("Issuer's ML-DSA-65: bit test", Kind::Rounds, i.bit_rounds);
    s.add("Issuer's ML-DSA-65: bit test", Kind::Values, i.bit_values);
    s.add("Issuer's ML-DSA-65: hidden tape", Kind::Lattice, i.tape);
    p256(&mut s, "Holder's ES256", &p.holder_sig);
    s.close("SVP3 presentation, Everyday80", &wire);
}

fn passkey_proof(s: &mut Sheet, p: &ZkSpinePasskeyProof) {
    flat(s, "Rows a & b = c", &p.bin_rows, 4);
    flat(s, "Link to the signature", &p.bin_linear, 1);
    uniform(s, &p.bin_opening);
    s.add("MACs of the signature's inputs", Kind::Values, 16 * p.macs.len());
    p256(s, "ES256", &p.p256);
    s.add("Proof", Kind::Framing, 4 + 1 + 4 * 4);
}

fn passkeys() {
    let mut rng = XofRng::from_seed([0x92; 32]);
    let key = issuers::Key::new(&mut rng);
    let (rp, origin) = ("dregg.test", "https://dregg.test");
    let scope = ChannelDelegationScope { channel_id: [0xA1; 32], spend_cap: 500_000, expiry_epoch: 20 };
    let (channel, epoch, count) = ([0x11; 32], 1, 7u32);
    let mut asked = Statement {
        base: DEFAULT_STATEMENT_BASE,
        rp_id: rp.into(),
        challenge: delegation_challenge(&channel, epoch, &scope).to_vec(),
        origin: origin.into(),
        stored_sign_count: count - 1,
        require_uv: true,
        key_commitment: [0; 32],
        cdj_len: 0,
    };
    let mut client_data = asked.prefix();
    client_data.push(b'}');
    asked.cdj_len = client_data.len();
    let auth_data = [&sha256(rp.as_bytes())[..], &[5], &count.to_be_bytes()].concat();
    let e = sha256(&[&auth_data[..], &sha256(&client_data)].concat());
    let sig = key.sign(&e, &mut rng);
    let half = |i: usize| <[u8; 32]>::try_from(&sig[32 * i..32 * i + 32]).expect("32 bytes");
    let assertion =
        Assertion { auth_data, client_data_json: client_data, cose_key: es256_cose_key(&key.x, &key.y).to_vec(), blind: [0; 32], sig_r: half(0), sig_s: half(1) };
    let (pq, nk) = ([0x5C; 32], derive_nullifier_key(&[0x7E; 32]));
    let siblings: Vec<[u8; 32]> = (0..FAST_POOL_DEPTH as u8).map(|i| [i + 1; 32]).collect();
    let sides: Vec<bool> = (0..FAST_POOL_DEPTH).map(|i| i % 3 == 0).collect();
    let root = pool_merkle_root(&pool_id_leaf(&key.x, &key.y, &pq, &nk), &siblings, &sides);
    let member = PoolWitness { nk, merkle_sibs: siblings, merkle_dirs: sides };
    for profile in [PasskeyProfile::Everyday80, PasskeyProfile::Standard128] {
        let b = PoolDelegationBundle::prove(
            profile, DEFAULT_STATEMENT_BASE, rp.into(), origin.into(), true, count - 1, channel, epoch, scope, POOL, root, spend_ticket_nonce(&POOL), pq,
            &assertion, &member, [0x41; 32], None,
        )
        .expect("a delegation");
        b.verify(FAST_POOL_DEPTH, &POOL).expect("it checks");
        let wire = b.to_bytes();
        assert_eq!(PoolDelegationBundle::from_bytes(&wire).expect("it is read back"), b);
        let mut s = Sheet::default();
        // The numbers of the statement, the channel's key and scope, and seven values of the pool with its depth.
        s.add("Statement", Kind::Public, 8 + rp.len() + origin.len() + 1 + 4 + 4 + 32 + 8 + 32 + 8 + 8 + 1 + 7 * 32);
        s.add("Bundle", Kind::Framing, 8 + 1 + 1 + 3 * 4 + 1);
        passkey_proof(&mut s, &b.proof);
        s.close(&format!("DRGDEL02 passkey delegation in a pool, {}", profile.name()), &wire);
    }
}

fn sem_vm(s: &mut Sheet, p: &SemVmZkProof) {
    let shape = {
        let mut header = 0;
        p.encode_with_sizes(|part, n| header += if part == "header_shape" { n } else { 0 });
        header
    };
    // The tag, whether it is tiled, and the shape's length are framing; the rest is the shape.
    s.add("Shape of the trace", Kind::Public, shape - 3 * WORD);
    s.add("Shape of the trace", Kind::Framing, 3 * WORD);
    let part = "Rows A & B = C of every region";
    let r = p.regions.inner();
    hidden(s, part, &p.regions, r.to_bytes().len());
    s.add(part, Kind::Rounds, rounds(&r.outer) + 2 * E * r.inner.len());
    s.add(part, Kind::Values, E * (3 * r.finals.len() + r.seg_vals.len()));
    s.add(part, Kind::Framing, 4 * WORD);
    p.intmul.iter().for_each(|m| int_mul(s, "Multiplications", m));
    p.arena_link.iter().for_each(|l| link(s, "Lookups in the arena", l));
    p.hash_link.iter().for_each(|l| link(s, "Lookups of hashes", l));
    p.exec_links.iter().for_each(|l| link(s, "Lookups of calls", l));
    p.adjacent.iter().for_each(|a| adjacent(s, "Adjacent calls", a));
    p.perm.iter().for_each(|k| keccak(s, "Keccak", k));
    wiring(s, "Wiring", &p.wiring);
    assert!(p.fields.is_empty() && p.aligned.is_none() && p.channels.is_empty() && p.twists.is_empty(), "parts that this book has not");
    opening(s, &p.opening);
    // The opening's length, the two lists' counts and the six flags of what a book may have.
    s.add("Proof", Kind::Framing, WORD * (1 + 2 + 6));
}

fn cert(s: &mut Sheet, c: &ZoleanCert) {
    let ZoleanProof::Zk(p) = &c.proof else { unreachable!("proved hiding") };
    s.add("Book, environment and goal", Kind::Public, 3 * 48);
    s.add("Ports", Kind::Public, (16 + 48) * c.bus_port_commits.len());
    s.add("Entry, fuel and what came back", Kind::Public, 4 * WORD);
    let bucket = c.smooth_bucket.as_ref().map_or(0, |b| 4 + b.region_lane_vars.len());
    s.add("Padded sizes", Kind::Public, WORD * bucket);
    // The tag, the domain, the mode, the ports' count, whether there are sizes, the proof's kind and length.
    s.add("Certificate", Kind::Framing, 7 * WORD);
    sem_vm(s, p);
}

fn certificates() {
    let corpus = include_str!("../../panzk-vm/src/zolean_corpus.export");
    // One more theorem, by the two lemmas before it: `lemma2 lemma1`.
    let text = format!("{}\n10000 #NS 2 thm_dag_sink\n10000 #EC 150\n10001 #EC 151\n10002 #EA 10001 10000\n#THM 10000 789 10002\n", corpus.trim_end());
    let file = LeanExportFile::parse(&text).expect("an export");
    let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1")).expect("an environment");
    let salts = [[1, 2, 3, 4], [5, 6, 7, 8]];
    let shard = |name: &str, imports: &[(&str, [u64; 4])], salt, seed: u8| {
        let d = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, name, imports, salt, true).expect("a derivation");
        let c = ZoleanCert::prove_zklean_zk_padded(&env.holo, &d.witness, BinZkProfile::Standard128, [seed; 32]).expect("a certificate");
        (d.goal_expr_hash, c)
    };
    let (_, one) = shard("ZoleanCorpus.lemma1", &[], Some(salts[0]), 0xA1);
    let (_, two) = shard("ZoleanCorpus.lemma2", &[], Some(salts[1]), 0xA2);
    let (goal, last) = shard("ZoleanCorpus.thm_dag_sink", &[("ZoleanCorpus.lemma1", salts[0]), ("ZoleanCorpus.lemma2", salts[1])], None, 0xA3);
    let dag = ZoleanCertDag { shards: vec![one, two, last] };
    dag.verify_closed(&env.holo.env_root, &goal, true, BinZkProfile::Standard128, None).expect("it checks");
    let wire = dag.to_bytes();
    assert_eq!(ZoleanCertDag::from_bytes(&wire).expect("it is read back").to_bytes(), wire);
    let mut s = Sheet::default();
    s.add("Certificate", Kind::Framing, WORD * (2 + dag.shards.len()));
    dag.shards.iter().for_each(|c| cert(&mut s, c));
    s.close("A .zolean certificate of three shards, Standard128", &wire);
}

/// The proof Solana checks for a batch of the smallest room, by `L1Proof::account`; the other rooms and the last proof are in
/// `docs/notes/proof-size.md`.
fn batch_for_l1() {
    let (name, room) = ROOMS[0];
    let counts = room.counts().expect("the room's counts");
    let (p, _) = room.full().expect("a batch").prove_l1(Opening1::of_room(name), &counts, [1; 32]).expect("a proof");
    p.verify().expect("it checks");
    let a = p.account().expect("an account");
    let wire: Vec<u8> = p.words().expect("its words").iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut s = Sheet::default();
    for part in &a.transcript {
        let kind = if part.name == "header" { Kind::Public } else { Kind::Rounds };
        s.add(&format!("Transcript: {}", part.name), kind, 8 * part.messages.iter().sum::<usize>());
    }
    for (i, t) in a.trees.iter().enumerate() {
        s.add(&format!("Table: tree {i}"), Kind::Opened, 8 * (t.base + t.ext));
        s.add(&format!("Table: tree {i}"), Kind::Paths, 8 * t.siblings);
    }
    s.close(&format!("SolanaSquared batch for L1, room `{name}`"), &wire);
}

fn main() {
    let asked: Vec<String> = std::env::args().skip(1).collect();
    let all: [(&str, fn()); 6] =
        [("spend", spends), ("flow", flow), ("vc", credentials), ("passkey", passkeys), ("zolean", certificates), ("l1", batch_for_l1)];
    assert!(asked.iter().all(|a| all.iter().any(|(n, _)| n == a)), "one of: {}", all.map(|a| a.0).join(" "));
    for (_, run) in all.iter().filter(|(n, _)| asked.is_empty() || asked.iter().any(|a| a == n)) {
        run();
    }
}

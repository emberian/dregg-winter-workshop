// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private-note frozen escape prover (`SSQESCN1`, `SSQESCD1`) for `escape.wasm`.
//!
//! Runs on a zeroized binary job emitted by `wallet.wasm` (never returning spend keys to JS):
//! - Proves the banked Pool5 spend for a vault that checks notes itself (`SSQESCD1`);
//! - Proves SOL and bridged-token notes via `escape_note.slbc` + `escape_note.kept` +
//!   `dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf` (exact mirror of
//!   `panzk_zkvm::solana_squared::frozen_escape::prove_note`);
//! - Reconstructs the shielded account's `View` and nullifier archive (`GlobalArchive` for
//!   `vk.shielded/v5` global trees, or `RoutedArchive` for frozen pre-v5 `vk.shielded/v4` vaults)
//!   from the verified `Told` history, checks its commitment against the opened frozen notes
//!   account, and produces the exact `head_hex`, `body_hex`, and `items_hex` (`shown_unspent_of`)
//!   for `EscapeItem`!

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, POOL5_QUAD_MAX_DEPTH, POOL5_QUAD_ZERO_HASHES, pool5_nullifier};
use dreggference_wire::pool5_banked::{BankedCircuit, banked_sbf_vk};
use dreggference_wire::pool_spend::{QuadStep, quad_node_hash, quad_path_root};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::escape_item::PINS;
use dsig_solana_wire::note_out::ANCHORS;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{
    ProvedSlab, encode_batched_statements, encode_slbc_vk_payload_for_sbf, extend_slbc_witness,
    prove_solana_slab_batch_for_sbf,
};
use serde::Deserialize;
use zeroize::{Zeroize, Zeroizing};

use crate::global_nullifiers::{GlobalArchive, GlobalVerifier};
use crate::routed_nullifiers::{RoutedArchive, RoutedParams, RoutedVerifier, cover};
use crate::shielded_note::{
    Hash, NULLIFIER_MAX_DEPTH, NULLIFIER_START_DEPTH, Owned, Spending, bytes, exit_binding,
    exit_notes, owner_of, pending_growing,
    pending_leaf, words,
};
use crate::tape::Tape;
use crate::tx::{ProvedNoteEscape, ProvedSlabWire, decode_hex_exact};

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/shielded_amm/leaving.rs"]
mod leaving;

/// A direct vault reads the key for ordinary spends in the shielded account.
pub fn direct_key() -> (&'static [u8], Hash) {
    banked_sbf_vk(BankedCircuit::Spend, POOL5_QUAD_DEPTH).expect("the spend circuit lowers to the verifier on Solana")
}

const NOTE: (&[u8], &[u8]) = (
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_note.slbc"),
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_note.kept"),
);
const WIDE_NOTE: (&[u8], &[u8]) = (
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_note_wide.slbc"),
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_note_wide.kept"),
);
const LEG: (&[u8], &[u8]) = (
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_leg.slbc"),
    include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/escape_leg.kept"),
);

const PK_TAG: &[u8] = b"DRGPOOL5/PK/v1";
const OWN_TAG: &[u8] = b"DRGOWN/v1";
const NOTE_TAG: &[u8] = b"DRGPN5\x01";
const NF_TAG: &[u8] = b"DRGNF5\x01";
const NODE_TAG: &[u8] = b"DRGPQN1";

/// Pre-v5 (`vk.shielded/v4`) epoch ladder shape kept so `escape.wasm` still exits notes from
/// frozen vaults whose deployed on-chain `escape_item.so` checks `routed-nullifiers/v2`.
const LEGACY_LADDER: RoutedParams = RoutedParams { levels: 8, depth: 16 };

type SbfKey = (Vec<u8>, [u8; 32]);

pub fn note_key() -> &'static SbfKey {
    static K: OnceLock<SbfKey> = OnceLock::new();
    K.get_or_init(|| {
        encode_slbc_vk_payload_for_sbf(NOTE.0)
            .expect("escape_note.slbc lowers to the SBF slab verifier")
    })
}

/// The key of a note's circuit for a tree that grew to depth 20.
pub fn wide_note_key() -> &'static SbfKey {
    static K: OnceLock<SbfKey> = OnceLock::new();
    K.get_or_init(|| {
        encode_slbc_vk_payload_for_sbf(WIDE_NOTE.0)
            .expect("escape_note_wide.slbc lowers to the SBF slab verifier")
    })
}

pub fn note_key_at(grown: bool) -> &'static SbfKey {
    if grown { wide_note_key() } else { note_key() }
}

/// The key that a proof of a note says it is under.
pub fn note_key_of(digest: &Hash) -> Option<&'static SbfKey> {
    [false, true].into_iter().map(note_key_at).find(|k| k.1 == *digest)
}

/// The circuit that reads a path of this length, and its key.
fn note_circuit(depth: usize) -> Option<(&'static (&'static [u8], &'static [u8]), &'static SbfKey)> {
    match depth {
        POOL5_QUAD_DEPTH => Some((&NOTE, note_key())),
        POOL5_QUAD_MAX_DEPTH => Some((&WIDE_NOTE, wide_note_key())),
        _ => None,
    }
}

pub fn leg_key() -> &'static SbfKey {
    static K: OnceLock<SbfKey> = OnceLock::new();
    K.get_or_init(|| {
        encode_slbc_vk_payload_for_sbf(LEG.0)
            .expect("escape_leg.slbc lowers to the SBF slab verifier")
    })
}

pub fn pins_bytes(instance: &Hash, verifier: &Hash, tier: u8) -> [u8; PINS] {
    let mut b = [0u8; PINS];
    let parts = [*instance, *verifier, note_key().1, leg_key().1];
    b[..128].copy_from_slice(parts.as_flattened());
    b[128] = tier;
    b[136..].copy_from_slice(&wide_note_key().1);
    b
}

pub fn circuit_id(instance: &Hash, verifier: &Hash, tier: u8) -> Hash {
    HostKeccak256.keccak256_slices(&[b"SSQESCK1", &pins_bytes(instance, verifier, tier)])
}

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    digest50(tag, parts)[..32].try_into().expect("32 bytes")
}

fn binding(scope: &Hash, to: &Hash, amount: u64) -> Hash {
    hash32(b"solana-squared.frozen-escape/v1", &[scope, to, &amount.to_le_bytes()])
}

fn salt_words(s: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

fn owner(t: &mut Tape, sk: &[u64; 4], guard: &[u64; 4]) -> [u64; 4] {
    let pk = t.sponge(PK_TAG, sk);
    t.sponge_parts(OWN_TAG, &[&pk, guard])
}

fn note_trace(
    sk_bytes: &Hash,
    guard_bytes: &Hash,
    note: &DrgPool5Note,
    at: u64,
    path: &[QuadStep],
    root: &Hash,
    scope: &Hash,
    nullifier: &Hash,
    bind: &Hash,
) -> (Vec<u64>, Zeroizing<Vec<u64>>) {
    let public = [
        &words(root)[..],
        &words(scope),
        &words(nullifier),
        &words(&note.asset_id),
        &[note.amount],
        &words(bind),
    ]
    .concat();
    let mut t = Tape(Vec::with_capacity(public.len() + 16 + 4 * 325 + 345 * path.len()));
    t.0.extend_from_slice(&public);
    let (sk, guard) = (t.words(words(sk_bytes)), t.words(words(guard_bytes)));
    let tag = t.words([0; 4]);
    let salt = t.words(salt_words(&note.salt));
    let at_w = t.word(at);
    let who = owner(&mut t, &sk, &guard);
    let mut cur = t.sponge_parts(NOTE_TAG, &[&words(&note.asset_id), &[note.amount], &who, &tag, &salt]);
    t.sponge_parts(NF_TAG, &[&sk, &cur, &[at_w], &words(scope)]);
    for s in path {
        t.words::<4>(std::array::from_fn(|i| if i == usize::from(s.position) { u64::MAX } else { 0 }));
        let children = s.children(&bytes(&cur)).map(|c| words(&c));
        children.iter().for_each(|c| {
            t.words(*c);
        });
        cur = t.sponge_parts(NODE_TAG, &[&children[0], &children[1], &children[2], &children[3]]);
    }
    (public, Zeroizing::new(t.0))
}

fn kept(of: &(&[u8], &[u8]), full: &[u64]) -> Zeroizing<Vec<u64>> {
    Zeroizing::new(
        of.1.as_chunks::<4>()
            .0
            .iter()
            .map(|k| full[u32::from_le_bytes(*k) as usize])
            .collect(),
    )
}

fn prove_note_slab(
    sk_bytes: &Hash,
    guard_bytes: &Hash,
    note: &DrgPool5Note,
    at: u64,
    path: &[QuadStep],
    root: &Hash,
    scope: &Hash,
    to: &Hash,
    tier_tag: u8,
    seed: Hash,
) -> Result<(Hash, ProvedSlab), String> {
    let (circuit, key) = note_circuit(path.len()).ok_or("a path of a length that no circuit reads")?;
    if note.app_tag != [0; 32]
        || owner_of(sk_bytes, guard_bytes) != note.owner_root
    {
        return Err("expected the opening and spend key of an untagged note".into());
    }
    let tier = SolanaSecurityTier::from_tag(tier_tag).ok_or("unknown Solana security tier")?;
    let nf = pool5_nullifier(sk_bytes, &note.commitment(), at, scope);
    let bind = binding(scope, to, note.amount);
    let (public, full) = note_trace(sk_bytes, guard_bytes, note, at, path, root, scope, &nf, &bind);
    let w = kept(circuit, &full);
    let mut rng = XofRng::bound(seed, b"solana-squared/frozen-escape/v1", &[&key.1], &[&w]);
    let w = Zeroizing::new(extend_slbc_witness(circuit.0, &w).map_err(|e| format!("note witness extend: {e:?}"))?);
    let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
    let _ = encode_batched_statements(&[&placed]);
    let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
    Ok((nf, prove_solana_slab_batch_for_sbf(&key.0, &[&w], &[&placed], tier, &entropy)))
}

#[derive(Deserialize)]
struct ToldHistory {
    epoch: u64,
    anchors: Vec<String>,
    leaves: Vec<String>,
    spent: Vec<(String, u64)>,
    #[serde(default)]
    flow: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Frontier {
    next: u32,
    left: [[Hash; 3]; POOL5_QUAD_DEPTH],
}

impl Default for Frontier {
    fn default() -> Self {
        Self { next: 0, left: [[[0; 32]; 3]; POOL5_QUAD_DEPTH] }
    }
}

impl Frontier {
    fn digit(&self, level: usize) -> usize {
        (self.next >> (2 * level)) as usize & 3
    }

    fn shape(&self) -> (u32, Vec<u8>) {
        (self.next, (0..POOL5_QUAD_DEPTH).flat_map(|l| self.left[l][..self.digit(l)].concat()).collect())
    }

    fn push(&mut self, cm: &Hash) -> Option<()> {
        if self.next >> (2 * POOL5_QUAD_DEPTH) != 0 || *cm == POOL5_QUAD_ZERO_HASHES[0] {
            return None;
        }
        let mut x = *cm;
        for l in 0..POOL5_QUAD_DEPTH {
            let d = self.digit(l);
            if d < 3 {
                self.left[l][d] = x;
                break;
            }
            let [a, b, c] = self.left[l];
            x = quad_node_hash(&[a, b, c, x]);
            self.left[l] = [[0; 32]; 3];
        }
        self.next += 1;
        Some(())
    }
}

enum NullifierView {
    /// `vk.shielded/v5` global dynamic-depth sorted-gap nullifier tree (`[16, 40]`, 2 items forever).
    Global { nullifiers: GlobalVerifier, archive: GlobalArchive },
    /// Pre-v5 `vk.shielded/v4` `LEVELS = 8` epoch ladder for exiting frozen pre-v5 vaults.
    LegacyRouted { nullifiers: RoutedVerifier, archive: RoutedArchive },
}

struct RebuiltView {
    notes: Frontier,
    anchors: Vec<Hash>,
    nullifiers: NullifierView,
    reserve: [u64; 2],
    pending: BTreeMap<Hash, [u8; 33]>,
}

impl RebuiltView {
    fn from_told_matching(told_json: &[u8], expected: [u64; 4]) -> Result<Self, String> {
        let t: ToldHistory = serde_json::from_slice(told_json).map_err(|e| format!("invalid notes history JSON: {e}"))?;
        if t.anchors.len() > ANCHORS {
            return Err("more note anchors than the account allows".into());
        }
        let mut notes = Frontier::default();
        for l in &t.leaves {
            let h = decode_hex_exact::<32>("leaf", l)?;
            notes.push(&h).ok_or("notes frontier overflow")?;
        }
        let mut anchors = Vec::with_capacity(t.anchors.len());
        for a in &t.anchors {
            anchors.push(decode_hex_exact::<32>("anchor", a)?);
        }
        let mut spent = Vec::with_capacity(t.spent.len());
        for (nf_hex, at) in &t.spent {
            spent.push((decode_hex_exact::<32>("spent nullifier", nf_hex)?, *at));
        }

        let mut reserve = [0u64; 2];
        let mut pending = BTreeMap::new();
        if !t.flow.is_empty() {
            let fb = hex::decode(t.flow.trim()).map_err(|_| "invalid flow hex in notes history")?;
            if fb.len() < 16 || (fb.len() - 16) % 65 != 0 {
                return Err("malformed flow bytes in notes history".into());
            }
            reserve[0] = u64::from_le_bytes(fb[0..8].try_into().unwrap());
            reserve[1] = u64::from_le_bytes(fb[8..16].try_into().unwrap());
            let mut rest = &fb[16..];
            while !rest.is_empty() {
                let cm: Hash = rest[..32].try_into().unwrap();
                let cl: [u8; 33] = rest[32..65].try_into().unwrap();
                pending.insert(cm, cl);
                rest = &rest[65..];
            }
        }

        // 1. Try `vk.shielded/v5` global dynamic-depth nullifier tree (`global-nullifiers/v1`).
        let mut g_ver = GlobalVerifier::with_bounds(NULLIFIER_START_DEPTH, NULLIFIER_MAX_DEPTH);
        let mut g_arc = GlobalArchive::with_bounds(NULLIFIER_START_DEPTH, NULLIFIER_MAX_DEPTH);
        for &(nf, _) in &spent {
            let step = g_arc.insert(&nf).map_err(|e| format!("nullifier insert: {e:?}"))?;
            g_ver.spend(&step).map_err(|e| format!("nullifier spend: {e:?}"))?;
        }
        let v5 = Self {
            notes: notes.clone(),
            anchors: anchors.clone(),
            nullifiers: NullifierView::Global { nullifiers: g_ver, archive: g_arc },
            reserve,
            pending: pending.clone(),
        };
        if v5.commitment() == expected {
            return Ok(v5);
        }

        // 2. Fallback for frozen pre-v5 (`vk.shielded/v4`, `routed-nullifiers/v2`) vaults.
        let mut r_ver = RoutedVerifier::starting(LEGACY_LADDER, 0);
        let mut r_arc = RoutedArchive::starting(LEGACY_LADDER, 0);
        let born = r_ver.start();
        for &(nf, at) in &spent {
            r_ver.advance_to(at).map_err(|e| format!("nullifier advance: {e:?}"))?;
            r_arc.advance_to(at);
            let tx = r_arc.spend(&nf, born, at).ok_or("duplicate spent nullifier in history")?;
            let inserts = r_arc.insert(&tx).map_err(|e| format!("nullifier insert: {e:?}"))?;
            r_ver.accept(&tx).map_err(|e| format!("nullifier accept: {e:?}"))?;
            r_ver.commit(&tx, &inserts).map_err(|e| format!("nullifier commit: {e:?}"))?;
        }
        r_ver.advance_to(t.epoch).map_err(|e| format!("nullifier final advance: {e:?}"))?;
        r_arc.advance_to(t.epoch);
        let v4 = Self {
            notes,
            anchors,
            nullifiers: NullifierView::LegacyRouted { nullifiers: r_ver, archive: r_arc },
            reserve,
            pending,
        };
        if v4.commitment() == expected {
            return Ok(v4);
        }
        Err("rebuilt notes history does not match the frozen notes account commitment".into())
    }

    fn flow_pending_base(&self) -> [u8; 50] {
        let (next, left) = self.notes.shape();
        let tree = digest50(b"solana-squared.shielded-notes/v1", &[&next.to_le_bytes(), &left]);
        if self.reserve == [0; 2] {
            return tree;
        }
        digest50(
            b"solana-squared.flow-reserve/v1",
            &[&tree, self.reserve.map(u64::to_le_bytes).as_flattened()],
        )
    }

    fn growing(&self) -> [u8; 50] {
        let leaves: Vec<[u8; 50]> = self
            .pending
            .iter()
            .map(|(cm, cl)| pending_leaf(cm, cl))
            .collect();
        pending_growing(&self.flow_pending_base(), &leaves)
    }

    fn commitment(&self) -> [u64; 4] {
        let nf_commit = match &self.nullifiers {
            NullifierView::Global { nullifiers, .. } => nullifiers.commitment(),
            NullifierView::LegacyRouted { nullifiers, .. } => nullifiers.commitment(),
        };
        let d = digest50(
            b"solana-squared.shielded/v3",
            &[&self.growing(), self.anchors.as_flattened(), &nf_commit],
        );
        words(&d[..32].try_into().unwrap())
    }

    fn shown(&self) -> Vec<u8> {
        let nf_bytes = match &self.nullifiers {
            NullifierView::Global { nullifiers, .. } => nullifiers.to_bytes(),
            NullifierView::LegacyRouted { nullifiers, .. } => nullifiers.committed().concat(),
        };
        [
            &self.growing()[..],
            &(self.anchors.len() as u16).to_le_bytes(),
            self.anchors.as_flattened(),
            &nf_bytes,
        ]
        .concat()
    }

    fn show_unspent(&self, nfs: &[Hash]) -> Result<Vec<Vec<u8>>, String> {
        match &self.nullifiers {
            NullifierView::Global { nullifiers, archive } => {
                let mut opens = Vec::new();
                for nf in nfs {
                    let open = archive.open(nf).ok_or("this note was already spent")?;
                    nullifiers
                        .accept_opened(nf, &open)
                        .map_err(|e| format!("note spent or history invalid: {e:?}"))?;
                    opens.extend_from_slice(&open.idx.to_le_bytes());
                    opens.extend_from_slice(&open.leaf.lo);
                    opens.extend_from_slice(&open.leaf.hi);
                    opens.extend_from_slice(open.siblings.as_flattened());
                }
                Ok(vec![self.shown(), opens])
            }
            NullifierView::LegacyRouted { nullifiers, archive } => {
                let [nf] = nfs else { return Err("direct note withdrawal needs a global nullifier tree".into()) };
                let (start, now) = (nullifiers.start(), nullifiers.epoch());
                let mut a = archive.clone();
                let tx = a.spend(nf, start, now).ok_or("this note was already spent")?;
                let open = a.open_now(nf).ok_or("this note was already spent")?;
                nullifiers
                    .accept_opened(&tx, &open)
                    .map_err(|e| format!("note spent or history invalid: {e:?}"))?;
                let enc_open = |o: &crate::routed_nullifiers::Opening| {
                    [&o.idx.to_le_bytes()[..], &o.leaf.lo, &o.leaf.hi, o.siblings.as_flattened()].concat()
                };
                let mut items = vec![self.shown()];
                for (i, b) in cover(LEGACY_LADDER.levels, start, now).iter().enumerate() {
                    let path = nullifiers.closed_path(b).ok_or("missing closed block path")?;
                    let depth = u8::try_from(path.len()).map_err(|_| "closed block path too deep")?;
                    let each = enc_open(&tx.openings[i]);
                    items.push([&tx.roots[i][..], &[depth], path.as_flattened(), &each].concat());
                }
                items.push(enc_open(&open));
                Ok(items)
            }
        }
    }
}

fn take_fixed<'a, const N: usize>(b: &mut &'a [u8]) -> Result<[u8; N], String> {
    let (a, rest) = b.split_first_chunk::<N>().ok_or("truncated note escape job")?;
    *b = rest;
    Ok(*a)
}

fn take_u32(b: &mut &[u8]) -> Result<u32, String> {
    Ok(u32::from_le_bytes(take_fixed::<4>(b)?))
}

fn take_u64(b: &mut &[u8]) -> Result<u64, String> {
    Ok(u64::from_le_bytes(take_fixed::<8>(b)?))
}

fn take_u8(b: &mut &[u8]) -> Result<u8, String> {
    Ok(take_fixed::<1>(b)?[0])
}

fn take_frame<'a>(b: &mut &'a [u8]) -> Result<&'a [u8], String> {
    let n = take_u32(b)? as usize;
    let (a, rest) = b.split_at_checked(n).ok_or("truncated note escape frame")?;
    *b = rest;
    Ok(a)
}

/// Prove unspent private notes from a zeroized wallet job. Both vaults take
/// the same witness. The job tag chooses which proof their program verifies.
pub fn prove_ssqescn1(job: &[u8]) -> Result<Vec<u8>, String> {
    let (magic, mut b) = job.split_first_chunk::<8>().ok_or("truncated escape job")?;
    let direct = match magic {
        b"SSQESCN1" => false,
        b"SSQESCD1" => true,
        _ => return Err("unknown note escape job".into()),
    };
    let instance = take_fixed::<32>(&mut b)?;
    let vault = take_fixed::<32>(&mut b)?;
    let state_root = take_fixed::<32>(&mut b)?;
    let inbox = take_u64(&mut b)?;
    let to = take_fixed::<32>(&mut b)?;
    let exit_verifier = take_fixed::<32>(&mut b)?;
    let exit_tier = take_u8(&mut b)?;
    let notes_account = take_fixed::<32>(&mut b)?;
    let scope = take_fixed::<32>(&mut b)?;
    let root = take_fixed::<32>(&mut b)?;
    let base_seed = take_fixed::<32>(&mut b)?;
    let key_shown = take_frame(&mut b)?;
    let notes_opening = take_frame(&mut b)?;
    let told_json = take_frame(&mut b)?;
    let count = take_u32(&mut b)?;

    // Verify notes_opening under frozen state_root and confirm rebuilt View commitment matches!
    let rec = crate::zoda::opened(&state_root, inbox, notes_opening).ok_or("notes account opening does not verify under the frozen vault state root")?;
    if rec[0] != dsig_solana_wire::claim_run::dg(&notes_account) {
        return Err("notes opening is for another account".into());
    }
    let view = RebuiltView::from_told_matching(told_json, rec[4])?;
    let pins = if direct {
        if scope != crate::shielded_note::scope(&words(&instance), &words(&notes_account)) || !view.anchors.contains(&root) {
            return Err("the note is not under this ledger and frozen account".into());
        }
        None
    } else {
        Some(pins_bytes(&instance, &exit_verifier, exit_tier))
    };

    let mut out = Vec::with_capacity(count as usize);
    for idx in 0..count {
        let mut spend_key = Zeroizing::new(take_fixed::<32>(&mut b)?);
        let guard = take_fixed::<32>(&mut b)?;
        let owner_root = take_fixed::<32>(&mut b)?;
        let asset_id = take_fixed::<32>(&mut b)?;
        let amount = take_u64(&mut b)?;
        let salt = take_fixed::<24>(&mut b)?;
        let at = take_u64(&mut b)?;
        let expected_nf = take_fixed::<32>(&mut b)?;
        let mint = take_fixed::<32>(&mut b)?;
        let decimals = take_u8(&mut b)?;
        let bridge_opening = take_frame(&mut b)?;
        let path_len = take_u8(&mut b)? as usize;
        let mut path = Vec::with_capacity(path_len);
        for _ in 0..path_len {
            let position = take_u8(&mut b)?;
            let s0 = take_fixed::<32>(&mut b)?;
            let s1 = take_fixed::<32>(&mut b)?;
            let s2 = take_fixed::<32>(&mut b)?;
            path.push(QuadStep { position, siblings: [s0, s1, s2] });
        }

        let note = DrgPool5Note {
            asset_id,
            amount,
            owner_root,
            app_tag: [0; 32],
            salt,
        };
        let note_seed = hash32(b"solana2-escape-note-seed/v1", &[&base_seed, &idx.to_le_bytes()]);
        let Some(pins) = &pins else {
            if mint != [0; 32] || !bridge_opening.is_empty() || note.asset_id != [0; 32] || amount == 0 {
                return Err("a direct proof vault pays private notes of lamports only".into());
            }
            if path.len() != POOL5_QUAD_DEPTH || quad_path_root(&note.commitment(), &path) != root
                || owner_of(&spend_key, &guard) != owner_root
            {
                return Err("the note opening does not match its owner and frozen root".into());
            }
            let tier = SolanaSecurityTier::from_tag(exit_tier).ok_or("unknown Solana security tier")?;
            let salt = hash32(b"solana2-direct-exit-change/v1", &[&note_seed]);
            let owned = Owned { note, key: *spend_key, guard };
            let made = exit_notes(&owned, amount, (owner_root, salt[..24].try_into().unwrap())).ok_or("invalid change")?;
            let mut spend = Spending {
                scope, binding: exit_binding(&scope, &words(&to), amount, 0),
                owned, at: at.try_into().map_err(|_| "a place past a tree of depth 12")?, path, second: None, root, made, out: amount,
            };
            let leaving = leaving::Leaving::prove(&spend, &to, tier, note_seed);
            spend.owned.key.zeroize();
            let leaving = leaving?;
            if leaving.nullifiers[0] != expected_nf {
                return Err("computed note nullifier differs from approved job".into());
            }
            let items = view.show_unspent(&leaving.nullifiers)?;
            let head = leaving.shown();
            let body = [key_shown, notes_opening].concat();
            // Check the actual reader's result before the wallet pays for verification.
            let state = dsig_solana_wire::ledger_run::wide(&words(&state_root));
            let mut run = dsig_solana_wire::note_out::NoteOut::open(
                &HostKeccak256, &[0; 32], &vault, &state, inbox, &words(&instance), &[&head[..], &body].concat(),
            ).map_err(|e| format!("the vault refuses this notes account: {e:?}"))?;
            for piece in &items {
                run.items(piece).map_err(|e| format!("the vault refuses the unspent openings: {e:?}"))?;
            }
            if !run.whole() || run.verifier != exit_verifier || run.vk != leaving.proof.vk_digest
                || run.tier > u64::from(leaving.proof.security_tier) || run.statement != leaving.proof.statements_root
            {
                return Err("the proof is not for this vault's note withdrawal".into());
            }
            out.push(ProvedNoteEscape {
                root_hex: hex::encode(root), nullifier_hex: hex::encode(expected_nf), mint_hex: None,
                decimals: 0, amount, proof: ProvedSlabWire::from_slab(&leaving.proof),
                head_hex: hex::encode(head), body_hex: hex::encode(body),
                items_hex: items.into_iter().map(hex::encode).collect(),
            });
            continue;
        };
        let (nf, proof) = prove_note_slab(
            &spend_key,
            &guard,
            &note,
            at,
            &path,
            &root,
            &scope,
            &to,
            exit_tier,
            note_seed,
        )?;
        spend_key.zeroize();
        if nf != expected_nf {
            return Err("computed note nullifier differs from approved job".into());
        }
        let items = view.show_unspent(&[nf])?;
        let head = [
            &[1u8][..],
            &vault,
            &state_root,
            &inbox.to_le_bytes(),
            pins,
            &to,
            &amount.to_le_bytes(),
            &nf,
            &root,
            &[0],
        ]
        .concat();
        let mut body = Vec::with_capacity(key_shown.len() + notes_opening.len() + bridge_opening.len());
        body.extend_from_slice(key_shown);
        body.extend_from_slice(notes_opening);
        if mint != [0; 32] {
            if bridge_opening.is_empty() {
                return Err("bridged-token note missing bridge_opening".into());
            }
            body.extend_from_slice(bridge_opening);
        }

        out.push(ProvedNoteEscape {
            root_hex: hex::encode(root),
            nullifier_hex: hex::encode(nf),
            mint_hex: (mint != [0; 32]).then(|| hex::encode(mint)),
            decimals: if mint != [0; 32] { decimals } else { 0 },
            amount,
            proof: ProvedSlabWire::from_slab(&proof),
            head_hex: hex::encode(head),
            body_hex: hex::encode(body),
            items_hex: items.into_iter().map(hex::encode).collect(),
        });
    }
    if !b.is_empty() {
        return Err("trailing bytes in note escape job".into());
    }
    serde_json::to_vec(&out).map_err(|e| e.to_string())
}

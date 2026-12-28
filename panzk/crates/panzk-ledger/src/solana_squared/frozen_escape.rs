// SPDX-License-Identifier: AGPL-3.0-or-later
//! What leaves a frozen vault that settled by proofs: a note of a shielded account, or the money of a flow order that a batch cleared and nobody settled.
//!
//! The vault (`SolanaLift.Vault.Clean`, `OP_ESCAPE_FROZEN`) pays an item once, on a receipt of the program and the name that it pinned when it was made. The program is Lean's
//! `SolanaLift.Shown.EscapeItem`. The owner proves what is private in one circuit a kind ([`EscapeItem`]), for the slab verifier on Solana; the program opens the state root to the account, its key and its notes'
//! state in a run of a few transactions, takes the verifier's receipt, and writes the vault's.
//!
//! * [`Item::Note`]: one unspent note, all of it, under its nullifier (Lean `PanZk.Pool.FrozenEscape.noteCircuit`).
//! * [`Item::Leg`]: the money that a waiting escrow is owed, by the opening of the order and the spend key of whom it pays (`legCircuit`): a keeper has the opening and not the key.
//!
//! Both are lamports. The other leg of an order is the account's own token, which no vault on Solana holds.

use std::sync::OnceLock;

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, POOL5_QUAD_MAX_DEPTH, pool5_nullifier};
use dreggference_wire::pool_spend::QuadStep;
use dsig_field::rng::XofRng;
use dsig_solana_wire::bridge_vault::EscapeStatementV3;
use dsig_solana_wire::escape_item::PINS;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{ProvedSlab, encode_batched_statements, encode_slbc_vk_payload_for_sbf, extend_slbc_witness, prove_solana_slab_batch_for_sbf};
use zeroize::Zeroizing;

use super::NATIVE;
use super::flow_curve::FlowSide;
use super::flow_keeper::{FlowClear, KeeperFillCap};
use super::flow_settle::{NOTE_TAG, body_witness, settlement_tape};
use super::shielded_amm::{Shielded, flow_venue};
use super::shielded_note::{Hash, Owned, bytes, hash32, note_asset, owner_of, words};
use super::step::Root;
use super::tape::Tape;

const NOTE: (&[u8], &[u8]) = (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_note.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_note.kept"));
/// The same for a tree of notes that grew to depth 20.
const WIDE_NOTE: (&[u8], &[u8]) =
    (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_note_wide.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_note_wide.kept"));
const LEG: (&[u8], &[u8]) = (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_leg.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/escape_leg.kept"));
const PK_TAG: &[u8] = b"DRGPOOL5/PK/v1";
const OWN_TAG: &[u8] = b"DRGOWN/v1";
const NF_TAG: &[u8] = b"DRGNF5\x01";
const NODE_TAG: &[u8] = b"DRGPQN1";

/// The instructions of the program (`SolanaLift.Shown.EscapeItem`).
pub const CLOSE: u8 = 2;
pub const OPEN: u8 = 10;
pub const ITEMS: u8 = 11;
pub const CERTIFY: u8 = 12;
pub const OPEN_TOKEN: u8 = 34;
/// A run is at `[RUN_SEED, payer, salt]`.
pub const RUN_SEED: &[u8; 8] = b"SSQESRUN";

type SbfKey = (Vec<u8>, [u8; 32]);

/// The keys of the circuits on Solana, and the digests they are sealed under there. A note has one for each depth of its tree.
pub fn note_key() -> &'static SbfKey {
    static K: OnceLock<SbfKey> = OnceLock::new();
    K.get_or_init(|| encode_slbc_vk_payload_for_sbf(NOTE.0).expect("the circuit of a note's way out lowers to the verifier on Solana"))
}

pub fn wide_note_key() -> &'static SbfKey {
    static K: OnceLock<SbfKey> = OnceLock::new();
    K.get_or_init(|| encode_slbc_vk_payload_for_sbf(WIDE_NOTE.0).expect("the circuit of a note's way out of a grown tree lowers to the verifier on Solana"))
}

/// The key of a note's circuit that is sealed under this digest.
pub fn note_key_of(digest: &[u8]) -> Option<&'static SbfKey> {
    [note_key(), wide_note_key()].into_iter().find(|k| k.1 == *digest)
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
    K.get_or_init(|| encode_slbc_vk_payload_for_sbf(LEG.0).expect("the circuit of a leg's way out lowers to the verifier on Solana"))
}

/// What a vault pins beside the program: the ledger's instance, by which nullifiers are scoped, the verifier program, the circuits of a note and of a leg, the least tier of a proof, and the circuit of a note of a grown tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pins {
    pub instance: Root,
    pub verifier: Hash,
    pub tier: u8,
}

impl Pins {
    pub fn to_bytes(&self) -> [u8; PINS] {
        let mut b = [0; PINS];
        let parts = [bytes(&self.instance), self.verifier, note_key().1, leg_key().1];
        b[..128].copy_from_slice(parts.as_flattened());
        b[128] = self.tier;
        b[136..].copy_from_slice(&wide_note_key().1);
        b
    }

    /// The name that `escape_vk_hash_v3` takes as the circuit.
    pub fn circuit_id(&self) -> Hash {
        HostKeccak256.keccak256_slices(&[b"SSQESCK1", &self.to_bytes()])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    /// A SOL note, by the root that it is spent under and its nullifier.
    Note { root: Hash, nullifier: Hash },
    /// The money (SOL) leg of an escrow, and what its batch cleared at.
    Leg { escrow: Hash, clear: FlowClear },
    /// A bridged-token note of `(mint, decimals)`, by the root that it is spent under and its nullifier.
    TokenNote { root: Hash, nullifier: Hash, mint: Hash, decimals: u8 },
    /// The goods (bridged-token) leg of an escrow, and what its batch cleared at.
    GoodsLeg { escrow: Hash, clear: FlowClear, mint: Hash, decimals: u8 },
}

impl Item {
    /// What the vault records that the item left by.
    pub fn id(&self) -> Hash {
        match self {
            Item::Note { nullifier, .. } | Item::TokenNote { nullifier, .. } => *nullifier,
            Item::Leg { escrow, .. } => HostKeccak256.keccak256_slices(&[b"SSQEPNDM", escrow]),
            Item::GoodsLeg { escrow, .. } => HostKeccak256.keccak256_slices(&[b"SSQEPNDG", escrow]),
        }
    }

    /// The Solana mint and decimals paid by the vault (`([0; 32], 0)` for native SOL).
    pub fn mint_decimals(&self) -> (Hash, u8) {
        match self {
            Item::Note { .. } | Item::Leg { .. } => ([0; 32], 0),
            Item::TokenNote { mint, decimals, .. } | Item::GoodsLeg { mint, decimals, .. } => (*mint, *decimals),
        }
    }
}

/// An item on its way out: who is paid how much, and the proof for the verifier on Solana.
#[derive(Clone, Debug)]
pub struct EscapeItem {
    pub item: Item,
    pub to: Hash,
    pub amount: u64,
    pub proof: ProvedSlab,
}

/// What the proof of an item is bound to.
fn binding(scope: &Hash, to: &Hash, amount: u64) -> Hash {
    hash32(b"solana-squared.frozen-escape/v1", &[scope, to, &amount.to_le_bytes()])
}

fn salt_words(s: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// Lean `ownerM`.
fn owner(t: &mut Tape, sk: &[u64; 4], guard: &[u64; 4]) -> [u64; 4] {
    let pk = t.sponge(PK_TAG, sk);
    t.sponge_parts(OWN_TAG, &[&pk, guard])
}

/// Lean `notePublics` and the trace of `noteCircuit`.
fn note_trace(owned: &Owned, at: u64, path: &[QuadStep], root: &Hash, scope: &Hash, nullifier: &Hash, bind: &Hash) -> (Vec<u64>, Zeroizing<Vec<u64>>) {
    let n = &owned.note;
    let public = [&words(root)[..], &words(scope), &words(nullifier), &words(&n.asset_id), &[n.amount], &words(bind)].concat();
    // The tape grows once: a copy of the key is not left behind in what it outgrew.
    let mut t = Tape(Vec::with_capacity(public.len() + 16 + 4 * 325 + 345 * path.len()));
    t.0.extend_from_slice(&public);
    let (sk, guard) = (t.words(words(&owned.key)), t.words(words(&owned.guard)));
    let tag = t.words([0; 4]);
    let salt = t.words(salt_words(&n.salt));
    let at = t.word(at);
    let who = owner(&mut t, &sk, &guard);
    let mut cur = t.sponge_parts(NOTE_TAG, &[&words(&n.asset_id), &[n.amount], &who, &tag, &salt]);
    t.sponge_parts(NF_TAG, &[&sk, &cur, &[at], &words(scope)]);
    for s in path {
        t.words::<4>(std::array::from_fn(|i| if i == usize::from(s.position) { u64::MAX } else { 0 }));
        let children = s.children(&bytes(&cur)).map(|c| words(&c));
        children.iter().for_each(|c| { t.words(*c); });
        cur = t.sponge_parts(NODE_TAG, &[&children[0], &children[1], &children[2], &children[3]]);
    }
    (public, Zeroizing::new(t.0))
}

/// The market of an account's orders (Lean `marketOf`).
struct Market {
    venue: Hash,
    money: Hash,
    goods: Hash,
}

/// Lean `legPublics` and the trace of `legCircuit`, for the money of `cap` or its goods.
fn leg_trace(m: &Market, clear: &FlowClear, cap: &KeeperFillCap, goods: bool, key: &Hash, guard: &Hash, bind: &Hash) -> Option<(Vec<u64>, Zeroizing<Vec<u64>>)> {
    let paid = cap.mint(clear, &m.money, &m.goods)?;
    let leg = if goods { &paid.goods } else { &paid.money };
    let mask = if goods { u64::MAX } else { 0 };
    let escrow = cap.escrow(&m.money, &m.goods).commitment();
    let mut public: Vec<u64> = [&m.venue, &m.money, &m.goods].into_iter().flat_map(words).collect();
    public.extend([clear.tick.into(), clear.price, clear.size, clear.k_buy, clear.k_sell]);
    public.extend(words(&escrow));
    public.extend([mask, leg.amount]);
    public.extend(words(bind));
    let fill = cap.fill(clear)?.0;
    let (into, out) = if cap.spec.side == FlowSide::Sell { (0, fill) } else { (fill, 0) };
    let (to_money, to_goods) = (words(&paid.money.commitment()), words(&paid.goods.commitment()));
    let private = [&[into, out][..], &to_money, &to_goods].concat();
    let mut t = settlement_tape(&public, &private, 1);
    t.0.reserve_exact(23 + 3 * 325);
    body_witness(m.venue, m.money, m.goods, clear, into, out, core::slice::from_ref(cap), core::slice::from_ref(&paid), 1, &mut t)?;
    // Lean `ownedM`.
    let (sk, guard) = (t.words(words(key)), t.words(words(guard)));
    let tag = t.words([0; 4]);
    let salt = t.words(salt_words(&leg.salt));
    let asset = t.select(goods, words(&m.goods), words(&m.money));
    t.select(goods, to_goods, to_money);
    let who = owner(&mut t, &sk, &guard);
    t.sponge_parts(NOTE_TAG, &[&asset, &[leg.amount], &who, &tag, &salt]);
    Some((public, Zeroizing::new(t.0)))
}

/// The words of a trace that the emitted circuit keeps.
fn kept(of: &(&[u8], &[u8]), full: &[u64]) -> Zeroizing<Vec<u64>> {
    Zeroizing::new(of.1.as_chunks::<4>().0.iter().map(|k| full[u32::from_le_bytes(*k) as usize]).collect())
}

fn prove(of: &(&[u8], &[u8]), key: &SbfKey, public: &[u64], full: &[u64], tier: SolanaSecurityTier, seed: [u8; 32]) -> Result<ProvedSlab, String> {
    let w = kept(of, full);
    let mut rng = XofRng::bound(seed, b"solana-squared/frozen-escape/v1", &[&key.1], &[&w]);
    let w = Zeroizing::new(extend_slbc_witness(of.0, &w).map_err(|e| format!("the way out: {e:?}"))?);
    let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
    let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
    Ok(prove_solana_slab_batch_for_sbf(&key.0, &[&w], &[&placed], tier, &entropy))
}

/// The statements root that the verifier's receipt for these public words has.
pub fn statements_root(public: &[u64]) -> Hash {
    let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
    encode_batched_statements(&[&placed]).1
}

fn tier(t: u8) -> Result<SolanaSecurityTier, String> {
    SolanaSecurityTier::from_tag(t).ok_or("no tier of the verifier on Solana".into())
}

/// Prove one real, untagged note of the public asset and units under this scope.
/// The receipt program derives the asset and the binding from the account kind. The length of the path says which circuit reads it.
pub fn prove_note(owned: &Owned, at: u64, path: &[QuadStep], root: &Hash, scope: &Hash, bind: &Hash, at_tier: u8, seed: Hash) -> Result<(Hash, ProvedSlab), String> {
    let (circuit, key) = note_circuit(path.len()).ok_or("a path of a length that no circuit reads")?;
    if owned.note.app_tag != [0; 32] || owner_of(&owned.key, &owned.guard) != owned.note.owner_root {
        return Err("expected the opening and spend key of an untagged note".into());
    }
    let nf = pool5_nullifier(&owned.key, &owned.note.commitment(), at, scope);
    let (public, full) = note_trace(owned, at, path, root, scope, &nf, bind);
    Ok((nf, prove(circuit, key, &public, &full, tier(at_tier)?, seed)?))
}

impl Shielded {
    /// All of `owned`, an unspent note of lamports of this account, to `to`, an address on Solana.
    pub fn escape_note(&self, owned: &Owned, to: &Hash, at_tier: u8, seed: [u8; 32]) -> Result<EscapeItem, String> {
        if owned.note.asset_id != note_asset(NATIVE) {
            return Err("a frozen vault pays lamports, for a note without a tag, to who has its key".into());
        }
        let cm = owned.note.commitment();
        let (at, path, root) = self.placed_note(&cm).ok_or("no such note")?;
        let (scope, amount) = (self.scope(), owned.note.amount);
        let (nullifier, proof) = prove_note(owned, at.into(), &path, &root, &scope, &binding(&scope, to, amount), at_tier, seed)?;
        Ok(EscapeItem { item: Item::Note { root, nullifier }, to: *to, amount, proof })
    }

    /// The money of the order that `cap` opens, which a batch cleared and nobody settled, to `to`. `key` and `guard` are of the owner that `cap` has its money paid to.
    pub fn escape_leg(&self, cap: &KeeperFillCap, (key, guard): (&Hash, &Hash), to: &Hash, at_tier: u8, seed: [u8; 32]) -> Result<EscapeItem, String> {
        let m = Market { venue: flow_venue(&self.key), money: note_asset(NATIVE), goods: note_asset(self.key.asset) };
        if cap.venue_id != m.venue || owner_of(key, guard) != cap.to.money_owner {
            return Err("an order of another venue, or whose money is somebody else's".into());
        }
        let escrow = cap.escrow(&m.money, &m.goods).commitment();
        let clear = *self.pending().get(&escrow).ok_or("no cleared escrow of this order waits")?;
        let amount = cap.mint(&clear, &m.money, &m.goods).ok_or("an escrow that does not cover its order")?.money.amount;
        if amount == 0 {
            return Err("the order is owed no lamports".into());
        }
        let (public, full) = leg_trace(&m, &clear, cap, false, key, guard, &binding(&self.scope(), to, amount)).ok_or("an order that this clearing does not settle")?;
        let proof = prove(&LEG, leg_key(), &public, &full, tier(at_tier)?, seed)?;
        Ok(EscapeItem { item: Item::Leg { escrow, clear }, to: *to, amount, proof })
    }

    /// All of `owned`, an unspent bridged-token note of `(mint, decimals)` of this account, to `to` on Solana.
    pub fn escape_token_note(
        &self,
        owned: &Owned,
        mint: &Hash,
        decimals: u8,
        to: &Hash,
        at_tier: u8,
        seed: [u8; 32],
    ) -> Result<EscapeItem, String> {
        if *mint == [0; 32] {
            return Err("bridged token escape requires a nonzero mint".into());
        }
        let asset = super::step::l1_asset(&words(mint), decimals);
        if (!self.key.is_masp() && self.key.asset != asset) || owned.note.asset_id != note_asset(asset) {
            return Err("the note or shielded account does not match this bridged mint and decimals".into());
        }
        let cm = owned.note.commitment();
        let (at, path, root) = self.placed_note(&cm).ok_or("no such note")?;
        let (scope, amount) = (self.scope(), owned.note.amount);
        if amount == 0 {
            return Err("the note holds zero tokens".into());
        }
        let (nullifier, proof) = prove_note(owned, at.into(), &path, &root, &scope, &binding(&scope, to, amount), at_tier, seed)?;
        Ok(EscapeItem { item: Item::TokenNote { root, nullifier, mint: *mint, decimals }, to: *to, amount, proof })
    }

    /// The goods (bridged-token) leg of the order that `cap` opens, which a batch cleared and nobody settled, to `to`.
    /// `key` and `guard` are of the owner that `cap` has its goods paid to.
    pub fn escape_goods_leg(
        &self,
        cap: &KeeperFillCap,
        (key, guard): (&Hash, &Hash),
        mint: &Hash,
        decimals: u8,
        to: &Hash,
        at_tier: u8,
        seed: [u8; 32],
    ) -> Result<EscapeItem, String> {
        if *mint == [0; 32] {
            return Err("bridged token escape requires a nonzero mint".into());
        }
        let asset = super::step::l1_asset(&words(mint), decimals);
        if self.key.asset != asset {
            return Err("this shielded account does not hold the requested bridged mint".into());
        }
        let m = Market { venue: flow_venue(&self.key), money: note_asset(NATIVE), goods: note_asset(self.key.asset) };
        if cap.venue_id != m.venue || owner_of(key, guard) != cap.to.goods_owner {
            return Err("an order of another venue, or whose goods are somebody else's".into());
        }
        let escrow = cap.escrow(&m.money, &m.goods).commitment();
        let clear = *self.pending().get(&escrow).ok_or("no cleared escrow of this order waits")?;
        let amount = cap.mint(&clear, &m.money, &m.goods).ok_or("an escrow that does not cover its order")?.goods.amount;
        if amount == 0 {
            return Err("the order is owed no bridged tokens".into());
        }
        let (public, full) = leg_trace(&m, &clear, cap, true, key, guard, &binding(&self.scope(), to, amount))
            .ok_or("an order that this clearing does not settle")?;
        let proof = prove(&LEG, leg_key(), &public, &full, tier(at_tier)?, seed)?;
        Ok(EscapeItem { item: Item::GoodsLeg { escrow, clear, mint: *mint, decimals }, to: *to, amount, proof })
    }

    /// Header and payload of [`OPEN`] (for SOL items), allowing the payload (`key || record`) to travel via `SSQEBYTS` buffer.
    pub fn escape_begun_parts(&self, x: &EscapeItem, vault: &Hash, state: &Hash, inbox: u64, pins: &Pins, record: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let (kind, what, more) = match &x.item {
            Item::Note { root, nullifier } | Item::TokenNote { root, nullifier, .. } => (1u8, nullifier, [&root[..], &[0]].concat()),
            Item::Leg { escrow, clear } | Item::GoodsLeg { escrow, clear, .. } => (2, escrow, clear.to_bytes().to_vec()),
        };
        let head = [&[kind][..], vault, state, &inbox.to_le_bytes(), &pins.to_bytes(), &x.to, &x.amount.to_le_bytes(), what, &more].concat();
        let body = [&self.key_shown()[..], record].concat();
        (head, body)
    }

    /// What a run for `x` begins with, after the opcode and a salt of eight bytes: the vault, the settled state's root and the entries it took in, what the vault pins, the item, the account's key and what opens its record.
    pub fn escape_begun(&self, x: &EscapeItem, vault: &Hash, state: &Hash, inbox: u64, pins: &Pins, record: &[u8]) -> Vec<u8> {
        let (head, body) = self.escape_begun_parts(x, vault, state, inbox, pins, record);
        [head, body].concat()
    }

    /// Header (after `[OPEN_TOKEN, salt(8)]`) and `Crossing.brought` payload (`key || record || bridge_opening`) for a bridged-token note or goods leg.
    pub fn escape_token_begun(
        &self,
        x: &EscapeItem,
        vault: &Hash,
        state: &Hash,
        inbox: u64,
        pins: &Pins,
        record: &[u8],
        bridge_opening: &[u8],
    ) -> Result<(Vec<u8>, Vec<u8>), String> {
        if !matches!(x.item, Item::TokenNote { .. } | Item::GoodsLeg { .. }) {
            return Err("expected a bridged-token note or goods leg".into());
        }
        let (head, mut body) = self.escape_begun_parts(x, vault, state, inbox, pins, record);
        body.extend_from_slice(bridge_opening);
        Ok((head, body))
    }

    /// What the run reads after that, a call each: the notes' state, and then the blocks that the note's nullifier is not in, or the path to the escrow.
    pub fn escape_items(&self, x: &EscapeItem) -> Result<Vec<Vec<u8>>, String> {
        match &x.item {
            Item::Note { nullifier, .. } | Item::TokenNote { nullifier, .. } => self.shown_unspent_of(&[*nullifier]),
            Item::Leg { escrow, .. } | Item::GoodsLeg { escrow, .. } => self.shown_pending(escrow).map(|x| x.1).ok_or("no cleared escrow of this order waits".into()),
        }
    }
}

impl EscapeItem {
    /// The words of the receipt that the vault pays.
    pub fn statement(&self, vault: &Hash, state: &Hash) -> EscapeStatementV3 {
        let (mint, decimals) = self.item.mint_decimals();
        EscapeStatementV3 {
            instance_id: *vault,
            frozen_state_root: *state,
            escape_item_id: self.item.id(),
            mint,
            recipient: self.to,
            decimals: u64::from(decimals),
            amount: self.amount,
        }
    }
}

#[cfg(test)]
#[path = "frozen_escape_tests.rs"]
mod tests;

// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account of the ledger whose state is Ethereum's (Lean `Dreggference.Evm.SolanaSquaredEvmAccount`), and one transaction over it, Solana's accounts
//! and shielded notes.
//!
//! The account's commitment is of a chain's id, a token's contract, a count and the root of an Ethereum state ([`Terms::commit`]). In that state the token's
//! ledger is as a chain has it, its balances words of a Merkle-Patricia trie. What holders have there the ledger keeps in the account's port: a token whose
//! supply is all the `reserve`'s at first gives its holders what comes in by a leg, and takes back what goes out ([`Vault`], Lean `Backed`).
//!
//! **A leg is transfers of the token** ([`EvmProof`]). It is shown by a zero-knowledge proof of the batch's circuit
//! ([`BatchZkProof`], Lean `Weth9BlockCircuit.batch_sound`, `TokenBlockCircuit.batch_state`), or by the nodes of the
//! two tries, on which the verifier runs the transfers itself ([`Step::run`]). Either way it checks that the port moves
//! by what the reserve gave out, that whoever else pays signed the leg with its Ethereum key ([`Terms::message`]), and
//! (with a venue) that every receiver shows an admitted credential at its door.
//!
//! **What the token's code does** is a theorem of its deployed bytes, or the account is not taken ([`Law`]): WETH9,
//! USDC on Base and the stock tokens on Robinhood Chain. The last two are proxies. Their code runs an implementation,
//! asks whether it is paused and who is blocked, and those words are checked where the balances are.
//!
//! **Ledger and node integration**: [`EvmAccountLeg`] binds [`Terms`] and [`EvmProof`] into
//! [`super::evidence::VkDesc::EvmAccount`] / [`super::evidence::Proof::EvmAccount`] so a single
//! atomic transaction composes Solana accounts, shielded `DRGPOOL5` notes, and Ethereum-state
//! accounts end-to-end on [`super::evidence::Verifier`] and `solana-squared-node`.
//!
//! **One transaction** ([`Order`], [`compose`], [`Atomic`]): a payer's account on Solana and notes of the pool pay, and the account with Ethereum's state
//! has it. Every part names the order's transaction, and the kernel does all of it or nothing ([`super::State::apply`], Lean `atomic_to_the_unit`,
//! `one_refused_none_done`).
//!
//! **Out of a frozen vault** ([`Frozen`], Lean `holder_leaves_alone`): whoever has a balance shows it by the nodes of two paths, as `eth_getProof` gives them, and its own
//! signature. No vault's program on Solana takes such a showing yet: this is the rule for one.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dreggference_wire::solana_fill::evidence::state::storage_word;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};

mod law;

pub use law::*;

use super::credentials::{Admission, Standing, Venue, admit};
use super::fission::Book;
use super::operator::signed_by;
use super::shielded_amm::{Made, Opening, ShieldedLeg};
use super::step::{Root, short, tx_of, wide};
use super::{Account, Asset, Backend, Delta, Digest, Evidence, Exec, Key, Leg, LegStatement, NATIVE, State, SvmStatement, solana_key};
use crate::bushel_host::digest50;
use crate::solana_slot::account_proof::AccountInfoSnapshot;

pub type Word = [u8; 32];
pub type Address = [u8; 20];

/// Why a leg is not taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// Bytes that are no node of a trie, or no account.
    Node,
    /// A node that the transfers need was not sent.
    Unopened,
    /// The token's account is not there, has another code, or one that nothing is proved of.
    Token,
    /// The token's code does not take the transfer: it is paused, a party is blocked, or it runs another implementation.
    Law,
    /// A sender has less than it sends.
    Funds,
    /// A balance that the token's issuer froze.
    Held,
    /// The batch does not name its holders once each, or is empty.
    Batch,
    /// The commitment before is not of the root that was opened.
    Before,
    /// The commitment after is not of the root that the transfers leave.
    After,
    /// The port does not move by what the reserve gave out, in whole units.
    Port,
    /// Somebody who pays did not sign the leg.
    Signature,
    /// Somebody who receives showed no credential that the venue takes.
    Credential,
    /// It left before, or the vault does not have what it is owed.
    Left,
    /// The batch's zero-knowledge proof did not verify or its circuit was not admitted.
    Proof,
}

type Check<T> = Result<T, Refused>;

fn keccak(parts: &[&[u8]]) -> Word {
    HostKeccak256.keccak256_slices(parts)
}

// --- Words ---

fn word(n: u128) -> Word {
    let mut w = [0; 32];
    w[16..].copy_from_slice(&n.to_be_bytes());
    w
}

fn add(a: &Word, b: &Word) -> Option<Word> {
    let (mut out, mut carry) = ([0; 32], 0u16);
    for i in (0..32).rev() {
        let s = u16::from(a[i]) + u16::from(b[i]) + carry;
        (out[i], carry) = (s as u8, s >> 8);
    }
    (carry == 0).then_some(out)
}

fn sub(a: &Word, b: &Word) -> Option<Word> {
    let (mut out, mut borrow) = ([0; 32], 0i16);
    for i in (0..32).rev() {
        let s = i16::from(a[i]) - i16::from(b[i]) - borrow;
        (out[i], borrow) = (s.rem_euclid(256) as u8, i16::from(s < 0));
    }
    (borrow == 0).then_some(out)
}

/// `n` as a number that fits, or nothing.
fn small(n: &Word) -> Option<u128> {
    n[..16].iter().all(|b| *b == 0).then(|| u128::from_be_bytes(n[16..].try_into().expect("16 bytes")))
}

/// A word without its leading zeros, as a trie holds it.
fn trimmed(n: &Word) -> &[u8] {
    &n[n.iter().position(|b| *b != 0).unwrap_or(32)..]
}

// --- Bytes of nodes ---

fn header(short: u8, len: usize) -> Vec<u8> {
    if len < 56 {
        return vec![short + len as u8];
    }
    let be = len.to_be_bytes();
    let n = &be[be.iter().position(|b| *b != 0).unwrap_or(8)..];
    [&[short + 55 + n.len() as u8][..], n].concat()
}

fn string(b: &[u8]) -> Vec<u8> {
    if let [x @ 0..=0x7f] = b { vec![*x] } else { [&header(0x80, b.len())[..], b].concat() }
}

fn list(items: &[Vec<u8>]) -> Vec<u8> {
    let body = items.concat();
    [header(0xc0, body.len()), body].concat()
}

/// One item: whether it is a list, its body, its whole encoding and what follows. An item has one encoding.
struct Item<'a> {
    list: bool,
    body: &'a [u8],
    raw: &'a [u8],
}

fn item(b: &[u8]) -> Check<(Item<'_>, &[u8])> {
    let no = Refused::Node;
    let first = *b.first().ok_or(no)?;
    let (list, head, len) = match first {
        0..=0x7f => (false, 0, 1),
        0x80..=0xb7 => (false, 1, usize::from(first - 0x80)),
        0xc0..=0xf7 => (true, 1, usize::from(first - 0xc0)),
        _ => {
            let n = usize::from(if first < 0xc0 { first - 0xb7 } else { first - 0xf7 });
            let be = b.get(1..1 + n).filter(|x| x[0] != 0 && n <= 4).ok_or(no)?;
            let len = be.iter().fold(0usize, |a, x| a << 8 | usize::from(*x));
            if len < 56 {
                return Err(no);
            }
            (first >= 0xc0, 1 + n, len)
        }
    };
    let end = head.checked_add(len).ok_or(no)?;
    let body = b.get(head..end).ok_or(no)?;
    if head == 1 && !list && len == 1 && body[0] < 0x80 {
        return Err(no);
    }
    Ok((Item { list, body, raw: &b[..end] }, &b[end..]))
}

fn items(raw: &[u8]) -> Check<Vec<Item<'_>>> {
    let (whole, rest) = item(raw)?;
    if !whole.list || !rest.is_empty() {
        return Err(Refused::Node);
    }
    let (mut b, mut out) = (whole.body, Vec::new());
    while !b.is_empty() {
        let (x, rest) = item(b)?;
        out.push(x);
        b = rest;
    }
    Ok(out)
}

// --- Tries ---

/// A trie opened in part (Lean `StateTrie.Node`). Paths are of nibbles.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Node {
    Empty,
    /// A subtree that is not opened.
    Closed(Word),
    Leaf(Vec<u8>, Vec<u8>),
    Ext(Vec<u8>, Box<Node>),
    Branch(Box<[Node; 16]>),
}

fn nibbles(b: &[u8]) -> Vec<u8> {
    b.iter().flat_map(|x| [x >> 4, x & 15]).collect()
}

/// A path with its flags, in bytes.
fn packed(path: &[u8], leaf: bool) -> Vec<u8> {
    let flag = if leaf { 2 } else { 0 } + (path.len() % 2) as u8;
    let head = if path.len() % 2 == 1 { vec![flag] } else { vec![flag, 0] };
    head.iter().chain(path).copied().collect::<Vec<u8>>().chunks(2).map(|c| c[0] << 4 | c[1]).collect()
}

fn unpacked(b: &[u8]) -> Check<(Vec<u8>, bool)> {
    let n = nibbles(b);
    let (flag, skip) = (*n.first().ok_or(Refused::Node)?, if n[0] & 1 == 1 { 1 } else { 2 });
    if flag > 3 || (skip == 2 && n[1] != 0) {
        return Err(Refused::Node);
    }
    Ok((n[skip..].to_vec(), flag >= 2))
}

/// The root of a trie of nothing: Keccak-256 of `0x80`.
fn nothing() -> Word {
    keccak(&[&[0x80]])
}

fn common(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// `node` under `path`, joined to its own path where it has one. A closed node may have one, so it has to be opened.
fn under(path: &[u8], node: Node) -> Check<Node> {
    Ok(match node {
        n if path.is_empty() => n,
        Node::Empty => Node::Empty,
        Node::Closed(_) => return Err(Refused::Unopened),
        Node::Leaf(p, v) => Node::Leaf([path, &p].concat(), v),
        Node::Ext(p, c) => Node::Ext([path, &p].concat(), c),
        n @ Node::Branch(_) => Node::Ext(path.to_vec(), Box::new(n)),
    })
}

impl Node {
    /// The trie with the root `root`, opened where `nodes` have its nodes' bytes.
    fn open(root: &Word, nodes: &BTreeMap<Word, &[u8]>) -> Check<Node> {
        if *root == nothing() {
            return Ok(Node::Empty);
        }
        Node::read(nodes.get(root).ok_or(Refused::Unopened)?, nodes, 0)
    }

    fn read(raw: &[u8], nodes: &BTreeMap<Word, &[u8]>, depth: usize) -> Check<Node> {
        if depth > 64 {
            return Err(Refused::Node);
        }
        let child = |x: &Item<'_>| match (x.list, x.body.len()) {
            (false, 0) => Ok(Node::Empty),
            (false, 32) => {
                let h: Word = x.body.try_into().expect("32 bytes");
                nodes.get(&h).map_or(Ok(Node::Closed(h)), |raw| Node::read(raw, nodes, depth + 1))
            }
            (true, _) if x.raw.len() < 32 => Node::read(x.raw, nodes, depth + 1),
            _ => Err(Refused::Node),
        };
        let xs = items(raw)?;
        match &xs[..] {
            [p, x] if !p.list => {
                let (path, leaf) = unpacked(p.body)?;
                if leaf {
                    return if x.list { Err(Refused::Node) } else { Ok(Node::Leaf(path, x.body.to_vec())) };
                }
                match child(x)? {
                    c @ (Node::Branch(_) | Node::Closed(_)) if !path.is_empty() => Ok(Node::Ext(path, Box::new(c))),
                    _ => Err(Refused::Node),
                }
            }
            // Keys have one length, so no branch has a value.
            [kids @ .., value] if kids.len() == 16 && !value.list && value.body.is_empty() => {
                let kids: Vec<Node> = kids.iter().map(child).collect::<Check<_>>()?;
                Ok(Node::Branch(Box::new(kids.try_into().map_err(|_| Refused::Node)?)))
            }
            _ => Err(Refused::Node),
        }
    }

    fn encoded(&self) -> Vec<u8> {
        match self {
            Node::Empty => vec![0x80],
            Node::Closed(h) => string(h),
            Node::Leaf(p, v) => list(&[string(&packed(p, true)), string(v)]),
            Node::Ext(p, c) => list(&[string(&packed(p, false)), c.named()]),
            Node::Branch(cs) => list(&cs.iter().map(Node::named).chain([vec![0x80]]).collect::<Vec<_>>()),
        }
    }

    /// How a parent names it.
    fn named(&self) -> Vec<u8> {
        let e = self.encoded();
        if e.len() < 32 || matches!(self, Node::Closed(_)) { e } else { string(&keccak(&[&e])) }
    }

    fn root(&self) -> Word {
        if let Node::Closed(h) = self { *h } else { keccak(&[&self.encoded()]) }
    }

    fn get(&self, key: &[u8]) -> Check<Option<&[u8]>> {
        match self {
            Node::Empty => Ok(None),
            Node::Closed(_) => Err(Refused::Unopened),
            Node::Leaf(p, v) => Ok((p == key).then_some(v)),
            Node::Ext(p, c) => key.strip_prefix(&p[..]).map_or(Ok(None), |k| c.get(k)),
            Node::Branch(cs) => key.split_first().map_or(Err(Refused::Node), |(n, k)| cs[usize::from(*n)].get(k)),
        }
    }

    fn put(self, key: &[u8], value: Vec<u8>) -> Check<Node> {
        let split = |p: &[u8], rest: &dyn Fn(&[u8]) -> Node, value: Vec<u8>| {
            let n = common(p, key);
            let (Some(a), Some(b)) = (p.get(n), key.get(n)) else { return Err(Refused::Node) };
            let mut kids: [Node; 16] = std::array::from_fn(|_| Node::Empty);
            kids[usize::from(*a)] = rest(&p[n + 1..]);
            kids[usize::from(*b)] = Node::Leaf(key[n + 1..].to_vec(), value);
            under(&key[..n], Node::Branch(Box::new(kids)))
        };
        match self {
            Node::Empty => Ok(Node::Leaf(key.to_vec(), value)),
            Node::Closed(_) => Err(Refused::Unopened),
            Node::Leaf(p, _) if p == key => Ok(Node::Leaf(p, value)),
            Node::Leaf(p, v) => split(&p, &|q| Node::Leaf(q.to_vec(), v.clone()), value),
            Node::Ext(p, c) => match key.strip_prefix(&p[..]) {
                Some(k) => Ok(Node::Ext(p.clone(), Box::new(c.put(k, value)?))),
                None => split(&p, &|q| if q.is_empty() { (*c).clone() } else { Node::Ext(q.to_vec(), c.clone()) }, value),
            },
            Node::Branch(mut cs) => {
                let (n, k) = key.split_first().ok_or(Refused::Node)?;
                let kid = &mut cs[usize::from(*n)];
                *kid = std::mem::replace(kid, Node::Empty).put(k, value)?;
                Ok(Node::Branch(cs))
            }
        }
    }

    fn del(self, key: &[u8]) -> Check<Node> {
        match self {
            Node::Empty => Ok(Node::Empty),
            Node::Closed(_) => Err(Refused::Unopened),
            Node::Leaf(p, v) => Ok(if p == key { Node::Empty } else { Node::Leaf(p, v) }),
            Node::Ext(p, c) => match key.strip_prefix(&p[..]) {
                Some(k) => under(&p, c.del(k)?),
                None => Ok(Node::Ext(p, c)),
            },
            Node::Branch(mut cs) => {
                let (n, k) = key.split_first().ok_or(Refused::Node)?;
                let kid = &mut cs[usize::from(*n)];
                *kid = std::mem::replace(kid, Node::Empty).del(k)?;
                let mut left = (0..16u8).filter(|i| cs[usize::from(*i)] != Node::Empty);
                match (left.next(), left.next()) {
                    (None, _) => Ok(Node::Empty),
                    (Some(i), None) => under(&[i], std::mem::replace(&mut cs[usize::from(i)], Node::Empty)),
                    _ => Ok(Node::Branch(cs)),
                }
            }
        }
    }

    /// A word of storage: a number without its leading zeros, and nothing for zero.
    fn word(&self, slot: &Word) -> Check<Word> {
        let Some(v) = self.get(&nibbles(&keccak(&[slot])))? else { return Ok([0; 32]) };
        let (x, rest) = item(v)?;
        if x.list || !rest.is_empty() || x.body.is_empty() || x.body.len() > 32 || x.body[0] == 0 {
            return Err(Refused::Node);
        }
        let mut w = [0; 32];
        w[32 - x.body.len()..].copy_from_slice(x.body);
        Ok(w)
    }

    fn store(self, slot: &Word, value: &Word) -> Check<Node> {
        let key = nibbles(&keccak(&[slot]));
        if *value == [0; 32] { self.del(&key) } else { self.put(&key, string(trimmed(value))) }
    }

    /// The bytes of the nodes on the path of `key`, from the root down, as `eth_getProof` lists them. Where a branch has at most `few` children the others are sent
    /// too: when removals leave one of them alone, it is joined to what is above it, and for that it has to be open.
    fn path(&self, key: &[u8], few: usize, out: &mut Vec<Vec<u8>>) {
        let hashed = |n: &Node, out: &mut Vec<Vec<u8>>| {
            let e = n.encoded();
            if e.len() >= 32 && !matches!(n, Node::Closed(_)) {
                out.push(e);
            }
        };
        match self {
            Node::Ext(p, c) => {
                if let Some(k) = key.strip_prefix(&p[..]) {
                    hashed(c, out);
                    c.path(k, few, out);
                }
            }
            Node::Branch(cs) => {
                let Some((n, k)) = key.split_first() else { return };
                if cs.iter().filter(|c| **c != Node::Empty).count() <= few {
                    cs.iter().enumerate().filter(|(i, _)| *i != usize::from(*n)).for_each(|(_, c)| hashed(c, out));
                }
                hashed(&cs[usize::from(*n)], out);
                cs[usize::from(*n)].path(k, few, out);
            }
            _ => {}
        }
    }

    /// Gather the union of paths in one encoding pass. Return the child's name
    /// to its parent, including inline nodes only in the parent's encoding.
    fn gather(&self, keys: Vec<&[u8]>, few: usize, root: bool, out: &mut BTreeSet<Vec<u8>>) -> Vec<u8> {
        let raw = match self {
            Node::Ext(prefix, child) if !keys.is_empty() => {
                let rest: Vec<_> = keys.into_iter().filter_map(|k| k.strip_prefix(&prefix[..])).collect();
                let name = if rest.is_empty() { child.named() } else { child.gather(rest, few, false, out) };
                list(&[string(&packed(prefix, false)), name])
            }
            Node::Branch(children) if !keys.is_empty() => {
                let mut groups: [Vec<&[u8]>; 16] = std::array::from_fn(|_| Vec::new());
                for key in keys {
                    if let Some((&digit, rest)) = key.split_first() {
                        groups[usize::from(digit)].push(rest);
                    }
                }
                let siblings = children.iter().filter(|c| **c != Node::Empty).count() <= few;
                let mut names = Vec::with_capacity(17);
                for (child, group) in children.iter().zip(groups) {
                    names.push(if siblings || !group.is_empty() {
                        child.gather(group, few, false, out)
                    } else {
                        child.named()
                    });
                }
                names.push(vec![0x80]);
                list(&names)
            }
            _ => self.encoded(),
        };
        if root {
            out.insert(raw);
            Vec::new()
        } else if raw.len() < 32 || matches!(self, Node::Closed(_)) {
            raw
        } else {
            let name = string(&keccak(&[&raw]));
            out.insert(raw);
            name
        }
    }

    fn proof(&self, key: &[u8], few: usize) -> Vec<Vec<u8>> {
        let mut out = vec![self.encoded()];
        self.path(key, few, &mut out);
        out
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        match self {
            Node::Empty => out.push(0),
            Node::Closed(h) => {
                out.push(1);
                out.extend_from_slice(h);
            }
            Node::Leaf(p, v) => {
                out.push(2);
                put_vec(out, p);
                put_vec(out, v);
            }
            Node::Ext(p, c) => {
                out.push(3);
                put_vec(out, p);
                c.write_bytes(out);
            }
            Node::Branch(cs) => {
                out.push(4);
                for c in cs.iter() {
                    c.write_bytes(out);
                }
            }
        }
    }

    fn read_bytes(b: &mut &[u8], depth: usize) -> Option<Self> {
        if depth > 64 {
            return None;
        }
        let tag = take_u8(b)?;
        match tag {
            0 => Some(Node::Empty),
            1 => Some(Node::Closed(take_arr::<32>(b)?)),
            2 => {
                let p = take_vec(b)?;
                let v = take_vec(b)?;
                Some(Node::Leaf(p, v))
            }
            3 => {
                let p = take_vec(b)?;
                let c = Node::read_bytes(b, depth + 1)?;
                Some(Node::Ext(p, Box::new(c)))
            }
            4 => {
                let mut kids = Vec::with_capacity(16);
                for _ in 0..16 {
                    kids.push(Node::read_bytes(b, depth + 1)?);
                }
                let arr: [Node; 16] = kids.try_into().ok()?;
                Some(Node::Branch(Box::new(arr)))
            }
            _ => None,
        }
    }
}

fn put_u32(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&(u32::try_from(n).expect("length fits in u32")).to_le_bytes());
}

fn put_vec(out: &mut Vec<u8>, bytes: &[u8]) {
    put_u32(out, bytes.len());
    out.extend_from_slice(bytes);
}

fn take_u8(b: &mut &[u8]) -> Option<u8> {
    let (&x, rest) = b.split_first()?;
    *b = rest;
    Some(x)
}

fn take_arr<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (head, rest) = b.split_first_chunk::<N>()?;
    *b = rest;
    Some(*head)
}

/// Whether there is one, then it.
fn option<const N: usize>(x: &Option<[u8; N]>) -> Vec<u8> {
    x.as_ref().map_or(vec![0], |x| [&[1], &x[..]].concat())
}

fn take_option<const N: usize>(b: &mut &[u8]) -> Option<Option<[u8; N]>> {
    match take_u8(b)? {
        0 => Some(None),
        1 => Some(Some(take_arr(b)?)),
        _ => None,
    }
}

fn take_u32(b: &mut &[u8]) -> Option<usize> {
    usize::try_from(u32::from_le_bytes(take_arr::<4>(b)?)).ok()
}

fn take_u64(b: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take_arr::<8>(b)?))
}

fn take_vec(b: &mut &[u8]) -> Option<Vec<u8>> {
    let n = take_u32(b)?;
    if n > b.len() {
        return None;
    }
    let (head, rest) = b.split_at(n);
    *b = rest;
    Some(head.to_vec())
}

fn profile_to_byte(p: BinZkProfile) -> u8 {
    match p {
        BinZkProfile::Everyday80 => 0,
        BinZkProfile::Standard128 => 1,
        BinZkProfile::Qrom148 => 2,
        BinZkProfile::Common128 => 3,
    }
}

fn profile_from_byte(tag: u8) -> Option<BinZkProfile> {
    match tag {
        0 => Some(BinZkProfile::Everyday80),
        1 => Some(BinZkProfile::Standard128),
        2 => Some(BinZkProfile::Qrom148),
        3 => Some(BinZkProfile::Common128),
        _ => None,
    }
}

/// An account as the state's trie has it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Held {
    nonce: Vec<u8>,
    balance: Vec<u8>,
    storage: Word,
    code: Word,
}

impl Held {
    fn read(leaf: &[u8]) -> Check<Self> {
        let xs = items(leaf)?;
        let [n, b, s, c] = &xs[..] else { return Err(Refused::Node) };
        if xs.iter().any(|x| x.list) {
            return Err(Refused::Node);
        }
        let hash = |x: &Item<'_>| <Word>::try_from(x.body).map_err(|_| Refused::Node);
        Ok(Held { nonce: n.body.to_vec(), balance: b.body.to_vec(), storage: hash(s)?, code: hash(c)? })
    }

    fn encoded(&self) -> Vec<u8> {
        list(&[string(&self.nonce), string(&self.balance), string(&self.storage), string(&self.code)])
    }
}

// --- The account's terms ---

/// Keccak-256 of WETH9's deployed bytes (Lean `Weth9.code`).
pub const WETH9_CODE: Word = [
    0xd0, 0xa0, 0x6b, 0x12, 0xac, 0x47, 0x86, 0x3b, 0x5c, 0x7b, 0xe4, 0x18, 0x5c, 0x2d, 0xea, 0xad, 0x1c, 0x61, 0x55, 0x70, 0x33, 0xf5, 0x6c, 0x7d, 0x4e, 0xa7, 0x44, 0x29,
    0xcb, 0xb2, 0x5e, 0x23,
];
/// Base's id.
pub const BASE: u64 = 8453;
/// Robinhood Chain's id.
pub const ROBINHOOD: u64 = 4663;
/// USDC's contract on Base.
pub const BASE_USDC: Address = [0x83, 0x35, 0x89, 0xfc, 0xd6, 0xed, 0xb6, 0xe0, 0x8f, 0x4c, 0x7c, 0x32, 0xd4, 0xf7, 0x1b, 0x54, 0xbd, 0xa0, 0x29, 0x13];

/// Lean `stateTag`, `moveTag`, `exitTag`.
const STATE_TAG: &[u8; 11] = b"DRGEVMAC/v1";
const MOVE_TAG: &[u8; 11] = b"DRGEVMMV/v1";
const EXIT_TAG: &[u8; 11] = b"DRGEVMXT/v1";

/// The terms of an account whose state is Ethereum's (Lean `Terms`), and what of the token is not WETH9's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    pub chain: u64,
    pub token: Address,
    /// Who has in the token's ledger what no holder has.
    pub reserve: Address,
    pub asset: Asset,
    /// Base units of the token that one unit of the asset is.
    pub unit: u64,
    pub code: Word,
    /// The storage slot of the mapping of balances.
    pub balances: Word,
    /// Whether the top bit of a balance's word is the issuer's hold on it, as in Circle's `FiatTokenV2_2`.
    pub holds: bool,
    /// The administrator of the token's proxy, for whom the proxy does not transfer.
    pub admin: Option<Address>,
    /// The [`Venue::digest`] that whoever receives shows a credential for.
    pub venue: Option<Digest>,
    /// The one admitted circuit for this account. None permits only direct transitions.
    pub circuit: Option<Digest>,
}

impl Terms {
    /// A token with WETH9's deployed bytes: the terms of Lean's theorems.
    pub fn weth9(chain: u64, token: Address, reserve: Address, asset: Asset, unit: u64) -> Self {
        Terms { chain, token, reserve, asset, unit, code: WETH9_CODE, balances: word(3), holds: false, admin: None, venue: None, circuit: None }
    }

    /// USDC as Base has it, with its proxy's administrator.
    pub fn usdc_on_base(reserve: Address, asset: Asset, admin: Address) -> Self {
        Terms {
            chain: BASE,
            token: BASE_USDC,
            reserve,
            asset,
            unit: 1,
            code: USDC_PROXY_CODE,
            balances: word(9),
            holds: true,
            admin: Some(admin),
            venue: None,
            circuit: None,
        }
    }

    /// A stock token on Robinhood Chain, which nobody receives without a credential at `venue`.
    pub fn equity(token: Address, reserve: Address, asset: Asset, unit: u64, venue: Digest) -> Self {
        Terms {
            chain: ROBINHOOD,
            token,
            reserve,
            asset,
            unit,
            code: EQUITY_CODE,
            balances: EQUITY_BALANCES,
            holds: false,
            admin: None,
            venue: Some(venue),
            circuit: None,
        }
    }

    /// What is proved of the token's code, where something is.
    pub fn law(&self) -> Option<Law> {
        Law::of(self)
    }

    /// Whether these terms are of Lean's `Terms`: WETH9's deployed bytes, balances at slot 3, no holds and no venue.
    pub fn is_verified_weth9(&self) -> bool {
        (self.code, self.balances, self.holds, self.admin, self.venue) == (WETH9_CODE, word(3), false, None, None)
    }

    /// The account's key: `SSQMOSVK1` over the terms and the rule that gives the circuit of a leg (Lean `Terms.vk`). Terms that are not WETH9's are
    /// of another rule, by name.
    pub fn vk(&self) -> Digest {
        let framed = |b: &[u8]| [&(b.len() as u64).to_le_bytes()[..], b].concat();
        let desc = [&self.chain.to_le_bytes()[..], &self.token, &self.reserve, &self.asset.to_le_bytes(), &self.unit.to_le_bytes()].concat();
        let mut rule = if self.is_verified_weth9() {
            [framed(b"Weth9BlockCircuit.batchKey/v1"), framed(&self.code)].concat()
        } else {
            let more = [&self.balances[..], &[self.holds as u8], &option(&self.admin), &option(&self.venue)].concat();
            [framed(b"solana-squared.evm-token/v2"), framed(&self.code), framed(&more)].concat()
        };
        let mut root = [0; 32];
        if let Some(pin) = self.circuit {
            rule.extend(framed(&pin));
        }
        turboshake256(&rule, 0x1F, &mut root);
        digest50(b"SSQMOSVK1", &[&desc, &root])
    }

    /// Canonical wire encoding of [`Terms`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(252);
        self.write_bytes(&mut out);
        out
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.chain.to_le_bytes());
        out.extend_from_slice(&self.token);
        out.extend_from_slice(&self.reserve);
        out.extend_from_slice(&self.asset.to_le_bytes());
        out.extend_from_slice(&self.unit.to_le_bytes());
        out.extend_from_slice(&self.code);
        out.extend_from_slice(&self.balances);
        out.push(u8::from(self.holds));
        out.extend(option(&self.admin));
        out.extend(option(&self.venue));
        out.extend(option(&self.circuit));
    }

    /// Parse canonical bytes written by [`Self::to_bytes`].
    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let t = Self::read_bytes(&mut b)?;
        b.is_empty().then_some(t)
    }

    fn read_bytes(b: &mut &[u8]) -> Option<Self> {
        let chain = take_u64(b)?;
        let token = take_arr::<20>(b)?;
        let reserve = take_arr::<20>(b)?;
        let asset = take_u64(b)?;
        let unit = take_u64(b)?;
        let code = take_arr::<32>(b)?;
        let balances = take_arr::<32>(b)?;
        let holds = match take_u8(b)? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let admin = take_option::<20>(b)?;
        let venue = take_option::<50>(b)?;
        let circuit = take_option::<50>(b)?;
        Some(Terms { chain, token, reserve, asset, unit, code, balances, holds, admin, venue, circuit })
    }

    /// The account's commitment to a state's root after `seq` batches (Lean `Terms.commit`).
    pub fn commit(&self, root: &Word, seq: u64) -> Digest {
        let mut d = [0; 50];
        turboshake256(&[&STATE_TAG[..], &self.chain.to_le_bytes(), &self.token, &seq.to_le_bytes(), root].concat(), 0x1F, &mut d);
        d
    }

    /// What whoever pays signs with its Ethereum key: the leg, with all it moves (Lean `Terms.message`).
    pub fn message(&self, st: &LegStatement, moved: i64, batch: &Word) -> Word {
        keccak(&[MOVE_TAG, &self.chain.to_le_bytes(), &self.token, &st.key, &st.tx, &st.nonce.to_le_bytes(), &moved.to_le_bytes(), batch])
    }

    /// What a holder that leaves a frozen vault signs (Lean `Terms.exitMessage`).
    pub fn exit_message(&self, frozen: &Digest, to: &Digest, value: &Word) -> Word {
        keccak(&[EXIT_TAG, &self.chain.to_le_bytes(), &self.token, frozen, to, value])
    }

    /// The scope of the credentials of those who receive: a credential has one tag in one account.
    pub fn scope(&self, key: &Key) -> Word {
        keccak(&[b"DRGEVMAC/SCOPE/v1", &self.chain.to_le_bytes(), &self.token, key])
    }

    /// The slot of `a`'s balance.
    pub fn slot(&self, a: &Address) -> Word {
        mapped(&self.balances, a)
    }

    /// A balance out of its word.
    fn free(&self, w: Word) -> Check<Word> {
        if self.holds && w[0] >> 7 == 1 { Err(Refused::Held) } else { Ok(w) }
    }
}

/// An Ethereum signature: `r`, `s` and the parity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    pub rs: [u8; 64],
    pub odd: bool,
}

impl Signature {
    /// Whose key signed `digest`, as `ecrecover` says.
    pub fn signer(&self, digest: &Word) -> Option<Address> {
        let sig = k256::ecdsa::Signature::from_slice(&self.rs).ok()?;
        let key = k256::ecdsa::VerifyingKey::recover_from_prehash(digest, &sig, k256::ecdsa::RecoveryId::new(self.odd, false)).ok()?;
        Some(address_of(&key))
    }

    pub fn to_bytes(&self) -> [u8; 65] {
        let mut out = [0u8; 65];
        out[..64].copy_from_slice(&self.rs);
        out[64] = u8::from(self.odd);
        out
    }

    pub fn from_bytes(b: &[u8; 65]) -> Option<Self> {
        let odd = match b[64] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let mut rs = [0u8; 64];
        rs.copy_from_slice(&b[..64]);
        Some(Signature { rs, odd })
    }
}

/// The address of a public key.
pub fn address_of(key: &k256::ecdsa::VerifyingKey) -> Address {
    keccak(&[&key.to_encoded_point(false).as_bytes()[1..]])[12..].try_into().expect("20 bytes")
}

// --- A batch of transfers ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer {
    pub from: Address,
    pub to: Address,
    pub amount: Word,
}

/// Words of a chunk of the posted batch (Lean `chunkLen`).
const CHUNK: usize = 84;

/// Fiat-Shamir domain context for the proofs of batches.
pub const BATCH_CONTEXT: &[u8] = b"evm-token-batch";

/// The batch as it is posted (Lean `Posted`): the numbers of holders and of transfers, the holders, and each transfer by the places of its two.
pub fn posted(transfers: &[Transfer]) -> Check<Vec<u64>> {
    if transfers.is_empty() || transfers.len() >= 1 << 31 {
        return Err(Refused::Batch);
    }

    let mut holders = Vec::<Address>::new();
    let mut positions = BTreeMap::<Address, u64>::new();

    let mut place = |a: Address| {
        *positions.entry(a).or_insert_with(|| {
            let index = holders.len() as u64;
            holders.push(a);
            index
        })
    };

    let mut moves = Vec::with_capacity(5 * transfers.len());
    for t in transfers {
        let from = place(t.from);
        let to = place(t.to);
        moves.push(from | (to << 32));
        moves.extend(t.amount.rchunks_exact(8)
            .map(|b| u64::from_be_bytes(b.try_into().expect("8 bytes"))));
    }

    let used = 1 + 3 * holders.len() + moves.len();
    let padded = used.next_multiple_of(CHUNK);
    let mut words = Vec::with_capacity(padded);
    words.push(holders.len() as u64 | ((transfers.len() as u64) << 32));

    for h in holders {
        words.extend_from_slice(&token_addr_words(&h)[..3]);
    }

    words.extend(moves);
    words.resize(padded, 0);
    Ok(words)
}

/// Decode a posted batch table (Lean `Weth9BlockCircuit.Posted`), checking header bounds,
/// canonical 20-byte holder addresses, in-bounds sender/recipient indices, and zero tail padding.
pub fn decode_posted(words: &[u64]) -> Check<Vec<Transfer>> {
    if words.is_empty() || words.len() % CHUNK != 0 {
        return Err(Refused::Batch);
    }
    let header = words[0];
    let holders_len = (header & 0xffff_ffff) as usize;
    let transfers_len = (header >> 32) as usize;
    if holders_len == 0 || transfers_len == 0 || transfers_len >= 1 << 31 {
        return Err(Refused::Batch);
    }
    let used = holders_len
        .checked_mul(3)
        .and_then(|n| n.checked_add(1))
        .and_then(|n| transfers_len.checked_mul(5).and_then(|m| n.checked_add(m)))
        .ok_or(Refused::Batch)?;
    if used > words.len() || words.len() != used.next_multiple_of(CHUNK) {
        return Err(Refused::Batch);
    }
    if words[used..].iter().any(|&w| w != 0) {
        return Err(Refused::Batch);
    }
    let mut holders = Vec::with_capacity(holders_len);
    for i in 0..holders_len {
        let l0 = words[1 + 3 * i];
        let l1 = words[2 + 3 * i];
        let l2 = words[3 + 3 * i];
        if l2 >> 32 != 0 {
            return Err(Refused::Batch);
        }
        let mut w = [0u8; 32];
        w[24..32].copy_from_slice(&l0.to_be_bytes());
        w[16..24].copy_from_slice(&l1.to_be_bytes());
        w[8..16].copy_from_slice(&l2.to_be_bytes());
        let addr: Address = w[12..32].try_into().expect("20 bytes");
        holders.push(addr);
    }
    let base_moves = 1 + 3 * holders_len;
    let mut transfers = Vec::with_capacity(transfers_len);
    for k in 0..transfers_len {
        let off = base_moves + 5 * k;
        let idx = words[off];
        let from_idx = (idx & 0xffff_ffff) as usize;
        let to_idx = (idx >> 32) as usize;
        if from_idx >= holders_len || to_idx >= holders_len {
            return Err(Refused::Batch);
        }
        let mut amount = [0u8; 32];
        for limb in 0..4 {
            amount[24 - 8 * limb..32 - 8 * limb].copy_from_slice(&words[off + 1 + limb].to_be_bytes());
        }
        transfers.push(Transfer { from: holders[from_idx], to: holders[to_idx], amount });
    }
    Ok(transfers)
}

/// The posted batch's digest (Lean `digestOf`): of the digests of its chunks.
pub fn batch_digest(words: &[u64]) -> Word {
    let of = |c: &[u64]| keccak(&[&c.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()]);
    keccak(&[words.chunks(CHUNK).map(of).collect::<Vec<Word>>().as_flattened()])
}

fn words_to_word_le(words: &[u64]) -> Word {
    let mut out = [0u8; 32];
    for (i, w) in words.iter().take(4).enumerate() {
        out[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn token_addr_words(token: &Address) -> [u64; 4] {
    let mut padded = [0u8; 32];
    padded[12..].copy_from_slice(token);
    std::array::from_fn(|i| u64::from_be_bytes(padded[24 - 8 * i..32 - 8 * i].try_into().expect("8 bytes")))
}

fn reserve_moved(terms: &Terms, transfers: &[Transfer]) -> Check<i64> {
    let (mut out, mut back) = ([0u8; 32], [0u8; 32]);
    for t in transfers {
        if t.from == terms.reserve {
            out = add(&out, &t.amount).ok_or(Refused::Port)?;
        }
        if t.to == terms.reserve {
            back = add(&back, &t.amount).ok_or(Refused::Port)?;
        }
    }
    let units = |n: Word| small(&n).filter(|n| terms.unit != 0 && n % u128::from(terms.unit) == 0).and_then(|n| i64::try_from(n / u128::from(terms.unit)).ok());
    let moved = match sub(&out, &back) {
        Some(n) => units(n),
        None => sub(&back, &out).and_then(units).map(|n| -n),
    };
    moved.ok_or(Refused::Port)
}

/// A zero-knowledge proof of a batch's circuit (Lean `Weth9BlockCircuit.batchCircuit`, `TokenBlockCircuit.batchCircuit`): the transfers take one state root
/// to the other by the token's code, and no node of either trie is sent.
#[derive(Clone, Debug)]
pub struct BatchZkProof {
    /// [`LoadedSlabCircuit::digest50`] of the circuit.
    pub circuit_digest: Digest,
    /// Seventeen public words: `[before_root(4 LE), after_root(4 LE), token_addr(4), batch_digest(4 LE), n_transfers(1)]`.
    pub pub_io: [u64; 17],
    /// Posted batch table (chunks of 84 words) whose digest equals `pub_io[12..16]`.
    pub posted: Vec<u64>,
    /// Batch sequence number prior to this step (`after` is `seq + 1`).
    pub seq: u64,
    /// Security profile verified by [`verify_slab_circuit`].
    pub profile: BinZkProfile,
    pub proof: SlabCircuitProof,
}

/// The last successful slab check in one draft. Trial, wire replay and append are
/// consecutive, so retaining just one proof bounds memory even for refused actions.
/// Cloning a draft shares immutable evidence without sharing mutable state.
#[derive(Clone, Default)]
pub struct BatchMemo {
    last: std::cell::RefCell<Option<Arc<VerifiedSlab>>>,
    #[cfg(test)]
    checks: std::cell::Cell<usize>,
}

struct VerifiedSlab {
    circuit: Arc<LoadedSlabCircuit>,
    words: [u64; 17],
    profile: BinZkProfile,
    proof: SlabCircuitProof,
}

impl BatchZkProof {
    // Domain and destination are constants here. The other arguments must
    // match exactly, including the proof read back from the wire.
    fn check_slab(&self, circuit: &Arc<LoadedSlabCircuit>, memo: Option<&BatchMemo>) -> Check<()> {
        if let Some(memo) = memo {
            if memo.last.borrow().as_ref().is_some_and(|ok| {
                Arc::ptr_eq(&ok.circuit, circuit) && ok.words == self.pub_io
                    && ok.profile == self.profile && ok.proof == self.proof
            }) {
                return Ok(());
            }
            #[cfg(test)]
            memo.checks.set(memo.checks.get() + 1);
        }
        verify_slab_circuit(
            circuit, &self.pub_io, BATCH_CONTEXT, self.profile, Destination::Offchain, &self.proof,
        ).map_err(|_| Refused::Proof)?;
        if let Some(memo) = memo {
            memo.last.replace(Some(Arc::new(VerifiedSlab {
                circuit: Arc::clone(circuit), words: self.pub_io, profile: self.profile, proof: self.proof.clone(),
            })));
        }
        Ok(())
    }

    /// Prove a batch with [`prove_slab_circuit`] under [`BATCH_CONTEXT`].
    pub fn prove(
        circuit: &LoadedSlabCircuit,
        pub_io: [u64; 17],
        witness: &[u64],
        posted: Vec<u64>,
        seq: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, String> {
        let proof = prove_slab_circuit(
            circuit,
            &pub_io,
            witness,
            BATCH_CONTEXT,
            profile,
            Destination::Offchain,
            &mut XofRng::from_seed(seed),
        )
        .map_err(|e| format!("batch prove: {e:?}"))?;
        Ok(Self {
            circuit_digest: *circuit.digest50(),
            pub_io,
            posted,
            seq,
            profile,
            proof,
        })
    }

    /// Verify the proof against `terms` and the circuits the verifier admitted: a token whose code has a [`Law`], which takes every posted transfer, the one
    /// circuit that the terms pin, with 17 public words, the token's address and the posted batch's digest among them.
    pub fn verify_run(
        &self,
        terms: &Terms,
        circuits: &BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    ) -> Check<(Word, Ran, Vec<Transfer>)> {
        self.verify_run_in(terms, circuits, None)
    }

    fn verify_run_in(
        &self,
        terms: &Terms,
        circuits: &BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
        memo: Option<&BatchMemo>,
    ) -> Check<(Word, Ran, Vec<Transfer>)> {
        let law = terms.law().ok_or(Refused::Token)?;
        if terms.circuit != Some(self.circuit_digest) {
            return Err(Refused::Proof);
        }
        let circuit = circuits.get(&self.circuit_digest).ok_or(Refused::Proof)?;
        if circuit.digest50() != &self.circuit_digest || circuit.pub_io_len() != 17 {
            return Err(Refused::Proof);
        }
        if self.pub_io[8..12] != token_addr_words(&terms.token) {
            return Err(Refused::Token);
        }
        let transfers = decode_posted(&self.posted)?;
        if transfers.len() as u64 != self.pub_io[16] {
            return Err(Refused::Batch);
        }
        if !transfers.iter().all(|t| law.takes(t)) {
            return Err(Refused::Law);
        }
        let batch = batch_digest(&self.posted);
        if batch != words_to_word_le(&self.pub_io[12..16]) {
            return Err(Refused::Batch);
        }
        self.check_slab(circuit, memo)?;
        let before_root = words_to_word_le(&self.pub_io[0..4]);
        let after_root = words_to_word_le(&self.pub_io[4..8]);
        let moved = reserve_moved(terms, &transfers)?;
        Ok((before_root, Ran { root: after_root, moved, batch }, transfers))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_bytes(&mut out);
        out
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.circuit_digest);
        for w in self.pub_io {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.push(profile_to_byte(self.profile));
        put_u32(out, self.posted.len());
        for &w in &self.posted {
            out.extend_from_slice(&w.to_le_bytes());
        }
        put_vec(out, &self.proof.to_wire_bytes());
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let zk = Self::read_bytes(&mut b)?;
        b.is_empty().then_some(zk)
    }

    fn read_bytes(b: &mut &[u8]) -> Option<Self> {
        let circuit_digest = take_arr::<50>(b)?;
        let mut pub_io = [0u64; 17];
        for slot in &mut pub_io {
            *slot = take_u64(b)?;
        }
        let seq = take_u64(b)?;
        let profile = profile_from_byte(take_u8(b)?)?;
        let n_posted = take_u32(b)?;
        if n_posted > b.len() / 8 {
            return None;
        }
        let mut posted = Vec::with_capacity(n_posted);
        for _ in 0..n_posted {
            posted.push(take_u64(b)?);
        }
        let proof_bytes = take_vec(b)?;
        let proof = SlabCircuitProof::from_wire_bytes(&proof_bytes).ok()?;
        Some(Self { circuit_digest, pub_io, posted, seq, profile, proof })
    }
}

/// Everybody who sends or receives, once.
fn parties(transfers: &[Transfer]) -> Vec<Address> {
    transfers.iter().flat_map(|t| [t.from, t.to]).collect::<BTreeSet<_>>().into_iter().collect()
}

/// Transfers from one state to another, with the nodes that show them.
#[derive(Clone, Debug)]
pub struct Step {
    /// The root before, and how many batches there were.
    pub root: Word,
    pub seq: u64,
    /// Nodes of the state's trie and of the accounts' storage, in any order.
    pub nodes: Vec<Vec<u8>>,
    pub transfers: Vec<Transfer>,
}

/// What a step does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ran {
    pub root: Word,
    /// What the reserve gave out, less what it took in, in units of the asset.
    pub moved: i64,
    pub batch: Word,
}

impl Step {
    /// An empty step placeholder used when an [`EvmProof`] settles by a [`BatchZkProof`].
    pub fn empty() -> Self {
        Self { root: [0; 32], seq: 0, nodes: Vec::new(), transfers: Vec::new() }
    }

    /// Run the transfers on the opened state, where the token's code runs them. The root after is of the whole state: what is not opened is as it was.
    pub fn run(&self, terms: &Terms) -> Check<Ran> {
        let law = terms.law().ok_or(Refused::Token)?;
        let batch = batch_digest(&posted(&self.transfers)?);
        let nodes: BTreeMap<Word, &[u8]> = self.nodes.iter().map(|n| (keccak(&[n]), &n[..])).collect();
        let state = Node::open(&self.root, &nodes)?;
        let at = nibbles(&keccak(&[&terms.token]));
        let mut token = Held::read(state.get(&at)?.ok_or(Refused::Token)?)?;
        if token.code != terms.code {
            return Err(Refused::Token);
        }
        let mut storage = Node::open(&token.storage, &nodes)?;
        law.ready(&state, &storage, &nodes, &parties(&self.transfers))?;
        if !self.transfers.iter().all(|t| law.takes(t)) {
            return Err(Refused::Law);
        }
        for t in &self.transfers {
            let (a, b) = (terms.slot(&t.from), terms.slot(&t.to));
            // The debit, then the credit on what the debit left: a transfer to oneself moves nothing.
            let left = sub(&terms.free(storage.word(&a)?)?, &t.amount).ok_or(Refused::Funds)?;
            storage = storage.store(&a, &left)?;
            let got = add(&terms.free(storage.word(&b)?)?, &t.amount).ok_or(Refused::Funds)?;
            storage = storage.store(&b, &terms.free(got)?)?;
        }
        token.storage = storage.root();
        let root = state.put(&at, token.encoded())?.root();
        let moved = reserve_moved(terms, &self.transfers)?;
        Ok(Ran { root, moved, batch })
    }

    /// The seventeen public words of Lean `Weth9BlockCircuit.batchCircuit`: the two roots, the token, the batch's digest and the number of transfers.
    pub fn public_words(&self, terms: &Terms, ran: &Ran) -> Vec<u64> {
        let bytes = |w: &Word| w.chunks(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect::<Vec<_>>();
        [bytes(&self.root), bytes(&ran.root), token_addr_words(&terms.token).to_vec(), bytes(&ran.batch), vec![self.transfers.len() as u64]].concat()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_bytes(&mut out);
        out
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.root);
        out.extend_from_slice(&self.seq.to_le_bytes());
        put_u32(out, self.nodes.len());
        for n in &self.nodes {
            put_vec(out, n);
        }
        put_u32(out, self.transfers.len());
        for t in &self.transfers {
            out.extend_from_slice(&t.from);
            out.extend_from_slice(&t.to);
            out.extend_from_slice(&t.amount);
        }
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let s = Self::read_bytes(&mut b)?;
        b.is_empty().then_some(s)
    }

    fn read_bytes(b: &mut &[u8]) -> Option<Self> {
        let root = take_arr::<32>(b)?;
        let seq = take_u64(b)?;
        let n_nodes = take_u32(b)?;
        if n_nodes > b.len() / 4 {
            return None;
        }
        let mut nodes = Vec::with_capacity(n_nodes);
        for _ in 0..n_nodes {
            nodes.push(take_vec(b)?);
        }
        let n_transfers = take_u32(b)?;
        if n_transfers > b.len() / 72 {
            return None;
        }
        let mut transfers = Vec::with_capacity(n_transfers);
        for _ in 0..n_transfers {
            let from = take_arr::<20>(b)?;
            let to = take_arr::<20>(b)?;
            let amount = take_arr::<32>(b)?;
            transfers.push(Transfer { from, to, amount });
        }
        Some(Step { root, seq, nodes, transfers })
    }
}

/// A leg's proof: the batch's circuit (`zk`), or the nodes and the transfers (`step`), with the Ethereum signatures of whoever pays and, with a venue, the
/// credentials of whoever receives.
#[derive(Clone, Debug)]
pub struct EvmProof {
    pub step: Step,
    pub zk: Option<Box<BatchZkProof>>,
    pub signatures: Vec<Signature>,
    pub admissions: Vec<(Address, Admission)>,
}

/// The venue at whose door whoever receives comes in, and what its receiver knows.
#[derive(Clone, Copy)]
pub struct Door<'a> {
    pub venue: &'a Venue,
    pub standing: Standing<'a>,
}

impl EvmProof {
    /// Construct a direct MPT-witnessed proof that the verifier runs itself.
    pub fn from_step(step: Step, signatures: Vec<Signature>, admissions: Vec<(Address, Admission)>) -> Self {
        Self { step, zk: None, signatures, admissions }
    }

    /// Construct a leg of a batch's zero-knowledge proof.
    pub fn from_zk(zk: BatchZkProof, signatures: Vec<Signature>, admissions: Vec<(Address, Admission)>) -> Self {
        Self { step: Step::empty(), zk: Some(Box::new(zk)), signatures, admissions }
    }

    /// Whether it shows what `st` states (Lean `EvmShown`), using full 50-byte commitments and an
    /// empty admitted-circuit table (sufficient for direct MPT execution).
    pub fn check(&self, terms: &Terms, st: &LegStatement, door: Option<Door<'_>>) -> Check<Ran> {
        let empty = BTreeMap::new();
        self.check_with_circuits(terms, st, door, &empty, &|d| *d)
    }

    /// Full verifier, of a batch's proof (`self.zk = Some(..)`) and of nodes (`self.zk = None`). `name` projects a 50-byte [`Terms::commit`] digest into the
    /// ledger form's commitment space (identity for `Form::Kernel`, `wide(&short(d))` for `Form::Step`).
    pub fn check_with_circuits(
        &self,
        terms: &Terms,
        st: &LegStatement,
        door: Option<Door<'_>>,
        circuits: &BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
        name: &dyn Fn(&Digest) -> Digest,
    ) -> Check<Ran> {
        self.check_in_draft(terms, st, door, circuits, name, None)
    }

    /// As in [`Self::check_with_circuits`], reusing only the pure slab check.
    /// Admission, posted data, balances and authorizations are checked on every call.
    pub fn check_in_draft(
        &self,
        terms: &Terms,
        st: &LegStatement,
        door: Option<Door<'_>>,
        circuits: &BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
        name: &dyn Fn(&Digest) -> Digest,
        memo: Option<&BatchMemo>,
    ) -> Check<Ran> {
        let (before_root, seq, ran, decoded_transfers);
        let transfers: &[Transfer] = if let Some(zk) = &self.zk {
            let (broot, r, xfers) = zk.verify_run_in(terms, circuits, memo)?;
            before_root = broot;
            seq = zk.seq;
            ran = r;
            decoded_transfers = xfers;
            &decoded_transfers
        } else {
            before_root = self.step.root;
            seq = self.step.seq;
            if name(&terms.commit(&before_root, seq)) != st.before {
                return Err(Refused::Before);
            }
            ran = self.step.run(terms)?;
            &self.step.transfers
        };
        if name(&terms.commit(&before_root, seq)) != st.before {
            return Err(Refused::Before);
        }
        if seq.checked_add(1).is_none_or(|next| name(&terms.commit(&ran.root, next)) != st.after) {
            return Err(Refused::After);
        }
        // A step ledger names lamports in every leg, and the other asset only where some of it moves.
        let moves = |d: &&Delta| d.delta != 0;
        if !st.deltas.iter().filter(moves).eq([Delta { asset: terms.asset, delta: ran.moved }].iter().filter(moves)) {
            return Err(Refused::Port);
        }
        let message = terms.message(st, ran.moved, &ran.batch);
        let signed: BTreeSet<Address> = self.signatures.iter().filter_map(|s| s.signer(&message)).collect();
        if transfers.iter().any(|t| t.from != terms.reserve && !signed.contains(&t.from)) {
            return Err(Refused::Signature);
        }
        if let Some(venue) = terms.venue {
            let door = door.filter(|d| d.venue.digest() == venue).ok_or(Refused::Credential)?;
            let scope = terms.scope(&st.key);
            let mut admissions = BTreeMap::new();
            for (address, admission) in &self.admissions {
                admissions.entry(*address).or_insert(admission);
            }
            for to in transfers.iter().map(|t| t.to).filter(|a| *a != terms.reserve).collect::<BTreeSet<_>>() {
                let a = *admissions.get(&to).ok_or(Refused::Credential)?;
                admit(door.venue, &door.standing, &scope, &receiver(&to, &st.tx), a, None).map_err(|_| Refused::Credential)?;
            }
        }
        Ok(ran)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_bytes(&mut out);
        out
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        match &self.zk {
            None => {
                out.push(0);
                self.step.write_bytes(out);
            }
            Some(zk) => {
                out.push(1);
                zk.write_bytes(out);
            }
        }
        put_u32(out, self.signatures.len());
        for s in &self.signatures {
            out.extend_from_slice(&s.to_bytes());
        }
        put_u32(out, self.admissions.len());
        for (addr, adm) in &self.admissions {
            out.extend_from_slice(addr);
            let adm_bytes = adm.to_bytes().expect("admission encodes");
            put_vec(out, &adm_bytes);
        }
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let p = Self::read_bytes(&mut b)?;
        b.is_empty().then_some(p)
    }

    fn read_bytes(b: &mut &[u8]) -> Option<Self> {
        let (step, zk) = match take_u8(b)? {
            0 => (Step::read_bytes(b)?, None),
            1 => (Step::empty(), Some(Box::new(BatchZkProof::read_bytes(b)?))),
            _ => return None,
        };
        let n_sigs = take_u32(b)?;
        if n_sigs > b.len() / 65 {
            return None;
        }
        let mut signatures = Vec::with_capacity(n_sigs);
        for _ in 0..n_sigs {
            signatures.push(Signature::from_bytes(&take_arr::<65>(b)?)?);
        }
        let n_adms = take_u32(b)?;
        if n_adms > b.len() / 24 {
            return None;
        }
        let mut admissions = Vec::with_capacity(n_adms);
        for _ in 0..n_adms {
            let addr = take_arr::<20>(b)?;
            let raw = take_vec(b)?;
            admissions.push((addr, Admission::from_bytes(&raw)?));
        }
        Some(EvmProof { step, zk, signatures, admissions })
    }
}

/// A self-contained leg evidence value for [`super::evidence::Proof::EvmAccount`], carrying the
/// account's [`Terms`] (checked against the account's registered `vk = terms.vk()`) and its
/// [`EvmProof`].
#[derive(Clone, Debug)]
pub struct EvmAccountLeg {
    pub terms: Terms,
    pub proof: EvmProof,
}

impl EvmAccountLeg {
    pub fn verify(
        &self,
        name: &dyn Fn(&Digest) -> Digest,
        st: &LegStatement,
        door: Option<Door<'_>>,
        circuits: &BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    ) -> Check<Ran> {
        self.proof.check_with_circuits(&self.terms, st, door, circuits, name)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.terms.write_bytes(&mut out);
        self.proof.write_bytes(&mut out);
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let terms = Terms::read_bytes(&mut b)?;
        let proof = EvmProof::read_bytes(&mut b)?;
        b.is_empty().then_some(Self { terms, proof })
    }
}

/// What a credential is shown for: an address, in a transaction.
pub fn receiver(to: &Address, tx: &Digest) -> Word {
    keccak(&[b"DRGEVMAC/RECEIVER/v1", to, tx])
}

/// The state as whoever serves its holders has it. All of it is made of what was posted, so anybody can.
#[derive(Clone, Debug)]
pub struct Vault {
    pub terms: Terms,
    pub seq: u64,
    state: Node,
    storage: Node,
    /// The storage of the other accounts of the token's [`Law`].
    others: BTreeMap<Address, Node>,
}

impl Vault {
    /// A state with the token's account and those its code needs, open for everybody, whose supply is the reserve's.
    pub fn new(terms: Terms, supply: Word) -> Check<Self> {
        let law = terms.law().ok_or(Refused::Token)?;
        let fill = |s: Node, words: Vec<(Word, Need)>| words.into_iter().try_fold(s, |s, (k, need)| s.store(&k, &need.first()));
        let storage = fill(Node::Empty.store(&terms.slot(&terms.reserve), &terms.free(supply)?)?, law.fixed())?;
        let account = |state: Node, a: &Address, storage: &Node, code| {
            let held = Held { nonce: vec![1], balance: vec![], storage: storage.root(), code };
            state.put(&nibbles(&keccak(&[a])), held.encoded())
        };
        let mut state = account(Node::Empty, &terms.token, &storage, terms.code)?;
        let mut others = BTreeMap::new();
        for o in law.others() {
            let s = fill(Node::Empty, o.fixed)?;
            state = account(state, &o.address, &s, o.code)?;
            others.insert(o.address, s);
        }
        Ok(Vault { terms, seq: 0, state, storage, others })
    }

    pub fn root(&self) -> Word {
        self.state.root()
    }

    pub fn commitment(&self) -> Digest {
        self.terms.commit(&self.root(), self.seq)
    }

    pub fn balance(&self, a: &Address) -> Check<Word> {
        self.terms.free(self.storage.word(&self.terms.slot(a))?)
    }

    /// The transfers with the nodes that show them.
    pub fn step(&self, transfers: Vec<Transfer>) -> Step {
        let mut nodes = BTreeSet::new();
        let others = self.terms.law().map_or(vec![], |l| l.others());
        let fixed = self.terms.law().map_or(vec![], |l| l.fixed());
        let accounts: Vec<_> = others.iter().map(|o| o.address).chain([self.terms.token]).map(|a| nibbles(&keccak(&[&a]))).collect();
        self.state.gather(accounts.iter().map(Vec::as_slice).collect(), 0, true, &mut nodes);
        let parties = parties(&transfers);
        let mut open = |storage: &Node, slots: Vec<Word>, few| {
            let keys: BTreeSet<_> = slots.iter().map(|k| nibbles(&keccak(&[k]))).collect();
            if !keys.is_empty() && *storage != Node::Empty {
                storage.gather(keys.iter().map(Vec::as_slice).collect(), few, true, &mut nodes);
            }
        };
        let balances = parties.iter().map(|a| self.terms.slot(a)).chain(fixed.iter().map(|f| f.0)).collect();
        open(&self.storage, balances, transfers.len().saturating_mul(2).saturating_add(1));
        for o in &others {
            let clear = o.clear.iter().flat_map(|b| parties.iter().map(|a| mapped(&word((*b).into()), a)));
            open(&self.others[&o.address], o.fixed.iter().map(|f| f.0).chain(clear).collect(), 0);
        }
        Step { root: self.root(), seq: self.seq, nodes: nodes.into_iter().collect(), transfers }
    }

    /// The state after transfers that were taken.
    pub fn follow(&self, transfers: &[Transfer]) -> Check<Self> {
        let (mut v, terms) = (self.clone(), &self.terms);
        let law = terms.law().ok_or(Refused::Token)?;
        if !transfers.iter().all(|t| law.takes(t)) {
            return Err(Refused::Law);
        }
        for t in transfers {
            let (a, b) = (terms.slot(&t.from), terms.slot(&t.to));
            let left = sub(&terms.free(v.storage.word(&a)?)?, &t.amount).ok_or(Refused::Funds)?;
            v.storage = v.storage.store(&a, &left)?;
            let got = add(&terms.free(v.storage.word(&b)?)?, &t.amount).ok_or(Refused::Funds)?;
            v.storage = v.storage.store(&b, &terms.free(got)?)?;
        }
        let at = nibbles(&keccak(&[&terms.token]));
        let mut token = Held::read(v.state.get(&at)?.ok_or(Refused::Token)?)?;
        token.storage = v.storage.root();
        v.state = v.state.put(&at, token.encoded())?;
        v.seq += 1;
        Ok(v)
    }

    /// What a holder shows a frozen vault, but for its signature.
    pub fn leaving(&self, holder: Address) -> Leaving {
        Leaving {
            root: self.root(),
            seq: self.seq,
            account: self.state.proof(&nibbles(&keccak(&[&self.terms.token])), 0),
            storage: self.storage.proof(&nibbles(&keccak(&[&self.terms.slot(&holder)])), 0),
            holder,
            signature: Signature { rs: [0; 64], odd: false },
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.terms.write_bytes(&mut out);
        out.extend_from_slice(&self.seq.to_le_bytes());
        self.state.write_bytes(&mut out);
        self.storage.write_bytes(&mut out);
        self.others.values().for_each(|s| s.write_bytes(&mut out));
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let terms = Terms::read_bytes(&mut b)?;
        let seq = take_u64(&mut b)?;
        let state = Node::read_bytes(&mut b, 0)?;
        let storage = Node::read_bytes(&mut b, 0)?;
        let mut others = terms.law()?.others();
        others.sort_by_key(|o| o.address);
        let others = others.iter().map(|o| Some((o.address, Node::read_bytes(&mut b, 0)?))).collect::<Option<_>>()?;
        b.is_empty().then_some(Vault { terms, seq, state, storage, others })
    }
}

// --- Out of a frozen vault ---

/// A holder's balance in the state that a frozen commitment is of (Lean `LeavingShown`).
#[derive(Clone, Debug)]
pub struct Leaving {
    pub root: Word,
    pub seq: u64,
    pub account: Vec<Vec<u8>>,
    pub storage: Vec<Vec<u8>>,
    pub holder: Address,
    pub signature: Signature,
}

/// What a vault that froze has of the account: its commitment, its port, who left and what they were paid (Lean `Left`).
#[derive(Clone, Debug)]
pub struct Frozen {
    pub terms: Terms,
    pub commitment: Digest,
    pub port: u64,
    pub left: BTreeSet<Word>,
    pub paid: u64,
}

impl Frozen {
    pub fn new(terms: Terms, commitment: Digest, port: u64) -> Self {
        Frozen { terms, commitment, port, left: BTreeSet::new(), paid: 0 }
    }

    /// Pay `to` the balance of a holder, once (Lean `takes`): the units of the asset it comes to.
    pub fn take(&mut self, to: &Digest, x: &Leaving) -> Check<u64> {
        let t = &self.terms;
        if t.commit(&x.root, x.seq) != self.commitment {
            return Err(Refused::Before);
        }
        let slot = t.slot(&x.holder);
        let value = t.free(storage_word(&x.root, &t.token, &slot, &x.account, &x.storage).map_err(|_| Refused::Node)?)?;
        if x.holder == t.reserve || x.signature.signer(&t.exit_message(&self.commitment, to, &value)) != Some(x.holder) {
            return Err(Refused::Signature);
        }
        let units = small(&value).and_then(|n| n.checked_div(t.unit.into())).and_then(|n| u64::try_from(n).ok()).ok_or(Refused::Left)?;
        let paid = self.paid.checked_add(units).filter(|p| *p <= self.port).ok_or(Refused::Left)?;
        if !self.left.insert(slot) {
            return Err(Refused::Left);
        }
        self.paid = paid;
        Ok(units)
    }
}

// --- The side of Solana ---

/// Where trjitt's transfer program finds things in the runtime's input (Lean `Weth9Solana`): the payer, its account and the recipient's.
pub mod input {
    pub const LEN: usize = 31_216;
    pub const PAYER: usize = 16;
    pub const FROM: usize = 10_352;
    pub const FROM_DATA: usize = 10_432;
    pub const TO: usize = 20_752;
    pub const TO_DATA: usize = 20_832;
    pub const AMOUNT: usize = 31_152;
}

/// Run the transfer on the serialized input and return the updated bytes or the program's error code.
/// Lean `SolanaLift.Compile.Weth.weth_run` describes the buffer on success and the nonzero return on failure.
pub fn sbpf_transfer(d: &[u8]) -> Result<Vec<u8>, u64> {
    let rd = |k: usize| u64::from_le_bytes(d[k..k + 8].try_into().expect("8 bytes"));
    if d.len() < input::LEN {
        return Err(1);
    }
    let shape = [(rd(0) == 3, 1), (d[9] != 0, 2), (rd(88) == 0, 3), (d[10_344] == 255, 4), (rd(10_424) == 64, 5), (d[20_744] == 255, 6), (rd(20_824) == 64, 7), (rd(31_144) == 32, 8)];
    if let Some((_, code)) = shape.iter().find(|(ok, _)| !ok) {
        return Err(*code);
    }
    if d[input::PAYER..input::PAYER + 32] != d[input::FROM_DATA..input::FROM_DATA + 32] {
        return Err(9);
    }
    // The program's words are little-endian.
    let at = |k: usize| -> Word { std::array::from_fn(|i| d[k + 31 - i]) };
    let amount = at(input::AMOUNT);
    let left = sub(&at(input::FROM_DATA + 32), &amount).ok_or(10u64)?;
    // The destination balance wraps modulo 2^256 (Lean `SolanaLift.Compile.Weth.weth_bpfExecute`).
    let had = at(input::TO_DATA + 32);
    let got = add(&had, &amount).unwrap_or_else(|| {
        let room = sub(&[0xff; 32], &had).expect("no more than all ones");
        sub(&sub(&amount, &room).expect("it wrapped"), &word(1)).expect("it wrapped")
    });
    let mut out = d.to_vec();
    for (k, w) in [(input::FROM_DATA + 32, left), (input::TO_DATA + 32, got)] {
        out[k..k + 32].iter_mut().zip(w.iter().rev()).for_each(|(o, b)| *o = *b);
    }
    Ok(out)
}

// --- One transaction ---

/// What the parts of a transaction agree on. Its digest is the transaction's: whoever signs that signs all of this.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The payer's address on Solana, the account with Ethereum's state and the shielded one.
    pub payer: Word,
    pub evm: Key,
    pub pool: Key,
    /// Units of the asset that the payer gives, what the notes give, and what the account has more.
    pub asset: Asset,
    pub pays: u64,
    pub out: u64,
    pub up: i64,
    /// Lamports, the payer's.
    pub fee: u64,
    /// [`batch_digest`] of the transfers.
    pub batch: Word,
    pub nonce: u64,
}

impl Order {
    pub fn salt(&self) -> Root {
        let n = [self.asset, self.pays, self.out, self.up as u64, self.fee, self.nonce].map(u64::to_le_bytes);
        short(&digest50(b"solana-squared.evm-order/v1", &[&self.payer, &self.evm, &self.pool, n.as_flattened(), &self.batch]))
    }

    /// The accounts whose transaction it is.
    pub fn keys(&self) -> [Key; 3] {
        [solana_key(&self.payer), self.evm, self.pool]
    }

    /// The transaction as the shielded account's leg opens it (`shielded_amm::Op::Pay`).
    pub fn opening(&self) -> Opening {
        Opening { exits: Vec::new(), keys: self.keys().iter().map(short).collect() }
    }

    pub fn tx(&self) -> Digest {
        wide(&tx_of(&self.salt(), &[], self.keys().iter().map(short)))
    }
}

/// The payer's word, and the run where its tokens are a program's.
#[derive(Clone, Debug)]
pub struct Payment {
    pub order: Order,
    /// On the transaction's digest.
    pub signature: [u8; 64],
    /// The runtime's input of [`sbpf_transfer`]. `None`: lamports, by the system program.
    pub run: Option<Vec<u8>>,
}

impl Payment {
    fn signed(&self, st: &SvmStatement) -> bool {
        self.order.tx() == st.tx && self.order.fee == st.fee && signed_by(&self.order.payer, &st.tx, &self.signature)
    }

    /// Lamports leave the payer's account for the ledger's legs and the fee; nothing else of it changes.
    fn lamports(&self, st: &SvmStatement) -> bool {
        let o = &self.order;
        let [(k, Some(Account::Svm { lamports: had, token: t, data: x }))] = &st.before[..] else { return false };
        let [(j, Account::Svm { lamports: has, token: u, data: y })] = &st.after[..] else { return false };
        self.run.is_none()
            && self.signed(st)
            && o.asset == NATIVE
            && *k == solana_key(&o.payer)
            && (k, t, x) == (j, u, y)
            && o.pays.checked_add(o.fee).and_then(|n| had.checked_sub(n)) == Some(*has)
    }

    /// The transfer program ran on the payer's token account and credited the account with Ethereum's state (Lean `SvmRan`).
    fn ran(&self, terms: &Terms, program: &Word, st: &SvmStatement) -> bool {
        let (o, Some(d)) = (&self.order, &self.run) else { return false };
        let Ok(after) = sbpf_transfer(d) else { return false };
        let at = |b: &[u8], k: usize| -> Word { b[k..k + 32].try_into().expect("32 bytes") };
        let account = |b: &[u8], lamports: u64| {
            let a = AccountInfoSnapshot { pubkey: at(b, input::FROM), lamports, owner: at(b, input::FROM + 32), executable: false, data: b[input::FROM_DATA..input::FROM_DATA + 64].to_vec() };
            let balance: Word = std::array::from_fn(|i| b[input::FROM_DATA + 63 - i]);
            let units = small(&balance).filter(|n| terms.unit != 0 && n % u128::from(terms.unit) == 0).and_then(|n| u64::try_from(n / u128::from(terms.unit)).ok())?;
            let Ok(Account::Svm { lamports, data, .. }) = super::evidence::step_account(&a) else { return None };
            Some(Account::Svm { lamports, token: Some((terms.asset, units)), data })
        };
        let lamports = u64::from_le_bytes(d[input::FROM + 64..input::FROM + 72].try_into().expect("8 bytes"));
        let k = solana_key(&at(d, input::FROM));
        let units = |a: &Option<Account>| if let Some(Account::Svm { token: Some((_, n)), .. }) = a { Some(*n) } else { None };
        let (before, left) = (account(d, lamports), lamports.checked_sub(o.fee).and_then(|l| account(&after, l)));
        self.signed(st)
            && o.asset == terms.asset
            && at(d, input::PAYER) == o.payer
            && at(d, input::FROM + 32) == *program
            && at(d, input::TO + 32) == *program
            && at(d, input::TO_DATA) == o.evm[..32]
            && units(&before).zip(units(&left)).is_some_and(|(a, b)| a.checked_sub(b) == Some(o.pays))
            && before.is_some_and(|a| st.before == [(k, Some(a))])
            && left.is_some_and(|a| st.after == [(k, a)])
    }
}

/// What a part of the transaction is shown by.
#[derive(Clone, Debug)]
pub enum Proof {
    Payment(Box<Payment>),
    Evm(Box<EvmProof>),
    Pool(Box<ShieldedLeg>),
}

/// A backend for ledgers with these two kinds of account beside Solana's.
pub struct Atomic<'a> {
    /// The ledger's own name, which its notes are of.
    pub instance: Root,
    pub terms: &'a [Terms],
    pub door: Option<Door<'a>>,
    /// Admitted circuits by [`LoadedSlabCircuit::digest50`].
    pub circuits: &'a BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    /// The program that has the token's accounts on Solana.
    pub program: Word,
    pub profile: BinZkProfile,
}

impl Backend<Proof> for Atomic<'_> {
    fn builtin(&self, st: &SvmStatement, p: &Proof) -> bool {
        matches!(p, Proof::Payment(p) if p.lamports(st))
    }

    fn bytecode(&self, st: &SvmStatement, p: &Proof) -> bool {
        matches!(p, Proof::Payment(p) if self.terms.iter().any(|t| p.ran(t, &self.program, st)))
    }

    fn leg(&self, vk: &Digest, st: &LegStatement, p: &Proof) -> bool {
        match p {
            Proof::Evm(p) => self.terms.iter().any(|t| t.vk() == *vk && p.check_with_circuits(t, st, self.door, self.circuits, &|d| *d).is_ok()),
            Proof::Pool(p) => p.key.digest() == *vk && p.verify(&self.instance, st, &Book::default(), self.profile).is_ok(),
            Proof::Payment(_) => false,
        }
    }

    fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &Proof) -> bool {
        false
    }

    fn floor(&self, _: &Digest, _: &Digest, _: Option<&Proof>) -> bool {
        false
    }
}

/// One transaction of the three: the payer's account after it, the account with Ethereum's state after `evm`, and the shielded one after `pool`.
/// `None` for a side that pays nothing.
pub fn compose(order: &Order, state: &State, payment: Payment, evm: (EvmProof, Digest), pool: Option<Made>) -> Option<Exec<Proof>> {
    let k = match &payment.run {
        None => solana_key(&order.payer),
        Some(d) => solana_key(d.get(input::FROM..input::FROM + 32)?.try_into().ok()?),
    };
    let mut paid = state.accounts.get(&k).ok()??.clone();
    let Account::Svm { lamports, token, data } = &mut paid else { return None };
    let run = payment.run.is_some();
    if run {
        let after = sbpf_transfer(payment.run.as_ref()?).ok()?;
        let t = token.as_mut()?;
        t.1 = t.1.checked_sub(order.pays)?;
        *lamports = lamports.checked_sub(order.fee)?;
        let owner = after[input::FROM + 32..input::FROM + 64].try_into().ok()?;
        let a = AccountInfoSnapshot { pubkey: after[input::FROM..input::FROM + 32].try_into().ok()?, lamports: *lamports, owner, executable: false, data: after[input::FROM_DATA..input::FROM_DATA + 64].to_vec() };
        let Ok(Account::Svm { data: image, .. }) = super::evidence::step_account(&a) else { return None };
        *data = image;
    } else {
        *lamports = lamports.checked_sub(order.pays.checked_add(order.fee)?)?;
    }
    let proof = Proof::Payment(Box::new(payment));
    let up = Delta { asset: order.asset, delta: order.up };
    let mut legs = vec![Leg { key: order.evm, commitment: evm.1, deltas: vec![up], proof: Proof::Evm(Box::new(evm.0)), skip: 0 }];
    if let Some(m) = pool {
        let down = Delta { asset: order.asset, delta: -i64::try_from(order.out).ok()? };
        legs.push(Leg { key: order.pool, commitment: wide(&m.after.commitment()), deltas: vec![down], proof: Proof::Pool(Box::new(m.leg)), skip: 0 });
    }
    let evidence = Some(if run { Evidence::Bytecode(proof) } else { Evidence::Builtin(proof) });
    Some(Exec { tx: order.tx(), writes: vec![(k, paid)], evidence, legs, exits: Vec::new(), fee: order.fee })
}

#[cfg(test)]
#[path = "evm_vk_account_tests.rs"]
mod tests;

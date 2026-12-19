//! Merkle Patricia tries: Keccak, the root of an ordered list (transactions, receipts,
//! withdrawals), lookups in a set of nodes keyed by their Keccak, and the derivation of the
//! node that a deletion merges into its parent.

use crate::rlp::{self, Item};
use std::collections::{BTreeMap, BTreeSet};
use tiny_keccak::{Hasher, Keccak};

pub type H256 = [u8; 32];

pub fn keccak(b: &[u8]) -> H256 {
    let mut k = Keccak::v256();
    k.update(b);
    let mut out = [0u8; 32];
    k.finalize(&mut out);
    out
}

/// Keccak of the encoding of the empty byte string: the root of the empty trie.
pub fn empty_root() -> H256 {
    keccak(&[0x80])
}

pub fn nibbles(key: &[u8]) -> Vec<u8> {
    key.iter().flat_map(|&b| [b >> 4, b & 15]).collect()
}

/// Hex-prefix encoding of a path.
fn hp(path: &[u8], leaf: bool) -> Vec<u8> {
    let flag = if leaf { 2 } else { 0 } + (path.len() % 2) as u8;
    let mut out = Vec::with_capacity(path.len() / 2 + 1);
    let mut rest = path;
    if path.len() % 2 == 1 {
        out.push(flag << 4 | path[0]);
        rest = &path[1..];
    } else {
        out.push(flag << 4);
    }
    for p in rest.chunks(2) {
        out.push(p[0] << 4 | p[1]);
    }
    out
}

/// Decode a hex-prefix path: the nibbles and whether it ends at a leaf.
pub fn unhp(b: &[u8]) -> Result<(Vec<u8>, bool), String> {
    let first = *b.first().ok_or("trie: empty path")?;
    let flag = first >> 4;
    if flag > 3 {
        return Err("trie: path flag above 3".into());
    }
    let mut path = Vec::new();
    if flag & 1 == 1 {
        path.push(first & 15);
    } else if first & 15 != 0 {
        return Err("trie: even path with a nonzero pad nibble".into());
    }
    path.extend(nibbles(&b[1..]));
    Ok((path, flag & 2 == 2))
}

/// How a node names a child: inline when its encoding is under 32 bytes, else by Keccak.
fn reference(node: Item) -> Item {
    let enc = rlp::encode(&node);
    if enc.len() < 32 {
        node
    } else {
        Item::Bytes(keccak(&enc).to_vec())
    }
}

fn build(entries: &[(Vec<u8>, Vec<u8>)], depth: usize) -> Item {
    if entries.len() == 1 {
        let (k, v) = &entries[0];
        return Item::List(vec![Item::Bytes(hp(&k[depth..], true)), Item::Bytes(v.clone())]);
    }
    // The longest prefix all keys share from `depth`.
    let first = &entries[0].0;
    let last = &entries[entries.len() - 1].0;
    let mut common = 0;
    while depth + common < first.len() && depth + common < last.len() && first[depth + common] == last[depth + common] {
        common += 1;
    }
    if common > 0 {
        let child = build(entries, depth + common);
        return Item::List(vec![Item::Bytes(hp(&first[depth..depth + common], false)), reference(child)]);
    }
    let mut children: Vec<Item> = Vec::with_capacity(17);
    let mut value = Vec::new();
    let mut i = 0;
    if entries[0].0.len() == depth {
        value = entries[0].1.clone();
        i = 1;
    }
    for nib in 0..16u8 {
        let s = i;
        while i < entries.len() && entries[i].0[depth] == nib {
            i += 1;
        }
        if s == i {
            children.push(Item::Bytes(Vec::new()));
        } else {
            children.push(reference(build(&entries[s..i], depth + 1)));
        }
    }
    children.push(Item::Bytes(value));
    Item::List(children)
}

/// The root of a trie holding `entries` (keys are byte strings; values nonempty).
pub fn root(entries: &BTreeMap<Vec<u8>, Vec<u8>>) -> H256 {
    if entries.is_empty() {
        return empty_root();
    }
    let e: Vec<(Vec<u8>, Vec<u8>)> = entries.iter().map(|(k, v)| (nibbles(k), v.clone())).collect();
    keccak(&rlp::encode(&build(&e, 0)))
}

/// The root of the trie of an ordered list: key `rlp(i)`, value item `i`.
pub fn ordered_root(values: &[Vec<u8>]) -> H256 {
    let mut m = BTreeMap::new();
    for (i, v) in values.iter().enumerate() {
        let mut k = Vec::new();
        rlp::encode_u64(&mut k, i as u64);
        m.insert(k, v.clone());
    }
    root(&m)
}

/// A set of trie nodes keyed by Keccak of their encoding.
#[derive(Default)]
pub struct Nodes {
    pub map: BTreeMap<H256, Vec<u8>>,
}

/// A lookup stopped at a node the set does not hold.
#[derive(Debug)]
pub struct Missing(pub H256);

/// One step of a lookup: the node visited, and the nibble depth at which it sits.
pub struct Step {
    pub node: Item,
    pub depth: usize,
    /// The Keccak naming the node, when it is not inline in its parent.
    pub hash: Option<H256>,
}

impl Nodes {
    pub fn insert(&mut self, enc: Vec<u8>) -> H256 {
        let h = keccak(&enc);
        self.map.insert(h, enc);
        h
    }

    fn resolve(&self, r: &Item) -> Result<Option<(Item, Option<H256>)>, String> {
        match r {
            Item::List(_) => Ok(Some((r.clone(), None))),
            Item::Bytes(b) if b.is_empty() => Ok(None),
            Item::Bytes(b) if b.len() == 32 => {
                let h: H256 = b.as_slice().try_into().unwrap();
                match self.map.get(&h) {
                    Some(enc) => Ok(Some((rlp::decode(enc)?, Some(h)))),
                    None => Err(format!("missing:{}", hex(&h))),
                }
            }
            Item::Bytes(_) => Err("trie: child reference neither empty, inline nor 32 bytes".into()),
        }
    }

    /// Look `key` up in the trie with root `root`. `Ok(None)` is a proof of absence. A node
    /// the set lacks is `Err("missing:<hash>")`. `steps` receives the nodes on the path.
    pub fn get(&self, root: &H256, key: &[u8], steps: &mut Vec<Step>) -> Result<Option<Vec<u8>>, String> {
        if *root == empty_root() {
            return Ok(None);
        }
        let path = nibbles(key);
        let mut cur = self.resolve(&Item::Bytes(root.to_vec()))?;
        let mut depth = 0;
        loop {
            let Some((node, hash)) = cur else { return Ok(None) };
            let l = node.list()?;
            steps.push(Step { node: node.clone(), depth, hash });
            match l.len() {
                17 => {
                    if depth == path.len() {
                        let v = l[16].bytes()?;
                        return Ok(if v.is_empty() { None } else { Some(v.to_vec()) });
                    }
                    cur = self.resolve(&l[path[depth] as usize])?;
                    depth += 1;
                }
                2 => {
                    let (p, leaf) = unhp(l[0].bytes()?)?;
                    let rest = &path[depth..];
                    if leaf {
                        return Ok(if rest == p.as_slice() { Some(l[1].bytes()?.to_vec()) } else { None });
                    }
                    if !rest.starts_with(&p) {
                        return Ok(None);
                    }
                    depth += p.len();
                    cur = self.resolve(&l[1])?;
                }
                _ => return Err("trie: node is neither a branch nor a two-item node".into()),
            }
        }
    }

    /// Every node reachable from `root` through nodes of the set.
    pub fn reachable(&self, root: &H256, seen: &mut BTreeSet<H256>) -> Result<(), String> {
        let mut stack = vec![*root];
        while let Some(h) = stack.pop() {
            if !seen.insert(h) {
                continue;
            }
            let Some(enc) = self.map.get(&h) else { continue };
            let mut items = vec![rlp::decode(enc)?];
            while let Some(it) = items.pop() {
                let l = it.list()?;
                let children: Vec<&Item> = match l.len() {
                    17 => l[..16].iter().collect(),
                    2 => {
                        let (_, leaf) = unhp(l[0].bytes()?)?;
                        if leaf {
                            vec![]
                        } else {
                            vec![&l[1]]
                        }
                    }
                    _ => return Err("trie: node is neither a branch nor a two-item node".into()),
                };
                for c in children {
                    match c {
                        Item::List(_) => items.push(c.clone()),
                        Item::Bytes(b) if b.len() == 32 => stack.push(b.as_slice().try_into().unwrap()),
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }
}

/// A deletion that leaves a branch with one child merges that child into the node above.
/// When the remaining child is a leaf or an extension named by hash, its content is needed
/// and no inclusion proof holds it. Given the pre-state path to the deleted key and the
/// post-state path to the same key, return the encoding of that child if it is such a case.
/// The caller checks that the result hashes to the reference in the pre-state branch.
pub fn collapsed_sibling(known: &Nodes, pre: &[Step], post: &[Step], key: &[u8]) -> Result<Option<(H256, Vec<u8>)>, String> {
    let path = nibbles(key);
    // The last branch on the pre path: the deleted leaf's parent.
    let Some(bi) = pre.iter().rposition(|s| matches!(&s.node, Item::List(l) if l.len() == 17)) else {
        return Ok(None);
    };
    let b = pre[bi].node.list()?;
    let bd = pre[bi].depth;
    if bd >= path.len() {
        return Ok(None);
    }
    let mine = path[bd] as usize;
    let others: Vec<usize> = (0..16).filter(|&i| i != mine && !matches!(&b[i], Item::Bytes(x) if x.is_empty())).collect();
    let has_value = !b[16].bytes()?.is_empty();
    if others.len() != 1 || has_value {
        return Ok(None);
    }
    let s = others[0];
    let Item::Bytes(sref) = &b[s] else { return Ok(None) };
    if sref.len() != 32 {
        return Ok(None);
    }
    let sh: H256 = sref.as_slice().try_into().unwrap();
    if known.map.contains_key(&sh) {
        return Ok(None); // the sibling was itself touched, so its proof holds it
    }
    // In the post path, the node covering depth `bd` from above: it starts at or before `bd`
    // and is a leaf or extension whose path runs through nibble `s` at `bd`.
    for st in post {
        let l = st.node.list()?;
        if l.len() == 17 && st.depth == bd {
            return Ok(None); // the branch survives (the block also put a key under it): nothing collapses
        }
        if l.len() != 2 || st.depth > bd {
            continue;
        }
        let (p, leaf) = unhp(l[0].bytes()?)?;
        let off = bd - st.depth;
        if p.len() <= off || p[off] as usize != s || path[st.depth..bd] != p[..off] {
            continue;
        }
        let rest = &p[off + 1..];
        if !leaf && rest.is_empty() {
            return Ok(None); // the sibling is a branch named by hash; nothing new is needed
        }
        let node = Item::List(vec![Item::Bytes(hp(rest, leaf)), l[1].clone()]);
        let enc = rlp::encode(&node);
        if keccak(&enc) == sh {
            return Ok(Some((sh, enc)));
        }
        return Err(format!("trie: derived sibling of a deleted key does not hash to {}", hex(&sh)));
    }
    Err("trie: post-state path holds no node merged from the deleted key's sibling".into())
}

pub fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 + 2 * b.len());
    s.push_str("0x");
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

pub fn unhex(s: &str) -> Result<Vec<u8>, String> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    let s = if s.len() % 2 == 1 { format!("0{s}") } else { s.to_string() };
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| format!("not hex: {s}")))
        .collect()
}

pub fn h256(s: &str) -> Result<H256, String> {
    let b = unhex(s)?;
    if b.len() > 32 {
        return Err(format!("wider than 32 bytes: {s}"));
    }
    let mut out = [0u8; 32];
    out[32 - b.len()..].copy_from_slice(&b);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_and_single() {
        assert_eq!(hex(&empty_root()), "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421");
        // The transactions root of a block with one legacy transaction is the hash of a leaf.
        let mut m = BTreeMap::new();
        m.insert(vec![0x80], vec![1, 2, 3]);
        let leaf = Item::List(vec![Item::Bytes(hp(&nibbles(&[0x80]), true)), Item::Bytes(vec![1, 2, 3])]);
        assert_eq!(root(&m), keccak(&rlp::encode(&leaf)));
    }
}

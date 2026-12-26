// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local Osaka execution evidence for a fill and immediate root publication.
//! The trusted input is a checkpoint selected independently of the witness.
//! This does not choose a canonical chain, attest consensus or publish a
//! Spine root. The caller must match the order and Spine to its reservation.
use super::*;
use crate::interchain::{evm_quad_node_hash as evm_quad_node, EVM_QUAD_DEPTH};
extern crate alloc;
use self::alloc::vec::Vec;

type Check<T> = Result<T, &'static str>;

/// The head image the fill adapter holds and its receipt checks read: tag,
/// Spine scope, finalized execution block, lane (chain id, vault, code
/// hash), then beacon root, finalized slot, genesis validators root and the
/// independently selected last admissible signature slot.
pub const ETH_HEAD_BYTES: usize = 132 + 32 + 8 + 32 + 8;
/// The head account: the image, then the receiver's network (current sync
/// committee root, trust window, fork slot, signing version, layout).
pub const HEAD_ACCOUNT_BYTES: usize = ETH_HEAD_BYTES + 32 + 8 + 8 + 4 + 1;
/// Anchored by the upgrade authority; no execution block yet.
pub const ETH_PENDING: &[u8; 8] = b"DRGXIN02";
/// Advanced by at least one checked light-client step.
pub const ETH_FINAL: &[u8; 8] = b"DRGXCP02";
/// A sealed sync committee: 512 affine keys and the aggregate key, named by
/// the SSZ root of their compressed forms.
pub const COMMITTEE_TAG: &[u8; 8] = b"DRGXSC01";
/// An uploaded light-client step for the adapter's head.
pub const LIGHT_TAG: &[u8; 8] = b"DRGXLU01";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Checkpoint {
    pub block_hash: Word,
    pub chain_id: u64,
    pub vault: [u8; 20],
    pub code_hash: Word,
}

impl Checkpoint {
    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() != 92 {
            return None;
        }
        Some(Self {
            block_hash: b[..32].try_into().ok()?,
            chain_id: u64::from_be_bytes(b[32..40].try_into().ok()?),
            vault: b[40..60].try_into().ok()?,
            code_hash: b[60..].try_into().ok()?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedFill {
    /// Reconstructed 852-byte candidate. The last 256 bytes come from
    /// the authenticated receipt. The caller pins the first 596 bytes.
    pub legacy: [u8; 852],
    pub fill: SolanaOpenFill,
    pub note: EvmDreggFiNote,
    pub committed_root: Word,
    pub index: u32,
    pub count: u64,
    pub frontier: Vec<u8>,
    pub checkpoint: Word,
}

impl VerifiedFill {
    /// Singleton outbox containing the exact target note position.
    pub fn record(&self) -> Option<Vec<u8>> {
        if self.count != u64::from(self.index) + 1
            || self.frontier.len() != origin::frontier_bytes(self.index)
        {
            return None;
        }
        let mut b = alloc::vec![0;104+self.frontier.len()];
        b[..8].copy_from_slice(if self.index == 0 {
            origin::FIRST_TAG
        } else {
            origin::INDEXED_TAG
        });
        b[8..40].copy_from_slice(&self.fill.claim.spine_scope);
        b[40..56].copy_from_slice(&self.note.amount.to_be_bytes());
        b[56..60].copy_from_slice(&self.index.to_be_bytes());
        b[72..104].copy_from_slice(&self.fill.leaf_hash());
        b[104..].copy_from_slice(&self.frontier);
        Some(b)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedEmpty {
    pub order: [u8; 596],
    pub intent_id: Word,
    pub timestamp: u64,
    pub checkpoint: Word,
}

fn array<const N: usize>(b: &[u8]) -> Check<[u8; N]> {
    b.try_into().map_err(|_| "bad length")
}
fn integer(b: &[u8]) -> Check<u64> {
    if b.len() > 8 || b.first() == Some(&0) {
        return Err("noncanonical integer");
    }
    Ok(b.iter().fold(0, |v, &n| (v << 8) | u64::from(n)))
}

/// Canonical bounded RLP. Decode lists only to the exact schema depth.
#[derive(Clone, Copy)]
struct Item<'a> {
    list: bool,
    body: &'a [u8],
    raw: &'a [u8],
}
impl<'a> Item<'a> {
    fn take(b: &mut &'a [u8]) -> Check<Self> {
        let tag = *b.first().ok_or("missing RLP")?;
        let list = tag >= 192;
        let (off, n) = match tag {
            0..=127 => (0, 1),
            128..=183 => (1, usize::from(tag - 128)),
            192..=247 => (1, usize::from(tag - 192)),
            _ => {
                let width = usize::from(tag - if list { 247 } else { 183 });
                if width > 2 {
                    return Err("oversized RLP");
                }
                let n = integer(b.get(1..=width).ok_or("short length")?)? as usize;
                if n < 56 {
                    return Err("long form for short RLP");
                }
                (1 + width, n)
            }
        };
        let (raw, rest) = b.split_at_checked(off + n).ok_or("short RLP")?;
        let body = &raw[off..];
        if tag == 129 && body[0] < 128 {
            return Err("noncanonical byte");
        }
        *b = rest;
        Ok(Self { list, body, raw })
    }
    fn parse(mut b: &'a [u8]) -> Check<Self> {
        let x = Self::take(&mut b)?;
        if !b.is_empty() {
            return Err("trailing RLP");
        }
        Ok(x)
    }
    fn bytes(self) -> Check<&'a [u8]> {
        if self.list {
            Err("expected RLP bytes")
        } else {
            Ok(self.body)
        }
    }
    fn items(self, max: usize) -> Check<Vec<Self>> {
        if !self.list {
            return Err("expected RLP list");
        }
        let mut b = self.body;
        // The SBF bump allocator never recycles grown vectors. Arity is
        // capped at 65, and most lists have an exact required length.
        // A short Patricia branch often contains long inline values.
        // Count the actual entries before reserving a dynamic path, so
        // the non-reclaiming SBF heap need not pay for 65 nodes per trie.
        let capacity = if max > 17 || max == 17 && self.body.first().is_some_and(|x| *x > 0x80) {
            let mut scan = b;
            let mut n = 0;
            while !scan.is_empty() {
                if n == max {
                    return Err("too many items");
                }
                Self::take(&mut scan)?;
                n += 1;
            }
            n
        } else {
            max.min(self.body.len())
        };
        let mut v = Vec::with_capacity(capacity);
        while !b.is_empty() {
            if v.len() >= max {
                return Err("too many items");
            }
            v.push(Self::take(&mut b)?);
        }
        Ok(v)
    }
    fn fields<const N: usize>(self) -> Check<[Self; N]> {
        self.items(N)?.try_into().map_err(|_| "wrong arity")
    }
}

fn nibble(path: &[u8], i: usize) -> u8 {
    if i % 2 == 0 {
        path[i / 2] >> 4
    } else {
        path[i / 2] & 15
    }
}

/// A failed path is distinct from an authenticated missing key. Inline
/// children are read from the parent. Hash references consume exactly one
/// additional proof node. The caller supplies the full encoded key, including any RLP prefix.
fn lookup<'a>(root: Word, key: &[u8], proof: &[Item<'a>]) -> Check<Option<&'a [u8]>> {
    let mut it = proof.iter();
    let mut load = |digest: &[u8]| -> Check<Item<'a>> {
        let raw = it.next().ok_or("missing trie node")?.bytes()?;
        if keccak256_hash(raw) != digest {
            return Err("trie node hash");
        }
        Item::parse(raw)
    };
    let mut node = load(&root)?;
    // Reuse one branch's worth of slots on the stack throughout the walk.
    let mut decoded = [node; 17];
    let mut at = 0;
    let end = 2 * key.len();
    let value = loop {
        // The encoding of the empty string is the whole of an empty trie, under which every key is absent. Only a root can be it:
        // a hashed child has 32 bytes or more and an inline one is a list (Lean `Trie.inspect`, `Trie.empty_absent`).
        if !node.list && node.body.is_empty() {
            break None;
        }
        if !node.list {
            return Err("expected RLP list");
        }
        let mut body = node.body;
        let mut len = 0usize;
        while !body.is_empty() {
            let dst = decoded.get_mut(len).ok_or("too many items")?;
            *dst = Item::take(&mut body)?;
            len += 1;
        }
        let next = match &decoded[..len] {
            [path, child] => {
                let p = path.bytes()?;
                let flag = p.first().ok_or("empty compact path")? >> 4;
                let offset = 2 - usize::from(flag & 1);
                if flag > 3 || (offset == 2 && p[0] & 15 != 0) {
                    return Err("compact path");
                }
                let n = 2 * p.len() - offset;
                if flag < 2 && n == 0 {
                    return Err("empty extension");
                }
                if at + n > end || (0..n).any(|i| nibble(p, i + offset) != nibble(key, at + i)) {
                    break None;
                }
                at += n;
                if flag >= 2 {
                    break if at == end {
                        Some(child.bytes()?)
                    } else {
                        None
                    };
                }
                *child
            }
            f if f.len() == 17 => {
                if at == end {
                    let v = f[16].bytes()?;
                    break (!v.is_empty()).then_some(v);
                }
                let next = f[usize::from(nibble(key, at))];
                at += 1;
                if !next.list && next.body.is_empty() {
                    break None;
                }
                next
            }
            _ => return Err("trie node arity"),
        };
        node = if next.list && next.raw.len() < 32 {
            next
        } else if !next.list && next.body.len() == 32 {
            let n = load(next.body)?;
            if n.raw.len() < 32 {
                return Err("short hashed child");
            }
            n
        } else {
            return Err("invalid child reference");
        };
    };
    if it.next().is_some() {
        return Err("unused trie node");
    }
    Ok(value)
}

/// The number of fields in a block header of the chain `id`, and whether a block may have its parent's timestamp.
/// Base and Robinhood Chain make several blocks a second, and a header of Nitro ends with its base fee
/// (Lean `Finality.RollupL2Bridge.l2Block`, `child`).
fn header_rule(id: u64) -> (usize, bool) {
    match id {
        4_663 | 46_630 => (16, true),
        8_453 | 84_532 => (21, true),
        _ => (21, false),
    }
}

fn header_fields(bytes: &[u8], count: usize) -> Check<Vec<Item<'_>>> {
    let h = Item::parse(bytes)?.items(count)?;
    if h.len() != count {
        return Err("wrong arity");
    }
    Ok(h)
}

struct Context {
    lane: SolanaFillLane,
    order: SolanaOpenOrder,
    terms: CrossChainCoReceiptTerms,
    timestamp: u64,
    receipts: Word,
    parent: Word,
    height: u64,
    storage: Word,
}

#[inline(never)]
fn context(
    pin: &Checkpoint,
    order: &[u8; 596],
    header: Item,
    account: Item,
    scope: Item,
) -> Check<Context> {
    let bytes = header.bytes()?;
    if keccak256_hash(bytes) != pin.block_hash {
        return Err("untrusted header");
    }
    let h = header_fields(bytes, header_rule(pin.chain_id).0)?;
    let timestamp = integer(h[11].bytes()?)?;
    let value = lookup(
        array(h[3].bytes()?)?,
        &keccak256_hash(&pin.vault),
        &account.items(65)?,
    )?
    .ok_or("missing vault")?;
    let [_, _, storage, code] = Item::parse(value)?.fields()?;
    if code.bytes()? != pin.code_hash {
        return Err("wrong code");
    }
    let storage = array(storage.bytes()?)?;
    let lane = SolanaFillLane {
        program: array(&order[..32])?,
        genesis: array(&order[32..64])?,
        origin_pool: array(&order[64..96])?,
        chain_id: u64::from_be_bytes(array(&order[96..104])?),
        vault: array(&order[104..124])?,
        target_pool: array(&order[124..156])?,
        spine_scope: array(&order[156..188])?,
    };
    if lane.vault != pin.vault || lane.chain_id != pin.chain_id {
        return Err("wrong chain or vault");
    }
    let terms = CrossChainCoReceiptTerms::decode(&order[220..]).ok_or("bad terms")?;
    let order = SolanaOpenOrder {
        salt: array(&order[188..220])?,
    };
    terms.validate().map_err(|_| "bad order")?;
    let scope_key = lane.scope();
    let nonce = order
        .intent_nonce(scope_key)
        .map_err(|_| "invalid order salt")?;
    scope_key
        .check_terms(&terms, nonce)
        .map_err(|_| "order mismatch")?;
    if terms.buy_asset != [0; 32] {
        return Err("expected native ETH buy asset");
    }
    let mut slot = [0; 32];
    slot[31] = 2;
    let stored =
        lookup(storage, &keccak256_hash(&slot), &scope.items(65)?)?.ok_or("missing pool scope")?;
    let v = Item::parse(stored)?.bytes()?;
    if v.len() > 32
        || v.first() == Some(&0)
        || terms.target_chain_scope[32 - v.len()..] != *v
        || terms.target_chain_scope[..32 - v.len()]
            .iter()
            .any(|&b| b != 0)
    {
        return Err("wrong pool");
    }
    Ok(Context {
        lane,
        order,
        terms,
        timestamp,
        receipts: array(h[5].bytes()?)?,
        parent: array(h[0].bytes()?)?,
        height: integer(h[8].bytes()?)?,
        storage,
    })
}

/// The trie key is RLP(transaction index), not the index's ABI word.
fn receipt_key(index: u64, buf: &mut [u8; 9]) -> &[u8] {
    if index < 128 {
        buf[0] = if index == 0 { 0x80 } else { index as u8 };
        return &buf[..1];
    }
    let start = index.leading_zeros() as usize / 8;
    buf[start] = 0x80 + (8 - start) as u8;
    buf[start + 1..].copy_from_slice(&index.to_be_bytes()[start..]);
    &buf[start..]
}

#[inline(never)]
fn logs<'a>(root: Word, index: u64, path: &[Item<'a>], count: usize) -> Check<Vec<Item<'a>>> {
    let mut encoded = [0; 9];
    let receipt = lookup(root, receipt_key(index, &mut encoded), path)?.ok_or("missing receipt")?;
    let payload = receipt.strip_prefix(&[2]).ok_or("expected type 2")?;
    let [status, _, bloom, logs] = Item::parse(payload)?.fields()?;
    if status.bytes()? != [1] || bloom.bytes()?.len() != 256 {
        return Err("unsuccessful receipt");
    }
    let result = logs.items(count)?;
    if result.len() != count {
        return Err("log count");
    }
    Ok(result)
}

fn event<'a, const N: usize>(
    log: Item<'a>,
    vault: [u8; 20],
    tag: &[u8],
) -> Check<([Word; N], &'a [u8])> {
    let [address, topics, data] = log.fields()?;
    if address.bytes()? != vault {
        return Err("wrong emitter");
    }
    let mut out = [[0; 32]; N];
    for (dest, t) in out.iter_mut().zip(topics.fields::<N>()?) {
        *dest = array(t.bytes()?)?
    }
    if out[0] != keccak256_hash(tag) {
        return Err("wrong topic");
    }
    Ok((out, data.bytes()?))
}

fn bundle(bytes: &[u8]) -> Check<Item<'_>> {
    if bytes.len() > 65535 {
        return Err("oversized evidence");
    }
    Item::parse(bytes)
}

struct Events<'a> {
    inserted: Item<'a>,
    filled: Item<'a>,
    published: Item<'a>,
    timestamp: u64,
    frontier: &'a [u8],
}

/// A previous-block fill must be in the direct parent of the pinned
/// publication block. Do not trust a second, independently supplied root.
#[inline(never)]
fn parent(ctx: &Context, header: Item) -> Check<(Word, u64)> {
    let bytes = header.bytes()?;
    if keccak256_hash(bytes) != ctx.parent {
        return Err("wrong parent header");
    }
    let (count, one_second) = header_rule(ctx.lane.chain_id);
    let fields = header_fields(bytes, count)?;
    let time = integer(fields[11].bytes()?)?;
    if time > ctx.timestamp || time == ctx.timestamp && !one_second || integer(fields[8].bytes()?)?.checked_add(1) != Some(ctx.height) {
        return Err("unordered headers");
    }
    Ok((array(fields[5].bytes()?)?, time))
}

#[inline(never)]
fn ordered<'a>(ctx: &Context, tag: &[u8], fields: &[Item<'a>]) -> Check<Events<'a>> {
    let (first, last, timestamp, frontier) = match (tag, fields) {
        // One type-2 transaction inserts, fills and publishes in order.
        // The helper has no authority. verify_receipts checks all three
        // emitters against the pinned vault, and enforces count == index+1.
        (b"DRGFEV05", [i, path, frontier]) => {
            let index = integer(i.bytes()?)?;
            let events = logs(ctx.receipts, index, &path.items(19)?, 3)?;
            return Ok(Events {
                inserted: events[0],
                filled: events[1],
                published: events[2],
                timestamp: ctx.timestamp,
                frontier: frontier.bytes()?,
            });
        }
        (b"DRGFEV01", [branch, a, b]) => (
            logs(ctx.receipts, 0, &[*branch, *a], 2)?,
            logs(ctx.receipts, 1, &[*branch, *b], 1)?,
            ctx.timestamp,
            &[][..],
        ),
        (b"DRGFEV02", [branch, a, b, path]) if !path.bytes()?.is_empty() => (
            logs(ctx.receipts, 0, &[*branch, *a], 2)?,
            logs(ctx.receipts, 1, &[*branch, *b], 1)?,
            ctx.timestamp,
            path.bytes()?,
        ),
        (b"DRGFEV03", [i, pi, j, pj, path]) | (b"DRGFEV04", [_, i, pi, j, pj, path]) => {
            let a = integer(i.bytes()?)?;
            let b = integer(j.bytes()?)?;
            let (root, stamp) = if fields.len() == 6 {
                parent(ctx, fields[0])?
            } else {
                if a >= b {
                    return Err("unordered receipts");
                }
                (ctx.receipts, ctx.timestamp)
            };
            // Nine RLP key bytes give at most 18 consumed nibbles + a leaf.
            (
                logs(root, a, &pi.items(19)?, 2)?,
                logs(ctx.receipts, b, &pj.items(19)?, 1)?,
                stamp,
                path.bytes()?,
            )
        }
        _ => return Err("wrong evidence domain"),
    };
    Ok(Events {
        inserted: first[0],
        filled: first[1],
        published: last[0],
        timestamp,
        frontier,
    })
}

/// Verify one atomic receipt, or ordered receipts within a pinned block or
/// across its direct parent. No other insertion may precede publication
/// after this note. Unrelated transactions are allowed in both blocks.
#[inline(never)]
pub fn verify(pin: &Checkpoint, bytes: &[u8]) -> Check<VerifiedFill> {
    let fields = bundle(bytes)?.items(11)?;
    let [tag, order, header, account, scope, rest @ ..] = fields.as_slice() else {
        return Err("wrong arity");
    };
    let prefix: &[u8; 596] = order
        .bytes()?
        .try_into()
        .map_err(|_| "wrong order length")?;
    let ctx = context(pin, prefix, *header, *account, *scope)?;
    let events = ordered(&ctx, tag.bytes()?, rest)?;
    verify_receipts(pin, &ctx, prefix, &events)
}

#[inline(never)]
fn verify_receipts(
    pin: &Checkpoint,
    ctx: &Context,
    prefix: &[u8; 596],
    events: &Events<'_>,
) -> Check<VerifiedFill> {
    let frontier = events.frontier;
    let ([_, idx, cm], empty) = event(events.inserted, pin.vault, b"NoteInserted(uint32,bytes32)")?;
    let index = u32::from_be_bytes(array(&idx[28..])?);
    if idx[..28] != [0; 28] || !empty.is_empty() || frontier.len() != origin::frontier_bytes(index)
    {
        return Err("bad insertion position or path length");
    }
    let (topics, data) = event::<4>(events.filled, pin.vault, EVENT)?;
    let (fill, note) = ctx
        .lane
        .candidate(&ctx.order, &ctx.terms, pin.vault, &topics, data)
        .map_err(|_| "fill mismatch")?;
    if fill.claim.fill_timestamp != events.timestamp || cm != note.commitment() {
        return Err("wrong note or time");
    }
    let ([_, count, root], stamp) = event(
        events.published,
        pin.vault,
        b"RootCommitted(uint64,bytes32,uint64)",
    )?;
    let published = u64::from(index) + 1;
    if count[..24] != [0; 24]
        || count[24..] != published.to_be_bytes()
        || stamp.len() != 32
        || stamp[..24] != [0; 24]
        || u64::from_be_bytes(array(&stamp[24..])?) != ctx.timestamp.max(1)
    {
        return Err("publication mismatch");
    }
    check_publication(cm, index, frontier, root)?;
    let mut legacy = [0; 852];
    legacy[..596].copy_from_slice(prefix);
    legacy[596..724].copy_from_slice(topics.as_flattened());
    legacy[724..].copy_from_slice(data);
    Ok(VerifiedFill {
        legacy,
        fill,
        note,
        committed_root: root,
        index,
        count: published,
        frontier: frontier.to_vec(),
        checkpoint: pin.block_hash,
    })
}

/// A strict negative requires a checkpoint past expiry under the same
/// immutable vault and a verified gap at the shared fill-key mapping.
/// A missing witness, or either ABI setting that key, cannot authorize it.
#[inline(never)]
pub fn verify_empty(pin: &Checkpoint, bytes: &[u8]) -> Check<VerifiedEmpty> {
    let [tag, order, header, account, scope, empty] = bundle(bytes)?.fields()?;
    if tag.bytes()? != b"DRGNAE01" {
        return Err("wrong evidence domain");
    }
    let order = array(order.bytes()?)?;
    let ctx = context(pin, &order, header, account, scope)?;
    if ctx.timestamp <= ctx.terms.expiry_timestamp {
        return Err("still fillable");
    }
    let mut key = [0; 64];
    key[..32].copy_from_slice(&ctx.terms.fill_key());
    key[63] = 103;
    if lookup(
        ctx.storage,
        &keccak256_hash(&keccak256_hash(&key)),
        &empty.items(65)?,
    )?
    .is_some()
    {
        return Err("filled key");
    }
    Ok(VerifiedEmpty {
        order,
        intent_id: ctx.terms.intent_id(),
        timestamp: ctx.timestamp,
        checkpoint: pin.block_hash,
    })
}

#[inline(never)]
fn check_publication(cm: Word, index: u32, frontier: &[u8], root: Word) -> Check<()> {
    let (mut current, mut zero) = (cm, [0; 32]);
    let mut left = frontier.chunks_exact(32);
    for level in 0..EVM_QUAD_DEPTH {
        let pos = ((index >> (2 * level)) & 3) as usize;
        let mut children = [zero; 4];
        for child in &mut children[..pos] {
            *child = array(left.next().ok_or("missing sibling")?)?;
        }
        children[pos] = current;
        current = evm_quad_node(&children);
        zero = evm_quad_node(&[zero; 4]);
    }
    if current != root {
        return Err("note not committed");
    }
    Ok(())
}

#[cfg(test)]
mod receipt_tests {
    use super::*;
    #[test]
    fn canonical_receipt_key_boundaries() {
        for (index, expected) in [
            (0, &[128][..]),
            (1, &[1]),
            (127, &[127]),
            (128, &[129, 128]),
            (255, &[129, 255]),
            (256, &[130, 1, 0]),
            (u64::MAX, &[136, 255, 255, 255, 255, 255, 255, 255, 255]),
        ] {
            let mut b = [0; 9];
            let key = receipt_key(index, &mut b);
            assert_eq!(key, expected);
            assert_eq!(
                integer(Item::parse(key).unwrap().bytes().unwrap()).unwrap(),
                index
            );
        }
    }
}

#[cfg(test)]
mod indexed_receipt_controls {
    use super::*;
    const V3: &[u8] = include_bytes!("../../tests/fixtures/solana-fill-evidence/v3-fill.bin");
    const V4: &[u8] = include_bytes!("../../tests/fixtures/solana-fill-evidence/v4-fill.bin");
    const HIGH: &[u8] = include_bytes!("../../tests/fixtures/solana-fill-evidence/high-fill.bin");

    fn mutate_field(original: &[u8], field: usize, byte: usize) -> Vec<u8> {
        let fields = bundle(original).unwrap().items(11).unwrap();
        let body = fields[field].body;
        let offset = body.as_ptr() as usize - original.as_ptr() as usize;
        let mut changed = original.to_vec();
        assert!(byte < body.len());
        changed[offset + byte] ^= 1;
        changed
    }

    #[test]
    fn atomic_fill_and_publication_use_one_authenticated_receipt() {
        let proof = include_bytes!("../../tests/fixtures/solana-fill-evidence/v5-fill.bin");
        let pin = Checkpoint::decode(include_bytes!(
            "../../tests/fixtures/solana-fill-evidence/v5-pin.bin"
        ))
        .unwrap();
        let v = verify(&pin, proof).unwrap();
        assert_eq!((v.index, v.count, v.note.amount), (5, 6, 100));
        let reference = Checkpoint::decode(include_bytes!(
            "../../tests/fixtures/solana-fill-evidence/v4-pin.bin"
        ))
        .unwrap();
        let delayed = verify(&reference, V4).unwrap();
        assert_eq!(v.legacy, delayed.legacy);
        assert_eq!(v.committed_root, delayed.committed_root);
        assert_eq!(v.record(), delayed.record());
        assert!(verify(&reference, proof).is_err());
        // Tag, receipt index, trie node and insertion path are all checked.
        for (field, byte) in [(0, 7), (5, 0), (6, 8), (7, 0)] {
            assert!(verify(&pin, &mutate_field(proof, field, byte)).is_err());
        }
    }

    #[test]
    fn actual_receipt_positions_are_ordered_and_pinned() {
        let p3 = Checkpoint::decode(include_bytes!(
            "../../tests/fixtures/solana-fill-evidence/v3-pin.bin"
        ))
        .unwrap();
        let p4 = Checkpoint::decode(include_bytes!(
            "../../tests/fixtures/solana-fill-evidence/v4-pin.bin"
        ))
        .unwrap();
        let hi = Checkpoint::decode(include_bytes!(
            "../../tests/fixtures/solana-fill-evidence/high-pin.bin"
        ))
        .unwrap();
        for (pin, b, i, j, position) in [
            (p3, V3, 2, 4, 0),
            (p4, V4, 2, 1, 5),
            (hi, HIGH, 128, 130, 5),
        ] {
            let path = bundle(b).unwrap().items(11).unwrap();
            let a = path.len() - 5;
            assert_eq!(integer(path[a].bytes().unwrap()).unwrap(), i);
            assert_eq!(integer(path[a + 2].bytes().unwrap()).unwrap(), j);
            let v = verify(&pin, b).unwrap();
            assert_eq!(v.index, position);
            for n in [a, a + 1, a + 2, a + 3] {
                let altered = mutate_field(b, n, path[n].body.len() - 1);
                assert!(verify(&pin, &altered).is_err());
            }
            let mut suffix = b.to_vec();
            suffix.push(0);
            assert!(verify(&pin, &suffix).is_err());
        }
        assert_eq!(
            verify(&p4, &mutate_field(V4, 5, 15)),
            Err("wrong parent header")
        );
        let mut unordered = V3.to_vec();
        let fields = bundle(V3).unwrap().items(11).unwrap();
        let off = fields[7].body.as_ptr() as usize - V3.as_ptr() as usize;
        unordered[off] = 2;
        assert_eq!(verify(&p3, &unordered), Err("unordered receipts"));
    }
}

pub mod history;
pub mod state;

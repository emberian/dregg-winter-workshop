//! The checked Ethereum head, advanced on chain by a sync-committee
//! light-client step.
//!
//! The head account holds the 212-byte image the receipt checks read
//! (`dreggference_wire::solana_fill::evidence`) and the receiver's network:
//! current sync committee root, trust window, fork slot, signing version
//! and container layout. Only the adapter's upgrade authority anchors a
//! head (op 9). Anyone may seal a committee (op 10): its account is named
//! by content, the SSZ root of the 512 keys it holds. Anyone may advance a
//! head (op 12) with an update that this program checks completely: the
//! SSZ openings, the BLS aggregate of the participating keys under the
//! head's committee (SIMD-0388 syscalls), and the slot, period, quorum and
//! fork rules of `Dreggference.Finality.Scalar`, which runs here as Lean's
//! compiled C (`dreggference-eth-decision`).
use dreggference_eth_decision::{decide, Clock, Observation};
use dreggference_sync_bls::{self as bls, G1, HINT_BYTES};
use dreggference_wire::solana_fill::evidence::{
    COMMITTEE_TAG, ETH_FINAL, ETH_HEAD_BYTES, ETH_PENDING, HEAD_ACCOUNT_BYTES, LIGHT_TAG,
};
use dreggference_wire::solana_fill::origin::STAGING_TAG;
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};

type Word = [u8; 32];
const BAD: ProgramError = ProgramError::InvalidInstructionData;
/// A step whose openings, signature or ordering do not check.
const REFUSED: ProgramError = ProgramError::Custom(1);
/// A checked step that finalizes another execution block than the caller named.
const OTHER_BLOCK: ProgramError = ProgramError::Custom(2);

/// 512 affine keys (96 bytes each, big-endian) and the compressed aggregate key.
pub const COMMITTEE_KEYS: usize = 512 * 96 + 48;
/// Staging prefix, the keys, then the sealed root.
pub const COMMITTEE_BYTES: usize = 12 + COMMITTEE_KEYS + 32;

/// The container layout of one fork: depths of the execution opening in
/// the body, of the finalized root and of a committee in the state.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Layout {
    pub execution: u64,
    pub finality: u64,
    pub current: u64,
    pub next: u64,
}

pub const FULU: Layout = Layout {
    execution: 25 * 32 + 12,
    finality: 169,
    current: 86,
    next: 87,
};
pub const GLOAS: Layout = Layout {
    execution: 2856,
    finality: 735,
    current: 2945,
    next: 2946,
};

pub fn layout(kind: u8) -> Option<Layout> {
    match kind {
        0 => Some(FULU),
        1 => Some(GLOAS),
        _ => None,
    }
}

fn depth(gindex: u64) -> usize {
    63 - gindex.leading_zeros() as usize
}

pub fn sha256(parts: &[&[u8]]) -> Word {
    let mut out = [0; 32];
    #[cfg(target_os = "solana")]
    // SAFETY: each part is a live (pointer, length) slice for this call and
    // the syscall writes exactly 32 bytes.
    unsafe {
        pinocchio::syscalls::sol_sha256(
            parts.as_ptr().cast(),
            parts.len() as u64,
            out.as_mut_ptr(),
        );
    }
    #[cfg(not(target_os = "solana"))]
    {
        use sha2::Digest;
        let mut h = sha2::Sha256::new();
        for p in parts {
            h.update(p);
        }
        out.copy_from_slice(&h.finalize());
    }
    out
}

fn pair(a: &Word, b: &Word) -> Word {
    sha256(&[a, b])
}

/// Walk an SSZ branch from `leaf` at generalized index `gindex`.
pub fn opens(mut leaf: Word, path: &[u8], mut gindex: u64, root: &Word) -> bool {
    if path.len() != 32 * depth(gindex) {
        return false;
    }
    for sibling in path.chunks_exact(32) {
        let s: &Word = sibling.try_into().unwrap();
        leaf = if gindex & 1 == 1 {
            pair(s, &leaf)
        } else {
            pair(&leaf, s)
        };
        gindex >>= 1;
    }
    &leaf == root
}

/// A beacon block header as SSZ lays it out: slot and proposer
/// (little-endian), parent, state and body roots.
pub const HEADER: usize = 112;

pub fn header_root(h: &[u8; HEADER]) -> Word {
    let mut slot = [0; 32];
    slot[..8].copy_from_slice(&h[..8]);
    let mut proposer = [0; 32];
    proposer[..8].copy_from_slice(&h[8..16]);
    let zero = [0; 32];
    let a = pair(&slot, &proposer);
    let b = pair(h[16..48].try_into().unwrap(), h[48..80].try_into().unwrap());
    let c = pair(h[80..112].try_into().unwrap(), &zero);
    let d = pair(&zero, &zero);
    pair(&pair(&a, &b), &pair(&c, &d))
}

fn slot_of(h: &[u8; HEADER]) -> u64 {
    u64::from_le_bytes(h[..8].try_into().unwrap())
}
fn state_of(h: &[u8; HEADER]) -> &Word {
    h[48..80].try_into().unwrap()
}
fn body_of(h: &[u8; HEADER]) -> &Word {
    h[80..112].try_into().unwrap()
}

/// p - 1 over 2 for BLS12-381's base field, big-endian: the largest y a
/// compressed key encodes without its sign bit.
const HALF: [u8; 48] = [
    0x0d, 0x00, 0x88, 0xf5, 0x1c, 0xbf, 0xf3, 0x4d, 0x25, 0x8d, 0xd3, 0xdb, 0x21, 0xa5, 0xd6, 0x6b,
    0xb2, 0x3b, 0xa5, 0xc2, 0x79, 0xc2, 0x89, 0x5f, 0xb3, 0x98, 0x69, 0x50, 0x7b, 0x58, 0x7b, 0x12,
    0x0f, 0x55, 0xff, 0xff, 0x58, 0xa9, 0xff, 0xff, 0xdc, 0xff, 0x7f, 0xff, 0xff, 0xff, 0xd5, 0x55,
];

/// The compressed form of an affine key: x with the compression flag and
/// the sign of y.
fn compressed(key: &G1) -> [u8; 48] {
    let mut c: [u8; 48] = key[..48].try_into().unwrap();
    c[0] |= 0x80;
    if key[48..] > HALF[..] {
        c[0] |= 0x20;
    }
    c
}

fn key_root(c: &[u8; 48]) -> Word {
    let mut hi = [0; 32];
    hi[..16].copy_from_slice(&c[32..]);
    pair(c[..32].try_into().unwrap(), &hi)
}

/// SSZ hash_tree_root of a SyncCommittee whose keys are the compressed
/// forms of these affine points.
pub fn committee_root(keys: &[u8; COMMITTEE_KEYS]) -> Word {
    // One pending node per level of the 512-leaf tree.
    let mut pending = [[0u8; 32]; 10];
    for i in 0..512usize {
        let mut node = key_root(&compressed(keys[96 * i..][..96].try_into().unwrap()));
        let mut level = 0;
        while (i >> level) & 1 == 1 {
            node = pair(&pending[level], &node);
            level += 1;
        }
        pending[level] = node;
    }
    pair(&pending[9], &key_root(keys[512 * 96..].try_into().unwrap()))
}

/// The head's network, from its extension bytes.
#[derive(Clone, Copy)]
pub struct Network {
    pub committee: Word,
    pub clock: Clock,
    pub version: [u8; 4],
    pub layout: Layout,
}

impl Network {
    pub fn read(head: &[u8]) -> Option<Self> {
        if head.len() != HEAD_ACCOUNT_BYTES {
            return None;
        }
        let x = &head[ETH_HEAD_BYTES..];
        Some(Self {
            committee: x[..32].try_into().ok()?,
            clock: Clock {
                window: u64::from_be_bytes(x[32..40].try_into().ok()?),
                fork_slot: u64::from_be_bytes(x[40..48].try_into().ok()?),
            },
            version: x[48..52].try_into().ok()?,
            layout: layout(x[52])?,
        })
    }
}

/// One update as the step encodes it, borrowed from the uploaded bytes.
struct Step<'a> {
    attested: &'a [u8; HEADER],
    attested_block: &'a Word,
    attested_path: &'a [u8],
    finalized: &'a [u8; HEADER],
    block: &'a Word,
    block_path: &'a [u8],
    finality_path: &'a [u8],
    next: Option<(&'a Word, &'a [u8])>,
    bits: &'a [u8; 64],
    signature: &'a [u8; 96],
    signature_slot: u64,
    hints: &'a [u8; HINT_BYTES],
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8], ProgramError> {
    let (head, tail) = b.split_at_checked(n).ok_or(REFUSED)?;
    *b = tail;
    Ok(head)
}
fn fixed<'a, const N: usize>(b: &mut &'a [u8]) -> Result<&'a [u8; N], ProgramError> {
    Ok(take(b, N)?.try_into().unwrap())
}

impl<'a> Step<'a> {
    fn read(b: &mut &'a [u8], l: Layout, rotate: bool) -> Result<Self, ProgramError> {
        let e = 32 * depth(l.execution);
        Ok(Self {
            attested: fixed(b)?,
            attested_block: fixed(b)?,
            attested_path: take(b, e)?,
            finalized: fixed(b)?,
            block: fixed(b)?,
            block_path: take(b, e)?,
            finality_path: take(b, 32 * depth(l.finality))?,
            next: if rotate {
                Some((fixed(b)?, take(b, 32 * depth(l.next))?))
            } else {
                None
            },
            bits: fixed(b)?,
            signature: fixed(b)?,
            signature_slot: u64::from_le_bytes(*fixed(b)?),
            hints: fixed(b)?,
        })
    }

    /// Check this step against a committee and the head's clock. Returns
    /// the finalized beacon root and slot. Every opening and the aggregate
    /// are computed first; the compiled Lean decision alone admits.
    #[allow(clippy::too_many_arguments)]
    fn check(
        &self,
        net: &Network,
        genesis: &Word,
        anchor: u64,
        observed: u64,
        previous: u64,
        stage: u8,
        keys: &[u8; COMMITTEE_KEYS],
    ) -> Result<(Word, u64), ProgramError> {
        let l = net.layout;
        let attested = header_root(self.attested);
        let finalized = header_root(self.finalized);
        let attested_open = opens(*self.attested_block, self.attested_path, l.execution, body_of(self.attested));
        let finalized_open = opens(*self.block, self.block_path, l.execution, body_of(self.finalized))
            && opens(finalized, self.finality_path, l.finality, state_of(self.attested));
        let shape = match self.next {
            Some((root, path)) => opens(*root, path, l.next, state_of(self.attested)),
            None => stage != 1,
        };
        let mut participants = 0u64;
        let signed = attested_open && {
            let mut version = [0; 32];
            version[..4].copy_from_slice(&net.version);
            let fork = pair(&version, genesis);
            let mut domain = [0; 32];
            domain[0] = 7;
            domain[4..].copy_from_slice(&fork[..28]);
            let message = pair(&attested, &domain);
            let chosen = (0..512)
                .filter(|i| self.bits[i / 8] & (1 << (i % 8)) != 0)
                .map(|i| -> &G1 { keys[96 * i..][..96].try_into().unwrap() });
            participants = chosen.clone().count() as u64;
            bls::aggregate(chosen)
                .is_some_and(|agg| bls::verify(&agg, &message, self.hints, self.signature))
        };
        let code = decide(
            net.clock,
            anchor,
            observed,
            Observation {
                previous,
                stage,
                signature: self.signature_slot,
                attested: slot_of(self.attested),
                finalized: slot_of(self.finalized),
                participants,
            },
            [true, finalized_open, attested_open, signed, shape],
        );
        if code != 0 {
            return Err(REFUSED);
        }
        Ok((finalized, slot_of(self.finalized)))
    }
}

/// Keys of a sealed committee account, if its root is `root`.
fn sealed<'a>(account: &'a [u8], root: &Word) -> Result<&'a [u8; COMMITTEE_KEYS], ProgramError> {
    if account.len() != COMMITTEE_BYTES
        || &account[..8] != COMMITTEE_TAG
        || &account[COMMITTEE_BYTES - 32..] != root
    {
        return Err(REFUSED);
    }
    Ok(account[12..12 + COMMITTEE_KEYS].try_into().unwrap())
}

/// Op 12: advance a head by one update (same period) or a handoff and an
/// update the next committee signed (next period). `expected` is the
/// execution block the caller wants finalized.
pub fn advance(
    head: &mut AccountView,
    committees: &[AccountView],
    upload: &[u8],
    expected: &[u8],
) -> ProgramResult {
    let mut h = head.try_borrow_mut()?;
    if h.len() != HEAD_ACCOUNT_BYTES || (&h[..8] != ETH_PENDING && &h[..8] != ETH_FINAL) {
        return Err(ProgramError::InvalidAccountData);
    }
    let net = Network::read(&h).ok_or(ProgramError::InvalidAccountData)?;
    let anchor = u64::from_be_bytes(h[164..172].try_into().unwrap());
    let observed = u64::from_be_bytes(h[204..212].try_into().unwrap());
    let genesis: Word = h[172..204].try_into().unwrap();
    let mut b = upload;
    if take(&mut b, 8)? != LIGHT_TAG {
        return Err(REFUSED);
    }
    let rotate = match take(&mut b, 1)? {
        [0] => false,
        [1] => true,
        _ => return Err(REFUSED),
    };
    let first = Step::read(&mut b, net.layout, rotate)?;
    let second = if rotate {
        Some(Step::read(&mut b, net.layout, false)?)
    } else {
        None
    };
    if !b.is_empty() || committees.len() != 1 + usize::from(rotate) {
        return Err(REFUSED);
    }
    let current = committees[0].try_borrow()?;
    let keys = sealed(&current, &net.committee)?;
    let (mut beacon, mut slot) = first.check(
        &net,
        &genesis,
        anchor,
        observed,
        anchor,
        u8::from(rotate),
        keys,
    )?;
    let mut block = first.block;
    let mut committee = net.committee;
    if let Some(second) = &second {
        let (root, _) = first.next.ok_or(REFUSED)?;
        let next = committees[1].try_borrow()?;
        let keys = sealed(&next, root)?;
        (beacon, slot) = second.check(&net, &genesis, anchor, observed, slot, 2, keys)?;
        block = second.block;
        committee = *root;
    }
    // A caller's attested header is never the head, even when signed.
    if expected != block {
        return Err(OTHER_BLOCK);
    }
    h[..8].copy_from_slice(ETH_FINAL);
    h[40..72].copy_from_slice(block);
    h[132..164].copy_from_slice(&beacon);
    h[164..172].copy_from_slice(&slot.to_be_bytes());
    h[ETH_HEAD_BYTES..ETH_HEAD_BYTES + 32].copy_from_slice(&committee);
    Ok(())
}

/// Op 10: seal a staged committee upload under the root of its keys.
pub fn seal(account: &mut AccountView) -> ProgramResult {
    if !account.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let mut b = account.try_borrow_mut()?;
    if b.len() != COMMITTEE_BYTES
        || &b[..8] != STAGING_TAG
        || b[8..12] != (COMMITTEE_KEYS as u32).to_le_bytes()
    {
        return Err(BAD);
    }
    let root = committee_root(b[12..12 + COMMITTEE_KEYS].try_into().unwrap());
    b[..8].copy_from_slice(COMMITTEE_TAG);
    b[COMMITTEE_BYTES - 32..].copy_from_slice(&root);
    Ok(())
}

const LOADER: Address = Address::new_from_array([
    2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22,
    193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
]);

/// The upgrade authority recorded for this program, from its program and
/// program-data accounts under the upgradeable loader.
fn upgrade_authority(
    program: &Address,
    account: &AccountView,
    data: &AccountView,
) -> Result<Address, ProgramError> {
    let pointer = account.try_borrow()?;
    let state = data.try_borrow()?;
    if account.address() != program
        || !account.owned_by(&LOADER)
        || pointer.len() != 36
        || pointer[..4] != 2u32.to_le_bytes()
        || &pointer[4..] != data.address().as_ref()
        || !data.owned_by(&LOADER)
        || state.len() < 45
        || state[..4] != 3u32.to_le_bytes()
        || state[12] != 1
    {
        return Err(ProgramError::IncorrectAuthority);
    }
    Ok(Address::new_from_array(state[13..45].try_into().unwrap()))
}

/// Op 9: the upgrade authority anchors (or re-anchors) a head at a
/// finalized beacon header it trusts. The header's state opens the
/// committee root the head starts with.
///
/// Data: lane (Spine 32, chain id 8 BE, vault 20, code hash 32), the
/// anchor header (112), the committee root (32) and its branch, the
/// genesis validators root (32), the observation slot, trust window and
/// fork slot (8 each, BE), the signing version (4) and the layout (1).
pub fn anchor(
    program: &Address,
    accounts: &mut [AccountView],
    mut data: &[u8],
) -> ProgramResult {
    let [authority, head, account, programdata] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if &upgrade_authority(program, account, programdata)? != authority.address() {
        return Err(ProgramError::IncorrectAuthority);
    }
    if !head.owned_by(program) || !head.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    let b = &mut data;
    let lane = take(b, 92)?;
    let header: &[u8; HEADER] = fixed(b)?;
    let committee: &Word = fixed(b)?;
    let tail = b.len().checked_sub(32 + 24 + 5).ok_or(BAD)?;
    let path = take(b, tail)?;
    let genesis = take(b, 32)?;
    let clock = take(b, 24)?;
    let version = take(b, 4)?;
    let kind = take(b, 1)?[0];
    let l = layout(kind).ok_or(BAD)?;
    if !opens(*committee, path, l.current, state_of(header)) {
        return Err(REFUSED);
    }
    let mut h = head.try_borrow_mut()?;
    if h.len() != HEAD_ACCOUNT_BYTES {
        return Err(ProgramError::InvalidAccountData);
    }
    h[..8].copy_from_slice(ETH_PENDING);
    h[8..40].copy_from_slice(&lane[..32]);
    h[40..72].fill(0);
    h[72..132].copy_from_slice(&lane[32..]);
    h[132..164].copy_from_slice(&header_root(header));
    h[164..172].copy_from_slice(&slot_of(header).to_be_bytes());
    h[172..204].copy_from_slice(genesis);
    h[204..212].copy_from_slice(&clock[..8]);
    let x = &mut h[ETH_HEAD_BYTES..];
    x[..32].copy_from_slice(committee);
    x[32..48].copy_from_slice(&clock[8..]);
    x[48..52].copy_from_slice(version);
    x[52] = kind;
    Ok(())
}

/// The update bytes from read-only staged pages, in account order.
pub fn assemble(pages: &[AccountView]) -> Result<alloc::vec::Vec<u8>, ProgramError> {
    let mut out = alloc::vec::Vec::new();
    for page in pages {
        let data = page.try_borrow()?;
        if page.is_writable() {
            return Err(ProgramError::InvalidAccountData);
        }
        let (prefix, part) = data.split_first_chunk::<12>().ok_or(BAD)?;
        if &prefix[..8] != STAGING_TAG
            || part.is_empty()
            || prefix[8..] != (part.len() as u32).to_le_bytes()
            || out.len() + part.len() > 65_535
        {
            return Err(ProgramError::InvalidAccountData);
        }
        out.extend_from_slice(part);
    }
    Ok(out)
}

extern crate alloc;

//! The few Solana wire formats this tool decodes, by hand.
//!
//! * Transactions, all three versions, as Agave's `solana-transaction` 4.3 `VersionedTransaction`
//!   reads them (`src/versioned/mod.rs`, `SchemaRead::read`): a first byte with the top bit clear
//!   is the compact-u16 signature count of a legacy or v0 transaction (signatures, then the
//!   message); `0x81` begins a v1 message (SIMD-0385), whose `num_required_signatures`
//!   signatures follow it. The signed bytes are the message exactly as serialized, version
//!   prefix included.
//! * Legacy and v0 messages (`solana-message` 4.6, `src/legacy.rs`, `src/versions/v0/mod.rs`):
//!   header (3 × u8), compact-u16 count of 32-byte keys, recent blockhash, compact-u16 count
//!   of instructions (program index u8, compact-u16 + account indices, compact-u16 + data), and
//!   for v0 a compact-u16 count of lookups (table key, compact-u16 + writable indices,
//!   compact-u16 + readonly indices).
//! * v1 messages (`src/versions/v1/message.rs`): header, config mask (u32 LE), lifetime
//!   blockhash, instruction count (u8), address count (u8), addresses, one 4-byte word per set
//!   mask bit (the priority fee takes bits 0–1, two words), instruction headers (program index
//!   u8, account count u8, data length u16 LE), then per instruction its account indices and data.
//! * Compact-u16 (`solana-short-vec`) and the LEB128 varint of vote lockout offsets
//!   (`solana-serde-varint`): seven bits per byte, low group first, top bit set on all but the last.
//! * Vote program instructions (`solana-vote-interface` 7.4, `src/instruction.rs`,
//!   `src/state/mod.rs`): bincode, a u32 LE variant tag, then for the compact forms
//!   `root: u64 (u64::MAX for none) ‖ short_vec<(varint offset, u8 confirmation count)> ‖
//!   hash[32] ‖ Option<i64> timestamp (one tag byte)` and, for TowerSync, `‖ block_id[32]`;
//!   the switch variants append the 32-byte switch-proof hash. Lockout slots are the running
//!   sum of the offsets starting from the root (from 0 when there is none).
//! * SPL Token accounts (`spl-token-interface` 3.0, `src/state.rs`, `impl Pack for Account`):
//!   165 bytes, mint[0..32] owner[32..64] amount u64 LE [64..72] delegate COption[72..108]
//!   state[108] is_native COption<u64>[109..121] delegated_amount[121..129]
//!   close_authority COption[129..165]; `Transfer` is instruction tag 3 with a u64 LE amount
//!   and the accounts source, destination, owner (a multisignature owner adds its signers).

use std::ops::Range;

pub type Key<'a> = &'a [u8; 32];

pub struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(b: &'a [u8]) -> Self {
        Reader { b, at: 0 }
    }
    pub fn at(&self) -> usize {
        self.at
    }
    pub fn rest(&self) -> usize {
        self.b.len() - self.at
    }
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.b.len());
        let end = end.ok_or_else(|| format!("{n} bytes wanted at offset {} of {}", self.at, self.b.len()))?;
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }
    pub fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    pub fn u16le(&mut self) -> Result<u16, String> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }
    pub fn u32le(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub fn u64le(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn key(&mut self) -> Result<Key<'a>, String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    /// Compact-u16: at most three bytes, the third holding the top two bits.
    pub fn compact_u16(&mut self) -> Result<usize, String> {
        let mut v = 0usize;
        for i in 0..3 {
            let b = self.u8()?;
            v |= usize::from(b & 0x7f) << (7 * i);
            if b & 0x80 == 0 {
                return if v <= 0xffff { Ok(v) } else { Err("compact-u16 above 65535".into()) };
            }
        }
        Err("compact-u16 longer than three bytes".into())
    }
    /// LEB128 u64, as `solana-serde-varint` writes it.
    pub fn varint_u64(&mut self) -> Result<u64, String> {
        let mut v = 0u64;
        for shift in (0..64).step_by(7) {
            let b = self.u8()?;
            v |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err("varint longer than ten bytes".into())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Version {
    Legacy,
    V0,
    V1,
}

impl Version {
    pub fn name(self) -> &'static str {
        match self {
            Version::Legacy => "legacy",
            Version::V0 => "0",
            Version::V1 => "1",
        }
    }
}

pub struct Instruction<'a> {
    pub program: u8,
    pub accounts: &'a [u8],
    pub data: &'a [u8],
}

pub struct Lookup<'a> {
    pub table: Key<'a>,
    pub writable: &'a [u8],
    pub readonly: &'a [u8],
}

/// A transaction as it appears on the wire, borrowing the raw bytes.
pub struct Tx<'a> {
    pub version: Version,
    pub signatures: Vec<&'a [u8; 64]>,
    /// The signed message bytes, as a range of the raw transaction.
    pub message: Range<usize>,
    /// num_required_signatures, num_readonly_signed, num_readonly_unsigned.
    pub header: [u8; 3],
    pub keys: Vec<Key<'a>>,
    pub blockhash: Key<'a>,
    pub instructions: Vec<Instruction<'a>>,
    pub lookups: Vec<Lookup<'a>>,
}

pub fn parse_tx(raw: &[u8]) -> Result<Tx<'_>, String> {
    let first = *raw.first().ok_or("empty transaction")?;
    if first & 0x80 == 0 {
        let mut r = Reader::new(raw);
        let n = r.compact_u16()?;
        let mut signatures = Vec::with_capacity(n);
        for _ in 0..n {
            signatures.push(r.take(64)?.try_into().unwrap());
        }
        let start = r.at();
        let mut tx = legacy_or_v0(&mut r, signatures)?;
        if r.rest() != 0 {
            return Err(format!("{} trailing bytes after the message", r.rest()));
        }
        tx.message = start..raw.len();
        Ok(tx)
    } else if first == 0x81 {
        let mut r = Reader::new(raw);
        let mut tx = v1(&mut r)?;
        let end = r.at();
        for _ in 0..tx.header[0] {
            tx.signatures.push(r.take(64)?.try_into().unwrap());
        }
        if r.rest() != 0 {
            return Err(format!("{} trailing bytes after the signatures", r.rest()));
        }
        tx.message = 0..end;
        Ok(tx)
    } else {
        Err(format!("unknown transaction discriminator {first:#04x}"))
    }
}

fn legacy_or_v0<'a>(r: &mut Reader<'a>, signatures: Vec<&'a [u8; 64]>) -> Result<Tx<'a>, String> {
    let mut version = Version::Legacy;
    let mut h0 = r.u8()?;
    if h0 & 0x80 != 0 {
        if h0 & 0x7f != 0 {
            return Err(format!("message version {} inside a signatures-first transaction", h0 & 0x7f));
        }
        version = Version::V0;
        h0 = r.u8()?;
    }
    let header = [h0, r.u8()?, r.u8()?];
    let nkeys = r.compact_u16()?;
    let mut keys = Vec::with_capacity(nkeys);
    for _ in 0..nkeys {
        keys.push(r.key()?);
    }
    let blockhash = r.key()?;
    let nix = r.compact_u16()?;
    let mut instructions = Vec::with_capacity(nix);
    for _ in 0..nix {
        let program = r.u8()?;
        let na = r.compact_u16()?;
        let accounts = r.take(na)?;
        let nd = r.compact_u16()?;
        let data = r.take(nd)?;
        instructions.push(Instruction { program, accounts, data });
    }
    let mut lookups = Vec::new();
    if version == Version::V0 {
        let nl = r.compact_u16()?;
        for _ in 0..nl {
            let table = r.key()?;
            let nw = r.compact_u16()?;
            let writable = r.take(nw)?;
            let nr = r.compact_u16()?;
            let readonly = r.take(nr)?;
            lookups.push(Lookup { table, writable, readonly });
        }
    }
    Ok(Tx { version, signatures, message: 0..0, header, keys, blockhash, instructions, lookups })
}

fn v1<'a>(r: &mut Reader<'a>) -> Result<Tx<'a>, String> {
    r.u8()?; // 0x81
    let header = [r.u8()?, r.u8()?, r.u8()?];
    let mask = r.u32le()?;
    let blockhash = r.key()?;
    let nix = usize::from(r.u8()?);
    let nkeys = usize::from(r.u8()?);
    let mut keys = Vec::with_capacity(nkeys);
    for _ in 0..nkeys {
        keys.push(r.key()?);
    }
    r.take(4 * mask.count_ones() as usize)?;
    let mut heads = Vec::with_capacity(nix);
    for _ in 0..nix {
        heads.push((r.u8()?, usize::from(r.u8()?), usize::from(r.u16le()?)));
    }
    let mut instructions = Vec::with_capacity(nix);
    for (program, na, nd) in heads {
        let accounts = r.take(na)?;
        let data = r.take(nd)?;
        instructions.push(Instruction { program, accounts, data });
    }
    Ok(Tx {
        version: Version::V1,
        signatures: Vec::new(),
        message: 0..0,
        header,
        keys,
        blockhash,
        instructions,
        lookups: Vec::new(),
    })
}

/// Agave's reserved account keys (`agave-reserved-account-keys` 4.3, `RESERVED_ACCOUNTS`, all
/// active): a transaction may list them as writable, but they are loaded read-only.
pub const RESERVED: [&str; 31] = [
    "AddressLookupTab1e1111111111111111111111111",
    "BPFLoader2111111111111111111111111111111111",
    "BPFLoader1111111111111111111111111111111111",
    "BPFLoaderUpgradeab1e11111111111111111111111",
    "ComputeBudget111111111111111111111111111111",
    "Config1111111111111111111111111111111111111",
    "Ed25519SigVerify111111111111111111111111111",
    "Feature111111111111111111111111111111111111",
    "LoaderV411111111111111111111111111111111111",
    "KeccakSecp256k11111111111111111111111111111",
    "Secp256r1SigVerify1111111111111111111111111",
    "StakeConfig11111111111111111111111111111111",
    "Stake11111111111111111111111111111111111111",
    "11111111111111111111111111111111",
    "Vote111111111111111111111111111111111111111",
    "ZkE1Gama1Proof11111111111111111111111111111",
    "ZkTokenProof1111111111111111111111111111111",
    "SysvarC1ock11111111111111111111111111111111",
    "SysvarEpochRewards1111111111111111111111111",
    "SysvarEpochSchedu1e111111111111111111111111",
    "SysvarFees111111111111111111111111111111111",
    "Sysvar1nstructions1111111111111111111111111",
    "SysvarLastRestartS1ot1111111111111111111111",
    "SysvarRecentB1ockHashes11111111111111111111",
    "SysvarRent111111111111111111111111111111111",
    "SysvarRewards111111111111111111111111111111",
    "SysvarS1otHashes111111111111111111111111111",
    "SysvarS1otHistory11111111111111111111111111",
    "SysvarStakeHistory1111111111111111111111111",
    "NativeLoader1111111111111111111111111111111",
    "Sysvar1111111111111111111111111111111111111",
];
pub const VOTE_PROGRAM: &str = "Vote111111111111111111111111111111111111111";
pub const TOKEN_PROGRAM: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const UPGRADEABLE_LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";

pub fn b58(b: &[u8]) -> String {
    bs58::encode(b).into_string()
}

/// One account of a transaction in Agave's order: static keys, then the writable and then the
/// read-only addresses its lookups loaded.
pub struct AccountUse {
    pub address: String,
    pub signer: bool,
    /// Writable by the message header (`is_writable_index`), or a writable lookup.
    pub requested_writable: bool,
    /// Loaded writable: requested, not a reserved key, and not demoted as an invoked program
    /// (`solana-message` 4.6, `v0/loaded.rs`, `is_writable_internal` / `demote_program_id`).
    pub writable: bool,
    pub source: &'static str,
}

/// The accounts of `tx`, given the addresses its lookups loaded (from the block's metadata,
/// `meta.loadedAddresses`: the tables themselves are other accounts).
pub fn account_uses(tx: &Tx, loaded_writable: &[String], loaded_readonly: &[String]) -> Vec<AccountUse> {
    let [nsig, ro_signed, ro_unsigned] = tx.header.map(usize::from);
    let n = tx.keys.len();
    let addresses: Vec<String> = tx.keys.iter().map(|k| b58(&k[..])).collect();
    let upgradeable_present = addresses.iter().any(|a| a == UPGRADEABLE_LOADER);
    let invoked = |i: usize| tx.instructions.iter().any(|ix| usize::from(ix.program) == i);
    let mut out = Vec::with_capacity(n + loaded_writable.len() + loaded_readonly.len());
    for (i, address) in addresses.into_iter().enumerate() {
        let requested = if i < nsig { i < nsig.saturating_sub(ro_signed) } else { i - nsig < (n - nsig).saturating_sub(ro_unsigned) };
        let demoted = RESERVED.contains(&address.as_str()) || (invoked(i) && !upgradeable_present);
        out.push(AccountUse { signer: i < nsig, requested_writable: requested, writable: requested && !demoted, address, source: "static" });
    }
    for a in loaded_writable {
        let demoted = RESERVED.contains(&a.as_str());
        out.push(AccountUse { address: a.clone(), signer: false, requested_writable: true, writable: !demoted, source: "lookup-writable" });
    }
    for a in loaded_readonly {
        out.push(AccountUse { address: a.clone(), signer: false, requested_writable: false, writable: false, source: "lookup-readonly" });
    }
    out
}

pub struct Lockout {
    pub slot: u64,
    pub confirmations: u8,
}

/// A tower vote: the state a validator's tower is in after voting, sent to the Vote program.
pub struct TowerVote {
    pub variant: &'static str,
    pub root: Option<u64>,
    pub lockouts: Vec<Lockout>,
    /// The bank hash of the last lockout's slot.
    pub hash: [u8; 32],
    pub timestamp: Option<i64>,
    /// TowerSync only: the block id (last FEC set's Merkle root) of the last lockout's slot.
    pub block_id: Option<[u8; 32]>,
    pub switch_hash: Option<[u8; 32]>,
}

impl TowerVote {
    pub fn last_slot(&self) -> Option<u64> {
        self.lockouts.last().map(|l| l.slot)
    }
}

/// Decode a Vote program instruction's data when it is one of the four compact tower forms
/// (`CompactUpdateVoteState` 12, `CompactUpdateVoteStateSwitch` 13, `TowerSync` 14,
/// `TowerSyncSwitch` 15). Any other variant gives `Ok(Err(tag))`; malformed data gives `Err`.
pub fn decode_vote(data: &[u8]) -> Result<Result<TowerVote, u32>, String> {
    let mut r = Reader::new(data);
    let tag = r.u32le()?;
    let (variant, tower, switch) = match tag {
        12 => ("CompactUpdateVoteState", false, false),
        13 => ("CompactUpdateVoteStateSwitch", false, true),
        14 => ("TowerSync", true, false),
        15 => ("TowerSyncSwitch", true, true),
        other => return Ok(Err(other)),
    };
    let root_raw = r.u64le()?;
    let root = (root_raw != u64::MAX).then_some(root_raw);
    let n = r.compact_u16()?;
    let mut lockouts = Vec::with_capacity(n);
    let mut slot = root.unwrap_or(0);
    for _ in 0..n {
        let offset = r.varint_u64()?;
        slot = slot.checked_add(offset).ok_or("lockout slot overflows")?;
        lockouts.push(Lockout { slot, confirmations: r.u8()? });
    }
    let hash = *r.key()?;
    let timestamp = match r.u8()? {
        0 => None,
        1 => Some(r.u64le()? as i64),
        t => return Err(format!("Option tag {t} in a vote timestamp")),
    };
    let block_id = if tower { Some(*r.key()?) } else { None };
    let switch_hash = if switch { Some(*r.key()?) } else { None };
    if r.rest() != 0 {
        return Err(format!("{} trailing bytes after a {variant}", r.rest()));
    }
    Ok(Ok(TowerVote { variant, root, lockouts, hash, timestamp, block_id, switch_hash }))
}

/// The fields of an SPL Token account this tool reads.
pub struct TokenAccount<'a> {
    pub mint: Key<'a>,
    pub owner: Key<'a>,
    pub amount: u64,
}

pub const TOKEN_AMOUNT: Range<usize> = 64..72;

pub fn token_account(data: &[u8]) -> Result<TokenAccount<'_>, String> {
    if data.len() != 165 {
        return Err(format!("an SPL Token account is 165 bytes, this is {}", data.len()));
    }
    Ok(TokenAccount {
        mint: data[0..32].try_into().unwrap(),
        owner: data[32..64].try_into().unwrap(),
        amount: u64::from_le_bytes(data[TOKEN_AMOUNT].try_into().unwrap()),
    })
}

/// The SIMD-0215 image the accounts lattice hash consumes:
/// `lamports (8 LE) ‖ data ‖ executable (1) ‖ owner (32) ‖ address (32)`.
pub fn lattice_image(lamports: u64, data: &[u8], executable: bool, owner: &[u8; 32], address: &[u8; 32]) -> Vec<u8> {
    let mut img = Vec::with_capacity(8 + data.len() + 65);
    img.extend_from_slice(&lamports.to_le_bytes());
    img.extend_from_slice(data);
    img.push(u8::from(executable));
    img.extend_from_slice(owner);
    img.extend_from_slice(address);
    img
}

pub fn hex(b: &[u8]) -> String {
    const D: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 * b.len());
    for &x in b {
        s.push(D[usize::from(x >> 4)] as char);
        s.push(D[usize::from(x & 15)] as char);
    }
    s
}

pub fn key32(s: &str) -> Result<[u8; 32], String> {
    let v = bs58::decode(s).into_vec().map_err(|e| format!("base58 {s}: {e}"))?;
    v.try_into().map_err(|_| format!("{s} is not 32 bytes"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use base64::Engine;
    use serde_json::Value;

    const B64: base64::engine::GeneralPurpose = base64::engine::general_purpose::STANDARD;

    /// The recorded transfer decodes to what the block's metadata says independently: one
    /// signature fee of 5,000 lamports per decoded signature, and a decoded amount equal to the
    /// source's token balance drop.
    #[test]
    fn recorded_transfer_decodes() {
        let doc: Value = serde_json::from_str(include_str!("../mainnet/transfer-482625338-66.json")).unwrap();
        let raw = B64.decode(doc["transaction_base64"].as_str().unwrap()).unwrap();
        let tx = parse_tx(&raw).unwrap();
        assert_eq!(b58(&tx.signatures[0][..]), doc["signature"].as_str().unwrap());
        assert_eq!(B64.encode(&raw[tx.message.clone()]), doc["message_base64"].as_str().unwrap());
        let [ix] = tx.instructions.as_slice() else { panic!("one instruction") };
        assert_eq!(b58(tx.keys[usize::from(ix.program)]), TOKEN_PROGRAM);
        assert_eq!(doc["fee"].as_u64(), Some(5_000 * tx.signatures.len() as u64));
        let amount = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
        let source = doc["written_accounts"].as_array().unwrap().iter().find(|a| a["roles"][0] == "source").unwrap();
        let (pre, post) = (source["meta"]["token_amount_pre"].as_u64().unwrap(), source["meta"]["token_amount_post"].as_u64().unwrap());
        assert_eq!(pre - post, amount);
        let data = B64.decode(source["post"]["image"]["data_base64"].as_str().unwrap()).unwrap();
        assert_eq!(token_account(&data).unwrap().amount, post);
    }

    /// Each recorded vote message decodes to a well-formed tower ending at the slot whose block
    /// `getBlock` returned: slots strictly increasing above the root, confirmation counts
    /// falling by one to 1.
    #[test]
    fn recorded_tower_votes_decode() {
        let doc: Value = serde_json::from_str(include_str!("../mainnet/votes-459652998.json")).unwrap();
        let slot = doc["block"]["slot"].as_u64().unwrap();
        for v in doc["top_voters"].as_array().unwrap() {
            let mut raw = vec![1u8];
            raw.extend_from_slice(&[0; 64]);
            raw.extend(B64.decode(v["message_base64"].as_str().unwrap()).unwrap());
            let tx = parse_tx(&raw).unwrap();
            let ix = tx.instructions.iter().find(|ix| b58(tx.keys[usize::from(ix.program)]) == VOTE_PROGRAM).unwrap();
            let t = decode_vote(ix.data).unwrap().unwrap();
            assert_eq!(t.last_slot(), Some(slot));
            let mut prev = t.root.unwrap_or(0);
            for (k, l) in t.lockouts.iter().enumerate() {
                assert!(l.slot > prev);
                assert_eq!(usize::from(l.confirmations), t.lockouts.len() - k);
                prev = l.slot;
            }
            assert_eq!(b58(&t.hash), v["bank_hash"].as_str().unwrap());
        }
    }
}

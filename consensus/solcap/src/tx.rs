//! Wire transactions, as `agave-transaction-view` 10.1 frames them.
//!
//! Legacy and v0: a short-vec of signatures, then the message: for v0 a `0x80` prefix, the
//! header (3), a short-vec of keys, the recent blockhash, a short-vec of instructions
//! `{program index, short-vec accounts, short-vec data}` and, for v0, a short-vec of lookups
//! `{table, short-vec writable indices, short-vec readonly indices}`.
//!
//! v1 (prefix `0x81`, SIMD-0385): the message first, then its signatures: version, header (3),
//! config mask (`u32`), recent blockhash, instruction count (`u8`), key count (`u8`), the keys,
//! the config values (4 bytes per mask bit; the priority fee takes bits 0 and 1 together as one
//! `u64`, then compute unit limit (bit 2), loaded accounts data size limit (bit 3) and heap size
//! (bit 4) as `u32`), per instruction a header `{program index: u8, account count: u8, data
//! length: u16}`, then each instruction's account indices and data.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    Legacy,
    V0,
    V1,
}

#[derive(Clone, Debug, Default)]
pub struct V1Config {
    pub priority_fee: Option<u64>,
    pub compute_unit_limit: Option<u32>,
    pub loaded_accounts_data_size_limit: Option<u32>,
    pub heap_size: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct Instr {
    pub program: u8,
    pub accounts: Vec<u8>,
    pub data: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Lookup {
    pub table: [u8; 32],
    pub writable: Vec<u8>,
    pub readonly: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Tx {
    pub version: Version,
    pub signatures: Vec<[u8; 64]>,
    pub header: [u8; 3],
    pub keys: Vec<[u8; 32]>,
    pub blockhash: [u8; 32],
    pub instrs: Vec<Instr>,
    pub lookups: Vec<Lookup>,
    pub config: V1Config,
    /// The transaction's wire bytes.
    pub wire: Vec<u8>,
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let s = self.b.get(self.at..self.at + n).ok_or_else(|| format!("transaction truncated at byte {}", self.at))?;
        self.at += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn h32(&mut self) -> Result<[u8; 32], String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn short(&mut self) -> Result<usize, String> {
        let mut v = 0usize;
        for k in 0..3 {
            let x = self.u8()?;
            v |= ((x & 0x7f) as usize) << (7 * k);
            if x & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err("short_vec length longer than three bytes".into())
    }
    fn short_bytes(&mut self) -> Result<Vec<u8>, String> {
        let n = self.short()?;
        Ok(self.take(n)?.to_vec())
    }
}

impl Tx {
    /// The signed message: the wire bytes after the signatures, or for v1 before them.
    pub fn message(&self) -> &[u8] {
        let sigs = 64 * self.signatures.len();
        match self.version {
            Version::V1 => &self.wire[..self.wire.len() - sigs],
            _ => {
                let prefix = if self.signatures.len() < 0x80 { 1 } else { 2 };
                &self.wire[prefix + sigs..]
            }
        }
    }
}

/// Parse the transaction at the start of `b`; its wire bytes are `tx.wire`.
pub fn parse(b: &[u8]) -> Result<Tx, String> {
    let mut r = Rd { b, at: 0 };
    let first = *b.first().ok_or("empty transaction")?;
    if first == 0x81 {
        r.at = 1;
        let header: [u8; 3] = r.take(3)?.try_into().unwrap();
        let mask = u32::from_le_bytes(r.take(4)?.try_into().unwrap());
        let blockhash = r.h32()?;
        let nix = r.u8()? as usize;
        let nkeys = r.u8()? as usize;
        let mut keys = Vec::with_capacity(nkeys);
        for _ in 0..nkeys {
            keys.push(r.h32()?);
        }
        let values = r.take(4 * mask.count_ones() as usize)?;
        if mask & !0x1f != 0 || (mask & 1) != ((mask >> 1) & 1) {
            return Err(format!("v1 config mask {mask:#x}"));
        }
        let mut v = values;
        let mut word = |n: usize| -> Vec<u8> {
            let (a, rest) = v.split_at(n);
            v = rest;
            a.to_vec()
        };
        let mut config = V1Config::default();
        if mask & 1 != 0 {
            config.priority_fee = Some(u64::from_le_bytes(word(8).try_into().unwrap()));
        }
        if mask & 4 != 0 {
            config.compute_unit_limit = Some(u32::from_le_bytes(word(4).try_into().unwrap()));
        }
        if mask & 8 != 0 {
            config.loaded_accounts_data_size_limit = Some(u32::from_le_bytes(word(4).try_into().unwrap()));
        }
        if mask & 16 != 0 {
            config.heap_size = Some(u32::from_le_bytes(word(4).try_into().unwrap()));
        }
        let heads = r.take(4 * nix)?;
        let mut instrs = Vec::with_capacity(nix);
        for h in heads.chunks(4) {
            let accounts = r.take(h[1] as usize)?.to_vec();
            let data = r.take(u16::from_le_bytes([h[2], h[3]]) as usize)?.to_vec();
            instrs.push(Instr { program: h[0], accounts, data });
        }
        let nsig = header[0] as usize;
        let mut signatures = Vec::with_capacity(nsig);
        for _ in 0..nsig {
            signatures.push(r.take(64)?.try_into().unwrap());
        }
        return Ok(Tx {
            version: Version::V1,
            signatures,
            header,
            keys,
            blockhash,
            instrs,
            lookups: vec![],
            config,
            wire: b[..r.at].to_vec(),
        });
    }
    let nsig = r.short()?;
    let mut signatures = Vec::with_capacity(nsig);
    for _ in 0..nsig {
        signatures.push(r.take(64)?.try_into().unwrap());
    }
    let version = match r.b.get(r.at) {
        Some(0x80) => {
            r.at += 1;
            Version::V0
        }
        Some(x) if x & 0x80 != 0 => return Err(format!("message version prefix {x:#x}")),
        _ => Version::Legacy,
    };
    let header: [u8; 3] = r.take(3)?.try_into().unwrap();
    let nkeys = r.short()?;
    let mut keys = Vec::with_capacity(nkeys);
    for _ in 0..nkeys {
        keys.push(r.h32()?);
    }
    let blockhash = r.h32()?;
    let nix = r.short()?;
    let mut instrs = Vec::with_capacity(nix);
    for _ in 0..nix {
        let program = r.u8()?;
        let accounts = r.short_bytes()?;
        let data = r.short_bytes()?;
        instrs.push(Instr { program, accounts, data });
    }
    let mut lookups = Vec::new();
    if version == Version::V0 {
        for _ in 0..r.short()? {
            let table = r.h32()?;
            let writable = r.short_bytes()?;
            let readonly = r.short_bytes()?;
            lookups.push(Lookup { table, writable, readonly });
        }
    }
    Ok(Tx { version, signatures, header, keys, blockhash, instrs, lookups, config: V1Config::default(), wire: b[..r.at].to_vec() })
}

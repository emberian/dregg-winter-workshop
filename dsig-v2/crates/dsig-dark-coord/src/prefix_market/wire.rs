//! Canonical frames shared by the process harness and the journal. Decoding a
//! frame never implies it has been admitted, verified or durably posted.
use super::{ASSETS, Balance, Claim, Digest, Error, OWNERS, Receipt, Wallet};
use std::mem::size_of;

const D: usize = size_of::<Digest>();
const B: usize = size_of::<Balance>();

pub(super) fn take<const N: usize>(cursor: &mut &[u8]) -> Result<[u8; N], Error> {
    let (value, rest) = cursor.split_first_chunk::<N>().ok_or(Error::Encoding)?;
    *cursor = rest;
    Ok(*value)
}

fn decode_balance(cursor: &mut &[u8]) -> Result<Balance, Error> {
    Ok([
        u64::from_le_bytes(take(cursor)?),
        u64::from_le_bytes(take(cursor)?),
    ])
}

fn owner(cursor: &mut &[u8]) -> Result<usize, Error> {
    let [i] = take(cursor)?;
    if usize::from(i) >= OWNERS {
        return Err(Error::Encoding);
    }
    Ok(i.into())
}

impl Receipt {
    pub(super) const HEADER_BYTES: usize = OWNERS * (D + B);
    // The proof reader independently bounds each section and checks EOF.
    // This is an outer limit for journal I/O and process handoff.
    pub const MAX_BYTES: usize = 32 * 1024 * 1024;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(Self::HEADER_BYTES + self.proof.len());
        for x in self.masked.iter().flatten() {
            bytes.extend(x.to_le_bytes());
        }
        for h in self.claims {
            bytes.extend(h);
        }
        bytes.extend(&self.proof);
        bytes
    }

    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if !(Self::HEADER_BYTES + 1..=Self::MAX_BYTES).contains(&bytes.len()) {
            return Err(Error::Encoding);
        }
        let mut masked = [[0; ASSETS]; OWNERS];
        for row in &mut masked {
            *row = decode_balance(&mut bytes)?;
        }
        let mut claims = [[0; D]; OWNERS];
        for claim in &mut claims {
            *claim = take(&mut bytes)?;
        }
        Ok(Self {
            masked,
            claims,
            proof: bytes.to_vec(),
        })
    }
}

impl Wallet {
    pub const LOCAL_BYTES: usize = 1 + 2 * D + 2 * B;

    /// Sensitive one-epoch backup. The pads and claim salt must remain with
    /// the holder, encrypted by the wallet's own storage layer. Does not
    /// contain the selector planes, any custodian shares or a signing key.
    pub fn to_local_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(Self::LOCAL_BYTES);
        bytes.push(self.owner as u8);
        bytes.extend(self.program);
        bytes.extend(self.digest);
        for word in self.pads.into_iter().chain(self.salt) {
            bytes.extend(word.to_le_bytes());
        }
        bytes
    }

    /// Use only for recovery. Wallet::recover checks the program and
    /// commitment against the published receipt before releasing a claim.
    pub fn from_local_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != Self::LOCAL_BYTES {
            return Err(Error::Encoding);
        }
        Ok(Self {
            owner: owner(&mut bytes)?,
            program: take(&mut bytes)?,
            digest: take(&mut bytes)?,
            pads: decode_balance(&mut bytes)?,
            salt: decode_balance(&mut bytes)?,
        })
    }
}

impl Claim {
    pub const MAX_BYTES: usize = 1 + 2 * B;

    pub fn owner(&self) -> usize {
        self.owner
    }

    /// Opening for payment to one fixed beneficiary. Discloses both amounts.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(Self::MAX_BYTES);
        bytes.push(self.owner as u8);
        for word in self.amount.into_iter().chain(self.salt) {
            bytes.extend(word.to_le_bytes());
        }
        bytes
    }

    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != Self::MAX_BYTES {
            return Err(Error::Encoding);
        }
        Ok(Self {
            owner: owner(&mut bytes)?,
            amount: decode_balance(&mut bytes)?,
            salt: decode_balance(&mut bytes)?,
        })
    }
}

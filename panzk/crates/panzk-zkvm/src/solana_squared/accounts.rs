// SPDX-License-Identifier: AGPL-3.0-or-later
// Account encoding shared by the native engine and the browser ledger reader.

use super::{Asset, Balances, Digest, NATIVE};

/// How much of `a`.
pub fn net(x: &[(Asset, i128)], a: Asset) -> i128 {
    x.iter().filter(|e| e.0 == a).map(|e| e.1).sum()
}

/// Add `n` of `a`.
pub fn bump(x: &mut Balances, a: Asset, n: i128) {
    match x.iter_mut().find(|e| e.0 == a) {
        Some(e) => e.1 += n,
        None => x.push((a, n)),
    }
}

/// An account that is a verifier key's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VkAccount {
    pub vk: Digest,
    /// What every key this account ever has must refine.
    pub floor: Option<Digest>,
    pub commitment: Digest,
    pub port: Balances,
    pub nonce: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Account {
    /// A Solana account: its lamports, its tokens when it is a token account, and the digest of its
    /// owner and data. A wrapped SOL account's tokens are its lamports: it is given with none.
    Svm { lamports: u64, token: Option<(Asset, u64)>, data: Digest },
    /// A mint of the ledger's own.
    Mint { lamports: u64, asset: Asset, supply: u64, data: Digest },
    Vk(VkAccount),
}

impl Account {
    /// What the account holds. A mint owes its supply.
    pub fn holds(&self) -> Balances {
        match self {
            Account::Svm { lamports, token, .. } => {
                let mut b = vec![(NATIVE, *lamports as i128)];
                b.extend(token.map(|(a, n)| (a, n as i128)));
                b
            }
            Account::Mint { lamports, asset, supply, .. } => vec![(NATIVE, *lamports as i128), (*asset, -(*supply as i128))],
            Account::Vk(v) => v.port.clone(),
        }
    }

    pub fn as_vk(&self) -> Option<&VkAccount> {
        match self {
            Account::Vk(v) => Some(v),
            _ => None,
        }
    }

    /// The account's encoding, which its leaf in the ledger's tree hashes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        let u = |b: &mut Vec<u8>, v: u64| b.extend(v.to_le_bytes());
        match self {
            Account::Svm { lamports, token, data } => {
                b.push(if token.is_some() { 1 } else { 0 });
                u(&mut b, *lamports);
                if let Some((a, n)) = token {
                    u(&mut b, *a);
                    u(&mut b, *n);
                }
                b.extend(data);
            }
            Account::Mint { lamports, asset, supply, data } => {
                b.push(2);
                [*lamports, *asset, *supply].into_iter().for_each(|v| u(&mut b, v));
                b.extend(data);
            }
            Account::Vk(v) => {
                b.push(if v.floor.is_some() { 4 } else { 3 });
                b.extend(v.vk);
                b.extend(v.floor.iter().flatten());
                b.extend(v.commitment);
                u(&mut b, v.nonce);
                b.extend((v.port.len() as u32).to_le_bytes());
                for (a, n) in &v.port {
                    u(&mut b, *a);
                    b.extend(n.to_le_bytes());
                }
            }
        }
        b
    }

    /// Read [`Self::to_bytes`] from the front of `b`.
    pub fn read(b: &mut &[u8]) -> Option<Self> {
        fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
            let (a, rest) = b.split_first_chunk::<N>()?;
            *b = rest;
            Some(*a)
        }
        let u = |b: &mut &[u8]| take::<8>(b).map(u64::from_le_bytes);
        let [tag] = take(b)?;
        Some(match tag {
            0 | 1 => Account::Svm {
                lamports: u(b)?,
                token: if tag == 1 { Some((u(b)?, u(b)?)) } else { None },
                data: take(b)?,
            },
            2 => Account::Mint { lamports: u(b)?, asset: u(b)?, supply: u(b)?, data: take(b)? },
            3 | 4 => {
                let vk = take(b)?;
                let floor = if tag == 4 { Some(take(b)?) } else { None };
                let (commitment, nonce) = (take(b)?, u(b)?);
                let n = u32::from_le_bytes(take(b)?) as usize;
                if n > b.len() / 24 {
                    return None;
                }
                let port = (0..n).map(|_| Some((u(b)?, i128::from_le_bytes(take(b)?)))).collect::<Option<_>>()?;
                Account::Vk(VkAccount { vk, floor, commitment, port, nonce })
            }
            _ => return None,
        })
    }
}

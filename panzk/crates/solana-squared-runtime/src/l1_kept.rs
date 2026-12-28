// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the proposed record table over finalized Solana RPC. The manifest
//! pins the vault. Every table account must belong to its program, and all
//! records together must open the independently read state root.

use super::{Address, Head, L1Account, L1Rpc, Pubkey, VaultClient};
use dsig_solana_wire::kept::{self, CELLS, table_len};
use panzk_zkvm::solana_squared::step::on_solana::Recovered;

fn read_table(
    program: &Address,
    vault: &Address,
    root: &Address,
    mut fetch: impl FnMut(Pubkey) -> Result<Option<L1Account>, String>,
) -> Result<Recovered, String> {
    let mut shards = Vec::new();
    let mut number = 0u32;
    let mut remaining = 0u32;
    loop {
        let (key, _) = Pubkey::find_program_address(&kept::seeds(vault, &number.to_le_bytes()), &Pubkey::new_from_array(*program));
        let account = fetch(key)?.ok_or_else(|| format!("no retained record account at {key}"))?;
        if account.executable || account.owner != *program {
            return Err(format!("invalid record account owner or type at {key}"));
        }
        let head = kept::Head::read(&account.data).ok_or("invalid record account header")?;
        if number == 0 {
            if head.number != 0 || head.loaded != 1 {
                return Err("record table not loaded".into());
            }
            remaining = u32::try_from(head.used).map_err(|_| "record table exceeds the cell index range")?;
        } else if head != kept::Head::new(number) {
            return Err("inconsistent record account number or header".into());
        }
        let used = remaining.min(CELLS);
        if account.data.len() < table_len(used) {
            return Err(format!("short record account at {key}"));
        }
        shards.push(account.data);
        remaining -= used;
        if remaining == 0 {
            break;
        }
        number += 1;
    }
    let views: Vec<_> = shards.iter().map(Vec::as_slice).collect();
    Recovered::read(&views, dsig_solana_wire::claim_run::dg(root)).ok_or_else(|| "records do not open the finalized vault state".into())
}

impl<R: L1Rpc> VaultClient<R> {
    /// Read-only openings under one finalized custody root. A settlement
    /// between two RPCs can change a shard. A mixed read that fails to
    /// reconstruct that root returns an error. Header-only vaults have no
    /// retained table and cannot supply this view.
    pub fn finalized_records(&self) -> Result<(Head, Recovered), String> {
        let (head, _) = self.finalized_custody(None)?;
        let records = read_table(&self.program_id, &self.vault_address, &head.state, |key| {
            let mut result = self.rpc.finalized_accounts(&[key])?;
            if result.len() != 1 {
                return Err("expected one finalized record account".into());
            }
            Ok(result.pop().flatten())
        })?;
        Ok((head, records))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::{kept::{Accounts, Blocks, HEAD, record_bytes}, ledger_run::{ZERO, bytes}};

    #[test]
    fn finalized_records_require_the_vaults_account_and_root() {
        let (program, vault) = ([11; 32], [12; 32]);
        let first = Pubkey::find_program_address(&[b"SSQKEPT1", &vault, &[0; 4]], &Pubkey::new_from_array(program)).0;
        let key = [123, 0, 0, 0];
        let record = [key, ZERO, [1, 17, 0, 0], ZERO, ZERO, ZERO];
        let blocks = Blocks::default();
        let root = bytes(&blocks.root(&Accounts::new(vec![record]).unwrap().root()));
        let mut data = vec![0; HEAD];
        kept::Head { loaded: 1, used: 1, blocks, ..kept::Head::new(0) }.write(&mut data);
        data.extend(record_bytes(&record));
        let a = L1Account { owner: program, executable: false, lamports: 0, data };
        let read = |account: L1Account| read_table(&program, &vault, &root, |at| {
            assert_eq!(at, first);
            Ok(Some(account.clone()))
        });
        let got = read(a.clone()).unwrap();
        assert_eq!(got.open(&key).unwrap().root(&key, &got.get(&key).unwrap()), Some(got.root()));
        assert!(got.escape(&key, 0).is_some());
        assert!(read(L1Account { owner: [44; 32], ..a.clone() }).is_err());
        assert!(read(L1Account { executable: true, ..a.clone() }).is_err());
        assert!(read_table(&program, &vault, &root, |_| Ok(None)).is_err());
        assert!(read_table(&program, &vault, &root, |_| Err("RPC unavailable".into())).is_err());
        let mut changed = a.clone();
        changed.data[HEAD + 72] ^= 1;
        assert!(read(changed).is_err());
        let mut short = a;
        short.data[16..24].copy_from_slice(&u64::from(CELLS + 1).to_le_bytes());
        assert!(read(short).is_err());
    }

    #[test]
    fn mixed_shard_reads_fail_and_a_consistent_retry_opens_the_account() {
        use panzk_zkvm::solana_squared::step::on_solana::order;
        let (program, vault) = ([13; 32], [17; 32]);
        let key = |n| Pubkey::find_program_address(&kept::seeds(&vault, &u32::to_le_bytes(n)), &Pubkey::new_from_array(program)).0;
        let row = |i| [[i, 7, 8, 9], ZERO, [1, i, 0, 0], ZERO, ZERO, ZERO];
        let mut records: Vec<_> = (1..=u64::from(CELLS) + 1).map(row).collect();
        let snapshot = |rs: &[kept::Record]| {
            let mut a = vec![0; HEAD];
            let mut b = vec![0; HEAD];
            kept::Head { loaded: 1, used: rs.len() as u64, ..kept::Head::new(0) }.write(&mut a);
            kept::Head::new(1).write(&mut b);
            a.extend(rs[..CELLS as usize].iter().flat_map(record_bytes));
            b.extend(rs[CELLS as usize..].iter().flat_map(record_bytes));
            let root = Blocks::default().root(&Accounts::new(rs.to_vec()).unwrap().root());
            (bytes(&root), a, b)
        };
        let load = |root: &Address, a: &[u8], b: &[u8]| {
            let mut calls = 0;
            read_table(&program, &vault, root, |address| {
                assert_eq!(address, key(calls));
                calls += 1;
                let data = match calls { 1 => a, 2 => b, _ => panic!("read beyond the last cell") };
                Ok(Some(L1Account { owner: program, executable: false, lamports: 0, data: data.to_vec() }))
            })
        };
        let mut extra = row(100_000);
        if order(&extra[0]) > order(&records[0][0]) {
            std::mem::swap(&mut records[0], &mut extra);
        }
        assert!(order(&extra[0]) < order(&records[0][0]));
        let (old, old0, mut old1) = snapshot(&records);
        old1.resize(table_len(2), 0);
        records[0][2][1] += 10;
        records[CELLS as usize][2][1] += 10;
        records.push(extra);
        let (new, new0, new1) = snapshot(&records);
        assert!(load(&old, &old0, &new1).is_err());
        assert!(load(&new, &new0, &old1).is_err());
        let recovered = load(&new, &new0, &new1).unwrap();
        let table = kept::Kept::read(&[&new0, &new1], &new).unwrap();
        assert_eq!(table.accounts.records(), records);
        for r in [records[0], records[CELLS as usize], extra] {
            let k = r[0];
            let account = recovered.get(&k).unwrap();
            assert_eq!(bytes(&recovered.open(&k).unwrap().root(&k, &account).unwrap()), new);
            let page = recovered.escape(&k, 0).unwrap();
            assert_eq!(&page[1 + 3 * 32..1 + 9 * 32], &record_bytes(&r));
        }
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
mod common;

use std::sync::{Arc, Mutex};
use common::{Authorities, Device, charter, limits};
use dregg_belt::{LedgerCheckpoint, WalError};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use wallet_authority::{Envelope, Keys, State, Turn, belt};
use zeroize::Zeroizing;

#[derive(Clone, Default)]
struct Remote(Arc<Mutex<(Option<LedgerCheckpoint>, bool)>>);

impl belt::Keeper for Remote {
    fn load(&self) -> Result<Option<LedgerCheckpoint>, WalError> {
        Ok(self.0.lock().unwrap().0)
    }

    fn advance(&mut self, old: Option<LedgerCheckpoint>, new: LedgerCheckpoint) -> Result<(), WalError> {
        let mut cell = self.0.lock().unwrap();
        if cell.1 || cell.0 != old {
            return Err(WalError::Io);
        }
        cell.0 = Some(new);
        Ok(())
    }
}

#[test]
fn belt_device_freezes_after_checkpointed_quorum() {
    let dir = tempfile::tempdir().unwrap();
    let remotes: [Remote; 4] = std::array::from_fn(|_| Remote::default());
    let path = |i: usize| dir.path().join(format!("{i}.wal"));
    let log = |i: usize, first| belt::log(path(i), [i as u8 + 1; 32], remotes[i].clone(), first);
    let logs = (0..4).map(|i| log(i, true).unwrap()).collect();
    let mut q = belt::deal(Zeroizing::new([27; 32]), 2, 2, logs).unwrap();
    let key = belt::authority(&q.holder.key().public).unwrap();
    let phone = Device::new(20);
    let laptop = Device::new(21);
    assert!(Keys::thresholds(vec![key, key], [1, 1, 2]).is_err());
    let keys = Keys::thresholds(vec![key, phone.authority(), laptop.authority()], [1, 2, 3]).unwrap();
    let clocks = [1, 2].map(Authorities::clock);
    let guardians = [3, 4, 5].map(Authorities::guardian);
    let witnesses = [50, 51, 52].map(Device::new);
    let c = charter(&witnesses.each_ref(), &clocks.each_ref(), &guardians.each_ref());
    let state = State::genesis(&c, keys, limits(), 0).unwrap();
    let signed = state.signing_digest(&c, &Turn::Freeze).unwrap();
    let request = belt::request(&q.holder, &signed).unwrap();
    let genesis = std::fs::read(path(0)).unwrap();
    assert!(belt::open(&mut q.parties[0], &[0; 50], &request).is_err());
    let a = belt::open(&mut q.parties[0], &signed, &request).unwrap();
    assert!(belt::finish(&mut q.holder, &request, &[a.clone(), a.clone()]).is_err());
    let b = belt::open(&mut q.parties[1], &signed, &request).unwrap();
    let mut bad = b.clone();
    bad.shares[0].tag.0 ^= 1;
    assert!(belt::finish(&mut q.holder, &request, &[a.clone(), bad]).is_err());
    assert_eq!(std::fs::read(path(0)).unwrap(), genesis);
    // One custodian loses its checkpoint service after the local fsync.
    remotes[3].0.lock().unwrap().1 = true;
    assert!(belt::open(&mut q.parties[2], &signed, &request).is_err());
    remotes[3].0.lock().unwrap().1 = false;
    assert!(belt::open(&mut q.parties[2], &signed, &request).is_err());
    let proof = belt::finish(&mut q.holder, &request, &[a, b]).unwrap();
    let e = Envelope { turn: Turn::Freeze, approval: vec![(0, proof)], witnesses: vec![] };
    let devices = DeviceKeys::default();
    let next = state.admit(&c, &devices, &e).unwrap().settle(&Proven::default()).unwrap();
    assert!(next.frozen_until > next.clock);
    assert!(next.admit(&c, &devices, &e).is_err());
    assert_eq!(belt::request(&q.holder, &[8; 50]).unwrap().leaf, 1);
    drop(q);
    assert!(log(3, false).is_ok());
    assert!(log(0, false).is_ok());
    std::fs::write(path(0), genesis).unwrap();
    assert!(log(0, false).is_err());
    assert!(log(0, true).is_err());
}

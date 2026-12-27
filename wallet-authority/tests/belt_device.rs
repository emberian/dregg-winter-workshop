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

#[test]
fn charter_payment_uses_only_its_approving_device() {
    use common::{SHOP, WALLET, sol_transfer, solana};
    use panzk_zkvm::solana_squared::{step, wallet_authority_account as native};
    use wallet_authority::port::{Location, Native};

    let dir = tempfile::tempdir().unwrap();
    let clocks = [1, 2].map(Authorities::clock);
    let guardians = [3, 4, 5].map(Authorities::guardian);
    let witnesses = [50, 51, 52].map(Device::new);
    let c = charter(&witnesses.each_ref(), &clocks.each_ref(), &guardians.each_ref());
    let devices = [1, 2, 3].map(Device::new);
    let keys = Keys::thresholds(devices.iter().map(Device::authority).collect(), [1, 2, 3]).unwrap();
    let mut directory = DeviceKeys::default();
    for d in &devices { directory.add(&d.pk).unwrap(); }
    let s = State::genesis(&c, keys, limits(), 0).unwrap();
    let hot = step::Keys::new([31; 32]);
    let laptop = step::Keys::new([32; 32]);
    let cold = step::Keys::new([33; 32]);
    let p = Native {
        devices: [hot.vk(), laptop.vk(), cold.vk()], payee: SHOP, window_slots: 4, freeze_slots: 8,
        drawdown_lamports: 500_000,
    };
    let before = native::State { wallet: step::short(&s.commitment()), ..Default::default() };
    let turn = Turn::Spend { hot: true, payload: solana(&[sol_transfer(WALLET, SHOP, 10_000)], WALLET), quote: None };
    let approval = devices[0].sign(&s.signing_digest(&c, &turn).unwrap());
    let e = Envelope { turn, approval: vec![(0, approval)], witnesses: vec![] };
    let check = |slot| p.check(&c, &s, &directory, &e, &Proven::default(), &before, Location { instance: [11; 4], nonce: 0, slot });
    let checked = check(17).unwrap();
    let tick = Envelope {
        turn: Turn::Tick { time: common::HOUR, releases: vec![(0, clocks[0].tick(common::HOUR)), (1, clocks[1].tick(common::HOUR))] },
        approval: vec![], witnesses: vec![],
    };
    let ticked = p.check_after(&c, &s, &directory, &[tick], &e, &Proven::default(), &before, Location { instance: [11; 4], nonce: 0, slot: 17 }).unwrap();
    assert_eq!(ticked.next().clock, common::HOUR);
    assert_ne!(ticked.turn().message().unwrap(), checked.turn().message().unwrap());
    let mut log = belt::log(dir.path().join("hot"), [41; 32], Remote::default(), true).unwrap();
    assert!(checked.sign(1, &laptop, &mut log).is_err());
    let signature = checked.sign(0, &hot, &mut log).unwrap();
    assert_eq!(checked.sign(0, &hot, &mut log).unwrap(), signature);
    assert!(check(18).unwrap().sign(0, &hot, &mut log).is_err());
    let tx = checked.turn().transaction().unwrap();
    assert_eq!(tx.exits[0].n, 10_000);
    assert_eq!(tx.legs[0].moves.lamports, -(10_000 + tx.fee as i64));
    assert_eq!(checked.turn().after().unwrap().wallet, step::short(&checked.next().commitment()));
    checked.turn().run(&[Some(signature), None, None]).unwrap();
}

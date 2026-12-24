// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private child with two programs that `cargo build-sbf` made (`private-programs-sbf`): a vault that takes a user's lamports into its pool by the System
//! program, and invokes the program of its shares under an address that it signs for.
#![allow(dead_code)]

use std::collections::BTreeMap;

use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::sbpf_zk_exec::cpi::derive_address;
use panzk_zkvm::solana_squared::private_l3::world::{App, EXIT, Held, Ix, Message, Meta, Performed, SYSTEM, perform, root_of};
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Keys, Moves, Root, StepLeg, Transaction};

pub const FEE: u64 = 5_000;
/// What the shares' account gets from the first who buys: nothing is in a ledger that no deposit brought.
const FUND: u64 = 500_000;

pub fn bytes(k: &Root) -> [u8; 32] {
    k.map(u64::to_le_bytes).as_flattened().try_into().unwrap()
}

pub struct Kit {
    pub apps: Vec<App>,
    pub held: BTreeMap<Root, Held>,
    pub keys: Keys,
    pub user: Root,
    pub pool: Root,
    pub mint: Root,
    pub shares: Root,
    bumps: [u8; 2],
}

fn found(seed: &[u8], program: &Root) -> (Root, u8) {
    let at = |b: u8| derive_address(&[seed.to_vec(), vec![b]], &bytes(program));
    let bump = (0..=255).rev().find(|b| at(*b).is_some()).unwrap();
    (root_of(&at(bump).unwrap()), bump)
}

/// The commitment of the user's account, which its program does not look at.
pub const USER: Root = [0x5ec, 1, 2, 3];

impl Kit {
    /// The shares' account has `len` bytes.
    pub fn new(len: usize) -> Self {
        let so = |b: &[u8]| App::from_elf(b).unwrap();
        let apps = vec![
            so(include_bytes!("../../artifacts/private_defi/private_vault.so")),
            so(include_bytes!("../../artifacts/private_defi/private_shares.so")),
        ];
        let ((pool, a), (mint, b)) = (found(b"pool", &apps[0].address()), found(b"mint", &apps[0].address()));
        let (user, shares): (Root, Root) = ([0xa11ce, 0x5a17, 7, 8], [0x5a4e5, 0x5a18, 9, 10]);
        let data = (0..len).map(|i| if i < 48 { 0 } else { i as u8 }).collect();
        let held = BTreeMap::from([(shares, Held { owner: apps[1].address(), lamports: 0, data })]);
        Kit { apps, held, keys: Keys::new([77; 32]), user, pool, mint, shares, bumps: [a, b] }
    }

    /// The child's accounts before anything is done.
    pub fn genesis(&self) -> Vec<(Root, Account)> {
        let held = self.held.iter().map(|(k, h)| (*k, h.account()));
        std::iter::once((self.user, step::account(&self.keys.vk(), &USER))).chain(held).collect()
    }

    /// Words of the child that nobody else may find anywhere.
    pub fn secrets(&self) -> Vec<u64> {
        let keys = [self.user, self.pool, self.mint, self.shares, self.apps[0].address(), self.apps[1].address(), self.keys.vk()];
        keys.iter().flat_map(|k| k[..2].to_vec()).chain(self.shares_of()).collect()
    }

    fn fund(&self) -> u64 {
        if self.held[&self.shares].lamports == 0 { FUND } else { 0 }
    }

    /// What [`Self::message`] takes from the user.
    pub fn cost(&self, lamports: u64, out: &[Crossing]) -> u64 {
        lamports + FEE + self.fund() + out.iter().map(|x| x.n).sum::<u64>()
    }

    /// The user buys shares for `lamports`, at a price of `rounds` steps, and sends `out` above.
    pub fn message(&self, n: u64, lamports: u64, rounds: u8, out: &[Crossing]) -> Message {
        let meta = |key, signer, writable| Meta { key, signer, writable };
        let mut accounts = vec![
            meta(self.user, true, true),
            meta(self.pool, false, true),
            meta(self.shares, false, true),
            meta(self.mint, false, false),
            meta(SYSTEM, false, false),
            meta(self.apps[1].address(), false, false),
            meta(self.apps[0].address(), false, false),
        ];
        let data = [&[self.bumps[0], self.bumps[1], rounds, 0, 0, 0, 0, 0][..], &lamports.to_le_bytes()].concat();
        let mut instructions = vec![Ix { program: 6, accounts: vec![0, 1, 2, 3, 4, 5], data }];
        if self.fund() != 0 {
            // `Transfer` of the System program.
            let data = [&2u32.to_le_bytes()[..], &self.fund().to_le_bytes()].concat();
            instructions.insert(0, Ix { program: 4, accounts: vec![0, 2], data });
        }
        if !out.is_empty() {
            accounts.push(meta(EXIT, false, false));
        }
        for x in out {
            instructions.push(Ix { program: 7, accounts: vec![0], data: [&bytes(&x.to)[..], &x.n.to_le_bytes()].concat() });
        }
        let salt = std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(4 * n + i as u64 + 1));
        Message { salt, fee: FEE, accounts, instructions }
    }

    pub fn perform(&self, m: Message, offered: u64) -> Result<Performed, String> {
        perform(m, &self.held, &BTreeMap::from([(self.user, (USER, offered))]), &self.apps)
    }

    /// Put a performed transaction in the child's batch, signed by the user, and keep the accounts it leaves.
    pub fn enter(&mut self, b: &mut Batch, m: &Message, p: &Performed) {
        let mut t = Transaction { salt: m.digest(), writes: p.ledger_writes(), exits: p.exits.clone(), fee: m.fee, legs: vec![] };
        let moves: Moves = p.legs[0].1;
        let leg = |auth| StepLeg { key: self.user, commitment: USER, moves, auth };
        t.legs = vec![leg(Auth::Claimed)];
        let digest = b.leg_digest(&t.digest(), &self.user, &USER, &moves).unwrap();
        let nonce = b.ledger().get(&self.user).unwrap().as_vk().unwrap().nonce;
        t.legs = vec![leg(Auth::Signed(self.keys.sign(nonce, &digest).unwrap()))];
        b.transaction(&t).unwrap();
        self.held.extend(p.writes.iter().cloned());
    }

    pub fn shares_of(&self) -> [u64; 2] {
        let d = &self.held[&self.shares].data;
        [32, 40].map(|at| u64::from_le_bytes(d[at..at + 8].try_into().unwrap()))
    }
}

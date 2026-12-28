// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the ledger's account of the directory commits to, opened down to the directory's own state (Lean `PanZk.Zkvm.DirectoryEditChild`, Rust
//! `panzk_zkvm::solana_squared::step::closing::directory::Frame`): who may change it and by which circuits, and the state whose roots the names are under.

use dsig_field::keccak::{digest50_framed, digest50_to_words};
use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from, compress, wide};

use crate::kept::first;
use crate::tshake50;
use crate::vpir::{DIR_STATE_PREIMAGE_BYTES, DirectoryPreimage};

/// The parts of an account's commitment that are not in the directory's state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The studio's pieces, the credential doors, and the circuits that change the account.
    pub studio: [u8; 32],
    pub doors: [u8; 32],
    pub cred_shape: [u8; 32],
    pub edit_pin: [u8; 32],
    pub gate_pin: [u8; 32],
    pub studio_pin: [u8; 32],
    /// The lease of a global handle: whom it is paid to, how much, for how many slots at most, and how long after its end only the owner has it.
    pub treasury: [u8; 32],
    pub price: u64,
    pub max_term: u64,
    pub grace_slots: u64,
    /// The commitment to the receipt keys of the committee's seats.
    pub roster: [u8; 32],
    pub mail_root: [u8; 32],
    pub v2_chain: [u8; 32],
    pub next_free: u64,
    pub live_count: u64,
    pub meta_slot: u64,
    pub mail_count: u64,
}

fn dg(b: &[u8]) -> Dg {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("32 bytes")))
}

/// The two blocks of a digest of 50 bytes, with a word beside its last bytes.
fn blocks(d: &[u8], beside: u64) -> [Dg; 2] {
    let w = digest50_to_words(d.try_into().expect("50 bytes"));
    [[w[0], w[1], w[2], w[3]], [w[4], w[5], w[6], beside]]
}

fn chain(l: &[Dg]) -> Dg {
    chain_from(ZERO, l)
}

const fn at(n: usize) -> usize {
    15 + 50 * n
}

impl Frame {
    pub const BYTES: usize = 10 * 32 + 7 * 8;

    fn roots(&self) -> [&[u8; 32]; 10] {
        let Self { studio, doors, cred_shape, edit_pin, gate_pin, studio_pin, treasury, roster, mail_root, v2_chain, .. } = self;
        [studio, doors, cred_shape, edit_pin, gate_pin, studio_pin, treasury, roster, mail_root, v2_chain]
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out: Vec<u8> = self.roots().into_iter().flatten().copied().collect();
        for n in [self.price, self.max_term, self.grace_slots, self.next_free, self.live_count, self.meta_slot, self.mail_count] {
            out.extend(n.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(b: &[u8; Self::BYTES]) -> Self {
        let r = |i: usize| b[32 * i..32 * i + 32].try_into().expect("32 bytes");
        let n = |i: usize| u64::from_le_bytes(b[320 + 8 * i..328 + 8 * i].try_into().expect("8 bytes"));
        Self {
            studio: r(0), doors: r(1), cred_shape: r(2), edit_pin: r(3), gate_pin: r(4), studio_pin: r(5), treasury: r(6), roster: r(7), mail_root: r(8), v2_chain: r(9),
            price: n(0), max_term: n(1), grace_slots: n(2), next_free: n(3), live_count: n(4), meta_slot: n(5), mail_count: n(6),
        }
    }

    /// The account's commitment, where its directory is the one of `scope` in the state with the preimage `pre`. `None` for bytes that are no such state.
    pub fn commitment(&self, scope: &[u8; 32], pre: &DirectoryPreimage) -> Option<[u8; 32]> {
        const { assert!(at(7) + 32 == DIR_STATE_PREIMAGE_BYTES) };
        // gap, record and lease roots, queue, committee, epoch and batch, spent fees, receipts, slot, window.
        let (after, slot) = (at(5) + 16, u64::from_le_bytes(pre[381..389].try_into().expect("8 bytes")));
        let spent = &pre[after..after + 50];
        // `meta_slot` is of the last edit: the directory's clock goes on in batches that change no record.
        if !pre.starts_with(b"DRGDIR/STATE/v3") || spent[32..] != [0; 18] || self.meta_slot > slot || self.live_count.checked_add(1) != Some(self.next_free) {
            return None;
        }
        let ([g0, g1], [r0, r1]) = (blocks(&pre[at(0)..at(1)], self.next_free), blocks(&pre[at(1)..at(2)], self.live_count));
        let meta = chain(&[g0, g1, r0, r1, dg(&spent[..32]), [self.meta_slot, self.mail_count, 0, 0], dg(&self.mail_root), dg(&self.v2_chain)]);
        let directory = compress(&dg(&tshake50(&[pre])[..32]), &meta);
        let digest = |d: &[u8]| {
            let [a, b] = blocks(d, 0);
            compress(&a, &b)
        };
        let home = digest50_framed(b"solana-squared.directory-home/v3", &[scope]);
        let of = chain(&[digest(&pre[at(4)..at(5)]), digest(&home), dg(&self.treasury), [self.price, self.max_term, self.grace_slots, 0], dg(&self.roster)]);
        let config = chain(&[chain(&[of, dg(&self.cred_shape)]), dg(&self.edit_pin), dg(&self.gate_pin), dg(&self.studio_pin)]);
        Some(first(wide(&chain(&[directory, dg(&self.studio), dg(&self.doors), config]))))
    }
}

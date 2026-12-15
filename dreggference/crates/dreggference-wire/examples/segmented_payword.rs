// SPDX-License-Identifier: AGPL-3.0-or-later
//! Segmented shielded PayWord. Run with --full to build the million-tick tree.
//! cargo run --offline --profile test -j2 -p dreggference-wire --example segmented_payword
//!
//! One final closure, as in Pool5 opcode 102. This is a native relation test.
//! A new circuit must hide the chain index, depth within chain and siblings,
//! mask to S steps, constrain arithmetic and selectors, and bind the payouts.
//! No current verifier accepts this new tag. Membership, authenticated time,
//! output delivery and an atomic spent set are obligations of the surrounding pool.

use dreggference_wire::{
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf, DrgPool5Note},
    pool5_payword::{payword_chain_ts12, payword_chan_domain},
    pool_spend::POOL_HASH_DOMAIN,
};
use dsig_field::keccak::turboshake256;
use std::collections::HashSet;

type D = [u8; 32];

fn hash(parts: &[&[u8]]) -> D {
    let msg = parts.concat();
    assert!(msg.len() <= 135);
    let mut digest = [0; 32];
    turboshake256(&msg, POOL_HASH_DOMAIN, &mut digest);
    digest
}

fn node(c: &[D]) -> D {
    assert_eq!(c.len(), 4);
    // A fresh seven-byte domain plus four children fills exactly one rate block.
    hash(&[b"DRGPSQ1", &c[0], &c[1], &c[2], &c[3]])
}

fn owner(sk: D) -> D {
    pool5_owner_root(&pool5_pk_prf(&sk), &[0; 32])
}

#[derive(Clone, Copy)]
struct Terms {
    depth: u8,
    steps: u32,
    max_ticks: u64,
    price: u64,
    expiry: u64,
    payee: D,
    payer: D,
    scope: D,
    nonce: D,
}

impl Terms {
    fn domain(&self) -> D {
        let terms = payword_chan_domain(
            self.max_ticks,
            self.price,
            self.expiry,
            &self.payee,
            &self.payer,
        );
        hash(&[
            b"DRGPSDOM/1",
            &terms,
            &self.scope,
            &self.nonce,
            &self.steps.to_le_bytes(),
            &[self.depth],
        ])
    }

    fn valid(&self, deposit: u64) -> bool {
        (1..=12).contains(&self.depth)
            && (1..=4096).contains(&self.steps)
            && self.price > 0
            && self.max_ticks > 0
            && self.max_ticks <= u64::from(self.steps) * 4u64.pow(self.depth.into())
            && self
                .max_ticks
                .checked_mul(self.price)
                .is_some_and(|x| x <= deposit)
    }

    // j is the low-to-high base-4 Merkle path, i is in 1..=S.
    fn position(&self, tick: u64) -> Option<(usize, u32)> {
        if tick == 0 || tick > self.max_ticks || self.steps == 0 {
            return None;
        }
        let s = u64::from(self.steps);
        Some((
            ((tick - 1) / s).try_into().ok()?,
            ((tick - 1) % s) as u32 + 1,
        ))
    }
}

fn seed(master: D, dom: D, j: usize) -> D {
    // Master stays with payer. Never send it with the shared channel secret.
    hash(&[b"DRGPSSEED/1", &master, &dom, &(j as u64).to_le_bytes()])
}

struct Tree(Vec<Vec<D>>);

impl Tree {
    fn build(t: Terms, master: D) -> Self {
        assert!(t.valid(u64::MAX));
        let dom = t.domain();
        let mut level: Vec<D> = (0..4usize.pow(t.depth.into()))
            .map(|j| payword_chain_ts12(&dom, &seed(master, dom, j), t.steps))
            .collect();
        let mut levels = vec![];
        while level.len() > 1 {
            let next = level.chunks_exact(4).map(node).collect();
            levels.push(level);
            level = next;
        }
        levels.push(level);
        Self(levels)
    }
    fn root(&self) -> D {
        self.0.last().unwrap()[0]
    }
    fn issue(&self, t: Terms, master: D, tick: u64) -> Voucher {
        let (mut j, i) = t.position(tick).unwrap();
        let dom = t.domain();
        let preimage = payword_chain_ts12(&dom, &seed(master, dom, j), t.steps - i);
        let mut path = vec![];
        for level in &self.0[..t.depth as usize] {
            let mut siblings = [[0; 32]; 3];
            for (to, k) in siblings.iter_mut().zip((0..4).filter(|k| *k != j % 4)) {
                *to = level[(j / 4) * 4 + k];
            }
            path.push(siblings);
            j /= 4;
        }
        Voucher {
            tick,
            preimage,
            path,
        }
    }
}

#[derive(Clone)]
struct Voucher {
    tick: u64,
    preimage: D,
    path: Vec<[D; 3]>,
}

impl Voucher {
    fn verify(&self, t: Terms, root: D) -> bool {
        if self.path.len() != t.depth as usize {
            return false;
        }
        let Some((mut j, i)) = t.position(self.tick) else {
            return false;
        };
        let mut cur = payword_chain_ts12(&t.domain(), &self.preimage, i);
        for siblings in &self.path {
            let mut it = siblings.iter();
            let c: [D; 4] =
                std::array::from_fn(|k| if k == j % 4 { cur } else { *it.next().unwrap() });
            cur = node(&c);
            j /= 4;
        }
        j == 0 && cur == root
    }
}

#[derive(Clone, Copy)]
struct Opening {
    terms: Terms,
    root: D,
    shared: D,
    deposit: u64,
    asset: D,
    salt: [u8; 24],
}

impl Opening {
    fn note_key(&self) -> (DrgPool5Note, D) {
        let app_tag = hash(&[b"DRGPSAPP/1", &self.terms.domain(), &self.root]);
        let key = hash(&[b"DRGPSKEY/1", &app_tag, &self.shared]);
        let owner_root = hash(&[b"DRGPSOWN/1", &key, &self.terms.payer]);
        (
            DrgPool5Note {
                asset_id: self.asset,
                amount: self.deposit,
                owner_root,
                app_tag,
                salt: self.salt,
            },
            key,
        )
    }

    // Caller pins the included note and pool scope. Both branches derive exactly
    // the same spend key. The worker has to collect before a competing expiry refund.
    fn close(
        &self,
        anchor: (D, D, u64),
        sk: D,
        now: u64,
        v: Option<&Voucher>,
    ) -> Option<(D, u64, u64)> {
        let (scope, cm, index) = anchor;
        let t = self.terms;
        let (note, key) = self.note_key();
        if scope != t.scope || note.commitment() != cm || !t.valid(self.deposit) {
            return None;
        }
        let paid = match v {
            Some(v) if owner(sk) == t.payee && v.verify(t, self.root) => {
                v.tick.checked_mul(t.price)?
            }
            None if owner(sk) == t.payer && now >= t.expiry => 0,
            _ => return None,
        };
        Some((
            pool5_nullifier(&key, &cm, index, &scope),
            paid,
            self.deposit.checked_sub(paid)?,
        ))
    }
}

fn exercise(depth: u8) {
    // Fixed seeds for reproducible tests only.
    let (master, worker, payer) = ([4; 32], [8; 32], [9; 32]);
    let t = Terms {
        depth,
        steps: 4,
        max_ticks: 4 * 4u64.pow(depth.into()),
        price: 7,
        expiry: 200,
        payee: owner(worker),
        payer: owner(payer),
        scope: [3; 32],
        nonce: [5; 32],
    };
    let deposit = t.max_ticks * t.price;
    let tree = Tree::build(t, master);
    let ch = Opening {
        terms: t,
        root: tree.root(),
        shared: [6; 32],
        asset: [7; 32],
        deposit,
        salt: [12; 24],
    };
    let anchor = (t.scope, ch.note_key().0.commitment(), 83);
    let ticks = if depth <= 3 {
        (1..=t.max_ticks).collect()
    } else {
        vec![1, 4, 5, t.max_ticks - 1, t.max_ticks]
    };
    for k in ticks {
        let v = tree.issue(t, master, k);
        let (_, paid, refund) = ch.close(anchor, worker, 70, Some(&v)).unwrap();
        assert_eq!((paid, refund), (7 * k, deposit - 7 * k));
    }
    let v = tree.issue(t, master, 5);
    let (nf, _, _) = ch.close(anchor, worker, 70, Some(&v)).unwrap();
    assert!(ch.close(anchor, payer, 70, Some(&v)).is_none());
    assert!(ch.close(anchor, worker, 200, None).is_none());
    assert!(ch.close(anchor, payer, 199, None).is_none());
    let refund = ch.close(anchor, payer, 200, None).unwrap();
    assert_eq!(refund, (nf, 0, deposit));
    let mut spent = HashSet::new();
    assert!(spent.insert(nf));
    assert!(!spent.insert(refund.0));
    for tick in [0, 1, 6, 9, t.max_ticks + 1] {
        assert!(!Voucher { tick, ..v.clone() }.verify(t, ch.root));
    }
    let mut wrong = v.clone();
    wrong.path[0][0][0] ^= 1;
    assert!(!wrong.verify(t, ch.root));
    wrong.path.pop();
    assert!(!wrong.verify(t, ch.root));
    assert!(!t.valid(deposit - 1));
    assert!(!Terms {
        price: u64::MAX,
        ..t
    }
    .valid(u64::MAX));
    for changed in [
        Terms {
            nonce: [11; 32],
            ..t
        },
        Terms {
            scope: [12; 32],
            ..t
        },
        Terms { price: 6, ..t },
        Terms { steps: 8, ..t },
        Terms { expiry: 77, ..t },
    ] {
        assert!(!v.verify(changed, ch.root));
        assert!(Opening {
            terms: changed,
            ..ch
        }
        .close(anchor, worker, 70, Some(&v))
        .is_none());
    }
    println!(
        "verified {}-tick channel with {}-level paths",
        t.max_ticks, depth
    );
}

fn main() {
    exercise(3);
    if std::env::args().any(|arg| arg == "--full") {
        exercise(9);
    }
    for (steps, depth) in [(4u64, 9u32), (16, 8)] {
        let chains = 4u64.pow(depth);
        let ticks = chains * steps;
        let nodes = (chains - 1) / 3;
        // A cache of the last path refreshes only the changed suffix of the path.
        let path_bytes = 96 * u64::from(depth);
        let cached_bytes = 96 * (0..depth).map(|d| chains / 4u64.pow(d)).sum::<u64>();
        println!("{ticks} ticks, {steps} steps: {} masked step + path hashes, {} setup hashes incl. seeds, {path_bytes} B fresh path, {:.4} B/tick cached siblings over a complete sequential stream",
            steps+u64::from(depth),ticks+chains+nodes,cached_bytes as f64/ticks as f64);
    }
}

#[test]
fn small_channel() {
    exercise(3);
}

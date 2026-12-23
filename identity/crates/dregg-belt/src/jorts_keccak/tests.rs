// SPDX-License-Identifier: AGPL-3.0-or-later
use core::cell::Cell;

use super::*;

const SECRET: [u8; 32] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Counts calls, sponge blocks and chain-step calls.
#[derive(Default)]
struct Counting {
    calls: Cell<usize>,
    blocks: Cell<usize>,
    steps: Cell<usize>,
}

impl Keccak256 for Counting {
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        self.calls.set(self.calls.get() + 1);
        self.blocks.set(self.blocks.get() + data.len() / 136 + 1);
        if data[1] == Role::ChainStep as u8 {
            self.steps.set(self.steps.get() + 1);
        }
        keccak256(data)
    }
}

fn signer(profile: Profile, leaves: usize) -> Signer<BeltLatchState> {
    Signer::new(profile, &SECRET, leaves, BeltLatchState::new_empty()).unwrap()
}

#[test]
fn keccak256_is_the_original_padding() {
    assert_eq!(hex(&keccak256(b"")), "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
    assert_eq!(hex(&keccak256(b"abc")), "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
    // 135, 136 and 137 bytes straddle the rate; the sponge must agree with itself fed in pieces.
    for len in [135usize, 136, 137, 676] {
        let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
        let mut pieces = KeccakSponge::<136>::new();
        for chunk in data.chunks(7) {
            pieces.absorb(chunk);
        }
        pieces.finalize(0x01);
        let mut out = [0u8; 32];
        pieces.squeeze(&mut out);
        assert_eq!(keccak256(&data), out, "{len}");
    }
}

#[test]
fn an_address_is_sixteen_little_endian_bytes() {
    let a = address(Profile::Ev80OneTx, Role::ChainStep, 5, 7, 0x0102_0304);
    assert_eq!(hex(&a), "01010000050000000700000004030201");
    let b = address(Profile::Cat1OneTx, Role::Tree, 0, 9, 511);
    assert_eq!(hex(&b), "040300000000000009000000ff010000");
    for p in Profile::ALL {
        assert_eq!(Profile::from_id(p.id()), Some(p));
    }
    assert_eq!(Profile::from_id(0), None);
    assert_eq!(Profile::from_id(5), None);
}

#[test]
fn digits_are_the_bits_low_order_first() {
    let cw: Vec<u8> = (0..32u32).map(|i| (i.wrapping_mul(0x9d) ^ 0x5b) as u8).collect();
    for p in Profile::ALL {
        let (digits, sum) = digits_of(p, &cw);
        let mut want_sum = 0;
        for i in 0..p.chains() {
            let mut d = 0u8;
            for b in 0..p.log2_w() {
                let bit = i * p.log2_w() + b;
                d |= ((cw[bit / 8] >> (bit % 8)) & 1) << b;
            }
            assert_eq!(digits[i], d, "{p:?} digit {i}");
            want_sum += usize::from(d);
        }
        assert_eq!(sum, want_sum);
        assert!(digits[p.chains()..].iter().all(|&d| d == 0));
    }
}

#[test]
fn every_profile_signs_and_its_signature_verifies() {
    for p in Profile::ALL {
        let leaves = p.capacity().min(2);
        let mut s = signer(p, leaves);
        let public = s.key().public.clone();
        assert_eq!((public.seed.len(), public.root.len()), (p.n(), p.n()));
        assert_eq!(PublicKey::from_bytes(p, &public.to_bytes()), Some(public.clone()));
        for leaf in 0..leaves {
            let msg = [leaf as u8 + 1; 32];
            let signed = s.sign(&msg).unwrap();
            assert_eq!(signed.leaf as usize, leaf);
            assert_eq!(signed.wire.len(), p.wire_bytes());
            assert_eq!(public.verify(&msg, &signed.wire), Some(signed.leaf), "{p:?}");
            assert_eq!(public.verify(&[0xee; 32], &signed.wire), None);
            // Asked again, the same bytes at the same leaf.
            assert_eq!(s.sign(&msg).unwrap(), signed);
        }
        assert_eq!(s.sign(&[0x77; 32]), Err(SignError::Exhausted), "{p:?}");
        // Another profile's verifier refuses the key and the signature.
        let other = Profile::ALL[(p.id() as usize) % 4];
        let signed = signer(p, 1).sign(&[3; 32]).unwrap();
        assert_eq!(verify_wire(other, &public.seed, &public.root, &[3; 32], &signed.wire), None);
    }
}

#[test]
fn keygen_is_the_signers_key_and_unassigned_leaves_fill_the_tree() {
    let p = Profile::Cat1OneTx;
    let key = keygen(p, &SECRET, 3).unwrap();
    assert_eq!(&key, signer(p, 3).key());
    assert_ne!(key.public.root, keygen(p, &SECRET, 4).unwrap().public.root);
    assert_ne!(key.public.seed, keygen(Profile::Ev80OneTx, &SECRET, 1).unwrap().public.seed[..16].to_vec());
    assert!(keygen(p, &SECRET, 0).is_none());
    assert!(keygen(p, &SECRET, p.capacity() + 1).is_none());
    assert!(keygen(Profile::Std128Guard, &SECRET, 2).is_none());
}

/// Each refusal of the receiver, told apart by how many hashes it made before refusing.
#[test]
fn the_receiver_refuses_for_each_reason_alone() {
    let p = Profile::Ev80OneTx;
    let mut s = signer(p, 2);
    let msg = [0x42; 32];
    let wire = s.sign(&msg).unwrap().wire;
    let (seed, root) = (s.key().public.seed.clone(), s.key().public.root.clone());
    let run = |seed: &[u8], root: &[u8], msg: &[u8; 32], sig: &[u8]| {
        let h = Counting::default();
        (verify_wire_with(&h, p, seed, root, msg, sig), h.calls.get())
    };
    assert_eq!(run(&seed, &root, &msg, &wire), (Some(0), 365));

    // Lengths: nothing is hashed.
    assert_eq!(run(&seed, &root, &msg, &wire[..867]), (None, 0));
    assert_eq!(run(&seed, &root, &msg, &[&wire[..], &[0]].concat()), (None, 0));
    assert_eq!(run(&seed[..19], &root, &msg, &wire), (None, 0));
    assert_eq!(run(&seed, &[&root[..], &[0]].concat(), &msg, &wire), (None, 0));
    // A leaf outside the tree, and a counter at the limit: nothing is hashed.
    let mut bad = wire.clone();
    bad[..4].copy_from_slice(&1024u32.to_le_bytes());
    assert_eq!(run(&seed, &root, &msg, &bad), (None, 0));
    let mut bad = wire.clone();
    bad[4..8].copy_from_slice(&p.grind_limit().to_le_bytes());
    assert_eq!(run(&seed, &root, &msg, &bad), (None, 0));
    // Another message, salt or counter: the digits no longer add up, after two hashes.
    assert_eq!(run(&seed, &root, &[0x43; 32], &wire), (None, 2));
    let mut bad = wire.clone();
    bad[8] ^= 1;
    assert_eq!(run(&seed, &root, &msg, &bad), (None, 2));
    let ctr = u32::from_le_bytes(wire[4..8].try_into().unwrap());
    let mut bad = wire.clone();
    bad[4..8].copy_from_slice(&(ctr + 1).to_le_bytes());
    assert_eq!(run(&seed, &root, &msg, &bad).0, None);
    // A chain node, a path node, the other leaf, the root: every hash is made and the root differs.
    for at in [p.chains_off(), p.chains_off() + 31 * 20 + 19, p.path_off(), 867] {
        let mut bad = wire.clone();
        bad[at] ^= 0x80;
        assert_eq!(run(&seed, &root, &msg, &bad), (None, 365), "byte {at}");
    }
    let mut other_root = root.clone();
    other_root[0] ^= 1;
    assert_eq!(run(&seed, &other_root, &msg, &wire).0, None);
    let mut bad = wire.clone();
    bad[0] = 1;
    assert_eq!(run(&seed, &root, &msg, &bad).0, None);
}

#[test]
fn a_verification_makes_the_profiles_count_of_hashes() {
    for (p, calls, blocks) in [(Profile::Ev80OneTx, 365, 369), (Profile::Cat1OneTx, 253, 257)] {
        let mut s = signer(p, 1);
        let wire = s.sign(&[9; 32]).unwrap().wire;
        let h = Counting::default();
        let public = &s.key().public;
        assert_eq!(verify_wire_with(&h, p, &public.seed, &public.root, &[9; 32], &wire), Some(0));
        assert_eq!((h.calls.get(), h.blocks.get(), h.steps.get()), (calls, blocks, p.verify_steps()), "{p:?}");
    }
}

#[test]
fn the_search_finds_the_smallest_counter() {
    for p in Profile::ALL {
        let public = keygen(p, &SECRET, 1).unwrap().public;
        let salt = [0x33; 32];
        let msg = [0x44; 32];
        let (ctr, digits) = Grinder::new(&public, 0, &salt, &msg).grind().unwrap();
        let at = |c| codeword(&HostKeccak, p, &public.seed, &public.root, 0, &salt[..p.n()], c, &msg);
        assert_eq!(at(ctr), Some(digits), "{p:?}");
        assert!((0..ctr).all(|c| at(c).is_none()), "{p:?}");
        assert_eq!(digits[..p.chains()].iter().map(|&d| usize::from(d)).sum::<usize>(), p.target_sum());
    }
}

/// A signer that stops after its log write (the signature is dropped here) has consumed the leaf:
/// the reopened signer gives another message another leaf, and the interrupted message its old
/// leaf with the same bytes. No leaf carries two signatures, and an older disk is refused.
#[cfg(feature = "std")]
#[test]
fn a_leaf_signs_one_message_across_crashes_and_restored_disks() {
    use crate::{FsBeltWal, LedgerCheckpoint, WalError};
    use std::rc::Rc;

    const KEY: [u8; 32] = [0x5a; 32];
    let p = Profile::Cat1OneTx;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("leaf.wal");
    let floor = Rc::new(Cell::new(LedgerCheckpoint { generation: 0, tag: [0; 32] }));
    let open = |wal: FsBeltWal| {
        let floor = floor.clone();
        let keep = move |c: LedgerCheckpoint| -> Result<(), WalError> {
            floor.set(c);
            Ok(())
        };
        Signer::new(p, &SECRET, 8, KeptWal { wal, keep }).unwrap()
    };
    let reopen = || open(FsBeltWal::open_existing_at_least(&path, KEY, floor.get()).unwrap());
    let (a, b, c) = ([1u8; 32], [2u8; 32], [3u8; 32]);
    let mut seen: Vec<Signed> = Vec::new();
    let mut record = |s: Signed| {
        assert!(seen.iter().all(|t| t.leaf != s.leaf || *t == s), "leaf {} signed twice", s.leaf);
        seen.push(s);
    };

    let genesis_floor;
    {
        let wal = FsBeltWal::provision_genesis(&path, KEY).unwrap();
        genesis_floor = wal.checkpoint();
        floor.set(genesis_floor);
        let mut s = open(wal);
        let lost = s.sign(&a).unwrap();
        assert_eq!(lost.leaf, 0);
        record(lost);
    }
    let genesis_disk_gone = std::fs::read(&path).unwrap();
    {
        let mut s = reopen();
        let again = s.sign(&a).unwrap();
        assert_eq!(again.leaf, 0);
        record(again);
        let next = s.sign(&b).unwrap();
        assert_eq!(next.leaf, 1);
        record(next);
    }
    {
        // After the crash the caller asks for something else: leaf 2, and `b` keeps leaf 1 only
        // while it is the record in flight.
        let mut s = reopen();
        let third = s.sign(&c).unwrap();
        assert_eq!(third.leaf, 2);
        record(third);
        let b_again = s.sign(&b).unwrap();
        assert_eq!(b_again.leaf, 3);
        record(b_again);
    }
    // The disk as it was after the first signature is older than the floor.
    std::fs::write(&path, &genesis_disk_gone).unwrap();
    assert!(FsBeltWal::open_existing_at_least(&path, KEY, floor.get()).is_err());
    assert!(floor.get().generation > genesis_floor.generation);
    assert_eq!(seen.len(), 5);
}

/// The known answer `PanZk.Custody.JortsKeccak` checks against. `JORTS_WRITE_VECTORS=1` rewrites it.
#[test]
fn the_ev80_vector_file_is_what_the_signer_makes() {
    let p = Profile::Ev80OneTx;
    let mut s = Signer::new(p, &SECRET, 8, BeltLatchState::idle_at(5)).unwrap();
    let msg: [u8; 32] = core::array::from_fn(|i| 32 + i as u8);
    let signed = s.sign(&msg).unwrap();
    let public = &s.key().public;
    assert_eq!(public.verify(&msg, &signed.wire), Some(5));
    let adrs = address(p, Role::ChainStep, 5, 7, 9);
    let node = &signed.wire[p.chains_off()..p.chains_off() + 20];
    let step_input = [&adrs[..], &public.seed[..], node].concat();
    let text = format!(
        "profile=1\nseed={}\nroot={}\nmessage={}\nleaf={}\nctr={}\nwire={}\naddress={}\nstep_input={}\nstep_output={}\n",
        hex(&public.seed),
        hex(&public.root),
        hex(&msg),
        signed.leaf,
        u32::from_le_bytes(signed.wire[4..8].try_into().unwrap()),
        hex(&signed.wire),
        hex(&adrs),
        hex(&step_input),
        hex(&keccak256(&step_input)[..20]),
    );
    if std::env::var_os("JORTS_WRITE_VECTORS").is_some() {
        std::fs::write(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/jorts_keccak_ev80.txt"), &text).unwrap();
    }
    assert_eq!(text, include_str!("../../tests/vectors/jorts_keccak_ev80.txt"));
}

/// Times on whatever machine runs it; `--ignored --nocapture`.
#[test]
#[ignore]
fn measure_ev80() {
    let p = Profile::Ev80OneTx;
    let rounds = 200usize;
    let t = std::time::Instant::now();
    let mut s = signer(p, rounds);
    let keygen_us = t.elapsed().as_micros();
    let msgs: Vec<[u8; 32]> = (0..rounds).map(|i| keccak256(&(i as u64).to_le_bytes())).collect();
    let t = std::time::Instant::now();
    let sigs: Vec<Signed> = msgs.iter().map(|m| s.sign(m).unwrap()).collect();
    let sign_us = t.elapsed().as_micros() as f64 / rounds as f64;
    let public = s.key().public.clone();
    let t = std::time::Instant::now();
    for (m, sig) in msgs.iter().zip(&sigs) {
        assert_eq!(public.verify(m, &sig.wire), Some(sig.leaf));
    }
    let verify_us = t.elapsed().as_micros() as f64 / rounds as f64;
    let ctrs: u64 = sigs.iter().map(|s| u64::from(u32::from_le_bytes(s.wire[4..8].try_into().unwrap()))).sum();
    println!(
        "ev80: keygen of {rounds} leaves {keygen_us} us; sign {sign_us:.1} us; verify {verify_us:.1} us; mean counter {:.0}",
        ctrs as f64 / rounds as f64
    );
}

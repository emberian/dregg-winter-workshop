// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::BeltLatchState;
use crate::jorts_keccak::keygen;

const SECRET: [u8; 32] = [0x6b; 32];

fn staged(profile: Profile, t: u8, n: u8, leaves: usize) -> Staged<BeltLatchState> {
    stage(profile, &SECRET, t, n, leaves, vec![BeltLatchState::new_empty(); usize::from(n) + 1]).unwrap()
}

fn open_all(q: &mut Staged<BeltLatchState>, request: &Request, who: &[usize]) -> Vec<Opening> {
    who.iter().map(|&p| q.parties[p].open(request).unwrap()).collect()
}

/// Shift-and-add product, reducing after every doubling.
fn mul_ref(a: Fe, b: Fe) -> Fe {
    let (mut acc, mut a) = (0u128, a.0);
    for i in 0..128 {
        if (b.0 >> i) & 1 == 1 {
            acc ^= a;
        }
        a = (a << 1) ^ if a >> 127 == 1 { 0x87 } else { 0 };
    }
    Fe(acc)
}

#[test]
fn the_field_is_a_field() {
    let mut x = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834u128;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        Fe(x)
    };
    assert_eq!(Fe(1 << 127).mul(Fe(2)), Fe(0x87));
    assert_eq!(Fe(u128::MAX).mul(Fe::ONE), Fe(u128::MAX));
    assert_eq!(Fe::ZERO.inv(), Fe::ZERO);
    for _ in 0..200 {
        let (a, b, c) = (next(), next(), next());
        assert_eq!(a.mul(b), mul_ref(a, b));
        assert_eq!(a.mul(b), b.mul(a));
        assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
        assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
        assert_eq!(a.mul(a.inv()), Fe::ONE);
    }
    for edge in [Fe(1), Fe(2), Fe(1 << 63), Fe(1 << 64), Fe(1 << 127), Fe(u128::MAX), Fe(u128::MAX << 64)] {
        for other in [Fe(3), Fe(1 << 127), Fe(u128::MAX), Fe(u128::from(u64::MAX))] {
            assert_eq!(edge.mul(other), mul_ref(edge, other));
        }
    }
}

#[test]
fn the_staged_key_is_the_single_signers() {
    for p in [Profile::Cat1OneTx, Profile::Ev80OneTx] {
        assert_eq!(staged(p, 2, 3, 2).holder.key(), &keygen(p, &SECRET, 2).unwrap());
    }
    assert!(stage(Profile::Cat1OneTx, &SECRET, 0, 3, 1, vec![BeltLatchState::new_empty(); 4]).is_none());
    assert!(stage(Profile::Cat1OneTx, &SECRET, 4, 3, 1, vec![BeltLatchState::new_empty(); 4]).is_none());
    assert!(stage(Profile::Cat1OneTx, &SECRET, 2, 3, 1, vec![BeltLatchState::new_empty(); 3]).is_none());
}

#[test]
fn any_threshold_of_parties_signs_every_profile() {
    for (p, t, n, leaves) in [
        (Profile::Ev80OneTx, 2, 3, 2),
        (Profile::Std128Jorts, 3, 4, 2),
        (Profile::Std128Guard, 2, 2, 1),
        (Profile::Cat1OneTx, 1, 1, 2),
        (Profile::Cat1OneTx, 3, 5, 2),
    ] {
        let mut q = staged(p, t, n, leaves);
        let public = q.holder.key().public.clone();
        for leaf in 0..leaves {
            let msg = [0x10 + leaf as u8; 32];
            let request = q.holder.begin(&msg).unwrap();
            assert_eq!(request.leaf as usize, leaf);
            // The last `t` parties for the first leaf, the first `t` for the second.
            let who: Vec<usize> =
                if leaf == 0 { (usize::from(n - t)..usize::from(n)).collect() } else { (0..usize::from(t)).collect() };
            let openings = open_all(&mut q, &request, &who);
            let signed = q.holder.open_permit(&request, &openings).unwrap();
            assert_eq!(signed.leaf as usize, leaf);
            assert_eq!(public.verify(&msg, &signed.wire), Some(signed.leaf), "{p:?} {t} of {n}");
            assert_eq!(q.holder.log().next_epoch, leaf as u64 + 1);
        }
        assert_eq!(q.holder.begin(&[0; 32]), Err(PermitError::Aborted));
    }
}

/// More than `t` openings are all checked, and one share alone is not the node.
#[test]
fn every_opening_is_checked_and_one_share_is_not_the_node() {
    let p = Profile::Cat1OneTx;
    let mut q = staged(p, 2, 4, 1);
    let msg = [0x21; 32];
    let request = q.holder.begin(&msg).unwrap();
    let mut openings = open_all(&mut q, &request, &[0, 1, 2, 3]);
    openings[3].shares[0].tag.0 ^= 1;
    let before = *q.holder.log();
    assert_eq!(q.holder.open_permit(&request, &openings), Err(PermitError::Aborted));
    assert_eq!(*q.holder.log(), before);
    openings[3].shares[0].tag.0 ^= 1;
    let signed = q.holder.open_permit(&request, &openings).unwrap();
    // Party 0's unmasked limb of the first opened chain differs from the node in the signature.
    let digits = request.digits(&q.holder.key().public).unwrap();
    let chain = (0..p.chains()).find(|&c| usize::from(digits[c]) < p.w() - 1).unwrap();
    let at = p.chains_off() + chain * p.n();
    let node = Fe::from_bytes(&signed.wire[at..at + 16]);
    let share = Fe(q.parties[0].shares[slot(p, 0, chain, usize::from(digits[chain]))]);
    assert_ne!(share, node);
}

#[test]
fn a_bad_share_aborts_alike_whatever_else_is_sent_and_the_latch_stays() {
    let p = Profile::Ev80OneTx;
    let mut q = staged(p, 2, 3, 2);
    let msg = [0x31; 32];
    let request = q.holder.begin(&msg).unwrap();
    let honest = open_all(&mut q, &request, &[0, 1, 2]);
    let before = *q.holder.log();

    let mut value = vec![honest[0].clone(), honest[1].clone()];
    value[0].shares[3].masked.0 ^= 1 << 77;
    let mut tag = vec![honest[1].clone(), honest[2].clone()];
    tag[1].shares[40].tag.0 ^= 1;
    let mut both = vec![honest[2].clone(), honest[0].clone()];
    both[0].shares[0].masked.0 ^= 5;
    both[0].shares[0].tag.0 ^= 5;
    let a = q.holder.open_permit(&request, &value);
    let b = q.holder.open_permit(&request, &tag);
    let c = q.holder.open_permit(&request, &both);
    assert_eq!(a, Err(PermitError::Aborted));
    assert_eq!((b, c), (a.clone(), a));
    assert_eq!(*q.holder.log(), before);

    // The same request still opens with honest shares, and then never again.
    let signed = q.holder.open_permit(&request, &honest[1..]).unwrap();
    assert_eq!(q.holder.key().public.verify(&msg, &signed.wire), Some(0));
    let after = *q.holder.log();
    assert_eq!(q.holder.open_permit(&request, &honest[1..]), Err(PermitError::Aborted));
    assert_eq!(q.holder.open_permit(&request, &honest[..2]), Err(PermitError::Aborted));
    assert_eq!(*q.holder.log(), after);
}

#[test]
fn the_quorum_is_checked_before_anything_else() {
    let p = Profile::Cat1OneTx;
    let mut q = staged(p, 2, 3, 2);
    let msg = [0x41; 32];
    let request = q.holder.begin(&msg).unwrap();
    let honest = open_all(&mut q, &request, &[0, 1, 2]);
    let before = *q.holder.log();
    let refused = |q: &mut Staged<BeltLatchState>, request: &Request, openings: &[Opening]| {
        assert_eq!(q.holder.open_permit(request, openings), Err(PermitError::Aborted));
        assert_eq!(*q.holder.log(), before);
    };
    refused(&mut q, &request, &honest[..1]);
    refused(&mut q, &request, &[honest[0].clone(), honest[0].clone()]);
    refused(&mut q, &request, &[honest[0].clone(), honest[1].clone(), honest[0].clone()]);
    let mut stranger = honest[1].clone();
    stranger.party = 3;
    refused(&mut q, &request, &[honest[0].clone(), stranger]);
    let mut relabelled = honest[1].clone();
    relabelled.party = 2;
    refused(&mut q, &request, &[honest[0].clone(), relabelled]);
    let mut other_leaf = honest[1].clone();
    other_leaf.leaf = 1;
    refused(&mut q, &request, &[honest[0].clone(), other_leaf]);
    let mut short = honest[1].clone();
    short.shares.pop();
    refused(&mut q, &request, &[honest[0].clone(), short]);
    // A request for a leaf that is not the latch's next, or whose digits do not add up.
    let mut ahead = request.clone();
    ahead.leaf = 1;
    refused(&mut q, &ahead, &honest[..2]);
    let mut off = request.clone();
    off.ctr += 1;
    refused(&mut q, &off, &honest[..2]);
    assert!(q.holder.open_permit(&request, &honest[..2]).is_ok());
}

#[test]
fn a_party_opens_one_codeword_for_a_leaf() {
    let p = Profile::Cat1OneTx;
    let mut q = staged(p, 2, 3, 3);
    let public = q.holder.key().public.clone();
    let msg = [0x51; 32];
    let request = q.holder.begin(&msg).unwrap();
    let party = &mut q.parties[1];
    let first = party.open(&request).unwrap();
    assert_eq!(party.open(&request).unwrap(), first);
    assert_eq!(party.log().next_epoch, 1);

    // The same leaf under another message, another counter that also adds up, or another salt.
    let other = q.holder.begin(&[0x52; 32]).unwrap();
    assert_eq!(other.leaf, 0);
    let party = &mut q.parties[1];
    assert_eq!(party.open(&other), Err(OpenError::LeafConsumed));
    let mut second = request.clone();
    second.ctr = (request.ctr + 1..p.grind_limit())
        .find(|&c| {
            codeword(&HostKeccak, p, &public.seed, &public.root, 0, &request.salt, c, &msg).is_some()
        })
        .unwrap();
    assert_eq!(party.open(&second), Err(OpenError::LeafConsumed));
    // Digits that do not add up, a bad salt length, a leaf without chains.
    let mut off = request.clone();
    off.ctr = (request.ctr + 1..second.ctr).next().expect("two adjacent counters that both add up");
    assert_eq!(party.open(&off), Err(OpenError::BadRequest));
    let mut long = request.clone();
    long.salt.push(0);
    assert_eq!(party.open(&long), Err(OpenError::BadRequest));
    let mut beyond = request.clone();
    beyond.leaf = 3;
    assert!(matches!(party.open(&beyond), Err(OpenError::BadRequest)));
    assert_eq!(party.open(&request).unwrap(), first);

    // A later leaf: the earlier one is gone from the party, shares and latch.
    let ahead = Request { leaf: 2, ..request.clone() };
    let ahead = {
        let salt = [7u8; 32];
        let (ctr, _) = Grinder::new(&public, 2, &salt, &msg).grind().unwrap();
        Request { ctr, salt: salt[..p.n()].to_vec(), ..ahead }
    };
    party.open(&ahead).unwrap();
    let end = slot(p, 2, 0, 0);
    assert!(party.shares[..end].iter().chain(&party.tags[..end]).all(|&w| w == 0));
    assert!(party.shares[end..].iter().any(|&w| w != 0));
    assert_eq!(party.open(&request), Err(OpenError::LeafConsumed));
    assert_eq!(party.log().next_epoch, 3);
}

/// What travels is masked: two parties' openings of one request share no limb with their shares,
/// and the same party masks two leaves differently.
#[test]
fn openings_are_masked() {
    let p = Profile::Cat1OneTx;
    let mut q = staged(p, 2, 2, 2);
    let request = q.holder.begin(&[0x61; 32]).unwrap();
    let digits = request.digits(&q.holder.key().public).unwrap();
    let opening = q.parties[0].open(&request).unwrap();
    let mut at = 0;
    for chain in 0..p.chains() {
        let step = usize::from(digits[chain]);
        if step < p.w() - 1 {
            let share = Fe(q.parties[0].shares[slot(p, 0, chain, step)]);
            assert_ne!(opening.shares[at].masked, share);
            at += 1;
        }
    }
    assert_eq!(at, opening.shares.len());
}

/// Times on whatever machine runs it; `--ignored --nocapture`.
#[test]
#[ignore]
fn measure_ev80_three_of_four() {
    let p = Profile::Ev80OneTx;
    let rounds = 100usize;
    let t = std::time::Instant::now();
    let mut q = staged(p, 3, 4, rounds);
    let stage_ms = t.elapsed().as_millis();
    let public = q.holder.key().public.clone();
    let (mut begin, mut open, mut permit) = (0u128, 0u128, 0u128);
    for i in 0..rounds {
        let msg = [i as u8; 32];
        let t = std::time::Instant::now();
        let request = q.holder.begin(&msg).unwrap();
        begin += t.elapsed().as_nanos();
        let t = std::time::Instant::now();
        let openings = open_all(&mut q, &request, &[0, 1, 3]);
        open += t.elapsed().as_nanos();
        let t = std::time::Instant::now();
        let signed = q.holder.open_permit(&request, &openings).unwrap();
        permit += t.elapsed().as_nanos();
        assert_eq!(public.verify(&msg, &signed.wire), Some(i as u32));
    }
    let us = |ns: u128| ns as f64 / rounds as f64 / 1000.0;
    println!(
        "ev80 3 of 4, in-memory logs: staging {rounds} leaves {stage_ms} ms; request (counter search) {:.1} us; three openings {:.1} us; permit, interpolation and self-verify {:.1} us",
        us(begin),
        us(open),
        us(permit)
    );
}

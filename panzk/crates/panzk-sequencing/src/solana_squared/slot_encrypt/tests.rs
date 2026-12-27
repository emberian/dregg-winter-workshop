// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use super::super::Digest;
use super::super::blind_seq::Lane;
use super::super::economics::Prices;
use super::blind::{SlotBlindCommittee, SlotBlindError, SlotSealedOrder, batch_id, settle_slot_keyset_fees};
use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit, Nonce,
    aead::{Aead, Payload},
};

/// One slot, number 42.
const ONE: Epoch = Epoch {
    number: 3,
    first_slot: 42,
    slots: 1,
};

/// A setup whose proofs open four columns: the committees below are large
/// and their tests are about encryption. Proofs at full strength are in
/// `a_full_epoch_at_full_strength` and `malformed_registrations_name_their_member`.
pub(crate) fn quick(seed: Hash, n: usize, k: usize) -> Setup {
    Setup::with_rank(seed, n, k)
        .unwrap()
        .with_shape(proof::tests::TOY)
}

/// Every member's keys for `epoch`, taken as admitted without their proofs: for the tests of what follows admission.
pub(crate) fn admitted(s: &Setup, epoch: &Epoch) -> (Vec<Admitted>, Vec<Vec<Secret>>) {
    (0..s.n)
        .map(|member| {
            let mut seed = [0; 32];
            entropy(&mut seed).unwrap();
            let (pairs, secrets, _) = s.build(member, s.samples(epoch, member, seed));
            let taken = Admitted {
                member,
                epoch: *epoch,
                pairs,
            };
            (taken, secrets)
        })
        .unzip()
}

/// The same for the one slot of `ONE`.
pub(crate) fn roster(s: &Setup) -> (Vec<Admitted>, Vec<Secret>) {
    let (taken, secrets) = admitted(s, &ONE);
    (taken, secrets.into_iter().flatten().collect())
}

#[test]
fn release_mutations() {
    let s = quick([2; 32], 16, RANK);
    let (bytes, secrets) = roster(&s);
    let id = [3; 32];
    let c = s.committee(42, &bytes, 16, Mode::Ramp).unwrap();
    let mut rs: Vec<_> = secrets.into_iter().map(|sk| sk.release(&id)).collect();
    c.combine(&id, &rs).unwrap();
    assert_eq!(c.combine(&id, &rs[..15]).err(), Some(Error::TooFew));
    assert_eq!(c.check(&[4; 32], &rs[5]), Err(Error::InvalidRelease(5)));
    rs.push(rs[3].clone());
    assert_eq!(c.combine(&id, &rs).err(), Some(Error::Duplicate(3)));
    rs.pop();
    let orig = rs[5].bytes[0];
    for v in [(orig & 15).wrapping_add(1) % 9, 15] {
        rs[5].bytes[0] = (orig & !15) | v;
        assert_eq!(c.combine(&id, &rs).err(), Some(Error::InvalidRelease(5)));
    }
    // A release has one length, which is what a key set is reserved for.
    assert_eq!(rs[4].bytes.len() + 2, s.release_entry_len());
    assert_eq!(release_len(&c), s.release_entry_len());
    rs[4].bytes.push(0);
    assert_eq!(c.check(&id, &rs[4]), Err(Error::InvalidRelease(4)));
    rs[4].bytes.pop();
    c.check(&id, &rs[4]).unwrap();
    rs[5].bytes.pop();
    assert_eq!(c.check(&id, &rs[5]), Err(Error::InvalidRelease(5)));
    rs[5].member = usize::MAX;
    assert_eq!(c.check(&id, &rs[5]), Err(Error::InvalidRelease(usize::MAX)));
}

fn round_trip(n: usize) {
    let id = [42; 32];
    for k in [RANK] {
        let s = quick([9; 32], n, k);
        let (bytes, secrets) = roster(&s);
        let releases: Vec<_> = secrets.into_iter().map(|sk| sk.release(&id)).collect();
        for mode in [Mode::Ramp, Mode::RomCompact, Mode::Exact128, Mode::Rom48] {
            let t = (2 * n).div_ceil(3).max(16 / mode.width());
            let c = s.committee(42, &bytes, t, mode).unwrap();
            let ct = c.encrypt(&id, b"transaction").unwrap();
            // One more bit a coefficient of `c1` in the compact mode, which reads two bits of a seed from a coefficient.
            let du = s.du + usize::from(mode == Mode::RomCompact);
            assert_eq!(ct.len(), k * 32 * du + mode.wrap_bytes() * n + 16 + 11);
            assert_eq!(ct.len(), s.ciphertext_overhead(mode) + 11);
            if n == 128 && mode == Mode::RomCompact {
                assert_eq!((ct.len() - 11, c.tape_len()), (3_536, 32));
            }
            let sibling = c.encrypt(&[41; 32], b"transaction").unwrap();
            for (offset, stride) in [(0, 1), (n - 1, n - 1), (7, 13)] {
                let rs: Vec<_> = (0..t)
                    .map(|j| releases[(offset + j * stride) % n].clone())
                    .collect();
                let key = c.combine(&id, &rs).unwrap();
                assert_eq!(key.decrypt(&ct).unwrap(), b"transaction");
                assert_eq!(key.decrypt(&sibling), Err(Error::Ciphertext));
                assert_eq!(c.combine(&id, &rs[..t - 1]).err(), Some(Error::TooFew));
            }
        }
    }
}

#[test]
fn round_trip_16() {
    normal_sampler_known_answers();
    round_trip(16)
}
#[test]
fn round_trip_128() {
    round_trip(128)
}
#[test]
fn round_trip_512() {
    round_trip(512)
}

#[test]
fn ciphertext_mutations() {
    let s = quick([1; 32], 32, RANK);
    let (bytes, secrets) = roster(&s);
    let c = s.committee(42, &bytes, 22, Mode::Ramp).unwrap();
    let id = [7; 32];
    let rs: Vec<_> = secrets
        .into_iter()
        .take(22)
        .map(|sk| sk.release(&id))
        .collect();
    let key = c.combine(&id, &rs).unwrap();
    let mut ct = c.encrypt(&id, b"X").unwrap();
    let end = ct.len();
    for index in [0, s.k * 32 * s.du, end - 18, end - 17, end - 1] {
        ct[index] ^= 1;
        assert_eq!(key.decrypt(&ct), Err(Error::Ciphertext));
        ct[index] ^= 1;
    }
    for len in [0, 1, end - 2, end - 1] {
        assert_eq!(key.decrypt(&ct[..len]), Err(Error::Ciphertext));
    }
    assert_eq!(key.decrypt(&c.encrypt(&id, b"").unwrap()).unwrap(), b"");
    assert_eq!(key.decrypt(&ct).unwrap(), b"X");
}

#[test]
fn committee_limits() {
    assert_eq!(Setup::new([0; 32], 2049).err(), Some(Error::Parameters));
    assert_eq!(Setup::new([0; 32], 16).unwrap().k, 5);
    assert_eq!(Setup::with_rank([0; 32], 16, 4).unwrap().k, 4);
    let setup = quick([0; 32], 16, RANK);
    let (mut pairs, _) = roster(&setup);
    for (mode, t) in [(Mode::Ramp, 15), (Mode::Exact128, 1), (Mode::Ramp, 17)] {
        assert_eq!(
            setup.committee(42, &pairs, t, mode).err(),
            Some(Error::Parameters)
        );
    }
    // A slot outside the epoch the members registered for.
    for slot in [41, 43] {
        assert_eq!(
            setup.committee(slot, &pairs, 16, Mode::Ramp).err(),
            Some(Error::Parameters)
        );
    }
    assert_eq!(
        setup.committee(42, &pairs[..15], 16, Mode::Ramp).err(),
        Some(Error::Parameters)
    );
    assert_eq!(
        setup.committee(42, &[], 16, Mode::Ramp).err(),
        Some(Error::Parameters)
    );
    // A member admitted for another epoch, in its own seat.
    let other = Epoch { number: 4, ..ONE };
    let (posted, _) = setup.register(&other, 9).unwrap();
    let mine = std::mem::replace(&mut pairs[9], setup.admit(&other, 9, &posted).unwrap());
    assert_eq!(
        setup.committee(42, &pairs, 16, Mode::Ramp).err(),
        Some(Error::Registration(9))
    );
    pairs[9] = mine;
    // An admitted registration in another member's seat.
    pairs.swap(4, 11);
    assert_eq!(
        setup.committee(42, &pairs, 16, Mode::Ramp).err(),
        Some(Error::Registration(4))
    );
    pairs.swap(4, 11);
    assert!(setup.committee(42, &pairs, 16, Mode::Ramp).is_ok());
}

/// Standard deviations between a wrap coefficient and its decoding
/// threshold, in the Gaussian model of the design's parameter script,
/// for a key whose coefficients have variance `key`: 8/3 for an honest
/// 3-ternary-mask key, 16 for the worst the proof admits (x_1 = x_2 = x_3 = c0 * y
/// with entries +-1, on a block whose challenge is c0, giving ||z||_inf = 4).
fn margin(s: &Setup, key: f64) -> f64 {
    let (q, k, d) = (s.ring.q as f64, s.k as f64, D as f64);
    let sender = 15.9 / std::f64::consts::TAU.sqrt();
    let flood = sender * (s.n as f64 * 2.0 * k).sqrt() * 4.0 * d;
    let rounding = q / (1u64 << s.du) as f64 / 12f64.sqrt() * (k * d * key).sqrt();
    let cross = (2.0 * k * d * key).sqrt() * sender;
    (q / 8.0) / (flood * flood + rounding * rounding + cross * cross).sqrt()
}

/// 13.1 standard deviations is the design's 2^-128 two-sided tail; 14.5 is
/// < 2^-157 (< 2^-150). The specified set meets 14.5+ for the worst admitted
/// key on both sides of every change of modulus. The rank 4 comparison misses
/// it at the largest committee of each modulus.
#[test]
fn the_worst_admitted_key_meets_the_failure_target() {
    for n in [16, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048] {
        let s = Setup::new([0; 32], n).unwrap();
        assert!(margin(&s, 16.0) >= 14.5, "{n}: {}", margin(&s, 16.0));
        assert!(margin(&s, 8.0 / 3.0) >= 17.2);
    }
    for n in [128, 512, 2048] {
        let four = Setup::with_rank([0; 32], n, 4).unwrap();
        assert!(
            margin(&four, 16.0) < 11.5 && margin(&four, 8.0 / 3.0) >= 13.1,
            "{n}"
        );
    }
}

/// Sixteen slots under one registration a member, used at both ends of the epoch.
#[test]
fn an_epoch_is_used_at_both_ends() {
    let epoch = Epoch {
        number: 11,
        first_slot: 5120,
        slots: 16,
    };
    let s = quick([6; 32], 16, RANK);
    let id = [1; 32];
    let (roster, mut secrets) = admitted(&s, &epoch);
    for last in [true, false] {
        let slot = if last { 5120 + 15 } else { 5120 };
        let c = s.committee(slot, &roster, 16, Mode::Ramp).unwrap();
        let ct = c.encrypt(&id, b"sealed").unwrap();
        let mut take = |own: bool| -> Vec<Release> {
            let pick = |sk: &mut Vec<Secret>| match (own, last) {
                (true, true) => sk.pop().unwrap(),
                (true, false) => sk.remove(0),
                (false, _) => sk.remove(1),
            };
            secrets.iter_mut().map(|sk| pick(sk).release(&id)).collect()
        };
        assert_eq!(
            c.combine(&id, &take(true)).unwrap().decrypt(&ct).unwrap(),
            b"sealed"
        );
        // The secret of another slot of the epoch is not a key here.
        assert_eq!(
            c.combine(&id, &take(false)).err(),
            Some(Error::InvalidRelease(0))
        );
    }
}

/// What a member can post in place of well-formed keys, each refused with its name. The full shape of the proof
/// is in `malformed_non_ternary_registration_and_tampered_absent_wrap_rejected`.
#[test]
fn malformed_registrations_name_their_member() {
    let epoch = Epoch {
        number: 11,
        first_slot: 5120,
        slots: 16,
    };
    let s = quick([6; 32], 16, RANK);
    let (me, them) = (3, 5);
    let refused = |epoch: &Epoch, member: usize, posted: &Registration| {
        assert_eq!(
            s.admit(epoch, member, posted).err(),
            Some(Error::Registration(member))
        );
    };
    let samples = s.samples(&epoch, me, [7; 32]);
    let (pairs, _, witness) = s.build(me, samples.clone());
    // The same algorithm on the honest samples is admitted.
    let honest = s.register_with(&epoch, me, pairs.clone(), &witness);
    assert!(s.admit(&epoch, me, &honest).is_ok());

    // Non-ternary summands across x_1, committed x'_2, derived x'_3, y, and derived y'.
    for (slot, which, value) in [
        (12, 0, 2),
        (7, 4, 2),
        (15, 5, 2),
        (15, 5, -40),
        (3, 6, 2),
        (15, 7, 2),
        (15, 7, -40),
    ] {
        let mut bad = samples.clone();
        bad[slot][which][1][77] = value;
        let (pairs, _, witness) = s.build(me, bad);
        refused(&epoch, me, &s.register_with(&epoch, me, pairs, &witness));
    }
    // A pair that is not under the matrix at all, with the honest witness.
    let mut random = pairs.clone();
    random[10] = pack(
        (0..2 * RANK as i32 * D as i32).map(|i| i * 6001 % s.ring.q),
        s.bits,
    );
    refused(&epoch, me, &s.register_with(&epoch, me, random, &witness));
    // The honest pairs with one coefficient written as itself plus q.
    let mut twice = pairs.clone();
    let spare = (1 << s.bits) - s.ring.q;
    let slot = (0..16)
        .find(|&i| unpack(&twice[i], s.bits).any(|v| v < spare))
        .unwrap();
    let mut values: Vec<i32> = unpack(&twice[slot], s.bits).collect();
    let small = values.iter().position(|&v| v < spare).unwrap();
    values[small] += s.ring.q;
    twice[slot] = pack(values, s.bits);
    refused(&epoch, me, &s.register_with(&epoch, me, twice, &witness));

    // Another member's keys: with that member's proof, and with a proof
    // of one's own from the witness one has.
    let (posted, _) = s.register(&epoch, them).unwrap();
    assert!(s.admit(&epoch, them, &posted).is_ok());
    refused(&epoch, me, &posted);
    refused(
        &epoch,
        me,
        &s.register_with(&epoch, me, posted.pairs.clone(), &witness),
    );
    // One's own registration under another epoch number, another first
    // slot, another length, another identity.
    refused(
        &Epoch {
            number: 12,
            ..epoch
        },
        me,
        &honest,
    );
    refused(
        &Epoch {
            first_slot: 5121,
            ..epoch
        },
        me,
        &honest,
    );
    refused(
        &Epoch {
            slots: 15,
            ..epoch
        },
        me,
        &honest,
    );
    refused(&epoch, me + 1, &honest);
    refused(&epoch, 16, &honest);
    // Pairs or proof cut short or changed.
    let mut short = honest.clone();
    short.pairs.pop();
    refused(&epoch, me, &short);
    let mut cut = honest.clone();
    cut.pairs[9].pop();
    refused(&epoch, me, &cut);
    let mut flipped = honest.clone();
    flipped.pairs[15][0] ^= 1;
    refused(&epoch, me, &flipped);
    let mut flipped = honest.clone();
    *flipped.proof.last_mut().unwrap() ^= 1;
    refused(&epoch, me, &flipped);
    assert_eq!(
        s.register(
            &Epoch {
                slots: 17,
                ..epoch
            },
            me
        )
        .err(),
        Some(Error::Registration(me))
    );
    assert_eq!(
        s.register(&Epoch { slots: 0, ..epoch }, me).err(),
        Some(Error::Registration(me))
    );
}

/// Two identities found by search, at n = 128, f = 42, t = 86 (ramp: t − 16 = 70
/// shares say nothing). A proposer prepares Q identities and takes the
/// pair whose challenge vectors agree at the most members, shows one to a
/// sender and has the other locked. The 42 corrupt members are outside the
/// agreement, chosen after the vectors are seen; every other member releases
/// its key for the locked one. The keys there are for the sender's identity
/// are the corrupt members' and the others' whose challenges agree:
/// at most 42 + 28 = 70.
#[test]
fn sibling_blocks_from_a_pair_search_stay_closed() {
    const Q: u32 = 1024;
    let (n, f, t) = (128, 42, 86);
    let code = ChallengeCode::for_committee(n).unwrap();
    let block = |q: u32| -> Hash { read(&mut xof(&[b"candidate identity", &q.to_le_bytes()])) };
    let vectors: Vec<Vec<(usize, i32)>> = (0..Q)
        .map(|q| (0..n).map(|i| code.challenge(&block(q), i)).collect())
        .collect();
    let mut best = (0, 1, 0);
    for a in 0..Q as usize {
        for b in a + 1..Q as usize {
            let agree = (0..n).filter(|&i| vectors[a][i] == vectors[b][i]).count();
            if agree > best.2 {
                best = (a, b, agree);
            }
        }
    }
    println!(
        "best challenge agreement among {Q} identities: {} of {n}",
        best.2
    );
    assert!(best.2 <= code.max_agreement());
    let (victim, winner) = (block(best.0 as u32), block(best.1 as u32));
    let s = quick([4; 32], n, RANK);
    let (pairs, secrets) = roster(&s);
    let c = s.committee(42, &pairs, t, Mode::Ramp).unwrap();
    let ct = c.encrypt(&victim, b"victim").unwrap();
    let held = held_for_victim(&c, &code, &victim, &winner, secrets, f);
    assert!(held.len() <= f + code.max_agreement());
    assert!(held.len() <= t - 16);
    assert_eq!(c.combine(&victim, &held).err(), Some(Error::TooFew));
    assert!(c.encrypt(&winner, b"w").is_ok());
    let _ = ct;
}

/// The keys there are for `victim` when `f` corrupt members, at which the two
/// identities' challenges differ, release for it and every other member
/// releases for `winner`: the corrupt members' keys and every other release
/// that is also valid for it.
fn held_for_victim(
    c: &Committee,
    code: &ChallengeCode,
    victim: &Hash,
    winner: &Hash,
    secrets: Vec<Secret>,
    f: usize,
) -> Vec<Release> {
    let n = secrets.len();
    let differ: Vec<usize> = (0..n)
        .filter(|&i| code.challenge(victim, i) != code.challenge(winner, i))
        .take(f)
        .collect();
    assert_eq!(differ.len(), f);
    let mut held = Vec::new();
    for (i, sk) in secrets.into_iter().enumerate() {
        let r = if differ.contains(&i) {
            sk.release(victim)
        } else {
            sk.release(winner)
        };
        if c.check(victim, &r).is_ok() {
            held.push(r);
        }
    }
    held
}

/// Ciphertexts of one batch for the void tests: well-formed ones, and the kinds
/// of malformed one.
fn block_ciphertexts(c: &Committee, id: &Hash, spoiled: &[bool]) -> Vec<Vec<u8>> {
    spoiled
        .iter()
        .enumerate()
        .map(|(j, &bad)| {
            let ct = c.encrypt(id, format!("tx {j}").as_bytes()).unwrap();
            if !bad {
                return ct;
            }
            match j % 4 {
                // Bytes of the right length.
                0 => read::<64>(&mut xof(&[b"junk", &[j as u8]])).repeat(ct.len() / 64 + 1)
                    [..ct.len()]
                    .to_vec(),
                // A consistent header with a body that does not open.
                1 => {
                    let mut ct = ct;
                    *ct.last_mut().unwrap() ^= 1;
                    ct
                }
                // A ciphertext for another identity.
                2 => c.encrypt(&[0xee; 32], b"elsewhere").unwrap(),
                // Too short to hold a header.
                _ => ct[..ct.len() / 2].to_vec(),
            }
        })
        .collect()
}

fn listed(cts: &[Vec<u8>]) -> Vec<(u32, &[u8])> {
    (0u32..).zip(cts.iter().map(Vec::as_slice)).collect()
}

#[test]
fn opened_tickets_carry_tapes_and_no_key_set() {
    let s = quick([6; 32], 24, RANK);
    let (pairs, secrets) = roster(&s);
    let id = [8; 32];
    let c = s.committee(42, &pairs, 20, Mode::Ramp).unwrap();
    let releases: Vec<_> = secrets.into_iter().map(|sk| sk.release(&id)).collect();
    let cts = block_ciphertexts(&c, &id, &[false; 3]);
    let part = c.key_part(&id, &listed(&cts), &releases).unwrap();
    assert_eq!(part.keys, None);
    assert!(
        part.entries
            .iter()
            .all(|e| matches!(e, Entry::Opened { tape, .. } if tape.len() == c.tape_len()))
    );
    let txs = c.check_key_part(&id, &listed(&cts), &part).unwrap();
    assert_eq!(txs[2], (2, Some(b"tx 2".to_vec())));
    assert_eq!(part.encode().len(), 4 + 3 * (4 + 1 + 2 * 20) + 2);
    // A key set where nothing is void is refused: its bytes would be no
    // one's.
    let mut padded = part.clone();
    padded.keys = Some(releases[..20].to_vec());
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &padded),
        Err(Invalid::KeysWithoutVoid)
    );
    // A tape that does not rebuild its ciphertext: another body key, or
    // the same body key and another mask word, so that only the rebuilt
    // header tells.
    for at in [0, 35] {
        let mut bent = part.clone();
        if let Entry::Opened { tape, .. } = &mut bent.entries[1] {
            tape[at] ^= 1;
        }
        assert_eq!(
            c.check_key_part(&id, &listed(&cts), &bent),
            Err(Invalid::Opened(1))
        );
    }
    // Entries for other tickets, or out of order.
    let mut swapped = part.clone();
    swapped.entries.swap(0, 1);
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &swapped),
        Err(Invalid::Tickets)
    );
    assert_eq!(
        c.check_key_part(&id, &listed(&cts[..2]), &part),
        Err(Invalid::Tickets)
    );
}

#[test]
fn a_void_is_confirmed_by_one_key_set() {
    let s = quick([7; 32], 24, RANK);
    let (pairs, secrets) = roster(&s);
    let id = [9; 32];
    let c = s.committee(42, &pairs, 16, Mode::Ramp).unwrap();
    let releases: Vec<_> = secrets.into_iter().map(|sk| sk.release(&id)).collect();
    let spoiled = [false, true, false, true, true, true];
    let cts = block_ciphertexts(&c, &id, &spoiled);
    let part = c.key_part(&id, &listed(&cts), &releases).unwrap();
    for (e, &bad) in part.entries.iter().zip(&spoiled) {
        assert_eq!(matches!(e, Entry::Void { .. }), bad);
    }
    assert_eq!(part.keys.as_ref().unwrap().len(), 16);
    assert_eq!(part.key_set_len(), 16 * release_len(&c));
    let txs = c.check_key_part(&id, &listed(&cts), &part).unwrap();
    assert_eq!(txs.iter().filter(|(_, tx)| tx.is_none()).count(), 4);
    // The verdicts do not depend on the key set: another builder with the
    // other members' releases makes the same entries.
    let other = c.key_part(&id, &listed(&cts), &releases[8..]).unwrap();
    assert_eq!(other.entries, part.entries);
    assert_ne!(other.keys, part.keys);
    // A good ciphertext passed off as void.
    let mut framed = part.clone();
    framed.entries[0] = Entry::Void { ticket: 0 };
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &framed),
        Err(Invalid::NotVoid(0))
    );
    // No key set, too few keys, or a key that is not valid for the batch.
    let mut bare = part.clone();
    bare.keys = None;
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &bare),
        Err(Invalid::VoidWithoutKeys)
    );
    let mut short = part.clone();
    short.keys.as_mut().unwrap().pop();
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &short),
        Err(Invalid::KeyCount)
    );
    // More than t keys is refused too: the bytes of a key set are bounded.
    let mut long = part.clone();
    let extra = releases
        .iter()
        .find(|r| {
            part.keys
                .as_ref()
                .unwrap()
                .iter()
                .all(|k| k.member != r.member)
        })
        .unwrap();
    long.keys.as_mut().unwrap().push(extra.clone());
    assert_eq!(
        c.check_key_part(&id, &listed(&cts), &long),
        Err(Invalid::KeyCount)
    );
    let mut wrong = part.clone();
    wrong.keys.as_mut().unwrap()[3].bytes[0] ^= 1;
    assert!(matches!(
        c.check_key_part(&id, &listed(&cts), &wrong),
        Err(Invalid::Keys(Error::InvalidRelease(_)))
    ));
    let mut twice = part.clone();
    let first = twice.keys.as_ref().unwrap()[0].clone();
    twice.keys.as_mut().unwrap()[1] = first;
    assert!(matches!(
        c.check_key_part(&id, &listed(&cts), &twice),
        Err(Invalid::Keys(Error::Duplicate(_)))
    ));
}

/// A spoiler that buys every ticket of every slot and fills each with a
/// malformed ciphertext forces one key set per slot, the same bytes as a
/// spoiler of one ticket, and pays for all of it; an honest ticket in a
/// slot with spoilers pays nothing.
#[test]
fn a_spoiler_in_every_slot_pays_for_its_key_set() {
    const SLOTS: usize = 4;
    const TICKETS: usize = 8;
    const PER_BYTE: u64 = 40;
    let s = quick([8; 32], 24, RANK);
    let epoch = Epoch {
        number: 3,
        first_slot: 42,
        slots: SLOTS,
    };
    let (posted, mut secrets) = admitted(&s, &epoch);
    let mut key_set_bytes = Vec::new();
    for slot in 0..SLOTS {
        let id = read::<32>(&mut xof(&[b"block", &[slot as u8]]));
        let c = s
            .committee(42 + slot as u64, &posted, 16, Mode::Ramp)
            .unwrap();
        let releases: Vec<_> = secrets
            .iter_mut()
            .map(|sks| sks.remove(0).release(&id))
            .collect();
        let reserved = c.key_set_reservation(PER_BYTE);
        // Every ticket spoiled; then one; then three among honest ones.
        for spoiled in [
            [true; TICKETS],
            [false, false, false, true, false, false, false, false],
            [true, false, true, false, false, false, true, false],
        ] {
            let cts = block_ciphertexts(&c, &id, &spoiled);
            let part = c.key_part(&id, &listed(&cts), &releases).unwrap();
            c.check_key_part(&id, &listed(&cts), &part).unwrap();
            key_set_bytes.push(part.key_set_len());
            let cost = (2 + part.key_set_len()) as u64 * PER_BYTE;
            assert_eq!(cost, reserved);
            let settled = settle(&part, reserved, cost);
            let charged: u64 = settled.values().map(|s| s.charged).sum();
            assert_eq!(
                charged, cost,
                "the spoilers together pay the key set, and no more"
            );
            for (j, &bad) in spoiled.iter().enumerate() {
                let st = settled[&(j as u32)];
                assert_eq!(st.charged + st.refunded, reserved);
                if !bad {
                    assert_eq!(st.charged, 0, "an honest ticket pays nothing");
                } else {
                    let v = spoiled.iter().filter(|&&b| b).count() as u64;
                    assert!(st.charged == cost / v || st.charged == cost / v + 1);
                }
            }
        }
    }
    // One key set per slot, of one size, however many tickets were spoiled.
    assert!(
        key_set_bytes
            .iter()
            .all(|&b| b == 16 * release_len(&s.committee(42, &posted, 16, Mode::Ramp).unwrap()))
    );
    // A slot with nothing spoiled settles to full refunds.
    let none = KeyPart {
        entries: vec![Entry::Opened {
            ticket: 0,
            tape: vec![],
        }],
        keys: None,
    };
    assert_eq!(
        settle(&none, 100, 0)[&0],
        Settled {
            charged: 0,
            refunded: 100
        }
    );
}

/// A verifier with the members' roots alone: batches without orders use no pair and carry no bytes, releasing
/// members supply (z_i, z'_i) from which u_i = A^T z_i + z'_i is computed, and the others' columns are opened.
#[test]
fn a_verifier_with_roots_alone_and_pairs_by_batches_with_orders() {
    let n = 24;
    let t = 16;
    let epoch = Epoch {
        number: 5,
        first_slot: 100,
        slots: 4,
    };
    let s = quick([0x55; 32], n, RANK);
    let (admitted, mut secrets): (Vec<_>, Vec<_>) = (0..n)
        .map(|i| {
            let (posted, sks) = s.register(&epoch, i).unwrap();
            (s.admit(&epoch, i, &posted).unwrap(), sks)
        })
        .unzip();
    let trees: Vec<_> = admitted.iter().map(|a| EpochTree::new(&s, a)).collect();
    let roots: Vec<Hash> = trees.iter().map(EpochTree::root).collect();

    let mut tracker = BatchTracker::new(roots, epoch.slots).unwrap();
    assert_eq!(tracker.state_bytes(), 32 * n);
    assert_eq!(tracker.consumed_batches(), 0);

    // Slot 100 has no orders: no bytes, no pair used.
    let spec_100 = SlotSpec {
        slot: 100,
        t,
        mode: Mode::Ramp,
        id: [0xa0; 32],
    };
    let w_empty = build_directory_free_witness(
        &s,
        &trees,
        &admitted,
        tracker.consumed_batches(),
        &spec_100,
        &[],
        &[],
    )
    .unwrap();
    assert_eq!(w_empty, DirectoryFreeWitness::Empty);
    assert_eq!(w_empty.directory_witness_bytes(), 0);
    assert_eq!(
        tracker.verify_slot(&s, &spec_100, &[], &w_empty).unwrap(),
        vec![]
    );
    assert_eq!(tracker.consumed_batches(), 0);

    // Slot 101 has orders and uses pair 0. Only t = 16 members release (z_i, z'_i);
    // the other N - t = 8 need opened columns.
    let id_101 = [0xa1; 32];
    let spec_101 = SlotSpec {
        slot: 101,
        t,
        mode: Mode::Ramp,
        id: id_101,
    };
    let c_b0 = s
        .committee_for_batch(101, 0, &admitted, t, Mode::Ramp)
        .unwrap();
    let tx_a = c_b0.encrypt(&id_101, b"batch0 tx0").unwrap();
    let tx_b = c_b0.encrypt(&id_101, b"batch0 tx1").unwrap();
    let cts_101 = vec![(0, tx_a.as_slice()), (1, tx_b.as_slice())];
    // The first t members release; the last n - t are silent.
    let full_rels_b0: Vec<FullRelease> = secrets[..t]
        .iter_mut()
        .map(|sks| sks.remove(0).release_with_error(&id_101))
        .collect();
    // The silent members drop their secrets of pair 0.
    for sks in &mut secrets[t..] {
        let _ = sks.remove(0);
    }
    let w_101 = build_directory_free_witness(
        &s,
        &trees,
        &admitted,
        0,
        &spec_101,
        &cts_101,
        &full_rels_b0,
    )
    .unwrap();
    if let DirectoryFreeWitness::Active {
        releases, silent, ..
    } = &w_101
    {
        assert_eq!(releases.len(), t);
        assert_eq!(silent.len(), n - t);
    } else {
        panic!("expected active witness");
    }

    // A changed z'_i, or a changed column of a silent member, is not under the member's root.
    let mut bad_rel = w_101.clone();
    if let DirectoryFreeWitness::Active { releases, .. } = &mut bad_rel {
        let b0 = releases[0].release.z_err_bytes[0];
        releases[0].release.z_err_bytes[0] = (b0 & !15) | (((b0 & 15) + 1) % 9);
    }
    assert_eq!(
        tracker.verify_slot(&s, &spec_101, &cts_101, &bad_rel),
        Err(DirFreeError::BadMerkleProof(0))
    );

    let mut bad_silent = w_101.clone();
    if let DirectoryFreeWitness::Active { silent, .. } = &mut bad_silent {
        silent[0].u_bytes[0] ^= 1;
    }
    assert!(matches!(
        tracker.verify_slot(&s, &spec_101, &cts_101, &bad_silent),
        Err(DirFreeError::BadMerkleProof(_) | DirFreeError::InvalidSilentColumn(_))
    ));

    let opened_101 = tracker
        .verify_slot(&s, &spec_101, &cts_101, &w_101)
        .unwrap();
    assert_eq!(
        opened_101,
        vec![
            (0, Some(b"batch0 tx0".to_vec())),
            (1, Some(b"batch0 tx1".to_vec())),
        ]
    );
    assert_eq!(tracker.consumed_batches(), 1);

    // Slots 102 and 103 have no orders: one pair used still.
    for empty_slot in [102, 103] {
        let espec = SlotSpec {
            slot: empty_slot,
            t,
            mode: Mode::Ramp,
            id: [empty_slot as u8; 32],
        };
        assert_eq!(
            tracker
                .verify_slot(&s, &espec, &[], &DirectoryFreeWitness::Empty)
                .unwrap(),
            vec![]
        );
    }
    assert_eq!(tracker.consumed_batches(), 1);

    // Slot 104 has an order that opens and one that does not, in Rom48 mode, and uses pair 1.
    let id_104 = [0xa4; 32];
    let spec_104 = SlotSpec {
        slot: 104,
        t,
        mode: Mode::Rom48,
        id: id_104,
    };
    let c_b1 = s
        .committee_for_batch(104, 1, &admitted, t, Mode::Rom48)
        .unwrap();
    let good_tx = c_b1.encrypt(&id_104, b"rom48 valid").unwrap();
    let mut bad_tx = c_b1.encrypt(&id_104, b"spoiled").unwrap();
    *bad_tx.last_mut().unwrap() ^= 1;
    let cts_104 = vec![(0, good_tx.as_slice()), (1, bad_tx.as_slice())];
    let full_rels_b1: Vec<FullRelease> = secrets
        .iter_mut()
        .skip(n - t)
        .map(|sks| sks.remove(0).release_with_error(&id_104))
        .collect();
    let w_104 = build_directory_free_witness(
        &s,
        &trees,
        &admitted,
        1,
        &spec_104,
        &cts_104,
        &full_rels_b1,
    )
    .unwrap();
    let opened_104 = tracker
        .verify_slot(&s, &spec_104, &cts_104, &w_104)
        .unwrap();
    assert_eq!(
        opened_104,
        vec![(0, Some(b"rom48 valid".to_vec())), (1, None)]
    );
    assert_eq!(tracker.consumed_batches(), 2);
}

// --- A round of a SolanaSquared committee ---


const LANE: Lane = Lane {
    instance: [0x51; 32],
    epoch: 3,
    seq: 42,
    round: 0,
};
const ANCHOR: Digest = [0x0a; 50];
const PRICES: Prices = Prices {
    byte: 40,
    bit: 0,
    margin: 0,
};

/// Every member registers for `ONE`: what it posts, and its secret.
fn registered(s: &Setup) -> (Vec<Registration>, Vec<Secret>) {
    (0..s.n)
        .map(|i| {
            let (posted, mut secrets) = s.register(&ONE, i).unwrap();
            (posted, secrets.remove(0))
        })
        .unzip()
}

/// Two identities whose challenges agree at 28 members, the most there can be, all of them honest. The 42 corrupt
/// members release for the one that did not lock, and the 86 others for the one that did. With t = 2f + 1 = 85 the
/// 70 keys there are for the other identity open nothing; with t = 70 they do. In the compact mode at t = 86 they open
/// nothing either, and leave 128 bits of the tape unknown.
#[test]
fn twin_block_equivocation_stays_sealed() {
    let (n, f) = (128, 42);
    let s = quick([0x71; 32], n, RANK);
    let code = ChallengeCode::for_committee(n).unwrap();
    assert_eq!(code.max_agreement(), 28);
    let locked = batch_id(&LANE, &ANCHOR);
    assert_ne!(locked, batch_id(&Lane { round: 1, ..LANE }, &ANCHOR));
    assert_ne!(locked, batch_id(&LANE, &[0x0b; 50]));
    let agree: Vec<u16> = (0..28).map(|j| (f + 3 * j) as u16).collect();
    let twin = code.twin(&locked, &agree).unwrap();
    let same: Vec<u16> = (0..n)
        .filter(|&i| code.challenge(&locked, i) == code.challenge(&twin, i))
        .map(|i| i as u16)
        .collect();
    assert_eq!(same, agree);

    let (admitted, secrets) = roster(&s);
    let releases: Vec<Release> = secrets
        .into_iter()
        .enumerate()
        .map(|(i, sk)| sk.release(if i < f { &twin } else { &locked }))
        .collect();
    for (t, mode, opens) in [(2 * f + 1, Mode::Rom48, false), (f + 28, Mode::Rom48, true), (86, Mode::RomCompact, false)] {
        let c = s.committee(42, &admitted, t, mode).unwrap();
        let ct = c.encrypt(&twin, b"sealed to the twin").unwrap();
        let held: Vec<Release> = releases
            .iter()
            .filter(|r| c.check(&twin, r).is_ok())
            .cloned()
            .collect();
        assert_eq!(held.len(), f + code.max_agreement());
        assert_eq!(f + code.max_agreement() <= mode.sealed_shares(t), !opens);
        match c.combine(&twin, &held) {
            Ok(key) => {
                assert!(opens, "t = {t}");
                assert_eq!(key.decrypt(&ct).unwrap(), b"sealed to the twin");
            }
            Err(e) => assert_eq!((e, opens), (Error::TooFew, false), "t = {t}"),
        }
        // The locked identity opens from the 86 members that released for it.
        let own = c.encrypt(&locked, b"locked").unwrap();
        assert_eq!(
            c.combine(&locked, &releases[f..])
                .unwrap()
                .decrypt(&own)
                .unwrap(),
            b"locked"
        );
    }
}

/// Four orders that open among 64 that do not, at N = 128 and t = 86. The batch carries one key set; a verifier
/// with 32 bytes a member accepts it; the four pay nothing of it and the 64 pay all of it.
#[test]
fn sixty_four_junk_ciphertexts_cost_one_keyset_paid_by_spoilers() {
    const HONEST: [u32; 4] = [5, 21, 40, 63];
    let (n, t) = (128, 86);
    let s = std::sync::Arc::new(quick([0x72; 32], n, RANK));
    let (taken, secrets) = roster(&s);
    let com = SlotBlindCommittee::from_admitted(s.clone(), t, Mode::Rom48, taken).unwrap();
    assert!(com.seals_twins(42));
    let mut verifier = com.verifier().unwrap();
    assert_eq!(verifier.key_bytes_held(), 32 * n);
    let id = batch_id(&LANE, &ANCHOR);
    let reserved = com.reservation(&PRICES);
    assert_eq!(reserved, (2 + 86 * 642) * 40);

    let orders: Vec<SlotSealedOrder> = (0..68u32)
        .map(|ticket| {
            let payer = [ticket as u8; 32];
            let text = format!("order {ticket}");
            let seal = |lane: &Lane| {
                com.seal(lane, &ANCHOR, 0, ticket, &payer, &PRICES, text.as_bytes())
                    .unwrap()
            };
            let mut o = seal(&LANE);
            if HONEST.contains(&ticket) {
                return o;
            }
            match ticket % 4 {
                // Bytes of the right length.
                0 => {
                    o.ciphertext = read::<64>(&mut xof(&[b"junk", &[ticket as u8]]))
                        .repeat(o.ciphertext.len() / 64 + 1)[..o.ciphertext.len()]
                        .to_vec()
                }
                // A consistent header with a body that does not open.
                1 => *o.ciphertext.last_mut().unwrap() ^= 1,
                // Sealed to another round.
                2 => o.ciphertext = seal(&Lane { round: 1, ..LANE }).ciphertext,
                // Too short to hold a header.
                _ => o.ciphertext.truncate(o.ciphertext.len() / 2),
            }
            o
        })
        .collect();
    assert_eq!(orders[5].ciphertext.len(), 5 * 256 * 13 / 8 + 48 * n + 16 + 32 + 7);
    let releases: Vec<FullRelease> = secrets
        .into_iter()
        .map(|sk| sk.release_with_error(&id))
        .collect();

    let witness = com.open(&LANE, &ANCHOR, 0, &orders, &releases).unwrap();
    let DirectoryFreeWitness::Active {
        part,
        releases: released,
        silent,
        ..
    } = &witness
    else {
        panic!("a batch with orders")
    };
    assert_eq!(part.keys.as_ref().unwrap().len(), t);
    assert_eq!(part.key_set_len(), t * 642);
    assert_eq!((released.len(), silent.len()), (t, n - t));
    let cost = (2 + part.key_set_len()) as u64 * PRICES.byte;
    assert_eq!(cost, reserved);

    // A builder that marks an order that opens as void is refused, and so is one that leaves the key set out.
    let mut framed = witness.clone();
    if let DirectoryFreeWitness::Active { part, .. } = &mut framed {
        part.entries[5] = Entry::Void { ticket: 5 };
    }
    let refuse = |w: &DirectoryFreeWitness| verifier.clone().verify(&s, &LANE, &ANCHOR, &orders, &PRICES, w).err();
    assert_eq!(
        refuse(&framed),
        Some(SlotBlindError::Batch(DirFreeError::KeyPart(Invalid::NotVoid(5))))
    );
    let mut bare = witness.clone();
    if let DirectoryFreeWitness::Active { part, .. } = &mut bare {
        part.keys = None;
    }
    assert_eq!(
        refuse(&bare),
        Some(SlotBlindError::Batch(DirFreeError::KeyPart(Invalid::VoidWithoutKeys)))
    );

    let opening = verifier
        .verify(&s, &LANE, &ANCHOR, &orders, &PRICES, &witness)
        .unwrap();
    assert_eq!((verifier.consumed_batches(), verifier.key_bytes_held()), (1, 32 * n));
    let mut spoilers = 0;
    for (ticket, text) in &opening.orders {
        let fee = opening.fees[ticket];
        assert_eq!(fee.charged + fee.refunded, reserved);
        if HONEST.contains(ticket) {
            assert_eq!(text.as_deref(), Some(format!("order {ticket}").as_bytes()));
            assert_eq!((fee.charged, fee.refunded), (0, reserved));
        } else {
            assert_eq!(*text, None);
            assert!(fee.charged == cost / 64 || fee.charged == cost / 64 + 1);
            spoilers += fee.charged;
        }
    }
    assert_eq!((opening.orders.len(), spoilers), (68, cost));

    // One void order alone pays the same key set, and with none there is nothing to pay: Lean `settle_kat`.
    let part_of = |void: &[u32]| {
        let entries = (0..5)
            .map(|ticket| match void.contains(&ticket) {
                true => Entry::Void { ticket },
                false => Entry::Opened { ticket, tape: vec![0; 32] },
            })
            .collect();
        KeyPart { entries, keys: (!void.is_empty()).then(|| part.keys.clone().unwrap()) }
    };
    let charged = |void: &[u32]| -> Vec<u64> {
        settle_slot_keyset_fees(&part_of(void), &PRICES, 642, t)
            .values()
            .map(|s| s.charged)
            .collect()
    };
    assert_eq!(charged(&[3]), [0, 0, 0, cost, 0]);
    assert_eq!(charged(&[]), [0; 5]);
    let lean = KeyPart {
        entries: part_of(&[1, 3, 4]).entries,
        keys: Some(vec![]),
    };
    assert_eq!(
        settle(&lean, 100, 100).values().map(|s| (s.charged, s.refunded)).collect::<Vec<_>>(),
        [(0, 100), (34, 66), (0, 100), (33, 67), (33, 67)]
    );
    // Charges go by an entry's place among the void ones, whatever the tickets say.
    let twice = KeyPart {
        entries: vec![Entry::Void { ticket: 9 }, Entry::Void { ticket: 5 }],
        keys: Some(vec![]),
    };
    assert_eq!(settle(&twice, 10, 11)[&9], Settled { charged: 6, refunded: 4 });
    assert_eq!(settle(&twice, 10, 11)[&5], Settled { charged: 5, refunded: 5 });
}

/// A batch without orders carries nothing and uses no pair, and a witness of the other kind is refused either way.
#[test]
fn empty_slot_consumes_zero_batches_and_carries_zero_bytes() {
    let (n, t) = (16, 11);
    let s = std::sync::Arc::new(quick([0x73; 32], n, RANK));
    let (posted, secrets) = registered(&s);
    let com = SlotBlindCommittee::new(s.clone(), ONE, t, Mode::Rom48, &posted).unwrap();
    let mut verifier = com.verifier().unwrap();

    let empty = com.open(&LANE, &ANCHOR, 0, &[], &[]).unwrap();
    assert_eq!(empty, DirectoryFreeWitness::Empty);
    assert_eq!(empty.directory_witness_bytes(), 0);
    for seq in 42..46 {
        let lane = Lane { seq, ..LANE };
        let opening = verifier.verify(&s, &lane, &ANCHOR, &[], &PRICES, &empty).unwrap();
        assert!(opening.orders.is_empty() && opening.fees.is_empty());
        assert_eq!(verifier.consumed_batches(), 0);
    }

    // The same pair, number 0, then serves the first batch that has an order.
    let lane = Lane { seq: 46, ..LANE };
    let id = batch_id(&lane, &ANCHOR);
    let order = com.seal(&lane, &ANCHOR, 0, 0, &[9; 32], &PRICES, b"first").unwrap();
    let releases: Vec<FullRelease> = secrets.into_iter().map(|sk| sk.release_with_error(&id)).collect();
    let active = com.open(&lane, &ANCHOR, 0, std::slice::from_ref(&order), &releases).unwrap();
    assert!(active.directory_witness_bytes() > 0);
    assert_eq!(
        verifier.verify(&s, &lane, &ANCHOR, &[], &PRICES, &active).err(),
        Some(SlotBlindError::Batch(DirFreeError::ActiveWitnessOnEmptySlot))
    );
    assert_eq!(
        verifier.verify(&s, &lane, &ANCHOR, std::slice::from_ref(&order), &PRICES, &empty).err(),
        Some(SlotBlindError::Batch(DirFreeError::EmptyWitnessOnActiveSlot))
    );
    assert_eq!(verifier.consumed_batches(), 0);
    let opening = verifier
        .verify(&s, &lane, &ANCHOR, std::slice::from_ref(&order), &PRICES, &active)
        .unwrap();
    assert_eq!(opening.orders, [(0, Some(b"first".to_vec()))]);
    assert_eq!(opening.fees[&0].charged, 0);
    assert_eq!(verifier.consumed_batches(), 1);
    // The same ciphertext under another payer opens, to no order: no key set, and the reservation back.
    let relabelled = SlotSealedOrder { payer: [8; 32], ..order.clone() };
    let again = com.open(&lane, &ANCHOR, 0, std::slice::from_ref(&relabelled), &releases).unwrap();
    let DirectoryFreeWitness::Active { part, .. } = &again else {
        panic!("a batch with orders")
    };
    assert_eq!(part.keys, None);
    let opening = com.verifier().unwrap().verify(&s, &lane, &ANCHOR, std::slice::from_ref(&relabelled), &PRICES, &again).unwrap();
    assert_eq!(opening.orders, [(0, None)]);
    assert_eq!(opening.fees[&0], Settled { charged: 0, refunded: order.reserved });
    // The epoch had one pair.
    assert_eq!(
        verifier.verify(&s, &lane, &ANCHOR, std::slice::from_ref(&order), &PRICES, &active).err(),
        Some(SlotBlindError::Batch(DirFreeError::WrongBatch { expected: 1, got: 0 }))
    );
}

/// A key with one coefficient of 2 in a summand is not admitted, at the full shape of the proof, where the same
/// algorithm on ternary summands is. And a ciphertext whose wrap for a member that does not release was changed,
/// under a tag made for the changed header, opens for nobody.
#[test]
fn malformed_non_ternary_registration_and_tampered_absent_wrap_rejected() {
    let epoch = Epoch {
        number: 11,
        first_slot: 5120,
        slots: EPOCH_SLOTS,
    };
    let s = Setup::new([6; 32], 16).unwrap();
    assert_eq!((s.shape, s.shape.t), (proof::Shape::standard(), 138));
    let samples = s.samples(&epoch, 3, [7; 32]);
    let (pairs, _, witness) = s.build(3, samples.clone());
    assert!(s.admit(&epoch, 3, &s.register_with(&epoch, 3, pairs, &witness)).is_ok());
    let mut bad = samples;
    bad[200][0][1][77] = 2;
    let (pairs, _, witness) = s.build(3, bad);
    assert_eq!(
        s.admit(&epoch, 3, &s.register_with(&epoch, 3, pairs, &witness)).err(),
        Some(Error::Registration(3))
    );

    let s = quick([1; 32], 20, RANK);
    let (admitted, secrets) = roster(&s);
    let id = [7; 32];
    let releases: Vec<Release> = secrets.into_iter().take(17).map(|sk| sk.release(&id)).collect();
    for (mode, tape) in [(Mode::Ramp, vec![11; 34]), (Mode::Rom48, vec![11; 32]), (Mode::RomCompact, vec![0x3c; 32])] {
        let c = s.committee(42, &admitted, 17, mode).unwrap();
        let key = c.combine(&id, &releases).unwrap();
        let tagged = |header: &[u8]| {
            let aead = ChaCha20Poly1305::new((&c.aead_key(&id, &tape)).into());
            let payload = Payload { msg: b"", aad: &c.aad(&id, header) };
            [header, &aead.encrypt(&Nonce::default(), payload).unwrap()[..]].concat()
        };
        let mut header = c.header(&id, &tape);
        let honest = tagged(&header);
        assert_eq!(honest, c.seal(&id, b"", &tape).unwrap());
        assert_eq!(key.open(&honest), Ok((tape.clone(), vec![])));
        assert_eq!(c.reopen(&id, &honest, &tape), Ok(vec![]));
        // Member 19's wrap, which no release above reads.
        *header.last_mut().unwrap() ^= 2;
        assert_eq!(key.reconstruct(&header), tape);
        let changed = tagged(&header);
        assert_eq!(key.open(&changed), Err(Error::Ciphertext));
        assert_eq!(c.reopen(&id, &changed, &tape), Err(Error::Ciphertext));
    }
}

fn dig(parts: &[&[u8]]) -> String {
    read::<16>(&mut xof(parts))
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Digests of the little-endian i32 samples, computed independently with
/// SHAKE256 and the paired Box–Muller equations.
fn normal_sampler_known_answers() {
    let sender = 15.9 / libm::sqrt(std::f64::consts::TAU);
    for (len, std, expected) in [
        (64, adaptive::compact_flood_std(27, 4), "5af6399ba3c75b1403056c2cdf92d7f4"),
        (1024, sender, "a8c2be6acb67a7b4aef74a01d4bf4bd0"),
        (1280, sender, "a5f67d938f3456c2a43da5e0803b423a"),
    ] {
        let mut samples = vec![0; len];
        cipher::normals(&mut xof(&[b"slot normal sampler"]), std, &mut samples);
        let bytes: Vec<_> = samples.into_iter().flat_map(i32::to_le_bytes).collect();
        assert_eq!(dig(&[&bytes]), expected);
    }
    assert!(std::panic::catch_unwind(|| cipher::normals(&mut xof(&[b"odd"]), sender, &mut [0; 3])).is_err());
}

/// Byte for byte what `pqtr`'s `srpw` makes (commit bd54cdf, `research/srpw`) of the same seeds, tapes and
/// identities: registrations with their proofs at the full shape, releases, ciphertexts in the three modes, the
/// members' roots, key parts and opened columns, under each of the three moduli and codes.
#[test]
fn as_the_reference_computes() {
    let mut got: Vec<(&str, String)> = Vec::new();
    // Two members at the full shape of the proof.
    let s = Setup::new([0x4b; 32], 2).unwrap();
    let epoch = Epoch {
        number: 9,
        first_slot: 700,
        slots: 2,
    };
    let (mut admitted, mut secrets) = (vec![], vec![]);
    for (i, name) in ["a.reg0", "a.reg1"].into_iter().enumerate() {
        let (reg, sk) = s.register_seeded(&epoch, i, [0x20 + i as u8; 32]).unwrap();
        got.push((name, dig(&[&reg.pairs.concat(), &reg.proof])));
        admitted.push(s.admit(&epoch, i, &reg).unwrap());
        secrets.push(sk);
    }
    let id = [0x5a; 32];
    let c = s.committee_for_batch(700, 1, &admitted, 2, Mode::Rom48).unwrap();
    let ct = c.seal(&id, b"known answer", &[0x33; 32]).unwrap();
    got.push(("a.rom48", dig(&[&ct])));
    let fulls: Vec<FullRelease> = secrets
        .iter_mut()
        .map(|sk| sk.remove(1).release_with_error(&id))
        .collect();
    let flat: Vec<u8> = fulls
        .iter()
        .flat_map(|f| [&f.z_bytes[..], &f.z_err_bytes].concat())
        .collect();
    got.push(("a.releases", dig(&[&flat])));
    let rs: Vec<Release> = fulls.iter().map(FullRelease::to_release).collect();
    assert_eq!(c.combine(&id, &rs).unwrap().decrypt(&ct).unwrap(), b"known answer");
    let c = s.committee(700, &admitted, 2, Mode::Exact128).unwrap();
    got.push(("a.exact128", dig(&[&c.seal(&id, b"known answer", &[0x34; 32]).unwrap()])));

    // Sixteen members, and a verifier with their roots alone.
    let s = quick([0x4c; 32], 16, RANK);
    let epoch = Epoch {
        number: 1,
        first_slot: 10,
        slots: 2,
    };
    let (mut admitted, mut secrets, mut all) = (vec![], vec![], vec![]);
    for i in 0..16 {
        let (reg, sk) = s.register_seeded(&epoch, i, [0x40 + i as u8; 32]).unwrap();
        all.extend(reg.pairs.concat());
        all.extend(&reg.proof);
        admitted.push(s.admit(&epoch, i, &reg).unwrap());
        secrets.push(sk);
    }
    got.push(("b.regs", dig(&[&all])));
    let trees: Vec<EpochTree> = admitted.iter().map(|a| EpochTree::new(&s, a)).collect();
    let roots: Vec<Hash> = trees.iter().map(EpochTree::root).collect();
    got.push(("b.roots", dig(&[roots.as_flattened()])));
    let mut tracker = BatchTracker::new(roots, 2).unwrap();
    let id = [0xa1; 32];
    let c = s.committee_for_batch(11, 0, &admitted, 16, Mode::Ramp).unwrap();
    let good = c.seal(&id, b"good", &[0x35; 32]).unwrap();
    got.push(("b.ramp", dig(&[&good])));
    let junk = vec![0x77; good.len()];
    let fulls: Vec<FullRelease> = secrets
        .iter_mut()
        .map(|sk| sk.remove(0).release_with_error(&id))
        .collect();
    let spec = SlotSpec {
        slot: 11,
        t: 16,
        mode: Mode::Ramp,
        id,
    };
    let cts = [(0u32, &good[..]), (1, &junk[..])];
    let w = build_directory_free_witness(&s, &trees, &admitted, 0, &spec, &cts, &fulls).unwrap();
    let DirectoryFreeWitness::Active { part, .. } = &w else {
        panic!("a batch with orders")
    };
    got.push(("b.part0", dig(&[&part.encode()])));
    assert_eq!(w.directory_witness_bytes(), 25632);
    assert_eq!(
        tracker.verify_slot(&s, &spec, &cts, &w).unwrap(),
        vec![(0, Some(b"good".to_vec())), (1, None)]
    );
    let id = [0xa2; 32];
    let c = s.committee_for_batch(12, 1, &admitted, 11, Mode::Rom48).unwrap();
    let rom = c.seal(&id, b"rom", &[0x36; 32]).unwrap();
    let fulls: Vec<FullRelease> = secrets
        .iter_mut()
        .skip(5)
        .map(|sk| sk.remove(0).release_with_error(&id))
        .collect();
    let spec = SlotSpec {
        slot: 12,
        t: 11,
        mode: Mode::Rom48,
        id,
    };
    let cts = [(4u32, &rom[..])];
    let w = build_directory_free_witness(&s, &trees, &admitted, 1, &spec, &cts, &fulls).unwrap();
    let DirectoryFreeWitness::Active {
        part,
        silent,
        releases,
        ..
    } = &w
    else {
        panic!("a batch with orders")
    };
    let cols: Vec<u8> = silent
        .iter()
        .flat_map(|c| [&c.u_bytes[..], c.path.as_flattened()].concat())
        .collect();
    let paths: Vec<u8> = releases
        .iter()
        .flat_map(|r| r.path.as_flattened().to_vec())
        .collect();
    got.push(("b.part1", dig(&[&part.encode()])));
    got.push(("b.silent", dig(&[&cols, &paths])));
    assert_eq!((silent.len(), w.directory_witness_bytes()), (5, 39232));
    assert_eq!(
        tracker.verify_slot(&s, &spec, &cts, &w).unwrap(),
        vec![(4, Some(b"rom".to_vec()))]
    );

    // One member under each of the other two moduli and codes.
    for (names, n, seed) in [(["c.reg", "c.release"], 600, 0x61), (["d.reg", "d.release"], 2048, 0x62)] {
        let s = quick([0x4d; 32], n, RANK);
        let epoch = Epoch {
            number: 2,
            first_slot: 50,
            slots: 2,
        };
        let (reg, mut sk) = s.register_seeded(&epoch, n - 1, [seed; 32]).unwrap();
        s.admit(&epoch, n - 1, &reg).unwrap();
        let f = sk.remove(1).release_with_error(&[0x5a; 32]);
        got.push((names[0], dig(&[&reg.pairs.concat(), &reg.proof])));
        got.push((names[1], dig(&[&f.z_bytes, &f.z_err_bytes])));
    }

    let want = [
        ("a.reg0", "dd8ed5c8bee1801a82f62561d57e33bf"),
        ("a.reg1", "1364385c939739319b88c76976c80132"),
        ("a.rom48", "dd4f0def793cc0685ef6dde3b1fb743f"),
        ("a.releases", "8e559d98398f482c1eff3f544464e45f"),
        ("a.exact128", "be5d443b3f036ad7f5aaf3eb2134d6f3"),
        ("b.regs", "92d8b5a85ef91b613a6f0459534bbd9a"),
        ("b.roots", "3ff5719f9c85c9d351b9b481b408deb8"),
        ("b.ramp", "5486c8ba43fc74594f7c19fd5e21542a"),
        ("b.part0", "356b429db3951a3132e951999acf62e2"),
        ("b.part1", "cf1c1ef36b13a222d7ae908ca2acdd94"),
        ("b.silent", "9c388e2feb789946673e6473f63b1bce"),
        ("c.reg", "a572816691b20f194365fa9c2eb09db4"),
        ("c.release", "c9ad2a451956c5564e0609c0878c9f89"),
        ("d.reg", "41528325910310a2b54b8af2aa0a0c5e"),
        ("d.release", "2e8cd5dbee534e2b5aa6285f1993bc44"),
    ];
    for ((name, got), (_, want)) in got.iter().zip(want) {
        assert_eq!(got, want, "{name}");
    }
    assert_eq!(got.iter().map(|g| g.0).collect::<Vec<_>>(), want.map(|w| w.0));
}

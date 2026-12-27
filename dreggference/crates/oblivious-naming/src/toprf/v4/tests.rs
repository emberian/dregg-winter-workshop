// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use std::collections::BTreeSet;

fn committee(t: u16, n: u16) -> (PublicParams, Vec<Seat>) {
    deal(7, t, n, &[42; 32]).unwrap()
}

/// `<H(seed), k>` for the sum `k` of every subset key: the value the seats' noise hides.
fn noiseless(seats: &[Seat], seed: &[u8; 32]) -> Poly {
    let mut key = vec![[0u64; DEGREE]; RANK];
    let mut seen = BTreeSet::new();
    for sub in seats.iter().flat_map(|s| &s.subshares) {
        if seen.insert(sub.subset) {
            for (k, part) in key.iter_mut().zip(sub.key.iter()) {
                add_assign(k, &lift(part));
            }
        }
    }
    inner(&hash_to_ring(seed)[..], &key)
}

fn lookup(
    p: &PublicParams,
    seats: &[Seat],
    seed: &[u8; 32],
    quorum: &[u16],
    blind_seed: u8,
) -> (BlindState, Vec<Share>) {
    let (b, state) = blind(p, seed, &[blind_seed; 32]);
    let w = RequestWitness::of(p, &state).unwrap();
    let req = VerifiedRequest::from_opening(p, &b, &w.commitment(), &w).unwrap();
    let mask = p.quorum(quorum).unwrap();
    let shares = quorum
        .iter()
        .map(|&id| {
            let entropy = [blind_seed ^ id as u8 ^ 0x5a; 32];
            seats[usize::from(id)].share(p, mask, &req, &entropy).unwrap()
        })
        .collect();
    (state, shares)
}

/// The seat's `(K, e, 0)` in `quorum`: the sums of the keys and key errors of the subsets it answers for.
fn seat_keys(seat: &Seat, quorum: u16) -> Vec<Signed> {
    let mut w = vec![[0i64; DEGREE]; 2 * RANK + 1];
    for s in seat.subshares.iter().filter(|s| owner(s.subset, quorum) == seat.id) {
        for (acc, part) in w.iter_mut().zip(s.key.iter().chain(s.err.iter())) {
            for (a, &v) in acc.iter_mut().zip(part) {
                *a += i64::from(v);
            }
        }
    }
    w
}

/// `(A^T K + e, <B, K> + E)` for `w = (K, e, E)`: the public values that `w` opens.
fn image(p: &PublicParams, b: &[Poly], w: &[Signed]) -> Vec<Poly> {
    let lifted: Vec<Poly> = w.iter().map(|s| s.map(|v| v as u64)).collect();
    let (key, rest) = lifted.split_at(RANK);
    let mut out = apply_transposed(&p.crs, key).to_vec();
    for (v, e) in out.iter_mut().zip(rest) {
        add_assign(v, e);
    }
    let mut y = inner(b, key);
    add_assign(&mut y, &rest[RANK]);
    out.push(y);
    out
}

fn copy_of(o: &ShareWitness) -> ShareWitness {
    ShareWitness {
        salt: o.salt.clone(),
        kc: o.kc.clone(),
        xc: o.xc.clone(),
        tc: o.tc.clone(),
    }
}

/// A lookup whose shares are timed: what a seat spends on a share and a reader on checking it.
fn timed_lookup(
    label: &str,
    p: &PublicParams,
    seats: &[Seat],
    seed: &[u8; 32],
    quorum: &[u16],
    blind_seed: u8,
) -> (BlindState, Vec<Share>) {
    let (b, state) = blind(p, seed, &[blind_seed; 32]);
    let w = RequestWitness::of(p, &state).unwrap();
    let req = VerifiedRequest::from_opening(p, &b, &w.commitment(), &w).unwrap();
    let mask = p.quorum(quorum).unwrap();
    let mut shares = Vec::new();
    for &id in quorum {
        let begun = std::time::Instant::now();
        let share = seats[usize::from(id)].share(p, mask, &req, &[blind_seed ^ id as u8 ^ 0x5a; 32]).unwrap();
        let proving = begun.elapsed();
        let begun = std::time::Instant::now();
        check_share(p, &state, mask, &share).unwrap();
        println!(
            "toprf v4 share proof, {label}, seat {id}: {} bytes ({} on the wire), made in {} ms, checked in {} ms",
            share.proof.proof.len(),
            share.to_bytes().len(),
            proving.as_millis(),
            begun.elapsed().as_millis()
        );
        shares.push(share);
    }
    (state, shares)
}

#[test]
fn every_quorum_rounds_to_the_noiseless_value() {
    let (p, seats) = committee(2, 3);
    assert_eq!(p.subsets(), 3);
    let seed = input_seed(b"GLOBAL", b"alice").unwrap();
    let truth = noiseless(&seats, &seed);
    let expected = round(&truth, 0).unwrap();
    for (n, quorum) in [&[0u16, 1][..], &[1, 2], &[2, 0], &[0, 1, 2]].into_iter().enumerate() {
        let (state, shares) = lookup(&p, &seats, &seed, quorum, n as u8);
        // What the reader unblinds is within the stated radius of the noiseless value.
        let mut u = [0u64; DEGREE];
        for share in &shares {
            add_assign(&mut u, &share.y);
        }
        sub_assign(&mut u, &inner(&lift_all(&state.r), &p.master_pk[..]));
        let bound = radius(p.subsets(), shares.len());
        let mut moved = false;
        for (a, b) in u.iter().zip(&truth) {
            let d = (a.wrapping_sub(*b) as i64).unsigned_abs();
            assert!(d <= bound);
            moved |= d > 1 << 20;
        }
        assert!(moved);
        assert_eq!(unblind(&p, &state, quorum, &shares).unwrap(), expected);
    }
    let other = input_seed(b"GLOBAL", b"bob").unwrap();
    let (state, shares) = lookup(&p, &seats, &other, &[0, 1], 9);
    assert_ne!(unblind(&p, &state, &[0, 1], &shares).unwrap(), expected);
    assert_ne!(input_seed(b"WEB", b"alice").unwrap(), seed);

    let (state, mut shares) = lookup(&p, &seats, &seed, &[1, 2], 11);
    assert!(unblind(&p, &state, &[1], &shares[..1]).is_err());
    assert!(unblind(&p, &state, &[1, 2], &shares[..1]).is_err());
    shares[1].seat_id = 1;
    assert!(unblind(&p, &state, &[1, 2], &shares).is_err());
    assert!(seats[0].share(&p, 0b110, &lookup_request(&p, &seed), &[0; 32]).is_err());
}

#[test]
fn a_share_is_accepted_from_its_seat_for_its_request_only() {
    let (p, seats) = committee(2, 3);
    let seed = input_seed(b"GLOBAL", b"erin").unwrap();
    let (state, shares) = lookup(&p, &seats, &seed, &[0, 2], 3);
    let expected = unblind(&p, &state, &[0, 2], &shares).unwrap();
    for share in &shares {
        check_share(&p, &state, 0b101, share).unwrap();
        let wire = share.proof.to_bytes();
        assert_eq!(ShareProof::from_prefix(&wire), Some((share.proof.clone(), &[][..])));
        assert!(ShareProof::from_prefix(&wire[..wire.len() - 1]).is_none());
        // A share is made for one quorum: in another the seat answers for other subsets.
        assert!(check_share(&p, &state, 0b111, share).is_err());
    }
    let refused = |seat_id: u16, edit: &dyn Fn(&mut Share)| {
        let mut bad = shares.clone();
        edit(&mut bad[usize::from(seat_id != 0)]);
        assert_eq!(
            unblind(&p, &state, &[0, 2], &bad).map_err(|e| matches!(e, ToprfError::CorruptSeatShare { seat_id: s, .. } if s == seat_id)),
            Err(true)
        );
    };
    // A share moved by one, by more than the noise, by half the modulus in one coefficient and in
    // every coefficient; another commitment; a changed and a shortened proof.
    refused(0, &|s| s.y[0] = s.y[0].wrapping_add(1));
    refused(2, &|s| s.y[255] = s.y[255].wrapping_add(1 << 40));
    refused(2, &|s| s.y[7] = s.y[7].wrapping_add(1 << 63));
    refused(0, &|s| s.y = s.y.map(|v| v.wrapping_add(1 << 63)));
    refused(0, &|s| s.proof.c[0] ^= 1);
    refused(2, &|s| {
        let at = s.proof.proof.len() / 2;
        s.proof.proof[at] ^= 1;
    });
    refused(0, &|s| {
        s.proof.proof.pop();
    });
    // The share of another request, and of the same request made by a seat
    // that holds other keys.
    let (other, others) = lookup(&p, &seats, &seed, &[0, 2], 4);
    assert!(check_share(&p, &state, 0b101, &others[0]).is_err());
    check_share(&p, &other, 0b101, &others[0]).unwrap();
    let (q, strangers) = deal(7, 2, 3, &[43; 32]).unwrap();
    assert_ne!(q.key_commit(), p.key_commit());
    let w = RequestWitness::of(&p, &state).unwrap();
    let req = VerifiedRequest::from_opening(&p, &state.b, &w.commitment(), &w).unwrap();
    assert!(strangers[0].share(&p, 0b101, &req, &[1; 32]).is_err());

    // A seat read back from its private bytes answers with the same keys.
    let bytes = seats[2].export_private();
    assert_eq!(bytes.len(), 60 + 2 * (2 + 2 * DIM) + 32);
    let again = Seat::from_private(&p, &bytes).unwrap();
    let mut both = shares.clone();
    both[1] = again.share(&p, 0b101, &req, &[9; 32]).unwrap();
    assert_ne!(both[1], shares[1]);
    assert_eq!(unblind(&p, &state, &[0, 2], &both).unwrap(), expected);
    assert!(Seat::from_private(&q, &bytes).is_none());
    assert!(Seat::from_private(&p, &bytes[..bytes.len() - 1]).is_none());
    // One key coefficient changed: the subset's verification key no longer matches.
    let mut wrong = bytes.to_vec();
    wrong[62] = (wrong[62] + 1) % 3;
    assert!(Seat::from_private(&p, &wrong).is_none());
}

#[test]
fn the_share_circuit_accepts_what_the_relation_does() {
    assert_eq!(
        share::artifact().map(|a| a.0),
        Some((169_257, 108_325, 4 * (DIM + DEGREE) + 3 * DIM, 0, 0))
    );
    let (p, seats) = committee(2, 3);
    let seed = input_seed(b"GLOBAL", b"dave").unwrap();
    let (b, _) = blind(&p, &seed, &[6; 32]);
    let quorum = p.quorum(&[0, 1]).unwrap();
    let seat = &seats[1];
    // The seat's keys, with a noise that touches both ends of its range.
    let bound = SMUDGE_BOUND as i64;
    let mut w = seat_keys(seat, quorum);
    w[2 * RANK] = smudge(&mut XofRng::from_seed([8; 32])).map(|v| v as i64);
    w[2 * RANK][0] = bound;
    w[2 * RANK][1] = -bound;
    let target = image(&p, &b[..], &w);
    assert_eq!(target[..RANK], p.effective_seat_vk(quorum, seat.id)[..]);
    let statement = [5u8; 32];
    let opening = ShareWitness::of(&p, &b[..], &target, &w, [1; 32]).unwrap();
    let public = SharePublic::derive(&p, &b[..], &target, &statement, &opening.commitment());
    assert_eq!(public.words().len(), 7 + 2 * (DIM + DEGREE) + 3 * DIM);
    assert!(public.holds(&opening));
    assert!(share::circuit_accepts(&public.words(), &opening));
    // The carries of two subset keys stay near the offset.
    assert!(opening.tc.iter().all(|t| t.abs_diff(1 << 18) < 1024));
    assert!(opening.tc.iter().any(|&t| t != 1 << 18));

    // The public words alone: another sum, another commitment.
    let mut words = public.words();
    words[5] ^= 1;
    assert!(!share::circuit_accepts(&words, &opening));
    let mut words = public.words();
    words[2] ^= 1 << 40;
    assert!(!share::circuit_accepts(&words, &opening));

    // An opening changed in one place, under its own commitment and the
    // challenge drawn from it: only the check on that place can refuse it.
    let refused = |edit: &dyn Fn(&mut ShareWitness)| {
        let mut bad = copy_of(&opening);
        edit(&mut bad);
        let public = SharePublic::derive(&p, &b[..], &target, &statement, &bad.commitment());
        assert!(!public.holds(&bad));
        assert!(!share::circuit_accepts(&public.words(), &bad));
    };
    // A key coordinate, a key error, a noise coefficient and a carry, each by one.
    refused(&|o| o.kc[0] ^= 1);
    refused(&|o| o.kc[DIM - 1] ^= 1);
    refused(&|o| o.xc[1000] ^= 1);
    refused(&|o| o.xc[DIM + 7] ^= 1);
    refused(&|o| o.tc[77] ^= 1);
    refused(&|o| o.tc[DIM + DEGREE - 1] ^= 1);
    // Codes outside their ranges: a ninth bit of a key code and of a key error, a noise code of
    // 2^31 + 1, a 33rd bit and a top bit of one, a carry of twenty bits.
    refused(&|o| o.kc[2000] |= 256);
    refused(&|o| o.xc[5] |= 256);
    refused(&|o| o.xc[DIM] += 1);
    refused(&|o| o.xc[DIM + 3] |= 1 << 32);
    refused(&|o| o.xc[DIM + 3] |= 1 << 63);
    refused(&|o| o.tc[3000] |= 1 << 19);

    // A noise coefficient set by hand, in the share and in the opening, with the carry of its row
    // or a neighbour of it: accepted at each end of the range, refused one past it and at 2^31.
    let forced = |at: usize, value: i64| -> bool {
        let mut wide = w.clone();
        wide[2 * RANK][at] = value;
        let far = image(&p, &b[..], &wide);
        [-1i64, 0, 1].iter().any(|&dt| {
            let mut o = copy_of(&opening);
            o.xc[DIM + at] = (value + bound) as u64;
            o.tc[DIM + at] = (o.tc[DIM + at] as i64 + dt) as u64;
            let public = SharePublic::derive(&p, &b[..], &far, &statement, &o.commitment());
            let held = public.holds(&o);
            assert_eq!(share::circuit_accepts(&public.words(), &o), held);
            held
        })
    };
    assert!(forced(5, bound));
    assert!(forced(5, -bound));
    assert!(!forced(5, bound + 1));
    assert!(!forced(5, -bound - 1));
    assert!(!forced(5, 1 << 31));
    assert!(ShareWitness::of(&p, &b[..], &target, &w, [1; 32]).is_ok());
    for excess in [bound + 1, -bound - 1, 1 << 31, 1 << 51] {
        let mut wide = w.clone();
        wide[2 * RANK][5] = excess;
        let far = image(&p, &b[..], &wide);
        assert!(ShareWitness::of(&p, &b[..], &far, &wide, [1; 32]).is_err());
    }

    // The share of the finding: 2^63 added to every coefficient. The seat's own keys and noise
    // do not open it, and with their codes the relation fails whatever the carries are.
    let mut moved = target.clone();
    moved[RANK] = moved[RANK].map(|v| v.wrapping_add(1 << 63));
    assert!(ShareWitness::of(&p, &b[..], &moved, &w, [1; 32]).is_err());
    for carry in [None, Some(0u64), Some(1 << 18), Some((1 << 19) - 1)] {
        let mut forged = copy_of(&opening);
        if let Some(c) = carry {
            forged.tc[DIM..].fill(c);
        }
        let public = SharePublic::derive(&p, &b[..], &moved, &statement, &forged.commitment());
        assert!(!public.holds(&forged));
        assert!(!share::circuit_accepts(&public.words(), &forged));
    }

    // Key coefficients at the ends of their range are opened, and one past either end is not.
    let mut edge = w.clone();
    edge[0][0] = -128;
    edge[1][255] = 127;
    edge[RANK][3] = 127;
    edge[2 * RANK - 1][0] = -128;
    let wide = image(&p, &b[..], &edge);
    let o = ShareWitness::of(&p, &b[..], &wide, &edge, [2; 32]).unwrap();
    let public = SharePublic::derive(&p, &b[..], &wide, &statement, &o.commitment());
    assert!(public.holds(&o));
    assert!(share::circuit_accepts(&public.words(), &o));
    for (part, value) in [(0, 128), (0, -129), (RANK, 128), (RANK, -129)] {
        let mut past = edge.clone();
        past[part][9] = value;
        assert!(ShareWitness::of(&p, &b[..], &image(&p, &b[..], &past), &past, [2; 32]).is_err());
    }

    // Ten seats, every key and key-error coefficient at an end of its range and every noise
    // coefficient at its bound: the carries stay in their words.
    let (p, _) = deal(9, 5, 10, &[3; 32]).unwrap();
    let b = p.master_pk.clone();
    let mut w: Vec<Signed> = (0..2 * RANK)
        .map(|i| std::array::from_fn(|c| if (i * 7 + c * 13) % 3 == 0 { -128 } else { 127 }))
        .collect();
    w.push([bound; DEGREE]);
    let target = image(&p, &b[..], &w);
    let o = ShareWitness::of(&p, &b[..], &target, &w, [3; 32]).unwrap();
    assert!(SharePublic::derive(&p, &b[..], &target, &[9; 32], &o.commitment()).holds(&o));
    let widest = o.tc.iter().map(|t| t.abs_diff(1 << 18)).max().unwrap();
    println!("toprf v4 share carries of the largest keys: within {widest} of the offset (word range 2^18)");
    assert!(widest < 196_611);
}

#[test]
fn a_share_proof_refuses_the_moved_share_and_a_wide_noise() {
    let (p, seats) = committee(2, 3);
    let seed = input_seed(b"GLOBAL", b"alice").unwrap();
    let ids = [0u16, 1];
    let (state, shares) = timed_lookup("2 of 3", &p, &seats, &seed, &ids, 9);
    let quorum = p.quorum(&ids).unwrap();
    let out = unblind(&p, &state, &ids, &shares).unwrap();
    assert_eq!(out, round(&noiseless(&seats, &seed), 0).unwrap());

    // The share of seat 1 moved by 2^63 in every coefficient, with the proof of the honest share.
    let seat = &seats[1];
    let mut moved = shares[1].clone();
    moved.y = moved.y.map(|v| v.wrapping_add(1 << 63));
    assert!(check_share(&p, &state, quorum, &moved).is_err());
    assert!(matches!(
        unblind(&p, &state, &ids, &[shares[0].clone(), moved.clone()]),
        Err(ToprfError::CorruptSeatShare { seat_id: 1, .. })
    ));
    // The seat's witness for the honest share: its keys, and the noise it added.
    let mut w = seat_keys(seat, quorum);
    let key: Vec<Poly> = w[..RANK].iter().map(|k| k.map(|v| v as u64)).collect();
    let mut noise = shares[1].y;
    sub_assign(&mut noise, &inner(&state.b[..], &key));
    w[2 * RANK] = noise.map(|v| v as i64);
    let mut target = p.effective_seat_vk(quorum, seat.id).to_vec();
    target.push(shares[1].y);
    let request = p.statement(&state.b[..]);
    let honest_statement = share_statement(&request, quorum, seat.id, &shares[1].y);
    let moved_statement = share_statement(&request, quorum, seat.id, &moved.y);
    // No proof can be made for the moved share from the seat's keys: with its own noise, with no
    // noise and with the largest.
    let mut moved_target = target.clone();
    moved_target[RANK] = moved.y;
    for guess in [None, Some(0), Some(SMUDGE_BOUND as i64), Some(-(SMUDGE_BOUND as i64))] {
        let mut attempt = w.clone();
        if let Some(g) = guess {
            attempt[2 * RANK] = [g; DEGREE];
        }
        assert!(share::prove(&p, &state.b[..], &moved_target, &moved_statement, &attempt, &[7; 32]).is_err());
    }
    // What the old forgery did: the honest witness, bound to the statement of the moved share.
    // The proof exists, and it is a proof of neither share.
    let crossed = share::prove(&p, &state.b[..], &target, &moved_statement, &w, &[8; 32]).unwrap();
    for y in [moved.y, shares[1].y] {
        let forged = Share {
            seat_id: seat.id,
            y,
            proof: crossed.clone(),
        };
        assert!(check_share(&p, &state, quorum, &forged).is_err());
    }
    // The same witness under its own statement is the seat's honest answer again.
    let again = Share {
        seat_id: seat.id,
        y: shares[1].y,
        proof: share::prove(&p, &state.b[..], &target, &honest_statement, &w, &[8; 32]).unwrap(),
    };
    check_share(&p, &state, quorum, &again).unwrap();
    assert_ne!(again.proof, shares[1].proof);

    // A noise of 2^31, of 2^51 and of one more than the bound in one coefficient: no proof is
    // made for it, and the share with the honest proof is refused.
    for wide in [1i64 << 31, 1 << 51, SMUDGE_BOUND as i64 + 1] {
        let mut noisy = w.clone();
        noisy[2 * RANK][0] = wide;
        let far = image(&p, &state.b[..], &noisy);
        assert_eq!(far[..RANK], target[..RANK]);
        let statement = share_statement(&request, quorum, seat.id, &far[RANK]);
        assert!(share::prove(&p, &state.b[..], &far, &statement, &noisy, &[7; 32]).is_err());
        let forged = Share {
            seat_id: seat.id,
            y: far[RANK],
            proof: shares[1].proof.clone(),
        };
        assert!(check_share(&p, &state, quorum, &forged).is_err());
    }

    // Five of ten: every share is checked and the reader rounds to the noiseless value.
    let (p, seats) = deal(9, 5, 10, &[3; 32]).unwrap();
    assert_eq!(p.subsets(), 210);
    let ids = [0u16, 2, 4, 6, 9];
    let (state, shares) = timed_lookup("5 of 10", &p, &seats, &seed, &ids, 4);
    assert_eq!(
        unblind(&p, &state, &ids, &shares).unwrap(),
        round(&noiseless(&seats, &seed), 0).unwrap()
    );
    let wire: usize = shares.iter().map(|s| s.to_bytes().len()).sum();
    println!(
        "toprf v4 shares of a quorum of five: {wire} bytes; an issuance frame with them holds {} more and is read up to {}",
        8 + 2 + 32 + issuance::PK + 32 + 8 * DIM,
        super::super::MAX_ISSUE_BYTES
    );
}

fn lookup_request(p: &PublicParams, seed: &[u8; 32]) -> VerifiedRequest {
    let (b, state) = blind(p, seed, &[77; 32]);
    let w = RequestWitness::of(p, &state).unwrap();
    VerifiedRequest::from_opening(p, &b, &w.commitment(), &w).unwrap()
}

#[test]
fn the_request_relation_holds_for_the_opening_only() {
    let (p, _) = committee(1, 1);
    let seed = input_seed(b"GLOBAL", b"bob").unwrap();
    let (b, state) = blind(&p, &seed, &[5; 32]);
    let w = RequestWitness::of(&p, &state).unwrap();
    let c = w.commitment();
    let public = RequestPublic::derive(&p, &b, &c);
    assert_eq!(public.words().len(), 7 + 5 * DIM);
    assert!(public.holds(&w));
    // Carries have deviation about 13 around the offset.
    assert!(w.tb.iter().all(|t| (16..240).contains(t)));
    assert!(w.tb.iter().any(|&t| t != 128));

    // The same opening does not open a request that differs in one coefficient,
    // nor one that is no sum of the three parts at all.
    let mut other = b.clone();
    other[3][17] = other[3][17].wrapping_add(1 << 63);
    assert!(!RequestPublic::derive(&p, &other, &c).holds(&w));
    assert!(VerifiedRequest::from_opening(&p, &other, &c, &w).is_none());
    let mut free = zero();
    free[0][0] = 1 << 20;
    assert!(VerifiedRequest::from_opening(&p, &free, &c, &w).is_none());

    // A changed code or carry no longer matches the commitment, and under its
    // own commitment (so a fresh challenge) the equation fails.
    let change = |edit: &dyn Fn(&mut RequestWitness)| {
        let mut bad = RequestWitness {
            seed: w.seed.clone(),
            xi: w.xi.clone(),
            tb: w.tb.clone(),
        };
        edit(&mut bad);
        assert!(!public.holds(&bad));
        assert!(!RequestPublic::derive(&p, &b, &bad.commitment()).holds(&bad));
    };
    change(&|w| w.xi[0] ^= 1);
    change(&|w| w.xi[1000] ^= 2);
    change(&|w| w.xi[DIM - 1] ^= 4);
    change(&|w| w.tb[77] ^= 1);
    change(&|w| w.seed[0] ^= 1);
}

#[test]
fn hash_blocks_and_pinned_keys() {
    let seed = [3u8; 32];
    let h = hash_to_ring(&seed);
    // Coordinate 17 * 180 = 3060 is coefficient 244 of the last polynomial.
    let mut block = [0u8; 136];
    tshake_into(&[b"DRGTOPRF/H/v4", &180u64.to_le_bytes(), &seed], &mut block);
    assert_eq!(h[11][244], u64::from_le_bytes(block[..8].try_into().unwrap()));
    assert_eq!(h[11][255], u64::from_le_bytes(block[88..96].try_into().unwrap()));
    tshake_into(&[b"DRGTOPRF/H/v4", &0u64.to_le_bytes(), &seed], &mut block);
    assert_eq!(h[0][16], u64::from_le_bytes(block[128..].try_into().unwrap()));

    let (p, seats) = committee(2, 3);
    assert_eq!(seats.iter().map(|s| s.subshares.len()).collect::<Vec<_>>(), [2, 2, 2]);
    let bytes = p.to_bytes();
    assert_eq!(bytes.len(), 20 + 8 * DIM + 3 * (2 + 8 * DIM + issuance::PK));
    assert_eq!(PublicParams::from_pinned_bytes(&bytes, p.key_commit()).unwrap(), p);
    assert!(PublicParams::from_pinned_bytes(&bytes, &[0; 50]).is_none());
    // A key that is not the sum of its parts is refused even under its own pin.
    let mut wrong = bytes.clone();
    wrong[20] ^= 1;
    assert!(PublicParams::from_pinned_bytes(&wrong, &tshake50(&[VK_COMMIT_TAG, &wrong])).is_none());
    assert!(PublicParams::from_pinned_bytes(&bytes[..bytes.len() - 1], p.key_commit()).is_none());
    assert!(deal(1, 0, 3, &[0; 32]).is_err());
    assert!(deal(1, 4, 3, &[0; 32]).is_err());
    assert!(deal(1, 1, 11, &[0; 32]).is_err());
}

#[test]
fn rounding_refuses_what_the_noise_could_move() {
    let r = radius(252, 10);
    assert_eq!(r, 252 * 6144 + 10 * (1 << 30));
    // The largest committee still leaves all but 2^-20 of each lookup's range clear.
    assert!(256 * 4 * u128::from(r) < 1 << 44);
    let mut u = [0u64; DEGREE];
    assert_eq!(round(&u, r).unwrap(), [0; OUTPUT_BYTES]);
    let mut at = |z: u64| {
        u[9] = z;
        round(&u, r)
    };
    let refused = Err(ToprfError::AmbiguousRounding);
    let mut one = [0; OUTPUT_BYTES];
    one[1] = 2;
    assert_eq!(at((1 << 62) - r - 1).unwrap(), [0; OUTPUT_BYTES]);
    assert_eq!(at((1 << 62) - r), refused);
    assert_eq!(at(1 << 62), refused);
    assert_eq!(at((1 << 62) + r - 1), refused);
    assert_eq!(at((1 << 62) + r).unwrap(), one);
    assert_eq!(at((3 << 62) - r - 1).unwrap(), one);
    assert_eq!(at((3 << 62) - r), refused);
    assert_eq!(at(3 << 62), refused);
    assert_eq!(at((3 << 62) + r).unwrap(), [0; OUTPUT_BYTES]);
    assert_eq!(at(u64::MAX).unwrap(), [0; OUTPUT_BYTES]);

    let mut rng = XofRng::from_seed([1; 32]);
    let e = smudge(&mut rng);
    assert!(e.iter().all(|&v| (v as i64).unsigned_abs() <= SMUDGE_BOUND));
    assert!(e.iter().any(|&v| (v as i64).unsigned_abs() > SMUDGE_BOUND / 8));
    let short = ternary(&mut rng);
    assert!(short.iter().all(|v| (-1..=1).contains(v)));
    for value in [-1i8, 0, 1] {
        assert!(short.contains(&value));
    }
}

#[test]
fn the_circuit_accepts_what_the_relation_does() {
    assert_eq!(request::artifact().map(|a| a.0), Some((169_100, 129_160, 4 * DIM, 0, 0)));
    let (p, _) = committee(1, 1);
    let seed = input_seed(b"GLOBAL", b"dave").unwrap();
    let (b, state) = blind(&p, &seed, &[6; 32]);
    let w = RequestWitness::of(&p, &state).unwrap();
    let public = RequestPublic::derive(&p, &b, &w.commitment());
    assert!(public.holds(&w));
    assert!(request::circuit_accepts(&public.words(), &w));

    // The public words alone: another sum, another commitment.
    let mut words = public.words();
    words[5] ^= 1;
    assert!(!request::circuit_accepts(&words, &w));
    let mut words = public.words();
    words[2] ^= 1 << 40;
    assert!(!request::circuit_accepts(&words, &w));

    // An opening changed in one place, under its own commitment and the
    // challenge drawn from it: only the check on that place can refuse it.
    let refused = |edit: &dyn Fn(&mut RequestWitness)| {
        let mut bad = RequestWitness {
            seed: w.seed.clone(),
            xi: w.xi.clone(),
            tb: w.tb.clone(),
        };
        edit(&mut bad);
        let public = RequestPublic::derive(&p, &b, &bad.commitment());
        assert!(!public.holds(&bad));
        assert!(!request::circuit_accepts(&public.words(), &bad));
    };
    let at = |want: u64| w.xi.iter().position(|&x| x & 3 == want).unwrap();
    // A coordinate of r: zero to one, one to zero, a sign.
    refused(&|o| o.xi[at(0)] |= 1);
    refused(&|o| o.xi[at(1)] &= !1);
    refused(&|o| o.xi[at(1)] |= 2);
    // A coordinate of e (zero or not), a carry, the seed.
    refused(&|o| o.xi[DIM - 1] ^= if o.xi[DIM - 1] & 4 == 0 { 4 } else { o.xi[DIM - 1] & 12 });
    refused(&|o| o.tb[77] ^= 1);
    refused(&|o| o.seed[31] ^= 0x80);
    // Codes and carries outside their alphabets: a negative zero of r and of e,
    // a fifth bit, a top bit, a carry of nine bits.
    refused(&|o| o.xi[at(0)] |= 2);
    refused(&|o| o.xi[at(0)] = o.xi[at(0)] & 3 | 8);
    refused(&|o| o.xi[2000] |= 16);
    refused(&|o| o.xi[2000] |= 1 << 63);
    refused(&|o| o.tb[3000] += 256);
}

#[test]
fn a_request_proof_is_accepted_for_its_request_only() {
    let (p, seats) = committee(2, 3);
    let seed = input_seed(b"GLOBAL", b"carol").unwrap();
    let (_, state) = blind(&p, &seed, &[21; 32]);
    let begun = std::time::Instant::now();
    let proven = prove(&p, &state, &[9; 32]).unwrap();
    let proving = begun.elapsed();
    let begun = std::time::Instant::now();
    let req = VerifiedRequest::from_proof(&p, &proven).unwrap();
    let (_, circuit, run) = request::artifact().unwrap();
    println!(
        "toprf v4 request proof: {} bytes, proved in {} ms, verified in {} ms; circuit {circuit} bytes, run {run} bytes",
        proven.proof.len(),
        proving.as_millis(),
        begun.elapsed().as_millis()
    );

    // Two seats answer the proved request and the reader unblinds the directory's value.
    let mask = p.quorum(&[0, 2]).unwrap();
    let shares: Vec<Share> = [0u16, 2]
        .iter()
        .map(|&id| seats[usize::from(id)].share(&p, mask, &req, &[id as u8; 32]).unwrap())
        .collect();
    assert_eq!(
        unblind(&p, &state, &[0, 2], &shares).unwrap(),
        round(&noiseless(&seats, &seed), 0).unwrap()
    );

    // Another request, another commitment, a shortened proof, another committee.
    let mut other = proven.clone();
    other.b[5][200] = other.b[5][200].wrapping_add(1);
    assert!(VerifiedRequest::from_proof(&p, &other).is_err());
    let mut other = proven.clone();
    other.c[31] ^= 0x80;
    assert!(VerifiedRequest::from_proof(&p, &other).is_err());
    let mut other = proven.clone();
    other.proof.truncate(proven.proof.len() - 1);
    assert!(VerifiedRequest::from_proof(&p, &other).is_err());
    let (q, _) = deal(8, 2, 3, &[42; 32]).unwrap();
    assert!(VerifiedRequest::from_proof(&q, &proven).is_err());
    assert!(prove(&q, &state, &[9; 32]).is_err());
}

/// Components of the paper's two-of-three lookup, without proof or ticket
/// costs. The wire benchmark measures those separately with the same quorum.
#[test]
#[ignore = "paper component timings, use --profile measure"]
fn directory_arithmetic_costs() {
    println!("COST debug assertions {}", cfg!(debug_assertions));
    fn timed<T>(name: &str, f: impl FnOnce() -> T) -> T {
        let t = std::time::Instant::now();
        let out = std::hint::black_box(f());
        println!("COST toprf.{name} = {:.6} ms", t.elapsed().as_secs_f64() * 1e3);
        out
    }
    let (p, seats) = committee(2, 3);
    let seed = input_seed(b"GLOBAL", b"alice").unwrap();
    let (b, state) = timed("blind", || blind(&p, &seed, &[21; 32]));
    let w = RequestWitness::of(&p, &state).unwrap();
    let c = w.commitment();
    let public = timed("public_vector", || RequestPublic::derive(&p, &b, &c));
    assert!(public.holds(&w));
    let quorum = p.quorum(&[0, 1]).unwrap();
    let mut sum = [0u64; DEGREE];
    for seat in &seats[..2] {
        let mut key = vec![[0u64; DEGREE]; RANK];
        for sub in seat.subshares.iter().filter(|s| owner(s.subset, quorum) == seat.id) {
            for (k, part) in key.iter_mut().zip(sub.key.iter()) {
                add_assign(k, &lift(part));
            }
        }
        let mut rng = XofRng::from_seed([seat.id as u8; 32]);
        let y = timed("share_inner_and_noise", || {
            let mut y = inner(&b[..], &key);
            add_assign(&mut y, &smudge(&mut rng));
            y
        });
        add_assign(&mut sum, &y);
    }
    let value = timed("unblind_and_round", || {
        sub_assign(&mut sum, &inner(&lift_all(&state.r), &p.master_pk[..]));
        round(&sum, radius(p.subsets(), 2)).unwrap()
    });
    assert_eq!(value, round(&noiseless(&seats, &seed), 0).unwrap());
}

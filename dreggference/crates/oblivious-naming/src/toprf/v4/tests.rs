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
) -> (BlindState, Vec<(u16, Poly)>) {
    let (b, state) = blind(p, seed, &[blind_seed; 32]);
    let w = RequestWitness::of(p, &state).unwrap();
    let req = VerifiedRequest::from_opening(p, &b, &w.commitment(), &w).unwrap();
    let mask = p.quorum(quorum).unwrap();
    let shares = quorum
        .iter()
        .map(|&id| {
            let entropy = [blind_seed ^ id as u8 ^ 0x5a; 32];
            (id, seats[usize::from(id)].share(p, mask, &req, &entropy).unwrap())
        })
        .collect();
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
        for (_, y) in &shares {
            add_assign(&mut u, y);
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
    shares[1].0 = 1;
    assert!(unblind(&p, &state, &[1, 2], &shares).is_err());
    assert!(seats[0].share(&p, 0b110, &lookup_request(&p, &seed), &[0; 32]).is_err());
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
    assert_eq!(bytes.len(), 20 + 8 * DIM + 3 * (2 + 8 * DIM));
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

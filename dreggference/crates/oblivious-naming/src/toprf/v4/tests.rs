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
        assert_eq!(share.proof.challenge.iter().filter(|&&c| c != 0).count(), share::WEIGHT);
        assert_eq!(ShareProof::from_bytes(&share.proof.to_bytes()).as_ref(), Some(&share.proof));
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
    // A share moved by one, by more than the noise, a response out of range,
    // a response moved inside its range, another challenge.
    refused(0, &|s| s.y[0] = s.y[0].wrapping_add(1));
    refused(2, &|s| s.y[255] = s.y[255].wrapping_add(1 << 40));
    refused(2, &|s| s.proof.responses[24][3] = i64::MIN);
    refused(0, &|s| s.proof.responses[0][0] += 1);
    refused(0, &|s| s.proof.challenge = [0; DEGREE]);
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
    assert_eq!(bytes.len(), 60 + 2 * (2 + 2 * DIM));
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

    // Every threshold of ten seats: the masks cover a seat that answers for
    // all its subsets with the largest keys and noise.
    for t in [1u16, 5, 10] {
        let (p, seats) = deal(9, t, 10, &[3; 32]).unwrap();
        let n = seats[0].subshares.len() as i64;
        let mut w = vec![[n; DEGREE]; 2 * RANK];
        w.push([SMUDGE_BOUND as i64; DEGREE]);
        let b = p.master_pk.clone();
        let first = share::prove(&p, &b[..], &[9; 32], &w, &[t as u8; 32]).unwrap();
        assert_ne!(first, share::prove(&p, &b[..], &[9; 32], &w, &[10 + t as u8; 32]).unwrap());
        w[0][0] = n + 1;
        assert!(share::prove(&p, &b[..], &[9; 32], &w, &[t as u8; 32]).is_err());
    }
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
    assert!(!cfg!(debug_assertions));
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

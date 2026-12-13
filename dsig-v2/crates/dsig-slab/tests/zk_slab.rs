//! The zero-knowledge spine end to end on a word system with its wiring: honest proofs
//! verify under both `Everyday80` (default) and `Standard128` (`QROM-128`), and a wrong wire,
//! wrong public input, tampered `mu_blind`, swapped commitment, swapped trace opening, non-zero
//! trace `U_k`, bad PoW nonce, flipped Merkle leaf/sibling, and profile downgrade are each rejected.

use dsig_binfield::{BinExt, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::wiring::{Wiring, WiringZk};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordLin, WordSystem};
use dsig_slab::zk::{ZkCoProver, ZkSlabError, ZkSlabProver, ZkSlabVerifier};

struct Setup {
    sys: WordSystem,
    layout: Layout,
    inputs: Vec<u64>,
    witness: Vec<u64>,
}

fn setup() -> Setup {
    // 32 words (`word_vars = 5`, `segment_vars = 12`, `b = 1` blinding half has `2048` bits so
    // two runs on the same segment comfortably span `640` bits).
    let mut sys = WordSystem::new(32);
    let mut rng = XofRng::from_seed([4; 32]);
    let inputs: Vec<u64> = (0..8).map(|_| rng.next_u64()).collect();
    let mut witness = vec![0u64; 32];
    witness[..8].copy_from_slice(&inputs);
    for r in 8..31usize {
        let a = (r - 8) % 8;
        let b = (r - 5) % r;
        let rot = ((r * 5) % 63 + 1) as u8;
        sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b),
            &WordLin::word(r).xor_with(&WordLin::shifted(a, ShiftOp::Rotr64(rot))),
        );
        witness[r] = (witness[a] & witness[b]) ^ witness[a].rotate_right(u32::from(rot));
    }
    witness[31] = witness[8];
    assert!(sys.eval_check(&witness));
    let layout = Layout::new(&[("prog", sys.segment_vars())]).unwrap();
    Setup { sys, layout, inputs, witness }
}

fn wiring(s: &Setup, co: &WordAndZkCo<'_>, public: &[u64]) -> Wiring {
    let mut w = Wiring::default();
    w.equal_run(co.bit_position(&s.layout, 8, 0), co.bit_position(&s.layout, 31, 0), 64);
    for (r, &val) in public.iter().enumerate() {
        w.fix_word(co.bit_position(&s.layout, r, 0), val, 64);
    }
    w
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tamper {
    None,
    MuBlind,
    /// The opening handed to `finish` carries another proof's commitment (committed after challenges).
    Commitments,
    /// The unified trace opening comes from another proof of the same statement.
    TraceOpening,
    /// Non-zero trace element injected into `U_k`.
    NonZeroTraceU,
    /// Corrupted PoW grinding nonce.
    BadPow,
    /// Flipped word in opened Merkle leaf.
    FlippedLeaf,
    /// Flipped byte in Merkle sibling.
    FlippedSibling,
    /// The coprocessor runs twice on the same segment.
    TwiceOnOneSegment,
}

fn prove_once(s: &Setup, data: &[u64], public: &[u64], profile: BinZkProfile, seed: u8) -> dsig_slab::zk::ZkOpening {
    let co = WordAndZkCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(s, &co, public);
    let wz = WiringZk(&w);
    let shapes = vec![co.mask_degrees(&s.layout), wz.mask_degrees(&s.layout)];
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut p = ZkSlabProver::commit_with_profile(s.layout.clone(), data, &shapes, b"stmt", profile, &mut rng, &mut t).unwrap();
    p.run(&co, &mut rng, &mut t).unwrap();
    p.run(&wz, &mut rng, &mut t).unwrap();
    p.open(&mut t).unwrap()
}

fn run(s: &Setup, data: Vec<u64>, public: &[u64], tamper_mu: bool) -> Result<(usize, usize), String> {
    run_t(s, data, public, BinZkProfile::Everyday80, if tamper_mu { Tamper::MuBlind } else { Tamper::None })
}

fn run_t(
    s: &Setup,
    data: Vec<u64>,
    public: &[u64],
    profile: BinZkProfile,
    tamper: Tamper,
) -> Result<(usize, usize), String> {
    let co = WordAndZkCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(s, &co, public);
    let wz = WiringZk(&w);
    let twice = tamper == Tamper::TwiceOnOneSegment;
    let mut shapes = vec![co.mask_degrees(&s.layout)];
    if twice {
        shapes.push(co.mask_degrees(&s.layout));
    }
    shapes.push(wz.mask_degrees(&s.layout));
    let mut rng = XofRng::from_seed([9; 32]);
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut p = if profile == BinZkProfile::Everyday80 {
        ZkSlabProver::commit(s.layout.clone(), &data, &shapes, b"stmt", &mut rng, &mut t).unwrap()
    } else {
        ZkSlabProver::commit_with_profile(s.layout.clone(), &data, &shapes, b"stmt", profile, &mut rng, &mut t).unwrap()
    };
    let cp = p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit: {e:?}"))?;
    let cp2 = match twice {
        true => Some(p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit again: {e:?}"))?),
        false => None,
    };
    let wp = p.run(&wz, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
    let mut opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;

    // Check canonical wire roundtrip on the honest opening.
    let opening_bytes = opening.to_bytes();
    assert_eq!(opening_bytes.len(), opening.byte_len());
    assert_eq!(dsig_slab::zk::ZkOpening::from_bytes(&opening_bytes), Some(opening.clone()));
    assert_eq!(opening.profile(), profile);

    let opening_size = opening.byte_len();
    let total_size = cp.byte_len() + wp.byte_len() + opening_size;
    let setup_opening = opening.clone();
    match tamper {
        Tamper::None | Tamper::TwiceOnOneSegment => {}
        Tamper::MuBlind => opening.mu_blind += BinExt::ONE,
        Tamper::Commitments => opening.commitment = prove_once(s, &data, public, profile, 21).commitment,
        Tamper::TraceOpening => opening.trace = prove_once(s, &data, public, profile, 22).trace,
        Tamper::NonZeroTraceU => opening.trace.u_trace[5] ^= dsig_binfield::gf64::trace_one_elem(),
        Tamper::BadPow => opening.trace.ligero.pow_nonce ^= 1,
        Tamper::FlippedLeaf => opening.trace.ligero.opened_cols[0] ^= GF2_64::ONE,
        Tamper::FlippedSibling => opening.trace.ligero.siblings[0] ^= 1,
    }
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut v = if profile == BinZkProfile::Everyday80 {
        ZkSlabVerifier::new(s.layout.clone(), &shapes, &setup_opening, b"stmt", &mut t).unwrap()
    } else {
        ZkSlabVerifier::new_with_profile(s.layout.clone(), &shapes, &setup_opening, b"stmt", profile, &mut t).unwrap()
    };
    v.run(&co, &cp, &mut t).map_err(|e| format!("circuit: {e:?}"))?;
    if let Some(cp2) = &cp2 {
        v.run(&co, cp2, &mut t).map_err(|e| format!("circuit again: {e:?}"))?;
    }
    v.run(&wz, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
    Ok((total_size, opening_size))
}

fn honest(s: &Setup) -> Vec<u64> {
    let co = WordAndZkCo::new(&s.layout, "prog", &s.sys).unwrap();
    let mut data = vec![0u64; s.layout.words()];
    co.fill(&s.layout, &s.witness, &mut data, &mut XofRng::from_seed([5; 32]));
    data
}

#[test]
fn honest_proofs_verify_and_tampering_is_rejected() {
    let s = setup();
    let data = honest(&s);

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let start = std::time::Instant::now();
        let (total, opening) = run_t(&s, data.clone(), &s.inputs, profile, Tamper::None).unwrap();
        println!(
            "zk spine ({profile:?}), 23 word rows: total={total} B (opening={opening} B), prove+verify {:?}",
            start.elapsed()
        );
    }

    // A wrong output word that nothing reads: every copy holds, its row equation does not.
    let co = WordAndZkCo::new(&s.layout, "prog", &s.sys).unwrap();
    let mut bad = data.clone();
    let p = co.bit_position(&s.layout, 30, 17);
    bad[p / 64] ^= 1 << (p % 64);
    let err = run(&s, bad, &s.inputs, false).unwrap_err();
    assert!(err.starts_with("circuit: Coprocessor(OuterFinal)"), "{err}");

    // The verifier's public inputs differ in one bit.
    let mut public = s.inputs.clone();
    public[7] ^= 1;
    let err = run(&s, data.clone(), &public, false).unwrap_err();
    assert!(err.starts_with("wiring:"), "{err}");

    // The blinded evaluation at the opening point is changed after the fact.
    let err = run(&s, data.clone(), &s.inputs, true).unwrap_err();
    assert!(err.starts_with("finish: Ligero("), "{err}");

    // Non-zero trace `U_k`, bad PoW nonce, flipped Merkle leaf, flipped Merkle sibling rejected.
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::NonZeroTraceU).unwrap_err(),
            "finish: Ligero(TraceNonZero)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::BadPow).unwrap_err(),
            "finish: Ligero(Pow)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedLeaf).unwrap_err(),
            "finish: Ligero(CodewordConsistency)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedSibling).unwrap_err(),
            "finish: Ligero(Merkle)"
        );
    }

    let _ = ZkSlabError::<()>::Blinding;
}

/// The verifier keeps the commitment it bound before the challenges: an opening that carries
/// another commitment is refused before anything is checked against it.
#[test]
fn regression_commitments_swapped_after_the_challenges() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::Commitments).unwrap_err();
    assert_eq!(err, "finish: Commitment");
}

/// Another proof's trace opening is rejected.
#[test]
fn regression_mask_opening_of_another_proof() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::TraceOpening).unwrap_err();
    assert!(err.starts_with("finish: Ligero("), "{err}");
}

/// A `Standard128` verifier MUST reject an `Everyday80` opening (no profile downgrade), and vice versa.
#[test]
fn profile_downgrade_is_rejected_by_verifier() {
    let s = setup();
    let data = honest(&s);
    let co = WordAndZkCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(&s, &co, &s.inputs);
    let wz = WiringZk(&w);
    let shapes = vec![co.mask_degrees(&s.layout), wz.mask_degrees(&s.layout)];

    let opening_80 = prove_once(&s, &data, &s.inputs, BinZkProfile::Everyday80, 13);
    let err_down = ZkSlabVerifier::new_with_profile(
        s.layout.clone(),
        &shapes,
        &opening_80,
        b"stmt",
        BinZkProfile::Standard128,
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_down, Some(ZkSlabError::ProfileMismatch));

    let opening_128 = prove_once(&s, &data, &s.inputs, BinZkProfile::Standard128, 14);
    let err_up = ZkSlabVerifier::new(
        s.layout.clone(),
        &shapes,
        &opening_128,
        b"stmt",
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_up, Some(ZkSlabError::ProfileMismatch));
}

/// A second run of the coprocessor on the same segment evaluates the blinding half at a second
/// point. The spine accepts it when the two points' `eq` vectors have joint rank 640 on the
/// blinding half (`check_regions`), and the two runs then verify.
#[test]
fn a_second_run_on_one_segment_verifies_with_joint_rank() {
    let s = setup();
    run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::TwiceOnOneSegment).unwrap();
}

/// End-to-end test of `ZkPcsMode::CosetBaseFold` welded into `ZkSlabProver` / `ZkSlabVerifier`,
/// composing hiding `WordAndCo` + `PointerLinkCo` (via `run_hidden`) + ZK 1-block TurboSHAKE12
/// sponge `WordAndZkCo` + `WiringZk`, verifying both `Everyday80` and `Standard128`, canonical
/// `ZKB1` wire roundtrip, and adversarial tamper rejections.
#[test]
fn coset_basefold_zk_slab_end_to_end_word_channel_keccak_and_falsifiers() {
    use dsig_binfield::zk_basefold::ZkBaseFoldError;
    use dsig_field::keccak::keccak_p;
    use dsig_slab::hidden::Coprocessor;
    use dsig_slab::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, TargetPart};
    use dsig_slab::word_ops::{ShiftOp, WordAndCo, WordAndZkCo, WordLin, WordSystem};
    use dsig_slab::zk::{ZkCosetBaseFoldOpening, ZkPcsMode, ZkSlabOpening};

    const RC: [u64; 24] = [
        0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
        0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
        0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
        0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
        0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
        0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
    ];
    const RHO: [u8; 25] = [
        0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
    ];
    const PI_SRC: [usize; 25] = [
        0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21,
    ];
    let rotl_lin = |lin: &WordLin, shift: u8| -> WordLin {
        let s = shift & 63;
        if s == 0 {
            return lin.clone();
        }
        let add_r = 64 - s;
        let terms = lin
            .terms
            .iter()
            .map(|&(w, prev)| {
                let prev_r = match prev {
                    ShiftOp::Id => 0u8,
                    ShiftOp::Rotr64(k) => k & 63,
                    other => panic!("unexpected shift op in Keccak theta: {other:?}"),
                };
                let total_r = (prev_r + add_r) & 63;
                let next_op = if total_r == 0 { ShiftOp::Id } else { ShiftOp::Rotr64(total_r) };
                (w, next_op)
            })
            .collect();
        WordLin { terms, constant: lin.constant.rotate_left(u32::from(s)) }
    };

    // 1. Build a 4-lane tiled SIMD WordSystem (`4` lanes x `4` words = `[en, a, b, out]` where
    //    `out = (a & b) ^ rotr64(a, 7)` and `en in {0, 1}`).
    let mut simd_sys = WordSystem::new(16);
    for lane in 0..4usize {
        let base = lane * 4;
        simd_sys.push_lin(&WordLin::word(base), &WordLin::from_const(!1u64), &WordLin::zero());
        simd_sys.push_lin(
            &WordLin::word(base + 1),
            &WordLin::word(base + 2),
            &WordLin::word(base + 3).xor_with(&WordLin::shifted(base + 1, ShiftOp::Rotr64(7))),
        );
    }

    // 2. Build a 1-block TurboSHAKE12 (12-round Keccak-p, 64-byte message, domain `0x1F`)
    //    ZK sponge `WordSystem` (`25 * 13 = 325` words).
    let domain_byte = 0x1Fu8;
    let rounds = 12usize;
    let mut keccak_sys = WordSystem::new(25 * (rounds + 1));
    let mut cur: [usize; 25] = core::array::from_fn(|k| k);
    for lane in 8..25usize {
        let expected = match lane {
            8 => domain_byte as u64,
            16 => 1u64 << 63,
            _ => 0u64,
        };
        keccak_sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(cur[lane]).xor_with(&WordLin::from_const(expected)),
        );
    }
    for r_idx in 0..rounds {
        let rc = RC[24 - rounds + r_idx];
        let c: [WordLin; 5] = core::array::from_fn(|x| {
            WordLin::word(cur[x])
                .xor_with(&WordLin::word(cur[x + 5]))
                .xor_with(&WordLin::word(cur[x + 10]))
                .xor_with(&WordLin::word(cur[x + 15]))
                .xor_with(&WordLin::word(cur[x + 20]))
        });
        let c_rot1: [WordLin; 5] = core::array::from_fn(|x| WordLin {
            terms: c[x].terms.iter().map(|&(w, _)| (w, ShiftOp::Rotr64(63))).collect(),
            constant: 0,
        });
        let d: [WordLin; 5] = core::array::from_fn(|x| c[(x + 4) % 5].xor_with(&c_rot1[(x + 1) % 5]));
        let theta: [WordLin; 25] = core::array::from_fn(|i| WordLin::word(cur[i]).xor_with(&d[i % 5]));
        let b: [WordLin; 25] = core::array::from_fn(|i| {
            let src = PI_SRC[i];
            rotl_lin(&theta[src], RHO[src])
        });
        let next: [usize; 25] = core::array::from_fn(|k| (r_idx + 1) * 25 + k);
        for y in 0..5usize {
            for x in 0..5usize {
                let i = x + 5 * y;
                let i1 = ((x + 1) % 5) + 5 * y;
                let i2 = ((x + 2) % 5) + 5 * y;
                let iota = if i == 0 { rc } else { 0 };
                keccak_sys.push_lin(
                    &b[i1].xor_with(&WordLin::from_const(!0u64)),
                    &b[i2],
                    &WordLin::word(next[i]).xor_with(&b[i]).xor_with(&WordLin::from_const(iota)),
                );
            }
        }
        cur = next;
    }
    let keccak_out_words = [cur[0], cur[1], cur[2], cur[3]];

    // 3. Receiver sink segment (`8` rows x `4` words = `[en, a, b, out]`, unequal depth vs 4-row emitter!).
    let mut sink_sys = WordSystem::new(32);
    for lane in 0..8usize {
        sink_sys.push_lin(&WordLin::word(lane * 4), &WordLin::from_const(!1u64), &WordLin::zero());
    }

    let layout = Layout::new(&[
        ("simd", WordAndCo::segment_vars(&simd_sys)),
        ("sink", WordAndCo::segment_vars(&sink_sys)),
        ("ptr", 2 + 6),
        ("keccak", keccak_sys.segment_vars()),
    ])
    .unwrap();

    let simd_co = WordAndCo::new(&layout, "simd", &simd_sys).unwrap();
    let sink_co = WordAndCo::new(&layout, "sink", &sink_sys).unwrap();
    let keccak_co = WordAndZkCo::new(&layout, "keccak", &keccak_sys).unwrap();

    // Populate honest witnesses: 3 enabled SIMD rows + 1 disabled row, permuted into the 8-row sink,
    // and feed `(a, b, out)` from the SIMD lanes into the 1-block TurboSHAKE12 sponge!
    let pairs: [(bool, u64, u64); 4] = [
        (true, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210),
        (false, 0xDEAD_BEEF_0000_1111, 0xCAFE_BABE_2222_3333),
        (true, 0xAAAA_5555_FFFF_0000, 0x1357_9BDF_2468_ACE0),
        (true, 0x9E37_79B9_7F4A_7C15, 0x517C_C1B7_2722_0A95),
    ];
    let mut simd_wit = vec![0u64; 16];
    for (lane, &(en, a, b)) in pairs.iter().enumerate() {
        let out = (a & b) ^ a.rotate_right(7);
        simd_wit[lane * 4] = u64::from(en);
        simd_wit[lane * 4 + 1] = a;
        simd_wit[lane * 4 + 2] = b;
        simd_wit[lane * 4 + 3] = out;
    }
    let mut sink_wit = vec![0u64; 32];
    // Place the 3 active tuples in permuted order inside the 8-row sink (leaving 5 disabled rows).
    let active_lanes = [3usize, 0, 2];
    for (dst_row, &src_lane) in [1usize, 4, 7].iter().zip(&active_lanes) {
        sink_wit[dst_row * 4] = 1;
        sink_wit[dst_row * 4 + 1] = simd_wit[src_lane * 4 + 1];
        sink_wit[dst_row * 4 + 2] = simd_wit[src_lane * 4 + 2];
        sink_wit[dst_row * 4 + 3] = simd_wit[src_lane * 4 + 3];
    }

    // Build 1-block TurboSHAKE12 sponge witness absorbing the SIMD outputs into message words 0..4!
    let msg: [u64; 8] = [
        simd_wit[3],
        simd_wit[7],
        simd_wit[11],
        simd_wit[15],
        0x1111_2222_3333_4444,
        0x5555_6666_7777_8888,
        0x9999_AAAA_BBBB_CCCC,
        0xDDDD_EEEE_FFFF_0000,
    ];
    let mut keccak_wit = vec![0u64; 25 * (rounds + 1)];
    let mut st = [0u64; 25];
    st[..8].copy_from_slice(&msg);
    st[8] = domain_byte as u64;
    st[16] = 1u64 << 63;
    keccak_wit[..25].copy_from_slice(&st);
    for r_idx in 0..rounds {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        for i in 0..25 {
            st[i] ^= d[i % 5];
        }
        let mut b = [0u64; 25];
        for i in 0..25 {
            let src = PI_SRC[i];
            b[i] = st[src].rotate_left(u32::from(RHO[src]));
        }
        for y in 0..5 {
            for x in 0..5 {
                let i = x + 5 * y;
                st[i] = b[i] ^ ((!b[((x + 1) % 5) + 5 * y]) & b[((x + 2) % 5) + 5 * y]);
            }
        }
        st[0] ^= RC[24 - rounds + r_idx];
        keccak_wit[(r_idx + 1) * 25..(r_idx + 2) * 25].copy_from_slice(&st);
    }
    let mut ref_st = [0u64; 25];
    ref_st[..8].copy_from_slice(&msg);
    ref_st[8] = domain_byte as u64;
    ref_st[16] = 1u64 << 63;
    keccak_p(&mut ref_st, rounds);
    assert_eq!([st[0], st[1], st[2], st[3]], [ref_st[0], ref_st[1], ref_st[2], ref_st[3]]);

    let mut data = vec![0u64; layout.words()];
    let mut fill_rng = XofRng::from_seed([0x31; 32]);
    simd_co.fill(&layout, &simd_wit, &mut data);
    sink_co.fill(&layout, &sink_wit, &mut data);
    keccak_co.fill(&layout, &keccak_wit, &mut data, &mut fill_rng);

    // Unequal-depth `PointerLinkCo` (via `run_hidden`): 4-row emitter -> 8-row receiver (`[a, b, out]`).
    let link_co = PointerLinkCo::new(
        &layout,
        LinkTarget::records(vec![TargetPart {
            seg: layout.id("sink").unwrap(),
            entry_vars: 3,
            slot_vars: 8,
            columns: vec![0, 64, 128, 192],
        }]),
        vec![LinkHost {
            seg: layout.id("simd").unwrap(),
            lane_vars: 2,
            stride_vars: 8,
            ptr_seg: layout.id("ptr").unwrap(),
            ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![0, 1, 2, 3] }],
        }],
    )
    .unwrap();
    link_co.fill_pointers(&layout, &mut data);

    // Wire SIMD outputs into Keccak input words `0..4` and pin the public 256-bit sponge digest!
    let mut wiring = Wiring::default();
    for lane in 0..4usize {
        wiring.equal_run(
            simd_co.bit_position(&layout, lane * 4 + 3, 0),
            keccak_co.bit_position(&layout, lane, 0),
            64,
        );
    }
    for j in 0..4usize {
        wiring.fix_word(keccak_co.bit_position(&layout, keccak_out_words[j], 0), ref_st[j], 64);
    }
    let wz = WiringZk(&wiring);

    let shapes = vec![
        simd_co.hidden_shape(&layout).mask_shape(),
        sink_co.hidden_shape(&layout).mask_shape(),
        keccak_co.mask_degrees(&layout),
        link_co.hidden_shape(&layout).mask_shape(),
        wz.mask_degrees(&layout),
    ];

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let mut rng = XofRng::from_seed([0x42 ^ profile.id(); 32]);
        let mut tp = BinTranscript::new(b"zk-slab-coset-bf");
        let mut prover = ZkSlabProver::commit_coset_basefold(
            layout.clone(),
            &data,
            &shapes,
            b"coset-e2e",
            profile,
            &mut rng,
            &mut tp,
        )
        .unwrap();
        assert_eq!(prover.pcs_mode(), ZkPcsMode::CosetBaseFold);
        let p_simd = prover.run_hidden(&simd_co, &mut rng, &mut tp).unwrap();
        let p_sink = prover.run_hidden(&sink_co, &mut rng, &mut tp).unwrap();
        let p_keccak = prover.run(&keccak_co, &mut rng, &mut tp).unwrap();
        let p_link = prover.run_hidden(&link_co, &mut rng, &mut tp).unwrap();
        let p_wire = prover.run(&wz, &mut rng, &mut tp).unwrap();
        let opening = prover.open_coset_basefold(&mut tp).unwrap();

        // Canonical `ZKB1` and unified `ZkSlabOpening` wire roundtrip + OOM / truncation rejection.
        let wire = opening.to_bytes();
        assert_eq!(wire.len(), opening.byte_len());
        assert_eq!(ZkCosetBaseFoldOpening::from_bytes(&wire), Some(opening.clone()));
        assert_eq!(ZkSlabOpening::from_bytes(&wire), Some(ZkSlabOpening::CosetBaseFold(opening.clone())));
        assert!(ZkCosetBaseFoldOpening::from_bytes(&wire[..wire.len() - 1]).is_none());
        let mut bad_tag = wire.clone();
        bad_tag[0] ^= 1;
        assert!(ZkCosetBaseFoldOpening::from_bytes(&bad_tag).is_none());

        // Honest verification via `new_coset_basefold` / `finish_coset_basefold` AND `new_with_mode` / `finish_slab`.
        let mut tv = BinTranscript::new(b"zk-slab-coset-bf");
        let mut verifier = ZkSlabVerifier::new_coset_basefold(
            layout.clone(),
            &shapes,
            &opening,
            b"coset-e2e",
            profile,
            &mut tv,
        )
        .unwrap();
        assert_eq!(verifier.pcs_mode(), ZkPcsMode::CosetBaseFold);
        verifier.run_hidden(&simd_co, &p_simd, &mut tv).unwrap();
        verifier.run_hidden(&sink_co, &p_sink, &mut tv).unwrap();
        verifier.run(&keccak_co, &p_keccak, &mut tv).unwrap();
        verifier.run_hidden(&link_co, &p_link, &mut tv).unwrap();
        verifier.run(&wz, &p_wire, &mut tv).unwrap();
        verifier.finish_coset_basefold(&opening, &mut tv).unwrap();

        let unified = ZkSlabOpening::CosetBaseFold(opening.clone());
        let mut tv_u = BinTranscript::new(b"zk-slab-coset-bf");
        let mut vu = ZkSlabVerifier::new_with_mode(
            layout.clone(),
            &shapes,
            &unified,
            b"coset-e2e",
            profile,
            ZkPcsMode::CosetBaseFold,
            &mut tv_u,
        )
        .unwrap();
        vu.run_hidden(&simd_co, &p_simd, &mut tv_u).unwrap();
        vu.run_hidden(&sink_co, &p_sink, &mut tv_u).unwrap();
        vu.run(&keccak_co, &p_keccak, &mut tv_u).unwrap();
        vu.run_hidden(&link_co, &p_link, &mut tv_u).unwrap();
        vu.run(&wz, &p_wire, &mut tv_u).unwrap();
        vu.finish_slab(&unified, &mut tv_u).unwrap();

        // Negative control 1: mode mismatch rejected.
        assert_eq!(
            ZkSlabVerifier::new_with_mode(
                layout.clone(),
                &shapes,
                &unified,
                b"coset-e2e",
                profile,
                ZkPcsMode::Ligero,
                &mut BinTranscript::new(b"zk-slab-coset-bf"),
            )
            .err(),
            Some(ZkSlabError::PcsModeMismatch)
        );

        // Negative control 2: profile mismatch rejected.
        let other_prof = match profile {
            BinZkProfile::Everyday80 => BinZkProfile::Standard128,
            BinZkProfile::Standard128 => BinZkProfile::Everyday80,
        };
        assert_eq!(
            ZkSlabVerifier::new_coset_basefold(
                layout.clone(),
                &shapes,
                &opening,
                b"coset-e2e",
                other_prof,
                &mut BinTranscript::new(b"zk-slab-coset-bf"),
            )
            .err(),
            Some(ZkSlabError::ProfileMismatch)
        );

        // Negative control 3: tampered `mu_blind`, non-zero trace `U_k`, bad PoW, tampered stage-0 fiber rejected.
        let check_tamper = |bad: ZkCosetBaseFoldOpening| -> ZkSlabError<core::convert::Infallible> {
            let mut tv_b = BinTranscript::new(b"zk-slab-coset-bf");
            let mut vb = ZkSlabVerifier::new_coset_basefold(
                layout.clone(),
                &shapes,
                &opening,
                b"coset-e2e",
                profile,
                &mut tv_b,
            )
            .unwrap();
            vb.run_hidden(&simd_co, &p_simd, &mut tv_b).unwrap();
            vb.run_hidden(&sink_co, &p_sink, &mut tv_b).unwrap();
            vb.run(&keccak_co, &p_keccak, &mut tv_b).unwrap();
            vb.run_hidden(&link_co, &p_link, &mut tv_b).unwrap();
            vb.run(&wz, &p_wire, &mut tv_b).unwrap();
            vb.finish_coset_basefold(&bad, &mut tv_b).unwrap_err()
        };

        let mut b_mu = opening.clone();
        b_mu.mu_blind ^= BinExt::ONE;
        assert!(matches!(check_tamper(b_mu), ZkSlabError::BaseFold(_)));

        let mut b_u = opening.clone();
        b_u.basefold.u_trace[0] ^= dsig_binfield::gf64::trace_one_elem();
        assert_eq!(check_tamper(b_u), ZkSlabError::BaseFold(ZkBaseFoldError::TraceNonZero));

        let mut b_pow = opening.clone();
        b_pow.basefold.pow_nonce ^= 1;
        assert_eq!(check_tamper(b_pow), ZkSlabError::BaseFold(ZkBaseFoldError::Pow));

        let mut b_fib = opening.clone();
        b_fib.basefold.stage0.fibers_m[0] ^= GF2_64::ONE;
        assert_eq!(check_tamper(b_fib), ZkSlabError::BaseFold(ZkBaseFoldError::Merkle { tree: 0 }));
    }
}

/// `WordSystem::tile_lanes` writes the copies as one `UniformWordBlock`. Its rows are the base
/// system's rows on every slot (`unrolled`), a satisfying slot-by-slot witness proves in
/// `WordAndZkCo` and verifies, and a witness that breaks one row of one slot is rejected.
#[test]
fn tiled_lanes_are_one_block_with_the_rows_of_every_slot() {
    use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordLin, WordSystem};

    // Base: 5 words `[x, y, z, s, en]`, `z = x & y`, `s = rotr(x, 9) ^ (y >> 3)` (through `AND 1`),
    // `en in {0, 1}`; padded to an 8-word slot.
    let mut base = WordSystem::new(5);
    base.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
    base.push_lin(
        &WordLin::shifted(0, ShiftOp::Rotr64(9)).xor_with(&WordLin::shifted(1, ShiftOp::Srl(3))),
        &WordLin::from_const(u64::MAX),
        &WordLin::word(3),
    );
    base.push_lin(&WordLin::word(4), &WordLin::from_const(!1u64), &WordLin::zero());
    let lane_vars = 4;
    let tiled = base.tile_lanes(lane_vars);
    assert!(tiled.terms.is_empty() && tiled.consts.is_empty() && tiled.blocks.len() == 1);
    let stride = 1usize << base.transparent_word_vars();
    assert_eq!(tiled.word_count, stride << lane_vars);
    assert_eq!(tiled.segment_vars(), base.transparent_word_vars() + lane_vars + 6 + 1);

    let mut rng = XofRng::from_seed([0x5a; 32]);
    let mut wit = vec![0u64; tiled.word_count];
    for slot in 0..1usize << lane_vars {
        let (x, y) = (rng.next_u64(), rng.next_u64());
        let w = &mut wit[slot * stride..];
        w[..5].copy_from_slice(&[x, y, x & y, x.rotate_right(9) ^ (y >> 3), (slot & 1) as u64]);
        // Padding words of a slot are read by no row.
        w[5] = rng.next_u64();
    }
    assert!(tiled.eval_check(&wit) && tiled.unrolled().eval_check(&wit));
    let unrolled = tiled.unrolled();
    assert_eq!(unrolled.num_rows(), base.num_rows() << lane_vars);
    // Every unrolled row is a base row on its slot's words.
    for slot in 0..1usize << lane_vars {
        for row in 0..base.num_rows() {
            let got = unrolled.eval_flat_row(slot * base.num_rows() + row, &wit);
            let want = base.eval_flat_row(row, &wit[slot * stride..slot * stride + base.word_count]);
            assert_eq!(got, want, "slot {slot} row {row}");
        }
    }

    let layout = Layout::new(&[("tiled", tiled.segment_vars()), ("other", 9)]).unwrap();
    let co = WordAndZkCo::new(&layout, "tiled", &tiled).unwrap();
    let shapes = vec![co.mask_degrees(&layout)];
    let prove_verify = |wit: &[u64]| -> Result<(), String> {
        let mut data = vec![0u64; layout.words()];
        let mut fill_rng = XofRng::from_seed([0x31; 32]);
        co.fill(&layout, wit, &mut data, &mut fill_rng);
        let mut rng = XofRng::from_seed([0x42; 32]);
        let mut tp = BinTranscript::new(b"zk-tiled");
        let mut p = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"stmt", &mut rng, &mut tp).unwrap();
        let proof = p.run(&co, &mut rng, &mut tp).map_err(|e| format!("{e:?}"))?;
        let opening = p.open(&mut tp).map_err(|e| format!("{e:?}"))?;
        let mut tv = BinTranscript::new(b"zk-tiled");
        let mut v = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"stmt", &mut tv).map_err(|e| format!("{e:?}"))?;
        v.run(&co, &proof, &mut tv).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut tv).map_err(|e| format!("{e:?}"))
    };
    prove_verify(&wit).unwrap();
    // One bit of one slot's `z`, `y` (read plain and shifted) and `en`.
    for (slot, word, bit) in [(11usize, 2usize, 17u32), (6, 1, 5), (9, 4, 1)] {
        let mut bad = wit.clone();
        bad[slot * stride + word] ^= 1u64 << bit;
        assert!(!tiled.eval_check(&bad));
        assert!(prove_verify(&bad).is_err(), "slot {slot} word {word} bit {bit}");
    }
    // A padding word is free.
    let mut pad = wit.clone();
    pad[3 * stride + 6] ^= 1;
    prove_verify(&pad).unwrap();
}

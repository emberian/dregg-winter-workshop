use dsig_realcrypto::hex;
use dsig_realcrypto::p256_ecdsa::*;
use dsig_realcrypto::sha256::sha256;

struct Kat {
    name: String,
    pk: Vec<u8>,
    pk_compressed: Vec<u8>,
    msg: Vec<u8>,
    r: [u8; 32],
    s: [u8; 32],
    der: Vec<u8>,
}

fn kats() -> Vec<Kat> {
    let text = include_str!("kat/p256_ecdsa.kat.txt");
    let v: Vec<Kat> = text
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(f.len(), 7, "bad KAT line {l}");
            Kat {
                name: f[0].to_string(),
                pk: hex(f[1]),
                pk_compressed: hex(f[2]),
                msg: if f[3] == "-" { vec![] } else { hex(f[3]) },
                r: hex(f[4]).try_into().unwrap(),
                s: hex(f[5]).try_into().unwrap(),
                der: hex(f[6]),
            }
        })
        .collect();
    assert!(v.len() >= 10);
    v
}

fn key(k: &Kat) -> PublicKey {
    PublicKey::from_sec1(&k.pk).expect("KAT key parses")
}

fn add_small(v: &[u8; 32], d: u64) -> [u8; 32] {
    U256::from_be_bytes(v)
        .adc(&U256([d, 0, 0, 0]))
        .0
        .to_be_bytes()
}

fn n_minus(v: &[u8; 32]) -> [u8; 32] {
    N.sbb(&U256::from_be_bytes(v)).0.to_be_bytes()
}

#[test]
fn p256_kats_verify() {
    for k in kats() {
        let pk = key(&k);
        assert!(verify(&pk, &k.msg, &k.r, &k.s), "{}", k.name);
        assert!(
            verify_prehash(&pk, &sha256(&k.msg), &k.r, &k.s),
            "{}",
            k.name
        );
        assert_eq!(pk.to_sec1_uncompressed().to_vec(), k.pk, "{}", k.name);
    }
}

#[test]
fn p256_kats_compressed_key() {
    for k in kats() {
        assert_eq!(
            PublicKey::from_sec1(&k.pk_compressed),
            Some(key(&k)),
            "{}",
            k.name
        );
    }
}

#[test]
fn p256_kats_der() {
    let ks = kats();
    for k in &ks {
        assert_eq!(parse_der_signature(&k.der), Some((k.r, k.s)), "{}", k.name);
    }
    assert!(
        ks.iter().any(|k| k.der[4] == 0x00),
        "a KAT with a 0x00 sign pad in r"
    );
    assert!(
        ks.iter().any(|k| k.r[0] == 0 || k.s[0] == 0),
        "a KAT with a leading zero byte"
    );
}

#[test]
fn p256_der_strictness() {
    let k = &kats()[0];
    let der = &k.der;
    let mut trailing = der.clone();
    trailing.push(0);
    assert!(parse_der_signature(&trailing).is_none());
    let mut bad_len = der.clone();
    bad_len[1] += 1;
    assert!(parse_der_signature(&bad_len).is_none());
    // long-form length for a short body
    let mut long = vec![0x30, 0x81, der[1]];
    long.extend_from_slice(&der[2..]);
    assert!(parse_der_signature(&long).is_none());
    // non-minimal: an extra 0x00 in front of r
    let mut padded = vec![0x30, der[1] + 1, 0x02, der[3] + 1, 0x00];
    padded.extend_from_slice(&der[4..]);
    assert!(parse_der_signature(&padded).is_none());
    // negative integer: drop the pad of a high-bit r
    let hi = kats().into_iter().find(|k| k.der[4] == 0x00).unwrap();
    let mut neg = vec![0x30, hi.der[1] - 1, 0x02, hi.der[3] - 1];
    neg.extend_from_slice(&hi.der[5..]);
    assert!(parse_der_signature(&neg).is_none());
    // wrong tags
    let mut tag = der.clone();
    tag[0] = 0x31;
    assert!(parse_der_signature(&tag).is_none());
    let mut itag = der.clone();
    itag[2] = 0x03;
    assert!(parse_der_signature(&itag).is_none());
    // 33 significant bytes is too wide
    let mut wide = vec![0x30, 0, 0x02, 33, 0x01];
    wide.extend_from_slice(&[0u8; 32]);
    wide.extend_from_slice(&[0x02, 0x01, 0x01]);
    wide[1] = (wide.len() - 2) as u8;
    assert!(parse_der_signature(&wide).is_none());
    assert!(parse_der_signature(&[]).is_none());
    assert!(parse_der_signature(&[0x30, 0x00]).is_none());
}

#[test]
fn p256_trace_checks_on_kats() {
    for k in kats() {
        let pk = key(&k);
        let d = sha256(&k.msg);
        let t = verify_trace(&pk, &d, &k.r, &k.s).expect("in-range scalars");
        assert!(t.verdict, "{}", k.name);
        assert!(t.check(), "{}", k.name);
        let mut bad = d;
        bad[0] ^= 1;
        let t = verify_trace(&pk, &bad, &k.r, &k.s).unwrap();
        assert!(!t.verdict, "{}", k.name);
        assert!(
            t.check(),
            "rejecting trace is still a valid trace: {}",
            k.name
        );
    }
}

#[test]
fn p256_trace_every_record_holds_and_breaks_on_r_mutation() {
    let k = &kats()[0];
    let t = verify_trace(&key(k), &sha256(&k.msg), &k.r, &k.s).unwrap();
    let recs = t.records();
    assert!(recs.len() > 256 * 43);
    for rec in &recs {
        assert!(rec.holds());
        let mut m = *rec;
        let r = m.r();
        *m.r_mut() = r.adc(&U256::ONE).0;
        assert!(!m.holds(), "{rec:?}");
        let mut m = *rec;
        *m.r_mut() = r.sbb(&U256::ONE).0;
        assert!(!m.holds(), "{rec:?}");
    }
}

#[test]
fn p256_trace_check_rejects_single_mutations() {
    let k = &kats()[1];
    let t = verify_trace(&key(k), &sha256(&k.msg), &k.r, &k.s).unwrap();
    assert!(t.check());
    fn bump(v: &mut U256) {
        *v = v.adc(&U256::ONE).0;
    }
    let muts: [fn(&mut EcdsaTrace); 13] = [
        |t: &mut EcdsaTrace| bump(&mut t.w.r),
        |t: &mut EcdsaTrace| bump(&mut t.u1.r),
        |t: &mut EcdsaTrace| bump(&mut t.u2.r),
        |t: &mut EcdsaTrace| bump(&mut t.z_inv.as_mut().unwrap().r),
        |t: &mut EcdsaTrace| bump(&mut t.x_affine.as_mut().unwrap().r),
        |t: &mut EcdsaTrace| bump(&mut t.x_mod_n.as_mut().unwrap().r),
        |t: &mut EcdsaTrace| bump(&mut t.w.y),
        |t: &mut EcdsaTrace| bump(&mut t.e),
        |t: &mut EcdsaTrace| t.u1_bits[17] ^= true,
        |t: &mut EcdsaTrace| t.u2_bits[255] ^= true,
        |t: &mut EcdsaTrace| t.verdict = false,
        |t: &mut EcdsaTrace| {
            t.ladder.pop();
        },
        |t: &mut EcdsaTrace| t.ladder.push(t.ladder[0].clone()),
    ];
    for f in muts {
        let mut m = t.clone();
        f(&mut m);
        assert!(!m.check());
    }

    // every r field of the point and curve records (sampled across the ladder)
    let total = t.clone().records_mut().len();
    let mut idx: Vec<usize> = (0..t.on_curve.len() + 43).collect();
    idx.extend((0..total).step_by(211));
    idx.extend(total - 43..total);
    for i in idx {
        let mut m = t.clone();
        let mut recs = m.records_mut();
        let r = recs[i].r();
        *recs[i].r_mut() = r.adc(&U256::ONE).0;
        assert!(!m.check(), "record {i}");
    }

    // a consistent record whose input is not the wired value is caught by wiring
    let mut m = t.clone();
    if let Record::Mul(rec) = &mut m.ladder[5][0] {
        let x = rec.x.adc(&U256::ONE).0;
        let y = rec.y;
        let wide = x.mul_wide(&y);
        let (q, r) = divrem_wide(&wide, &P);
        *rec = MulModRecord {
            x,
            y,
            q: U256([q[0], q[1], q[2], q[3]]),
            r,
            modulus: Modulus::P,
        };
        assert!(rec.holds());
    } else {
        panic!("first op of POINT_ADD is a multiplication");
    }
    assert!(!m.check());
}

#[test]
fn regression_flipped_message_bit() {
    for k in kats().iter().take(4) {
        let mut msg = k.msg.clone();
        if msg.is_empty() {
            msg.push(0);
        } else {
            msg[0] ^= 1;
        }
        assert!(!verify(&key(k), &msg, &k.r, &k.s), "{}", k.name);
    }
}

#[test]
fn regression_r_plus_one_and_s_plus_one() {
    let k = &kats()[0];
    let pk = key(k);
    assert!(!verify(&pk, &k.msg, &add_small(&k.r, 1), &k.s));
    assert!(!verify(&pk, &k.msg, &k.r, &add_small(&k.s, 1)));
}

/// ECDSA is malleable: `(r, n - s)` verifies whenever `(r, s)` does, because `-R` has the
/// same `x`. `verify_low_s` admits only the representative with `s <= (n-1)/2`.
#[test]
fn regression_high_s_malleability() {
    for k in kats() {
        let pk = key(&k);
        let s2 = n_minus(&k.s);
        assert!(verify(&pk, &k.msg, &k.r, &s2), "{}", k.name);
        let low = U256::from_be_bytes(&k.s) <= HALF_N;
        assert_eq!(verify_low_s(&pk, &k.msg, &k.r, &k.s), low, "{}", k.name);
        assert_eq!(verify_low_s(&pk, &k.msg, &k.r, &s2), !low, "{}", k.name);
    }
}

#[test]
fn regression_scalar_out_of_range() {
    let k = &kats()[0];
    let pk = key(k);
    let d = sha256(&k.msg);
    let zero = [0u8; 32];
    let n = N.to_be_bytes();
    let n1 = add_small(&n, 1);
    for (r, s) in [
        (zero, k.s),
        (k.r, zero),
        (n, k.s),
        (k.r, n),
        (n1, k.s),
        (k.r, n1),
    ] {
        assert!(!verify(&pk, &k.msg, &r, &s));
        assert!(verify_trace(&pk, &d, &r, &s).is_none());
    }
    // r + n and s + n (when they fit) denote the same residues but are out of range
    let rn = U256::from_be_bytes(&k.r).adc(&N);
    if !rn.1 {
        assert!(!verify(&pk, &k.msg, &rn.0.to_be_bytes(), &k.s));
    }
}

#[test]
fn regression_public_key_off_curve() {
    for k in kats() {
        let mut pk = k.pk.clone();
        let y = U256::from_be_bytes(pk[33..65].try_into().unwrap())
            .adc(&U256::ONE)
            .0;
        pk[33..].copy_from_slice(&y.to_be_bytes());
        assert!(PublicKey::from_sec1(&pk).is_none(), "{}", k.name);
    }
    // coordinate >= p: x + p would wrap, so use y + p where it fits and (x, y) on-curve mod p
    let mut g = vec![0x04];
    g.extend_from_slice(&GX.to_be_bytes());
    g.extend_from_slice(&GY.to_be_bytes());
    assert!(PublicKey::from_sec1(&g).is_some());
    let (yp, carry) = GY.adc(&P);
    if !carry {
        g[33..].copy_from_slice(&yp.to_be_bytes());
        assert!(PublicKey::from_sec1(&g).is_none());
    }
    // compressed x with no square root on the curve
    let mut x = U256::ZERO;
    let mut found = false;
    for i in 0..64u64 {
        x.0[0] = i;
        let mut c = vec![0x02];
        c.extend_from_slice(&x.to_be_bytes());
        if PublicKey::from_sec1(&c).is_none() {
            found = true;
            break;
        }
    }
    assert!(found);
    let mut c = vec![0x02];
    c.extend_from_slice(&P.to_be_bytes());
    assert!(PublicKey::from_sec1(&c).is_none());
}

#[test]
fn regression_public_key_identity_and_bad_encodings() {
    assert!(PublicKey::from_sec1(&[0x00]).is_none());
    assert!(PublicKey::from_sec1(&[0x04; 65][..64]).is_none());
    assert!(PublicKey::from_sec1(&[]).is_none());
    let mut z = vec![0x04];
    z.extend_from_slice(&[0u8; 64]);
    assert!(PublicKey::from_sec1(&z).is_none());
    let k = &kats()[0];
    let mut hybrid = k.pk.clone();
    hybrid[0] = 0x06;
    assert!(PublicKey::from_sec1(&hybrid).is_none());
}

#[test]
fn regression_swapped_r_s() {
    for k in kats().iter().take(4) {
        assert!(!verify(&key(k), &k.msg, &k.s, &k.r), "{}", k.name);
    }
}

#[test]
fn regression_wrong_key() {
    let ks = kats();
    let other = key(&ks[3]);
    for k in ks.iter().take(3) {
        assert_ne!(key(k), other);
        assert!(!verify(&other, &k.msg, &k.r, &k.s), "{}", k.name);
    }
    let g = PublicKey::from_affine(GX, GY).unwrap();
    assert!(!verify(&g, &ks[0].msg, &ks[0].r, &ks[0].s));
}

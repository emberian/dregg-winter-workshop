//! FIPS 204 ML-DSA-65 verification against OpenSSL 3.5 vectors, plus forgery rejection.

use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{
    BETA, CTILDE_BYTES, GAMMA1, K, KeccakSite, L, OMEGA, PK_BYTES, SIG_BYTES, Signature,
    format_message, verify, verify_internal, verify_trace,
};

#[derive(Clone)]
struct Kat {
    internal: bool,
    pk: Vec<u8>,
    msg: Vec<u8>,
    ctx: Vec<u8>,
    sig: Vec<u8>,
}

impl Kat {
    fn m_prime(&self) -> Vec<u8> {
        if self.internal { self.msg.clone() } else { format_message(&self.msg, &self.ctx).unwrap() }
    }

    fn verifies(&self) -> bool {
        if self.internal {
            verify_internal(&self.pk, &self.msg, &self.sig)
        } else {
            verify(&self.pk, &self.msg, &self.ctx, &self.sig)
        }
    }
}

fn field(s: &str) -> Vec<u8> {
    if s == "-" { Vec::new() } else { hex(s) }
}

fn kats() -> Vec<Kat> {
    include_str!("kat/mldsa65.kat.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(f.len(), 5, "malformed KAT line");
            let k = Kat {
                internal: match f[0] {
                    "pure" => false,
                    "internal" => true,
                    m => panic!("unknown mode {m}"),
                },
                pk: field(f[1]),
                msg: field(f[2]),
                ctx: field(f[3]),
                sig: field(f[4]),
            };
            assert_eq!(k.pk.len(), PK_BYTES);
            assert_eq!(k.sig.len(), SIG_BYTES);
            k
        })
        .collect()
}

fn pure_kats() -> Vec<Kat> {
    kats().into_iter().filter(|k| !k.internal).collect()
}

#[test]
fn kat_all_verify() {
    let ks = kats();
    assert!(ks.len() >= 6);
    assert!(ks.iter().any(|k| !k.internal && !k.ctx.is_empty()));
    for (i, k) in ks.iter().enumerate() {
        assert!(k.verifies(), "KAT {i} rejected");
    }
}

#[test]
fn kat_empty_message_as_pure() {
    let k = kats().into_iter().rfind(|k| k.internal && k.msg == [0, 0]).unwrap();
    assert!(verify(&k.pk, b"", b"", &k.sig));
    assert!(!verify(&k.pk, b"", b"\x00", &k.sig));
    assert!(!verify(&k.pk, b"\x00", b"", &k.sig));
}

#[test]
fn kat_trace_witness_shape() {
    for k in kats() {
        let t = verify_trace(&k.pk, &k.m_prime(), &k.sig).unwrap();
        assert!(t.accepted && t.z_norm_ok && t.c_tilde_ok);
        assert_eq!(t.c_tilde, t.c_tilde_prime);
        assert_eq!(t.z.len(), L);
        assert_eq!(t.h.len(), K);
        assert_eq!(t.w1.len(), K);
        assert!(t.w1.iter().flatten().all(|&w| w < 16));
        assert_eq!(t.c.iter().filter(|&&c| c != 0).count(), 49);
        assert!(t.c.iter().all(|&c| (-1..=1).contains(&c)));
        assert!(t.h.iter().flatten().filter(|&&b| b).count() <= OMEGA);
        assert_eq!(Signature::from_bytes(&k.sig).unwrap().to_bytes(), k.sig);

        assert_eq!(t.keccak_inputs.len(), t.keccak_sites.len());
        // The first permutation input of RejNTTPoly(rho || 0 || 0) is the padded single block.
        assert_eq!(t.keccak_sites[0], KeccakSite::ExpandA { r: 0, s: 0 });
        let first: Vec<u8> = t.keccak_inputs[0].iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(&first[..32], &k.pk[..32]);
        assert_eq!(&first[32..35], &[0, 0, 0x1F]);
        assert_eq!(first[167], 0x80);
        assert!(first[168..].iter().all(|&b| b == 0));
        // tr absorbs 1952 bytes at rate 136: 14 full blocks and one padded block.
        assert_eq!(t.keccak_sites.iter().filter(|&&s| s == KeccakSite::Tr).count(), 15);
        // mu: 64 + |M'| bytes; commitment: 64 + 768 bytes (7 blocks).
        let mu_blocks = (64 + k.m_prime().len()) / 136 + 1;
        assert_eq!(t.keccak_sites.iter().filter(|&&s| s == KeccakSite::Mu).count(), mu_blocks);
        assert_eq!(t.keccak_sites.iter().filter(|&&s| s == KeccakSite::Commitment).count(), 7);
        let order: Vec<u8> = t
            .keccak_sites
            .iter()
            .map(|s| match s {
                KeccakSite::ExpandA { .. } => 0,
                KeccakSite::Tr => 1,
                KeccakSite::Mu => 2,
                KeccakSite::SampleInBall => 3,
                KeccakSite::Commitment => 4,
            })
            .collect();
        assert!(order.is_sorted());
        assert_eq!(*order.last().unwrap(), 4);
    }
}

#[test]
fn regression_msg_bitflip() {
    for k in kats() {
        if k.msg.is_empty() {
            continue;
        }
        for bit in [0, k.msg.len() * 8 - 1] {
            let mut m = k.clone();
            m.msg[bit / 8] ^= 1 << (bit % 8);
            assert!(!m.verifies());
        }
        let mut m = k.clone();
        m.msg.push(0);
        assert!(!m.verifies());
    }
}

#[test]
fn regression_ctilde_bitflip() {
    for k in kats() {
        for bit in [0, 200, CTILDE_BYTES * 8 - 1] {
            let mut m = k.clone();
            m.sig[bit / 8] ^= 1 << (bit % 8);
            let t = verify_trace(&m.pk, &m.m_prime(), &m.sig).unwrap();
            assert!(t.z_norm_ok && !t.c_tilde_ok && !t.accepted);
            assert!(!m.verifies());
        }
    }
}

#[test]
fn regression_z_norm_bound() {
    for k in kats() {
        let sig = Signature::from_bytes(&k.sig).unwrap();
        for (poly, coeff, val) in [
            (0, 0, GAMMA1 - BETA),
            (4, 255, -(GAMMA1 - BETA)),
            (2, 100, GAMMA1),
            (1, 7, -(GAMMA1 - 1)),
        ] {
            let mut s = sig.clone();
            s.z[poly][coeff] = val as i32;
            let bytes = s.to_bytes();
            assert_eq!(bytes.len(), SIG_BYTES);
            let back = Signature::from_bytes(&bytes).unwrap();
            assert_eq!(back.z[poly][coeff], val as i32, "re-encoding is exact");
            let t = verify_trace(&k.pk, &k.m_prime(), &bytes).unwrap();
            assert!(!t.z_norm_ok, "the norm check fires");
            assert!(!t.accepted);
            assert!(!verify_internal(&k.pk, &k.m_prime(), &bytes));
        }
        // One step inside the bound: the norm check passes and only the hash check rejects.
        let mut s = sig.clone();
        s.z[3][9] = (GAMMA1 - BETA - 1) as i32;
        let t = verify_trace(&k.pk, &k.m_prime(), &s.to_bytes()).unwrap();
        assert!(t.z_norm_ok && !t.c_tilde_ok && !t.accepted);
    }
}

const HINT_OFF: usize = SIG_BYTES - OMEGA - K;

#[test]
fn regression_hint_count_beyond_omega() {
    for k in kats() {
        let mut sig = k.sig.clone();
        sig[SIG_BYTES - 1] = OMEGA as u8 + 1;
        assert!(verify_trace(&k.pk, &k.m_prime(), &sig).is_none());
        assert!(!verify_internal(&k.pk, &k.m_prime(), &sig));
        sig[SIG_BYTES - 1] = 0xFF;
        assert!(!verify_internal(&k.pk, &k.m_prime(), &sig));
    }
}

#[test]
fn regression_hint_decreasing_counts() {
    for k in kats() {
        let y = &k.sig[HINT_OFF..];
        let i = (0..K - 1).find(|&i| y[OMEGA + i] > 0).expect("some poly has a hint");
        let mut sig = k.sig.clone();
        // Make count[i+1] < count[i].
        sig[HINT_OFF + OMEGA + i + 1] = y[OMEGA + i] - 1;
        assert!(!verify_internal(&k.pk, &k.m_prime(), &sig));
        assert!(verify_trace(&k.pk, &k.m_prime(), &sig).is_none());
    }
}

#[test]
fn regression_hint_non_increasing_indices() {
    let mut tested = 0;
    for k in kats() {
        let y = &k.sig[HINT_OFF..];
        let mut start = 0usize;
        for i in 0..K {
            let end = y[OMEGA + i] as usize;
            if end - start >= 2 {
                let mut swapped = k.sig.clone();
                swapped.swap(HINT_OFF + start, HINT_OFF + start + 1);
                assert!(verify_trace(&k.pk, &k.m_prime(), &swapped).is_none());
                let mut repeated = k.sig.clone();
                repeated[HINT_OFF + start + 1] = repeated[HINT_OFF + start];
                assert!(verify_trace(&k.pk, &k.m_prime(), &repeated).is_none());
                tested += 1;
                break;
            }
            start = end;
        }
    }
    assert!(tested > 0);
}

#[test]
fn regression_hint_nonzero_padding() {
    for k in kats() {
        let used = k.sig[SIG_BYTES - 1] as usize;
        if used == OMEGA {
            continue;
        }
        let mut sig = k.sig.clone();
        sig[HINT_OFF + OMEGA - 1] = 1;
        assert!(verify_trace(&k.pk, &k.m_prime(), &sig).is_none());
    }
}

#[test]
fn regression_hint_well_formed_but_wrong() {
    for k in kats() {
        let mut s = Signature::from_bytes(&k.sig).unwrap();
        let ones: usize = s.h.iter().flatten().filter(|&&b| b).count();
        if ones < OMEGA {
            let j = s.h[0].iter().position(|&b| !b).unwrap();
            s.h[0][j] = true;
        } else {
            let j = s.h[0].iter().position(|&b| b).unwrap();
            s.h[0][j] = false;
        }
        let t = verify_trace(&k.pk, &k.m_prime(), &s.to_bytes()).unwrap();
        assert!(t.z_norm_ok && !t.c_tilde_ok && !t.accepted);
    }
}

#[test]
fn regression_wrong_context() {
    for k in pure_kats() {
        if k.ctx.is_empty() {
            assert!(!verify(&k.pk, &k.msg, b"x", &k.sig));
        } else {
            assert!(!verify(&k.pk, &k.msg, b"", &k.sig));
            let mut c = k.ctx.clone();
            c[0] ^= 1;
            assert!(!verify(&k.pk, &k.msg, &c, &k.sig));
            assert!(!verify(&k.pk, &k.msg, &k.ctx[..k.ctx.len() - 1], &k.sig));
        }
        // The pure signature is not a Verify_internal signature on the raw message.
        assert!(!verify_internal(&k.pk, &k.msg, &k.sig));
        assert!(!verify(&k.pk, &k.msg, &[0u8; 256], &k.sig));
    }
    // A context string of 255 bytes is in range and exercised by the KAT file.
    assert!(pure_kats().iter().any(|k| k.ctx.len() == 255));
}

#[test]
fn regression_wrong_pk() {
    for k in kats() {
        for bit in [0, 255, 32 * 8, PK_BYTES * 8 - 1] {
            let mut m = k.clone();
            m.pk[bit / 8] ^= 1 << (bit % 8);
            assert!(!m.verifies(), "pk bit {bit}");
        }
    }
    let ks = kats();
    let other = ks.iter().find(|o| o.pk != ks[0].pk).unwrap();
    let mut m = ks[0].clone();
    m.pk = other.pk.clone();
    assert!(!m.verifies());
}

#[test]
fn regression_wrong_lengths() {
    for k in kats() {
        let mp = k.m_prime();
        assert!(!verify_internal(&k.pk, &mp, &k.sig[..SIG_BYTES - 1]));
        assert!(!verify_internal(&k.pk, &mp, &k.sig[..CTILDE_BYTES]));
        assert!(!verify_internal(&k.pk, &mp, &[]));
        let mut long = k.sig.clone();
        long.push(0);
        assert!(!verify_internal(&k.pk, &mp, &long));
        assert!(!verify_internal(&k.pk[..PK_BYTES - 1], &mp, &k.sig));
        let mut long_pk = k.pk.clone();
        long_pk.push(0);
        assert!(!verify_internal(&long_pk, &mp, &k.sig));
    }
}

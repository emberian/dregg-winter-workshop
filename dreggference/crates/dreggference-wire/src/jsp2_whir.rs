// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Test vectors for the direct prime-field public-I/O check. The private rows
//! are committed, but their constraints are outside this sub-verifier.
//! To export the seeded opening fixtures set the output
//! JSP2_FIXTURES directory with cargo test -p dreggference-wire
//! --features evm-whir-fixtures --lib -- jsp2_whir::public_prefix.
use super::{tests::fixture, Relation, Schedule};
use dsig_field::{keccak::keccak256, poly::mle_eval_base, rng::XofRng, Ext5, Fp, WordChannel};
use dsig_whir::{
    commit_with,
    evm::{encode_calldata, label_word, vk_digest, EvmProfile, EvmTier, KeccakChannel},
    open, verify, Keccak256, WhirParams,
};

fn quarter_table() -> (super::Public, Vec<Fp>, usize, WhirParams) {
    let (public, _, words) = fixture(0, 0).build_quarter_trace().unwrap();
    assert_eq!(words.len(), 6176);
    assert_eq!(&words[..44], &public.public_words());
    // Reserve the first 128 cells for the public subcube. The actual
    // minimum dimension is 14, even with the 40 cells of public padding.
    let cells = 128 + 2 * (words.len() - 44);
    let n = cells.next_power_of_two().ilog2() as usize;
    assert_eq!((cells, n), (12_392, 14));
    let mut table = vec![Fp::ZERO; 1 << n];
    // Each u64 occupies two u32 cells, least significant limb first.
    // Only the first 44 words and zero padding lie in the public subcube.
    for (i, &w) in words.iter().enumerate() {
        let offset = if i < 44 { 2 * i } else { 128 + 2 * (i - 44) };
        table[offset] = Fp::new(w & 0xffff_ffff);
        table[offset + 1] = Fp::new(w >> 32);
    }
    let profile = EvmProfile { tier: EvmTier::Johnson128, num_vars: n, zk: true };
    let p = WhirParams::with_plan_domains_grinding(
        profile.config(), vec![23, 22, 21], vec![5, 3, 2], profile.tier.grind_bits(),
    ).unwrap();
    assert_eq!(p.schedule.rounds.iter().map(|r| r.queries).collect::<Vec<_>>(), [25, 17, 15]);
    (public, table, cells, p)
}

// Keep the opening independent of export order and share the expensive proof
// with the calldata test even when only one of the two tests is selected.
fn prefix_vectors() -> &'static [Vec<u8>; 2] {
    static VECTORS: std::sync::OnceLock<[Vec<u8>; 2]> = std::sync::OnceLock::new();
    VECTORS.get_or_init(build_prefix_vectors)
}

fn build_prefix_vectors() -> [Vec<u8>; 2] {
    let (public, mut table, cells, p) = quarter_table();
    let n = p.num_vars();
    let relation = Relation::load(Schedule::Quarter);
    let (_, _, statement) = relation.plan(&public);
    let ctx = keccak256(
        &[
            label_word(b"jsp2/u32/v1"),
            relation.digest,
            public.vault_spend_digest(),
            vk_digest(&p),
        ]
        .concat(),
    );
    let channel = || {
        let mut t = KeccakChannel::evm();
        t.absorb(b"dreggfi/statements", &ctx);
        t
    };
    super::tests::assert_quarter_statement(&statement);
    let mut rng = XofRng::from_seed([37; 32]); // Test vector only.
    let expected = table[..128].to_vec();
    [true, false].map(|honest| {
        if !honest {
            table[0] += Fp::ONE;
        }
        let (commitment, state) = commit_with::<Keccak256>(&p, &table, &mut rng);
        let mut links = KeccakChannel::evm();
        links.absorb(
            b"jsp2/public",
            &[ctx, commitment.root, commitment.tree_nonce.unwrap()].concat(),
        );
        let mut z: Vec<Ext5> = (0..7).map(|_| links.challenge()).collect();
        let want = mle_eval_base(&expected, &z);
        z.resize(n, Ext5::ZERO);
        let got = mle_eval_base(&table, &z);
        assert_eq!(got == want, honest);
        let claims = [(z, got)];
        let proof = open(&p, state, &claims, &mut channel()).unwrap();
        verify(&p, &commitment, &claims, &proof, &mut channel()).unwrap();
        let bytes = encode_calldata(&p, &commitment, &claims, &proof);
        if honest {
            let paths: usize = proof.rounds.iter().map(|r| r.opening.siblings.len() * 32).sum();
            println!("WHIR cells={cells} n={n} wire={} siblings={paths}", bytes.len());
        }
        bytes
    })
}

#[test]
fn public_prefix() {
    let [honest, wrong] = prefix_vectors();
    // Pin the seeded calldata even in a checkout with no generated fixtures.
    let digest = [
        0xe2, 0x8b, 0xc6, 0xbb, 0xfb, 0x75, 0x27, 0xca, 0x7a, 0xfa, 0xd6, 0xa8, 0xab, 0x3c, 0x81, 0x16,
        0x39, 0xf3, 0xb6, 0x9c, 0x02, 0x1a, 0x78, 0xb4, 0x44, 0x48, 0x71, 0x4c, 0x63, 0x3e, 0x3e, 0x5b,
    ];
    assert_eq!(keccak256(honest), digest);
    if let Some(dir) = std::env::var_os("JSP2_FIXTURES") {
        let dir = std::path::PathBuf::from(dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("jsp2-whir.bin"), honest).unwrap();
        std::fs::write(dir.join("jsp2-whir-wrong-io.bin"), wrong).unwrap();
    }
}

/// Encoding test only. Two one-variable products share the real n14 table
/// and one WHIR opening with the public prefix. No private Keccak relation
/// or verifier-side proof of the mask degrees is supplied here.
#[test]
fn exact_degree_shared_opening() {
    use dsig_field::{
        libra::{mask_sum, LibraRounds, LimbMaskBank, LIMB_SLOT_VARS},
        sumcheck::{product_message, verifier_round},
    };
    use dsig_whir::{domain::zeta, stack_columns};

    let (_, mut table, cells, p) = quarter_table();
    let mut rng = XofRng::from_seed([74; 32]);
    let degrees = [4, 6];
    let mut bank = LimbMaskBank::sample(degrees.len(), &mut rng);
    let mut coefficients = Vec::new();
    for (slot, degree) in degrees.into_iter().enumerate() {
        let mut coeff: Vec<_> = (0..=degree).map(|_| rng.ext5()).collect();
        coefficients.push(coeff.clone());
        // Zero high monomials before conversion. Zeroing high evaluations
        // would not impose the desired degree at (r, r², r⁴).
        coeff.resize(1 << LIMB_SLOT_VARS, Ext5::ZERO);
        zeta(&mut coeff);
        for (i, value) in coeff.iter().enumerate() {
            for (limb, column) in bank.limbs.iter_mut().enumerate() {
                column[(slot << LIMB_SLOT_VARS) + i] = value.0[limb];
            }
        }
    }
    let packed = stack_columns(&bank.limbs.iter().map(Vec::as_slice).collect::<Vec<_>>());
    let offset = table.len() - packed.len();
    assert!(offset >= cells);
    table[offset..].copy_from_slice(&packed);
    let (commitment, state) = commit_with::<Keccak256>(&p, &table, &mut rng);
    let mut t = KeccakChannel::evm();
    t.absorb(b"jsp2/exact-masks", &[commitment.root, commitment.tree_nonce.unwrap()].concat());
    let mut z: Vec<Ext5> = (0..7).map(|_| t.challenge()).collect();
    let public_eval = mle_eval_base(&table[..128], &z);
    z.resize(p.num_vars(), Ext5::ZERO);
    let mut claims = vec![(z, public_eval)];
    for (slot, degree) in degrees.into_iter().enumerate() {
        let mask = bank.view(slot, 1, 3);
        let mut libra = LibraRounds::new(&mask);
        let sum = mask_sum(&mask);
        t.absorb_field(b"mask-sum", &[sum]);
        let rho: Ext5 = t.challenge();
        let mut msg = product_message(&vec![vec![Ext5::ZERO, Ext5::ONE]; degree], degree);
        libra.mask_message(&mask, rho, &mut msg);
        let (reduced, r) = verifier_round(&mut t, b"round", Ext5::ONE + rho * sum, &msg, degree).unwrap();
        let eval = libra.bind(&mask, r);
        assert_eq!(eval, coefficients[slot].iter().rev().fold(Ext5::ZERO, |acc, &x| acc * r + x));
        assert_eq!(reduced - rho * eval, (0..degree).fold(Ext5::ONE, |acc, _| acc * r));
        let (mut point, scale) = bank.opening_point(slot, r, 3);
        point.resize(p.num_vars(), Ext5::ONE); // last aligned subcube
        assert_eq!(mle_eval_base(&table, &point), scale * eval);
        claims.push((point, scale * eval));
    }
    let proof = open(&p, state, &claims, &mut t.clone()).unwrap();
    verify(&p, &commitment, &claims, &proof, &mut t.clone()).unwrap();
    println!("exact masks: shared claims={} wire={}", claims.len(), encode_calldata(&p, &commitment, &claims, &proof).len());
    for i in 1..claims.len() {
        let mut wrong = claims.clone();
        wrong[i].1 += Ext5::ONE;
        assert!(verify(&p, &commitment, &wrong, &proof, &mut t.clone()).is_err());
    }
}

/// Calldata screen for a direct Fp61 GKR port. Only the opening is a real
/// JoinSplit fixture. Sample the existing Libra codec on a zero summand to
/// model the zero-byte mix, without claiming a proof or an EVM receipt.
/// Grant free wiring, limb decomposition, mask openings and verifier work.
#[test]
fn quarter_calldata_screen() {
    use dsig_field::libra::{power_mask_degree, LibraRounds, LimbMaskBank};
    use dsig_whir::merkle::ext5_be;

    let ports = Relation::load(Schedule::Quarter).ports;
    let segments: usize = ports.iter().map(|p| 1 + p.checkpoints.len()).sum();
    let vars = |bits: usize| (segments * bits).next_power_of_two().ilog2() as usize;
    let (c, a) = (vars(5 * 64), vars(25 * 64));
    assert_eq!((segments, c, a), (180, 16, 19));

    // On signs (-1)^bit, XOR is a product. Count (variables, gate degree)
    // before multiplying by one multilinear weight. Fuse rho/pi and iota.
    // Direct: five-way column parity C, theta from A and two C's, then chi.
    // Split: share D across five rows, then A*D. Split chi into AND and XOR.
    let direct = [(c, 5), (a, 3), (a, 3)];
    let split = [(c, 5), (c, 2), (a, 2), (a, 2), (a, 2)];
    let opening = &prefix_vectors()[0];
    let gas = |byte: &u8| if *byte == 0 { 10usize } else { 40 };
    let fixed = 21_000 + opening.iter().map(gas).sum::<usize>();
    const TARGET: usize = 4_456_311; // COMPARISON.md, SEAL self-submitted transfer
    for (name, layers, bytes) in [("direct", &direct[..], 90_720), ("split", &split[..], 79_440)] {
        let mut rng = XofRng::from_seed([73; 32]);
        let mut wire = Vec::new();
        let mut packed = Vec::new();
        let (mut tail, mut bits) = (0u128, 0);
        for _ in 0..6 {
            for &(rounds, degree) in layers {
                let (ell, width) = power_mask_degree(degree + 1);
                let bank = LimbMaskBank::sample(rounds, &mut rng);
                let mask = bank.view(0, rounds, ell);
                let mut libra = LibraRounds::new(&mask);
                let rho = rng.ext5();
                for _ in 0..rounds {
                    let mut message = vec![Ext5::ZERO; width];
                    libra.mask_message(&mask, rho, &mut message);
                    libra.bind(&mask, rng.ext5());
                    for value in message {
                        wire.extend(ext5_be(value));
                        for limb in value.0 {
                            tail |= u128::from(limb.value()) << bits;
                            bits += 61;
                            while bits >= 8 {
                                packed.push(tail as u8);
                                tail >>= 8;
                                bits -= 8;
                            }
                        }
                    }
                }
            }
        }
        if bits != 0 {
            packed.push(tail as u8);
        }
        assert_eq!(wire.len(), bytes);
        assert_eq!(packed.len(), (bytes * 61).div_ceil(64));
        for body in [wire, packed] {
            let floor = fixed + body.iter().map(gas).sum::<usize>();
            println!("model={name} opening={} messages={} floor={floor}", opening.len(), body.len());
            assert!(floor > TARGET);
        }
    }
    // A different masking scheme retaining the raw degrees would need a
    // new hiding argument. Compare its messages alone and the cost of also
    // carrying the mask sums and evaluations in today's MaskedSumcheckProof.
    let raw = 6 * 40 * direct.iter().map(|(vars, degree)| vars * (degree + 1)).sum::<usize>();
    let disclosures = 6 * 40 * direct.iter().map(|(vars, _)| vars + 1).sum::<usize>();
    assert_eq!(raw, 59_520);
    assert_eq!(disclosures, 13_680);
    assert!(fixed + 40 * raw < TARGET);
    println!("hypothetical exact-degree messages={raw} mask_disclosures={disclosures}");
}

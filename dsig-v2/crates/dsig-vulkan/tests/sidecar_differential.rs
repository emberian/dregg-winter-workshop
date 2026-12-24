//! The sidecar's prime-field prover on the GPU (`dsig_vulkan::sidecar`) against the host
//! prover: the field kernels against `MontFp`, a BaseFold commitment and opening, and a whole
//! Ed25519 batch proof (commitment and GKR on the device), byte for byte. Without a Vulkan GPU every test fails;
//! with `DSIG_VULKAN_ALLOW_SKIP` set it says so and returns.

use std::time::Instant;

use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::{self, CircleBaseFoldParams, CircleP256Profile};
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_sidecar::{PrimeField, Scalar};
use dsig_vulkan::service::{GpuService, with_sidecar_service};
use dsig_vulkan::{Device, sidecar};

fn gpu(test: &str) -> Option<Device> {
    match Device::open() {
        Ok(d) => {
            eprintln!("{test}: running on {} (Vulkan {:?})", d.info().name, d.info().api_version);
            Some(d)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "{test}: no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
            eprintln!("{test}: skipped: no Vulkan device ({e})");
            None
        }
    }
}

fn service(test: &str) -> Option<GpuService> {
    match GpuService::start() {
        Ok(s) => {
            eprintln!("{test}: GPU service on {}", s.info().name);
            Some(s)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "{test}: no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
            eprintln!("{test}: skipped: no GPU service ({e})");
            None
        }
    }
}

fn words<F: PrimeField>(v: &[F]) -> Vec<u64> {
    F::device_words(v).expect("MontFp words").to_vec()
}

fn elems<F: PrimeField>(w: &[u64]) -> Vec<F> {
    F::from_device_words(w).expect("the device's results are below p")
}

/// Elements whose Montgomery words or canonical values sit at the edges: 0, 1, -1, the
/// Montgomery words 1, p - 1, p - 2, 2^128 - 1 and a top-limb bit, and the canonical values
/// p - 1, p - 2 and 2^128.
fn edge_values<F: PrimeField>() -> Vec<F> {
    let p = F::device_field().unwrap().modulus.to_vec();
    let n = p.len();
    let minus = |k: u64| {
        let mut w = p.clone();
        w[0] -= k;
        w
    };
    let unit = |i: usize, v: u64| {
        let mut w = vec![0u64; n];
        w[i] = v;
        w
    };
    let mut wide = vec![0u64; n];
    wide[0] = u64::MAX;
    wide[1] = u64::MAX;
    let mut out = vec![F::ZERO, F::ONE, F::NEG_ONE];
    for w in [unit(0, 1), minus(1), minus(2), wide, unit(n - 1, 1 << ((F::MODULUS_BITS - 2) % 64))] {
        out.extend(elems::<F>(&w));
    }
    for canonical in [minus(1), minus(2), unit(2, 1)] {
        let mut bytes = vec![0u8; 8 * n];
        for (i, l) in canonical.iter().enumerate() {
            bytes[8 * i..8 * i + 8].copy_from_slice(&l.to_le_bytes());
        }
        out.push(F::read_le(&bytes).expect("below p"));
    }
    out
}

/// Products, sums, differences, canonical values and chains of products of `F` on the GPU are
/// MontFp's, on every pair of edge values and on random pairs.
fn kernels_match_montfp<F: PrimeField + std::fmt::Debug>(dev: &Device) {
    let field = F::device_field().unwrap();
    let edges = edge_values::<F>();
    let mut a: Vec<F> = Vec::new();
    let mut b: Vec<F> = Vec::new();
    for &x in &edges {
        for &y in &edges {
            a.push(x);
            b.push(y);
        }
    }
    let mut rng = XofRng::from_seed([0x5c; 32]);
    for _ in 0..4096 {
        a.push(F::sample_rng(&mut rng));
        b.push(F::sample_rng(&mut rng));
    }
    let (wa, wb) = (words(&a), words(&b));
    let run = |op: u32, iters: u32| sidecar::fp_ops(dev, &field, op, &wa, &wb, iters).unwrap().0;
    let prod: Vec<F> = elems(&run(0, 0));
    let sum: Vec<F> = elems(&run(1, 0));
    let diff: Vec<F> = elems(&run(2, 0));
    let canon = run(3, 0);
    let chain: Vec<F> = elems(&run(4, 5));
    let inv: Vec<F> = elems(&run(5, 0));
    let n = field.limbs();
    for i in 0..a.len() {
        let (x, y) = (a[i], b[i]);
        assert_eq!(prod[i], x * y, "{} product {i}: {x:?} {y:?}", field.name);
        assert_eq!(sum[i], x + y, "{} sum {i}: {x:?} {y:?}", field.name);
        assert_eq!(diff[i], x - y, "{} difference {i}: {x:?} {y:?}", field.name);
        let mut bytes = vec![0u8; 8 * n];
        x.write_le(&mut bytes);
        let want: Vec<u64> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        assert_eq!(&canon[i * n..(i + 1) * n], &want[..], "{} canonical value {i}: {x:?}", field.name);
        assert_eq!(chain[i], x * y * y * y * y * y, "{} chain {i}: {x:?} {y:?}", field.name);
        if !x.is_zero() {
            assert_eq!(inv[i], x.inverse(), "{} inverse {i}: {x:?}", field.name);
        }
    }
}

/// The field kernels of 2^255 - 19 and of BLS12-381's base field against MontFp.
#[test]
fn field_kernels_match_montfp() {
    let Some(dev) = gpu("field_kernels") else { return };
    kernels_match_montfp::<Fp25519>(&dev);
    kernels_match_montfp::<FpBls381>(&dev);
}

/// The product rate of the 2^255 - 19 kernel: `PRODUCT_RATE_N` elements (default 2^20) times
/// `PRODUCT_RATE_ITERS` (default 1024) dependent products, timed on the GPU.
#[test]
#[ignore = "measurement"]
fn fp25519_product_rate() {
    let Some(dev) = gpu("fp25519_product_rate") else { return };
    let field = Fp25519::device_field().unwrap();
    let n: usize = std::env::var("PRODUCT_RATE_N").ok().and_then(|v| v.parse().ok()).unwrap_or(1 << 20);
    let iters: u32 = std::env::var("PRODUCT_RATE_ITERS").ok().and_then(|v| v.parse().ok()).unwrap_or(1024);
    let mut rng = XofRng::from_seed([0x7a; 32]);
    let a: Vec<Fp25519> = (0..n).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
    let b: Vec<Fp25519> = (0..n).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
    let (wa, wb) = (words(&a), words(&b));
    for _ in 0..3 {
        let (_, ms) = sidecar::fp_ops(&dev, &field, 4, &wa, &wb, iters).unwrap();
        println!(
            "fp25519 products: {n} x {iters} in {ms:.2} ms GPU = {:.3} G products/s",
            (n as f64) * (iters as f64) / (ms * 1e6)
        );
    }
}

/// The elliptic-curve FFT domain of 2^255 - 19 built on the GPU from its plan (coset tables,
/// bit-reversed layer 0, isogeny layers) has the host domain's twiddles at every layer: one coset
/// (2^12, 2^16) and two cosets of the 2^22-point tree (2^23); BLS12-381's at 2^12 and 2^17.
#[test]
fn ecfft_domain_built_on_vulkan_is_the_host_domain() {
    use dsig_sidecar::accel::{DomainSource, DomainWords};
    let Some(dev) = gpu("ecfft_domain") else { return };
    let gb = sidecar::GpuBaseFold::new(std::rc::Rc::new(dev));
    let field = Fp25519::device_field().unwrap();
    for m in [12usize, 16, 23] {
        let plan = Fp25519::device_domain(m).expect("an ECFFT field");
        let key = (field.name, m);
        let t = Instant::now();
        gb.domain(&field, &DomainWords { key, log_size: m, source: DomainSource::Ecfft(plan) }).unwrap();
        let dev_ms = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let host = Fp25519::domain(m);
        let host_ms = t.elapsed().as_secs_f64() * 1e3;
        let tw1 = host.tw1.as_ref().expect("a general domain");
        assert_eq!(host.tw0.len(), plan.layers);
        for s in 0..plan.layers {
            let (d0, d1) = gb.domain_twiddles(key, s).unwrap();
            assert_eq!(d0, words(&host.tw0[s]), "m {m} layer {s} tw0");
            assert_eq!(d1, words(&tw1[s]), "m {m} layer {s} tw1");
        }
        println!("ecfft domain 2^{m}: GPU {dev_ms:.1} ms, host {host_ms:.1} ms");
    }
    let field = FpBls381::device_field().unwrap();
    for m in [12usize, 17] {
        let plan = FpBls381::device_domain(m).expect("an ECFFT field");
        let key = (field.name, m);
        gb.domain(&field, &DomainWords { key, log_size: m, source: DomainSource::Ecfft(plan) }).unwrap();
        let host = FpBls381::domain(m);
        let tw1 = host.tw1.as_ref().expect("a general domain");
        for s in 0..plan.layers {
            let (d0, d1) = gb.domain_twiddles(key, s).unwrap();
            assert_eq!(d0, words(&host.tw0[s]), "bls m {m} layer {s} tw0");
            assert_eq!(d1, words(&tw1[s]), "bls m {m} layer {s} tw1");
        }
    }
}

/// The roofline of one slot-sized commitment: `ROOFLINE_LOG_DEG` (default 22) random
/// coefficients of 2^255 - 19 at the Everyday80 batch schedule (rate 1/16), committed through the
/// GPU service three times; prints the device time of the encodes, the leaves and the tree, with
/// the products, permutations and bytes each moves.
#[test]
#[ignore = "measurement"]
fn basefold_commit_roofline() {
    let Some(svc) = service("basefold_roofline") else { return };
    let client = svc.client();
    let log_deg: usize = std::env::var("ROOFLINE_LOG_DEG").ok().and_then(|v| v.parse().ok()).unwrap_or(22);
    let params = CircleBaseFoldParams::batch(CircleP256Profile::Everyday80, log_deg, dsig_sidecar::Destination::Chain);
    let mut rng = XofRng::from_seed([0x11; 32]);
    let coeffs: Vec<Fp25519> = (0..1usize << log_deg).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
    let n = 1usize << params.log_domain();
    let leaves = params.num_leaves();
    let mask_n = leaves;
    let mask_live = params.log_deg - params.fold0;
    // General ECFFT butterflies: two products each, `live` layers of n / 2.
    let products = (log_deg * n + mask_live * mask_n) as f64;
    let layer_bytes = 32.0 * 2.0 * (n as f64);
    let encode_bytes = (log_deg as f64) * (2.0 * layer_bytes + 32.0 * (n as f64)) + (mask_live as f64) * 3.0 * 32.0 * (mask_n as f64);
    let leaf_msg = 1 + 32 * params.fiber_len() + 32 + params.salt_bytes;
    let leaf_perms = (leaves * (leaf_msg / 136 + 1)) as f64;
    let leaf_bytes = 32.0 * (n + mask_n) as f64 + (leaves * (params.salt_bytes + 32)) as f64;
    for _ in 0..3 {
        let before = client.sidecar_stats();
        with_sidecar_service(&client, || {
            let mut rng = XofRng::from_seed([0x12; 32]);
            basefold::commit::<Fp25519>(&params, coeffs.clone(), &mut rng).unwrap()
        });
        let s = client.sidecar_stats();
        let (e, l, t) = (s.encode_ms - before.encode_ms, s.leaf_ms - before.leaf_ms, s.node_ms - before.node_ms);
        println!(
            "log_deg {log_deg} domain 2^{}: encode {e:.1} ms ({:.2} G products/s, {:.0} GB/s), leaves {l:.1} ms ({:.2} G perm/s, {:.0} GB/s), tree {t:.1} ms ({:.2} G perm/s); upload {:.1} ms",
            params.log_domain(),
            products / (e * 1e6),
            encode_bytes / (e * 1e6),
            leaf_perms / (l * 1e6),
            leaf_bytes / (l * 1e6),
            (leaves as f64) / (t * 1e6),
            s.upload_ms - before.upload_ms,
        );
    }
}

/// A BaseFold commitment and opening at the Ed25519 batch schedule, through the GPU service:
/// the same root and the same proof as the host's, for every size from 2^11 to 2^15.
#[test]
fn basefold_on_vulkan_has_the_host_proof() {
    let Some(svc) = service("basefold") else { return };
    let client = svc.client();
    for log_deg in 11..=15usize {
        let params = CircleBaseFoldParams::batch(CircleP256Profile::Everyday80, log_deg, dsig_sidecar::Destination::Chain);
        if params.validate().is_err() {
            continue;
        }
        let mut rng = XofRng::from_seed([log_deg as u8; 32]);
        let coeffs: Vec<Fp25519> = (0..1usize << log_deg).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
        let weights: Vec<Fp25519> = (0..1usize << log_deg).map(|_| <Fp25519 as Scalar>::sample_rng(&mut rng)).collect();
        let claim = coeffs.iter().zip(&weights).fold(<Fp25519 as Scalar>::ZERO, |acc, (&c, &w)| acc + c * w);
        let prove = || {
            let mut rng = XofRng::from_seed([0xb7; 32]);
            let (com, state) = basefold::commit::<Fp25519>(&params, coeffs.clone(), &mut rng).unwrap();
            let mut t = Transcript::new(b"sidecar-differential");
            let proof = basefold::open(&state, &weights, claim, &mut t).unwrap();
            (com, proof)
        };
        let (host_com, host_proof) = prove();
        let (dev_com, dev_proof) = with_sidecar_service(&client, prove);
        assert_eq!(dev_com, host_com, "log_deg {log_deg}: root");
        assert_eq!(dev_proof.to_bytes(&params), host_proof.to_bytes(&params), "log_deg {log_deg}: proof bytes");
        assert_eq!(dev_proof, host_proof);
    }
    eprintln!("{:?}", client.sidecar_stats());
}

/// An Ed25519 batch (`ED25519_N` copies, default 16, of `ED25519_SLOT`'s captured signatures or
/// the test vectors) proved on the host and with the GPU service attached, from the same seed:
/// the same proof, byte for byte. Prints both prove times and the GPU's counters.
#[test]
fn ed25519_batch_on_vulkan_has_the_cpu_proof_bytes() {
    use dsig_sidecar::ed25519;
    let Some(svc) = service("ed25519_batch") else { return };
    let client = svc.client();
    let circuits = concat!(env!("CARGO_MANIFEST_DIR"), "/../dsig-sidecar/circuits");
    let path = match std::env::var("ED25519_SLOT") {
        Ok(slot) => format!("{circuits}/ed25519_{slot}.wit"),
        Err(_) => format!("{circuits}/ed25519_vectors.wit"),
    };
    let real = ed25519::parse_witnesses(&std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all dsig)"))).unwrap();
    let n: usize = std::env::var("ED25519_N").ok().and_then(|v| v.parse().ok()).unwrap_or(16);
    let copies: Vec<Vec<Fp25519>> = (0..n).map(|i| real[i % real.len()].clone()).collect();
    let sc = ed25519::batch::<Fp25519>(n, CircleP256Profile::Everyday80, dsig_sidecar::Destination::Offchain).unwrap();
    let prove = || {
        let mut rng = XofRng::from_seed([0x25; 32]);
        let t = Instant::now();
        let out = sc.prove::<Fp25519>(&copies, &mut rng).unwrap();
        (out, t.elapsed().as_secs_f64() * 1e3)
    };
    // The first host proof builds the domain (cached for the rest of the process).
    let (_, cold_ms) = prove();
    let ((host_pubs, host), host_ms) = prove();
    let ((dev_pubs, dev), dev_cold_ms) = with_sidecar_service(&client, prove);
    let (_, dev_ms) = with_sidecar_service(&client, prove);
    let bytes = |p: &dsig_sidecar::sidecar::SidecarProof<Fp25519>| {
        let mut out = p.commitment.root.clone();
        out.extend(p.gkr.to_bytes());
        out.extend(p.basefold.to_bytes(&sc.params));
        out
    };
    assert_eq!(dev_pubs, host_pubs);
    assert_eq!(bytes(&dev), bytes(&host), "proof bytes");
    assert_eq!(dev, host);
    sc.verify(&dev_pubs, &dev).unwrap();
    println!(
        "ed25519 n={n} log_deg {}: host prove {host_ms:.1} ms (first {cold_ms:.1} ms with the domain), GPU prove {dev_ms:.1} ms (first {dev_cold_ms:.1} ms with the domain built on the device); {:?}; {:?}",
        sc.params.log_deg,
        client.sidecar_stats(),
        client.sidecar_gkr_stats()
    );
}

/// The slot's Alpenglow fast certificate over BLS12-381 (epoch 1117's 644 keys, slot 482,658,308's
/// certificate from block 482,658,310's footer, its copies computed by `bls12381::cert_copies` and
/// `witness::pairing_copy`) proved on the host and with the GPU service attached, from the same
/// seed: the same epoch proof and certificate proof. Prints the prove times.
#[test]
fn bls_certificate_on_vulkan_has_the_cpu_proof_bytes() {
    use dsig_sidecar::bls12381::{BlsCertificate, BlsEpoch, alpenglow::FastCertificate, cert_copies, parse_witnesses, witness::pairing_copy};
    let Some(svc) = service("bls_certificate") else { return };
    let client = svc.client();
    let circuits = concat!(env!("CARGO_MANIFEST_DIR"), "/../dsig-sidecar/circuits");
    let read = |name: &str| std::fs::read(format!("{circuits}/{name}")).unwrap_or_else(|e| panic!("{name}: {e} (scripts/emit-all dsig)"));
    let n = 644;
    let profile = CircleP256Profile::Everyday80;
    let epoch = BlsEpoch::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let cert = BlsCertificate::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let keys = parse_witnesses(&read("alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
    let footer = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../consensus/helius/mainnet/block-482658310.footer.json")).unwrap();
    let fc = FastCertificate::from_footer(&footer, n).expect("a fast certificate");
    assert_eq!(fc.slot, 482_658_308);
    let (cert_copies, end) = cert_copies(&keys, &fc.bits);
    let pairing = pairing_copy(&fc.sig, &hash_to_g2(&fc.payload()), &[end[1], end[2]]).expect("the signature decodes");
    let prove = || {
        let mut rng = XofRng::from_seed([0x5b; 32]);
        let t = Instant::now();
        let (_, eproof, table) = epoch.prove::<FpBls381>(&keys, &mut rng).unwrap();
        let epoch_ms = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (_, cproof) = cert.prove::<FpBls381>(&table, &cert_copies, &pairing, &mut rng).unwrap();
        (eproof, cproof, epoch_ms, t.elapsed().as_secs_f64() * 1e3)
    };
    let (host_e, host_c, he_ms, hc_ms) = prove();
    let (dev_e, dev_c, de_ms, dc_ms) = with_sidecar_service(&client, prove);
    assert_eq!(dev_e, host_e, "epoch proof");
    assert_eq!(dev_c, host_c, "certificate proof");
    let (_, _, de2_ms, dc2_ms) = with_sidecar_service(&client, prove);
    println!(
        "bls epoch n={n}: host {he_ms:.1} ms, GPU {de_ms:.1} ms first, {de2_ms:.1} ms again; certificate: host {hc_ms:.1} ms, GPU {dc_ms:.1} ms first, {dc2_ms:.1} ms again; {:?}; {:?}",
        client.sidecar_stats(),
        client.sidecar_gkr_stats()
    );
}

/// blst's `H = hash_to_curve(msg, DST_POP)` (RFC 9380), as the receiver computes it.
fn hash_to_g2(msg: &[u8]) -> dsig_sidecar::bls12381::G2Coords {
    const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";
    let mut p = blst::blst_p2::default();
    let mut a = blst::blst_p2_affine::default();
    let mut ser = [0u8; 192];
    // SAFETY: blst writes into the three locals and reads `msg` and `DST_POP` within their lengths.
    unsafe {
        blst::blst_hash_to_g2(&mut p, msg.as_ptr(), msg.len(), DST_POP.as_ptr(), DST_POP.len(), core::ptr::null(), 0);
        blst::blst_p2_to_affine(&mut a, &p);
        blst::blst_p2_affine_serialize(ser.as_mut_ptr(), &a);
    }
    dsig_sidecar::bls12381::g2_from_uncompressed(&ser).unwrap()
}

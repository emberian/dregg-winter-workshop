//! The sidecar's prime-field prover on the GPU (`dsig_vulkan::sidecar`) against the host
//! prover: the field kernels against `MontFp`, a BaseFold commitment and opening, and a whole
//! Ed25519 batch proof (commitment and GKR on the device), byte for byte. Without a Vulkan GPU every test prints "skipped" and
//! returns; with `DSIG_VULKAN_REQUIRE_GPU=1` it fails instead.

use std::time::Instant;

use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::{self, CircleBaseFoldParams, CircleP256Profile};
use dsig_sidecar::fields::Fp25519;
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
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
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
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
            eprintln!("{test}: skipped: no GPU service ({e})");
            None
        }
    }
}

fn words(v: &[Fp25519]) -> Vec<u64> {
    Fp25519::device_words(v).expect("MontFp words").to_vec()
}

fn elems(w: &[u64]) -> Vec<Fp25519> {
    Fp25519::from_device_words(w).expect("the device's results are below p")
}

/// Elements whose Montgomery words or canonical values sit at the edges: 0, 1, -1, the
/// Montgomery words 1 and p - 1, p - 2, and canonical values near 2^255 and 2^128.
fn edge_values() -> Vec<Fp25519> {
    let p = Fp25519::device_field().unwrap().modulus.to_vec();
    let minus = |k: u64| {
        let mut w = p.clone();
        w[0] -= k;
        w
    };
    let mut out = vec![<Fp25519 as PrimeField>::ZERO, <Fp25519 as PrimeField>::ONE, <Fp25519 as PrimeField>::NEG_ONE];
    for w in [vec![1u64, 0, 0, 0], minus(1), minus(2), vec![u64::MAX, u64::MAX, 0, 0], vec![0, 0, 0, 1 << 62]] {
        out.extend(elems(&w));
    }
    for canonical in [minus(1), minus(2), vec![0, 0, 1, 0], vec![u64::MAX - 7, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_fffe]] {
        let mut bytes = [0u8; 32];
        for (i, l) in canonical.iter().enumerate() {
            bytes[8 * i..8 * i + 8].copy_from_slice(&l.to_le_bytes());
        }
        out.push(Fp25519::read_le(&bytes).expect("below p"));
    }
    out
}

/// Products, sums, differences, canonical values and chains of products of 2^255 - 19 on the
/// GPU are MontFp's, on every pair of edge values and on random pairs.
#[test]
fn fp25519_kernels_match_montfp() {
    let Some(dev) = gpu("fp25519_kernels") else { return };
    let field = Fp25519::device_field().unwrap();
    let edges = edge_values();
    let mut a: Vec<Fp25519> = Vec::new();
    let mut b: Vec<Fp25519> = Vec::new();
    for &x in &edges {
        for &y in &edges {
            a.push(x);
            b.push(y);
        }
    }
    let mut rng = XofRng::from_seed([0x5c; 32]);
    for _ in 0..4096 {
        a.push(<Fp25519 as PrimeField>::sample_rng(&mut rng));
        b.push(<Fp25519 as PrimeField>::sample_rng(&mut rng));
    }
    let (wa, wb) = (words(&a), words(&b));
    let run = |op: u32, iters: u32| elems(&sidecar::fp_ops(&dev, &field, op, &wa, &wb, iters).unwrap().0);
    let prod = run(0, 0);
    let sum = run(1, 0);
    let diff = run(2, 0);
    let canon = run(3, 0);
    let chain = run(4, 5);
    for i in 0..a.len() {
        let (x, y) = (a[i], b[i]);
        assert_eq!(prod[i], x * y, "product {i}: {x:?} {y:?}");
        assert_eq!(sum[i], x + y, "sum {i}: {x:?} {y:?}");
        assert_eq!(diff[i], x - y, "difference {i}: {x:?} {y:?}");
        assert_eq!(canon[i].0, x.to_canonical(), "canonical value {i}: {x:?}");
        assert_eq!(chain[i], x * y * y * y * y * y, "chain {i}: {x:?} {y:?}");
    }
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
/// (2^12, 2^16) and two cosets of the 2^22-point tree (2^23).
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
}

/// A BaseFold commitment and opening at the Ed25519 batch schedule, through the GPU service:
/// the same root and the same proof as the host's, for every size from 2^11 to 2^15.
#[test]
fn basefold_on_vulkan_has_the_host_proof() {
    let Some(svc) = service("basefold") else { return };
    let client = svc.client();
    for log_deg in 11..=15usize {
        let params = CircleBaseFoldParams::batch(CircleP256Profile::Everyday80, log_deg);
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
    let sc = ed25519::batch::<Fp25519>(n, CircleP256Profile::Everyday80).unwrap();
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

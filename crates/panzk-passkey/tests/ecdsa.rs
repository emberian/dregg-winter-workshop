//! The ECDSA coprocessor on a standalone spine: its segments and a `stmt` segment holding `qx`,
//! `qy` and `e` as big-endian bytes, tied together by [`EcdsaCo::wiring`].
//!
//! The tests without `#[ignore]` build tables and check the wiring relation directly; the
//! `#[ignore]` ones prove and verify (`cargo test --release -p panzk-passkey --test ecdsa --
//! --ignored`).

use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::hex;
use dsig_realcrypto::p256_ecdsa::U256;
use dsig_realcrypto::p256_ecdsa_circuit::{Assignment, Big, Choices, EcdsaCircuit, L, Pt, point_add};
use dsig_realcrypto::sha256::sha256;
use dsig_spine::piop::PiopSpineProof;
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::{Bits, Layout, SpineOpening, SpineProver, SpineVerifier};
use panzk_passkey::ecdsa::{self, EcdsaCo, NUMBER_BITS, number_bits_of_be_bytes};

const PROTOCOL: &[u8] = b"panzk-passkey/test/ecdsa/v1";
const TARGET: BinTarget = BinTarget::Qrom128;
const STMT: &str = "stmt";

fn u(h: &str) -> U256 {
    U256::from_be_bytes(&hex(h).try_into().expect("32 bytes"))
}

/// RFC 6979 A.2.5, SHA-256, message "sample".
struct Vector {
    qx: U256,
    qy: U256,
    e: U256,
    r: U256,
    s: U256,
}

fn rfc6979() -> Vector {
    Vector {
        qx: u("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"),
        qy: u("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"),
        e: U256::from_be_bytes(&sha256(b"sample")),
        r: u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"),
        s: u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"),
    }
}

/// Another key: `2 Q`.
fn other_key(v: &Vector) -> (U256, U256) {
    let q = Pt::affine(v.qx, v.qy);
    let two_q = point_add(&q, &q).out;
    assert!(!two_q.inf);
    (two_q.x, two_q.y)
}

struct System {
    co: EcdsaCo,
    layout: Layout,
}

/// What the verifier checks: the wiring, and whether the ECDSA descriptor is run.
#[derive(Clone)]
struct Checks {
    wiring: Wiring,
    ecdsa: bool,
}

struct Proof {
    opening: SpineOpening,
    ecdsa: Option<PiopSpineProof>,
    wiring: WiringProof,
}

impl Proof {
    /// `(total, [opening, ecdsa, wiring])` in bytes.
    fn byte_len(&self) -> (usize, [usize; 3]) {
        let parts = [self.opening.byte_len(), self.ecdsa.as_ref().map_or(0, PiopSpineProof::byte_len), self.wiring.byte_len()];
        (parts.iter().sum(), parts)
    }
}

#[derive(Debug, Default)]
struct Timings {
    commit: Duration,
    ecdsa: Duration,
    wiring: Duration,
    open: Duration,
}

/// `(what rejected, reason)`.
type Rejection = (&'static str, String);

impl System {
    fn new() -> Self {
        let co = EcdsaCo::new("ecdsa").expect("map");
        let mut specs = co.segments();
        specs.push((STMT, 10));
        let layout = Layout::new(&specs).expect("layout");
        Self { co, layout }
    }

    /// Position of bit `j` of byte `k` of number `n` (0 `qx`, 1 `qy`, 2 `e`) in `stmt`.
    fn stmt_bit(&self, n: usize, k: usize, j: usize) -> usize {
        self.layout.position(self.layout.id(STMT).unwrap(), 256 * n + 8 * k + j)
    }

    fn number_bits(&self, n: usize) -> [usize; NUMBER_BITS] {
        number_bits_of_be_bytes(&core::array::from_fn(|k| core::array::from_fn(|j| self.stmt_bit(n, k, j))))
    }

    /// The table: the ECDSA columns of `a` and `stmt` holding `(qx, qy, e)`.
    fn table(&self, a: &Assignment, stmt: [&U256; 3]) -> Vec<u64> {
        let mut words = vec![0u64; self.layout.words()];
        self.co.fill(&self.layout, a, &mut words).expect("widths fit");
        for (n, x) in stmt.iter().enumerate() {
            for (k, byte) in x.to_be_bytes().iter().enumerate() {
                for j in 0..8 {
                    let p = self.stmt_bit(n, k, j);
                    words[p / 64] |= (((byte >> j) & 1) as u64) << (p % 64);
                }
            }
        }
        words
    }

    /// The ECDSA wiring, and with `public = Some(..)` the statement bits fixed to it.
    fn checks(&self, public: Option<[&U256; 3]>) -> Checks {
        let mut w = Wiring::default();
        self.co.wiring(&self.layout, &mut w, &self.number_bits(0), &self.number_bits(1), &self.number_bits(2)).expect("wiring");
        if let Some(stmt) = public {
            for (n, x) in stmt.iter().enumerate() {
                for (k, byte) in x.to_be_bytes().iter().enumerate() {
                    for j in 0..8 {
                        w.fix(self.stmt_bit(n, k, j), (byte >> j) & 1 == 1);
                    }
                }
            }
        }
        Checks { wiring: w, ecdsa: true }
    }

    fn holds(&self, w: &Wiring, words: &[u64]) -> bool {
        w.holds(&Bits { layout: &self.layout, words })
    }

    /// Positions of the deferred `table.column` bits on `rows` that are tied to the statement.
    fn tied(&self, table: &str, column: &str, rows: impl Iterator<Item = usize>) -> Vec<usize> {
        rows.flat_map(|row| self.co.deferred_bits(&self.layout, table, column, row).unwrap())
            .filter(|&(_, i)| i < NUMBER_BITS)
            .map(|(p, _)| p)
            .collect()
    }

    fn prove(&self, words: Vec<u64>, a: &Assignment, checks: &Checks) -> (Proof, Timings) {
        let mut times = Timings::default();
        let mut rng = XofRng::from_seed([7; 32]);
        let mut t = BinTranscript::new(PROTOCOL);
        let witness = EcdsaCo::witness(a);
        let clock = Instant::now();
        let mut p = SpineProver::commit(self.layout.clone(), words, TARGET, b"", &mut t).expect("commit");
        times.commit = clock.elapsed();
        let clock = Instant::now();
        let ecdsa = checks.ecdsa.then(|| p.run(&self.co.prover(&witness), &mut rng, &mut t).expect("ecdsa prover"));
        times.ecdsa = clock.elapsed();
        let clock = Instant::now();
        let wiring = p.run(&checks.wiring, &mut rng, &mut t).expect("wiring prover");
        times.wiring = clock.elapsed();
        let clock = Instant::now();
        let opening = p.open(&mut t).expect("open");
        times.open = clock.elapsed();
        (Proof { opening, ecdsa, wiring }, times)
    }

    fn verify(&self, proof: &Proof, checks: &Checks) -> Result<(), Rejection> {
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SpineVerifier::new(self.layout.clone(), &proof.opening.commitment, TARGET, b"", &mut t)
            .map_err(|e| ("opening", format!("{e:?}")))?;
        let public = EcdsaCo::public();
        match (checks.ecdsa, &proof.ecdsa) {
            (true, Some(ep)) => v.run(&self.co.verifier(&public), ep, &mut t).map_err(|e| ("ecdsa", format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(("ecdsa", "proof presence".into())),
        }
        v.run(&checks.wiring, &proof.wiring, &mut t).map_err(|e| ("wiring", format!("{e:?}")))?;
        v.finish(&proof.opening.pcs, &mut t).map_err(|e| ("opening", format!("{e:?}")))
    }
}

fn honest() -> (System, Vector, Assignment) {
    let v = rfc6979();
    let a = ecdsa::assign(&v.qx, &v.qy, &v.e, &v.r, &v.s).expect("the vector verifies");
    (System::new(), v, a)
}

/// A table whose `stmt` holds another key than the one the ladder used.
fn tooth_a_table(sys: &System, v: &Vector, a: &Assignment) -> (Vec<u64>, U256, U256) {
    let (ox, oy) = other_key(v);
    (sys.table(a, [&ox, &oy, &v.e]), ox, oy)
}

/// The honest assignment with `ec.qx` on one doubling row replaced by another key's abscissa.
/// No gate of the descriptor reads `qx` on that row, so the assignment still satisfies it.
const MIXED_ROW: usize = 200;

fn tooth_b_assignment(v: &Vector, a: &Assignment) -> Assignment {
    let (ox, _) = other_key(v);
    let mut mixed = a.clone();
    mixed.ec.set_limbs("qx", MIXED_ROW, &Big::from_u256(&ox), L);
    mixed
}

/// The honest assignment for `(r, s + 1)`: same public values, a signature that does not verify.
fn tooth_c_assignment(v: &Vector) -> Assignment {
    let c = EcdsaCircuit::get();
    let q = Pt::affine(v.qx, v.qy);
    let (s1, _) = v.s.adc(&U256::ONE);
    let mut a = c.assign(&q, &v.e, &Choices::honest(&q, &v.e, &v.r, &s1));
    assert!(!a.closes);
    ecdsa::fit_inverses(&mut a).expect("fits");
    a
}

#[test]
fn layout_and_widths() {
    let sys = System::new();
    println!("segments {:?}, table 2^{} bits", sys.co.segments(), sys.layout.bit_vars());
    for t in sys.co.map().tables() {
        println!("  {}: {} bit columns of {} rows", t.name, t.columns.iter().map(|c| c.width).sum::<usize>(), 1usize << t.log_rows);
    }
    let ec = sys.co.map().tables().iter().map(|t| (t.name.clone(), t.vars())).collect::<Vec<_>>();
    assert_eq!(ec.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(), ["ec", "fin", "key"]);
}

#[test]
fn honest_table_satisfies_the_wiring() {
    let (sys, v, a) = honest();
    assert!(EcdsaCircuit::get().violations(&a).is_empty());
    let words = sys.table(&a, [&v.qx, &v.qy, &v.e]);
    assert!(sys.holds(&sys.checks(Some([&v.qx, &v.qy, &v.e])).wiring, &words));
    assert!(sys.holds(&sys.checks(None).wiring, &words));
    // Another statement does not.
    let (ox, oy) = other_key(&v);
    assert!(!sys.holds(&sys.checks(Some([&ox, &oy, &v.e])).wiring, &words));
    // The tie covers every deferred bit once: 512 + 2 rows of qx and of qy, 2 of e.
    let w = sys.checks(None).wiring;
    assert_eq!(w.equal.len(), (2 * 514 + 2) * NUMBER_BITS);
    assert_eq!(w.fixed.len(), (2 * 514 + 2) * (13 * L - NUMBER_BITS));
}

#[test]
fn tooth_tables() {
    let (sys, v, a) = honest();
    let c = EcdsaCircuit::get();
    // (a) the statement segment holds another key.
    let (words, ox, oy) = tooth_a_table(&sys, &v, &a);
    let checks = sys.checks(Some([&ox, &oy, &v.e]));
    assert!(!sys.holds(&checks.wiring, &words));
    let mut weak = checks.wiring.clone();
    let key = [sys.tied("ec", "qx", 0..512), sys.tied("ec", "qy", 0..512), sys.tied("key", "qx", 0..2), sys.tied("key", "qy", 0..2)].concat();
    weak.equal.retain(|(p, _)| !key.contains(p));
    assert!(sys.holds(&weak, &words));
    // (b) one ladder row carries another abscissa; the descriptor does not see it.
    let mixed = tooth_b_assignment(&v, &a);
    assert!(c.violations(&mixed).is_empty(), "{:?}", c.violations(&mixed));
    let words = sys.table(&mixed, [&v.qx, &v.qy, &v.e]);
    let checks = sys.checks(Some([&v.qx, &v.qy, &v.e]));
    assert!(!sys.holds(&checks.wiring, &words));
    let row = sys.tied("ec", "qx", MIXED_ROW..MIXED_ROW + 1);
    let mut weak = checks.wiring.clone();
    weak.equal.retain(|(p, _)| !row.contains(p));
    assert_eq!(weak.equal.len(), checks.wiring.equal.len() - NUMBER_BITS);
    assert!(sys.holds(&weak, &words));
    // (c) a signature that does not verify, with the right public values: the wiring holds.
    let forged = tooth_c_assignment(&v);
    assert!(!c.violations(&forged).is_empty());
    let words = sys.table(&forged, [&v.qx, &v.qy, &v.e]);
    assert!(sys.holds(&checks.wiring, &words));
}

fn report(label: &str, sys: &System, proof: &Proof, times: &Timings, verify: Duration) {
    let (total, [opening, ecdsa, wiring]) = proof.byte_len();
    println!(
        "{label}: table 2^{} bits; prove {:?} (commit {:?}, ecdsa {:?}, wiring {:?}, open {:?}); verify {:?}; proof {total} bytes (opening {opening}, ecdsa {ecdsa}, wiring {wiring}); threads {}",
        sys.layout.bit_vars(),
        times.commit + times.ecdsa + times.wiring + times.open,
        times.commit,
        times.ecdsa,
        times.wiring,
        times.open,
        verify,
        std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "default".into()),
    );
    if let Some(ep) = &proof.ecdsa {
        let piop = ep.piop.as_bytes().len();
        let evals: usize = ep.groups.iter().map(|g| 40 * g.bit_evals.len()).sum();
        println!(
            "{label}: ecdsa part: PIOP {piop} bytes; {} claim groups, bit evaluations {evals} bytes, BitZ bridges {} bytes",
            ep.groups.len(),
            ep.byte_len() - piop - evals
        );
    }
}

/// The ECDSA descriptor's oracle on the spine binds nothing of its own (the table's root is in
/// the transcript); the same here, to time the PIOP without its bridges.
struct NoOracle;

impl dsig_piop::Oracle for NoOracle {
    fn commit(&mut self, _table: usize, _columns: &[(usize, &[dsig_field::Fp])]) -> Vec<u8> {
        b"none".to_vec()
    }
}

/// An honest proof for a public `(Q, e)`: the statement segment fixed to it.
#[test]
#[ignore = "proves; run on the build box"]
fn honest_fixed_statement_proves() {
    let clock = Instant::now();
    let (sys, v, a) = honest();
    let witness_time = clock.elapsed();
    let checks = sys.checks(Some([&v.qx, &v.qy, &v.e]));
    let words = sys.table(&a, [&v.qx, &v.qy, &v.e]);
    let (proof, times) = sys.prove(words, &a, &checks);
    let clock = Instant::now();
    sys.verify(&proof, &checks).expect("honest proof verifies");
    report("fixed", &sys, &proof, &times, clock.elapsed());
    println!("witness (assignment, Rust) {witness_time:?}");
    let witness = EcdsaCo::witness(&a);
    let clock = Instant::now();
    let mut t = dsig_field::Transcript::new(PROTOCOL);
    let (_piop, _claims) = dsig_piop::prove_deferring(&witness, sys.co.map().deferred(), &mut NoOracle, &mut t).expect("complete witness");
    println!("fixed: the PIOP alone (prove_deferring, no bit evaluations or bridges) {:?}", clock.elapsed());
    // The same proof does not verify for another key.
    let (ox, oy) = other_key(&v);
    assert_eq!(sys.verify(&proof, &sys.checks(Some([&ox, &oy, &v.e]))).unwrap_err().0, "wiring");
}

/// An honest proof with the key and digest free: committed bits no check reveals.
#[test]
#[ignore = "proves; run on the build box"]
fn honest_free_statement_proves() {
    let (sys, v, a) = honest();
    let checks = sys.checks(None);
    let (proof, times) = sys.prove(sys.table(&a, [&v.qx, &v.qy, &v.e]), &a, &checks);
    let clock = Instant::now();
    sys.verify(&proof, &checks).expect("honest proof verifies");
    report("free", &sys, &proof, &times, clock.elapsed());
}

/// Tooth (a): the statement names another key than the ladder used. The wiring rejects; without
/// the copies of the deferred key columns to the statement, it accepts.
#[test]
#[ignore = "proves; run on the build box"]
fn tooth_statement_key_differs() {
    let (sys, v, a) = honest();
    let (words, ox, oy) = tooth_a_table(&sys, &v, &a);
    let checks = sys.checks(Some([&ox, &oy, &v.e]));
    let (proof, _) = sys.prove(words.clone(), &a, &checks);
    assert_eq!(sys.verify(&proof, &checks).unwrap_err().0, "wiring");

    let key = [sys.tied("ec", "qx", 0..512), sys.tied("ec", "qy", 0..512), sys.tied("key", "qx", 0..2), sys.tied("key", "qy", 0..2)].concat();
    let mut weak = checks.clone();
    weak.wiring.equal.retain(|(p, _)| !key.contains(p));
    assert_eq!(weak.wiring.equal.len(), checks.wiring.equal.len() - 2 * 514 * NUMBER_BITS);
    let (proof, _) = sys.prove(words, &a, &weak);
    sys.verify(&proof, &weak).expect("without the key copies, the forged statement is accepted");
}

/// Tooth (b): a ladder row whose `ec.qx` is another key's. The descriptor accepts it; the wiring
/// rejects; without that row's copies, it accepts.
#[test]
#[ignore = "proves; run on the build box"]
fn tooth_mixed_key_ladder() {
    let (sys, v, a) = honest();
    let mixed = tooth_b_assignment(&v, &a);
    let words = sys.table(&mixed, [&v.qx, &v.qy, &v.e]);
    let checks = sys.checks(Some([&v.qx, &v.qy, &v.e]));
    let (proof, _) = sys.prove(words.clone(), &mixed, &checks);
    assert_eq!(sys.verify(&proof, &checks).unwrap_err().0, "wiring");

    let row = sys.tied("ec", "qx", MIXED_ROW..MIXED_ROW + 1);
    let mut weak = checks.clone();
    weak.wiring.equal.retain(|(p, _)| !row.contains(p));
    let (proof, _) = sys.prove(words, &mixed, &weak);
    sys.verify(&proof, &weak).expect("without that row's copies, the mixed ladder is accepted");
}

/// Tooth (c): a signature that does not verify, with the right public values. The descriptor
/// rejects; without it, the wiring alone accepts.
#[test]
#[ignore = "proves; run on the build box"]
fn tooth_tampered_signature() {
    let (sys, v, _) = honest();
    let forged = tooth_c_assignment(&v);
    let words = sys.table(&forged, [&v.qx, &v.qy, &v.e]);
    let checks = sys.checks(Some([&v.qx, &v.qy, &v.e]));
    let (proof, _) = sys.prove(words.clone(), &forged, &checks);
    assert_eq!(sys.verify(&proof, &checks).unwrap_err().0, "ecdsa");

    let weak = Checks { ecdsa: false, ..checks };
    let (proof, _) = sys.prove(words, &forged, &weak);
    sys.verify(&proof, &weak).expect("without the descriptor, the forged signature is accepted");
}

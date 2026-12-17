//! Experimental one-in/one-out fixed-denomination payment. The verifier must
//! authenticate the funded prefix against chain state and bind the scope to
//! chain, vault, denomination and policy. This does not mutate vault state.
//!
//! A funded commitment is SHAKE256(DRGCOHC1 || scope || secret), truncated to
//! 48 bytes. Its nullifier is SHAKE256(DRGCOHN1 || scope || secret || indexLE64)
//! with the same output length. Both permutations use the same committed secret
//! words. The public cohort is visible, so a singleton provides no sender anonymity.
//!
//! CHP1 binds scope, authenticated prefix digest, nullifier, output commitment
//! and terms digest, in that order, in the proof transcript. These are external
//! public inputs. A recipient must check that the output matches their invoice.
//! Always charge fees separately to preserve the fixed denomination.

use dsig_binfield::{
    pcs::FiberWire,
    wire::{Reader, Writer},
    BinPcsParams, BinTranscript, BinZkProfile,
};
use dsig_field::{
    keccak::{keccak256, round, shake256_parts, RC},
    rng::XofRng,
};
use dsig_slab::{
    hidden::{Coprocessor, HiddenProof},
    keccak_in_place::{KeccakInPlaceCo, KeccakInPlaceProof, PermHost, PermPort, QuarterPort},
    word_ops::{ShiftOp, WordAndCo, WordAndProof, WordLin, WordSystem},
    zk::{uniform_target, PlanChoice, ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening},
    Layout, SegId,
};
use zeroize::Zeroizing;

pub const SLOTS: usize = 64;
pub type Commitment = [u8; 48];

/// Public rows in consecutive absolute positions, with no padding on the wire.
#[derive(Clone, Copy)]
pub struct Cohort<'a> {
    first: u64,
    funded: &'a [Commitment],
}

/// Private word positions in the composable selector gadget.
pub const SELECTOR: usize = 0;
pub const INDEX: usize = 1;
pub const COMMITMENT: usize = 2;
pub const WORDS: usize = COMMITMENT + 6;

impl<'a> Cohort<'a> {
    pub fn new(first: u64, funded: &'a [Commitment]) -> Option<Self> {
        // Alignment makes first + i safe even for the last cohort of the u64 space.
        (first & 63 == 0 && (1..=SLOTS).contains(&funded.len())).then_some(Self { first, funded })
    }

    /// Keccak256 over Solidity packed bytes8, bytes32, uint64, uint8 and raw rows.
    pub fn digest(&self, scope: &[u8; 32]) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(49 + 48 * self.funded.len());
        bytes.extend_from_slice(b"DRGCOH01");
        bytes.extend_from_slice(scope);
        bytes.extend_from_slice(&self.first.to_be_bytes());
        bytes.push(self.funded.len() as u8);
        bytes.extend_from_slice(self.funded.as_flattened());
        keccak256(&bytes)
    }

    /// All eight words are private. Embed via WordSystemComposer using the same
    /// commitment and index wires as the ownership and nullifier subrelations.
    pub fn witness(&self, slot: usize) -> Option<[u64; WORDS]> {
        let commitment = self.funded.get(slot)?;
        let mut words = [0; WORDS];
        words[SELECTOR] = 1 << slot;
        words[INDEX] = self.first + slot as u64;
        words[COMMITMENT..].copy_from_slice(&le_words::<6>(commitment));
        Some(words)
    }

    /// The 63 nontrivial products of PrefixParity.lean occupy a single AND row.
    /// Each projected bit takes one further word row with a public constant mask.
    pub fn system(&self) -> WordSystem {
        let mut sys = WordSystem::new(WORDS);
        let selector = WordLin::word(SELECTOR);
        // At position i, XOR of the shifts contains exactly bits 0..i (exclusive).
        let prefix = WordLin {
            terms: (1..64).map(|s| (SELECTOR, ShiftOp::Sll(s))).collect(),
            constant: 0,
        };
        sys.push_lin(&selector, &prefix, &WordLin::zero());
        let top = WordLin::from_const(1 << 63);
        sys.push_lin(&selector.xor_with(&prefix), &top, &top);
        // With exactly one bit set, excluding the suffix is equivalent to
        // projecting a public occupancy column and demanding one.
        let occupied = u64::MAX >> (SLOTS - self.funded.len());
        sys.push_lin(&selector, &WordLin::from_const(!occupied), &WordLin::zero());
        sys.push_lin(
            &WordLin::word(INDEX),
            &WordLin::from_const(!63),
            &WordLin::from_const(self.first),
        );

        let mut project = |word: usize, bit: usize, column: u64| {
            // Shift the output and each selected input coefficient to bit zero.
            let mut eq = WordLin::shifted(word, ShiftOp::Srl(bit as u8));
            for slot in 0..SLOTS {
                if column & (1 << slot) != 0 {
                    eq.terms.push((SELECTOR, ShiftOp::Srl(slot as u8)));
                }
            }
            sys.push_lin(&eq, &WordLin::from_const(1), &WordLin::zero());
        };
        for bit in 0..6 {
            let column = (0..SLOTS).fold(0, |mask, i| mask | (((i as u64 >> bit) & 1) << i));
            project(INDEX, bit, column);
        }
        for bit in 0..384 {
            let column = self.funded.iter().enumerate().fold(0, |mask, (i, row)| {
                mask | ((((row[bit / 8] >> (bit % 8)) & 1) as u64) << i)
            });
            project(COMMITMENT + bit / 64, bit % 64, column);
        }
        sys
    }
}

const C_TAG: &[u8; 8] = b"DRGCOHC1";
const N_TAG: &[u8; 8] = b"DRGCOHN1";
const DOMAIN: &[u8] = b"DRGCOH/spend/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const INPUT: usize = WORDS;
const N_DOMAIN: usize = INPUT + 25;
const STATES: usize = N_DOMAIN + 1;
const TRACE_WORDS: usize = STATES + 2 * 4 * 25;

/// Recipient generates a fresh, high-entropy secret offline and sends only this commitment.
pub fn commitment(scope: &[u8; 32], secret: &[u8; 48]) -> Commitment {
    let mut out = [0; 48];
    shake256_parts(&[C_TAG, scope, secret], &mut out);
    out
}

/// Remains stable across extensions of a funded prefix. Two funded positions
/// holding the same commitment have different nullifiers.
pub fn nullifier(scope: &[u8; 32], secret: &[u8; 48], position: u64) -> [u8; 48] {
    let mut out = [0; 48];
    shake256_parts(&[N_TAG, scope, secret, &position.to_le_bytes()], &mut out);
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Payment {
    pub scope: [u8; 32],
    pub nullifier: [u8; 48],
    pub output: Commitment,
    /// Caller-supplied digest of canonical public terms, including fees and expiry.
    pub terms: [u8; 32],
}

impl Payment {
    /// Fixed-width public transcript, 192 bytes.
    pub fn statement(&self, cohort: Cohort<'_>) -> [u8; 192] {
        let mut out = [0; 192];
        out[..32].copy_from_slice(&self.scope);
        out[32..64].copy_from_slice(&cohort.digest(&self.scope));
        out[64..112].copy_from_slice(&self.nullifier);
        out[112..160].copy_from_slice(&self.output);
        out[160..].copy_from_slice(&self.terms);
        out
    }
}

fn le_words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

// C absorbs tag, scope and secret (11 words) in one SHAKE256 rate block.
// N reuses all four scope and six secret wires verbatim. Only the tag and
// the last two message/padding words differ. The index wire is private.
fn ports() -> [QuarterPort; 2] {
    std::array::from_fn(|i| {
        let mut inputs: Vec<_> = (INPUT..INPUT + 25).collect();
        if i == 1 {
            inputs[0] = N_DOMAIN;
            inputs[11] = INDEX;
            inputs[12] = INPUT + 11;
        }
        let state = |n: usize| std::array::from_fn::<_, 25, _>(|j| STATES + 100 * i + 25 * n + j);
        QuarterPort {
            port: PermPort {
                in_words: inputs,
                out_words: state(3).to_vec(),
            },
            checkpoints: (0..3).map(state).collect(),
        }
    })
}

fn fixed_inputs(scope: &[u8; 32]) -> impl Iterator<Item = (usize, u64)> {
    let mut input = [0u64; 25];
    input[0] = u64::from_le_bytes(*C_TAG);
    input[1..5].copy_from_slice(&le_words::<4>(scope));
    input[11] = 0x1f;
    input[16] = 1 << 63;
    input
        .into_iter()
        .enumerate()
        .filter(|(i, _)| !(5..11).contains(i))
        .map(|(i, w)| (INPUT + i, w))
        .chain([(N_DOMAIN, u64::from_le_bytes(*N_TAG))])
}

fn relation(cohort: Cohort<'_>, payment: &Payment) -> WordSystem {
    let mut sys = cohort.system();
    sys.word_count = TRACE_WORDS;
    let mut equal = |idx: usize, rhs: WordLin| {
        sys.push_lin(&WordLin::word(idx), &WordLin::from_const(u64::MAX), &rhs);
    };
    for (i, w) in fixed_inputs(&payment.scope) {
        equal(i, WordLin::from_const(w));
    }
    let [c, n] = ports();
    for (i, w) in le_words::<6>(&payment.nullifier).into_iter().enumerate() {
        equal(c.port.out_words[i], WordLin::word(COMMITMENT + i));
        equal(n.port.out_words[i], WordLin::from_const(w));
    }
    sys
}

fn trace(selector: &[u64; WORDS], scope: &[u8; 32], secret: &[u8; 48]) -> Zeroizing<Vec<u64>> {
    let mut data = Zeroizing::new(vec![0u64; TRACE_WORDS.next_power_of_two()]);
    data[..WORDS].copy_from_slice(selector);
    for (i, w) in fixed_inputs(scope) {
        data[i] = w;
    }
    data[INPUT + 5..INPUT + 11].copy_from_slice(&le_words::<6>(secret));
    for p in ports() {
        let mut state = Zeroizing::new(std::array::from_fn::<_, 25, _>(|j| data[p.port.in_words[j]]));
        let outputs = p
            .checkpoints
            .iter()
            .map(|x| x.as_slice())
            .chain([p.port.out_words.as_slice()]);
        for (rounds, destination) in RC.as_chunks::<6>().0.iter().zip(outputs) {
            for &rc in rounds {
                round(&mut state, rc);
            }
            for (&i, &w) in destination.iter().zip(state.iter()) {
                data[i] = w;
            }
        }
    }
    data
}

fn params() -> BinPcsParams {
    BinPcsParams::new_with_schedule(19, 9, vec![5], 8, uniform_target(PROFILE), 18).expect("fixed cohort schedule")
}

fn plan(sys: &WordSystem) -> (Layout, WordAndCo<'_>, KeccakInPlaceCo) {
    let stride_vars = WordAndCo::segment_vars(sys);
    let layout = Layout::new(&[("input", stride_vars)]).expect("fixed cohort layout");
    let rows = WordAndCo::new(&layout, "input", sys).expect("verifier-compiled rows");
    let hash = KeccakInPlaceCo::quarter(
        &layout,
        vec![PermHost {
            seg: SegId(0),
            lane_vars: 0,
            stride_vars,
            ports: ports().to_vec(),
        }],
    )
    .expect("fixed cohort ports");
    (layout, rows, hash)
}

/// Authorize exactly one recipient commitment under the input denomination.
/// This experimental proof does not prove that the recipient knows its opening.
pub fn prove(
    cohort: Cohort<'_>,
    scope: [u8; 32],
    slot: usize,
    secret: &[u8; 48],
    output: Commitment,
    terms: [u8; 32],
) -> Result<(Payment, Vec<u8>), String> {
    let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
    prove_inner(cohort, scope, slot, secret, output, terms, &mut rng)
}

fn prove_inner(
    cohort: Cohort<'_>,
    scope: [u8; 32],
    slot: usize,
    secret: &[u8; 48],
    output: Commitment,
    terms: [u8; 32],
    rng: &mut XofRng,
) -> Result<(Payment, Vec<u8>), String> {
    let selected = Zeroizing::new(cohort.witness(slot).ok_or("unfunded position")?);
    let payment = Payment {
        scope,
        nullifier: nullifier(&scope, secret, selected[INDEX]),
        output,
        terms,
    };
    let statement = payment.statement(cohort);
    let sys = relation(cohort, &payment);
    let data = trace(&selected, &scope, secret);
    if !sys.eval_check(&data[..TRACE_WORDS]) {
        return Err("incorrect opening".into());
    }
    let (layout, rows, hash) = plan(&sys);
    let shapes = [
        rows.hidden_shape(&layout).mask_shape(),
        hash.hidden_shape(&layout).mask_shape(),
    ];
    for _ in 0..16 {
        let mut t = BinTranscript::new(DOMAIN);
        let mut p = ZkSlabProver::commit_uniform_with_plan(
            layout.clone(),
            &data,
            &shapes,
            &statement,
            PROFILE,
            &PlanChoice::Pinned(params()),
            rng,
            &mut t,
        )
        .map_err(|e| format!("commit: {e:?}"))?;
        let a = p.run_hidden(&rows, rng, &mut t).map_err(|e| format!("rows: {e:?}"))?;
        let b = p.run_hidden(&hash, rng, &mut t).map_err(|e| format!("hash: {e:?}"))?;
        let opening = match p.open_uniform_encoded(FiberWire::Reduced, &mut t) {
            Ok(o) => o,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("open: {e:?}")),
        };
        let mut w = Writer::new();
        w.tag(b"CHP1");
        a.write_with(&mut w, &a.inner().to_bytes());
        b.write_with(&mut w, &b.inner().to_bytes());
        w.part(&opening.to_bytes());
        return Ok((payment, w.finish()));
    }
    Err("general position retry limit".into())
}

/// Verify the native proof only. The caller must authenticate cohort and
/// scope, check terms and atomically consume the nullifier and create output.
pub fn verify(cohort: Cohort<'_>, payment: &Payment, proof: &[u8]) -> bool {
    verify_inner(cohort, payment, proof).is_some()
}

fn verify_inner(cohort: Cohort<'_>, payment: &Payment, proof: &[u8]) -> Option<()> {
    if proof.len() > 128 * 1024 {
        return None;
    }
    let mut r = Reader::new(proof);
    r.tag(b"CHP1")?;
    let a = HiddenProof::read_with(&mut r, WordAndProof::from_bytes)?;
    let b = HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes)?;
    let opening = ZkUniformOpening::from_bytes(r.rest())?;
    let sys = relation(cohort, payment);
    let (layout, rows, hash) = plan(&sys);
    let shapes = [
        rows.hidden_shape(&layout).mask_shape(),
        hash.hidden_shape(&layout).mask_shape(),
    ];
    let mut t = BinTranscript::new(DOMAIN);
    let mut v = ZkSlabVerifier::new_uniform_with_plan(
        layout,
        &shapes,
        &opening,
        &payment.statement(cohort),
        PROFILE,
        &PlanChoice::Pinned(params()),
        &mut t,
    )
    .ok()?;
    v.run_hidden(&rows, &a, &mut t).ok()?;
    v.run_hidden(&hash, &b, &mut t).ok()?;
    v.finish_uniform_encoded(&opening, FiberWire::Reduced, &mut t).ok()?;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entries() -> [Commitment; SLOTS] {
        std::array::from_fn(|i| std::array::from_fn(|j| (i * 48 + j) as u8))
    }

    #[test]
    fn evm_digest_and_shape() {
        let rows = entries();
        assert!(Cohort::new(0, &[]).is_none());
        assert!(Cohort::new(1, &rows).is_none());
        assert!(Cohort::new(0, &[[0; 48]; 65]).is_none());
        let c = Cohort::new(128, &rows[..2]).unwrap();
        let digest = c.digest(&[0x11; 32]);
        assert_eq!(
            digest,
            [
                0xf6, 0x9a, 0xb3, 0x39, 0x6e, 0x47, 0xe7, 0xee, 0x3d, 0xdf, 0x47, 0x94, 0x92, 0xb7, 0xb9, 0x58, 0x67,
                0xe3, 0xbd, 0xf5, 0x56, 0x97, 0xfb, 0xd8, 0x42, 0x87, 0x53, 0x84, 0x90, 0x7b, 0xdb, 0xb7,
            ]
        );
        assert_ne!(digest, c.digest(&[0x12; 32]));
        assert_ne!(digest, Cohort::new(128, &rows[..1]).unwrap().digest(&[0x11; 32]));
        assert_ne!(digest, Cohort::new(64, &rows[..2]).unwrap().digest(&[0x11; 32]));
    }

    #[test]
    fn private_word_selection() {
        let rows = entries();
        let c = Cohort::new(u64::MAX - 63, &rows).unwrap();
        let sys = c.system();
        sys.validate().unwrap();
        assert_eq!(sys.num_rows(), 394);
        for slot in 0..64 {
            let w = c.witness(slot).unwrap();
            assert!(sys.eval_check(&w));
            assert_eq!(w[INDEX], c.first + slot as u64);
        }
        let w = c.witness(63).unwrap();
        for bit in 0..WORDS * 64 {
            let mut bad = w;
            bad[bit / 64] ^= 1 << (bit % 64);
            assert!(!sys.eval_check(&bad));
        }
        // Projections and final parity hold for the XOR of three honest
        // witnesses. Only the prefix products can reject this combination.
        let bad = [0, 17, 63].map(|slot| c.witness(slot).unwrap());
        let w: [u64; WORDS] = std::array::from_fn(|i| bad[0][i] ^ bad[1][i] ^ bad[2][i]);
        assert!(!sys.eval_check(&w));
        for row in 1..sys.num_rows() {
            let [a, b, c] = sys.eval_row(row, &w);
            assert_eq!(a & b, c);
        }
    }

    #[test]
    fn padding_is_excluded_even_when_the_last_funded_row_is_zero() {
        let rows = [[0; 48]; SLOTS];
        let full = Cohort::new(0, &rows).unwrap();
        for n in 1..SLOTS {
            let partial = Cohort::new(0, &rows[..n]).unwrap();
            let sys = partial.system();
            assert!(sys.eval_check(&full.witness(n - 1).unwrap()));
            assert!(partial.witness(n).is_none());
            assert!(!sys.eval_check(&full.witness(n).unwrap()));
        }
    }

    #[test]
    fn native_payment() {
        let scope = [0x11; 32];
        let secret = [0x42; 48];
        let mut rows = entries();
        rows[36] = commitment(&scope, &secret);
        rows[62] = rows[36];
        let cohort = Cohort::new(128, &rows).unwrap();
        let output = commitment(&scope, &[7; 48]);
        let terms = [9; 32];
        let mut rng = XofRng::from_seed([5; 32]);
        assert!(prove_inner(cohort, scope, 35, &secret, output, terms, &mut rng).is_err());
        let (payment, proof) = prove_inner(cohort, scope, 36, &secret, output, terms, &mut rng).unwrap();
        assert_eq!(payment.nullifier, nullifier(&scope, &secret, 164));
        assert_ne!(payment.nullifier, nullifier(&scope, &secret, 190));
        assert!(verify(cohort, &payment, &proof));
        assert!(!verify(Cohort::new(128, &rows[..63]).unwrap(), &payment, &proof));
        assert!(!verify(Cohort::new(192, &rows).unwrap(), &payment, &proof));
        for bad in [
            Payment {
                output: rows[7],
                ..payment.clone()
            },
            Payment {
                terms: [0; 32],
                ..payment.clone()
            },
            Payment {
                scope: [0; 32],
                ..payment.clone()
            },
            Payment {
                nullifier: nullifier(&scope, &secret, 190),
                ..payment.clone()
            },
        ] {
            assert!(!verify(cohort, &bad, &proof));
        }
        assert!(!verify(cohort, &payment, &proof[..proof.len() - 1]));
        let mut corrupted = proof;
        corrupted[20] ^= 1;
        assert!(!verify(cohort, &payment, &corrupted));
    }

    #[test]
    fn growth_keeps_the_same_nullifier() {
        let scope = [0x11; 32];
        let secret = [0x42; 48];
        let mut rows: [Commitment; SLOTS] = std::array::from_fn(|i| commitment(&scope, &[i as u8; 48]));
        rows[0] = commitment(&scope, &secret);
        // Independent SHAKE256 reference vectors for fixed 48-byte squeezes.
        let hex = |bytes: [u8; 48]| bytes.iter().map(|x| format!("{x:02x}")).collect::<String>();
        assert_eq!(
            hex(rows[0]),
            "4db6c0d1be7294a3415b9ad7aff979885c3596312a83d31e0cd173c4cf1140d171212ce05d67495b87edc91b5b4c8623"
        );
        assert_eq!(
            hex(nullifier(&scope, &secret, 128)),
            "2800c7cbb9c1a0b3c55e569980218daa8eb2bfca525e02e4b900c0dee4b5c3e274e6775c47446615cb255da4adfa69ba"
        );
        let output = commitment(&scope, &[0x81; 48]);
        let terms = [9; 32];
        let p = params();
        // dsig-v2/lean/Dsig/ConcreteSecurity/EvmCohortPlan.lean
        assert_eq!(
            (
                p.bit_vars,
                p.log_inv_rate,
                &p.fold_schedule[..],
                p.final_vars,
                p.pow_bits
            ),
            (19, 9, &[5][..], 8, 18)
        );
        assert_eq!((p.agreement, p.mca_m, p.mca_d, p.queries), (48729, 4117, 634547, 58));
        eprintln!(
            "CHP1 plan: q={} agreement={} m={} d={}",
            p.queries, p.agreement, p.mca_m, p.mca_d
        );
        let mut rng = XofRng::from_seed([0x55; 32]);
        for n in [1, 16, 64] {
            let cohort = Cohort::new(128, &rows[..n]).unwrap();
            let (payment, proof) = prove_inner(cohort, scope, 0, &secret, output, terms, &mut rng).unwrap();
            assert!(verify(cohort, &payment, &proof));
            assert_eq!(payment.nullifier, nullifier(&scope, &secret, 128));
            report(cohort, &payment, &proof);
        }
        // Independently open the recipient's new note after an assumed ledger append.
        let next = [output];
        let cohort = Cohort::new(192, &next).unwrap();
        let (payment, proof) = prove_inner(cohort, scope, 0, &[0x81; 48], rows[8], terms, &mut rng).unwrap();
        assert!(verify(cohort, &payment, &proof));
        assert_eq!(payment.nullifier, nullifier(&scope, &[0x81; 48], 192));
    }

    fn report(cohort: Cohort<'_>, payment: &Payment, proof: &[u8]) {
        let n = cohort.funded.len();
        let mut r = Reader::new(proof);
        r.tag(b"CHP1").unwrap();
        HiddenProof::read_with(&mut r, WordAndProof::from_bytes).unwrap();
        let front = proof.len() - r.rest().len();
        let mut r = Reader::new(&proof[front..]);
        HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes).unwrap();
        let opening = r.rest().len();
        eprintln!(
            "CHP1 n={n}: {} bytes (rows+tag {front}, Keccak {}, opening {opening})",
            proof.len(),
            proof.len() - front - opening
        );
        if let Some(path) = std::env::var_os("COHORT_FIXTURES") {
            let dir = std::path::Path::new(&path);
            std::fs::create_dir_all(dir).unwrap();
            std::fs::write(dir.join(format!("{n}-proof.bin")), proof).unwrap();
            std::fs::write(dir.join(format!("{n}-statement.bin")), payment.statement(cohort)).unwrap();
            std::fs::write(dir.join(format!("{n}-rows.bin")), cohort.funded.as_flattened()).unwrap();
        }
    }
}

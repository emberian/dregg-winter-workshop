//! True two-prover blinded cospan port composition on [`ZkSlabProver`] / [`ZkSlabVerifier`].
//!
//! Enables two independent provers—**Prover A** holding private `(x_A, y_port, r_port)` and
//! **Prover B** holding private `(y_port, r_port, z_B)`—to each generate an independent hiding
//! `ZkSlab` proof against one public 50-byte `TurboShake12` salted port anchor:
//!
//! ```text
//! C_port = TurboSHAKE256("BLIND_PORT_V1" || y_port_words (LE) || r_port_256, domain = 0x1F)[..50]
//! ```
//!
//! Each leg is a Lean-authored circuit `Dsig.Category.BlindedPortSlabEmit.blindedPortLeg inner
//! portWords`, pinned as `SLBC` bytes and run by [`crate::slab_circuit`]. No constraint is
//! written here: this module only fills witnesses and names the public words.
//!
//! * **Pre-challenge transcript binding:** the driver absorbs the circuit's 50-byte digest, the
//!   7 public anchor words (all 400 bits of `C_port`), and this module's context (the side role
//!   [`PortSide::Left`] vs [`PortSide::Right`] and the caller's public statement) before round-0
//!   challenges are derived, preventing adaptive post-challenge splicing and cross-side replay.
//! * **In-circuit 400-bit sponge enforcement:** the leg circuit contains the Lean
//!   `emitTurboShake12Commit` gadget: linear rows pin the padded block of
//!   `"BLIND_PORT_V1" || y_port_words || r_port_256` (RFC 9861 padding, zero capacity) to the
//!   inner circuit's port words and 4 salt words, 300 rows enforce `Keccak-p[1600, 12]`, and the
//!   7 digest words are public.
//! * **Full witness privacy:** Prover A never sees `z_B`, Prover B never sees `x_A`, and the
//!   single composed verifier checks `(C_port, pi_A, pi_B)` without ever learning `x_A`, `z_B`,
//!   `y_port`, or `r_port`.
//!
//! Formally paired with Lean 4 modules `Dsig.Category.BlindedPortZk` (composition and hiding) and
//! `Dsig.Category.BlindedPortSlabEmit` (the circuits and `SlabCircuit.Sat` implies the relation).

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, RATE, RC, round, turboshake256};
use dsig_field::rng::XofRng;

use crate::slab_circuit::{LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

/// Canonical 13-byte ASCII prefix absorbed before `y_port_words || r_port_256`.
pub const BLIND_PORT_DOMAIN_TAG: &[u8] = b"BLIND_PORT_V1";
/// RFC 9861 `TurboSHAKE256` domain separation byte used for salted port anchors.
pub const BLIND_PORT_DOMAIN_BYTE: u8 = 0x1F;
/// Salt width in bytes (`256` bits).
pub const BLIND_PORT_SALT_BYTES: usize = 32;
/// Port anchor width in bytes (`400` bits = `50` bytes).
pub const BLIND_PORT_ANCHOR_BYTES: usize = DIGEST_BYTES;
/// Maximum number of 64-bit shared port words fitting in one 136-byte `TurboShake12` rate block
/// (`13 + 8 * 11 + 32 = 133 < 136`).
pub const MAX_BLIND_PORT_WORDS: usize = 11;

const TURBOSHAKE_ROUNDS: usize = 12;
const STATEMENT_DOMAIN_TAG: &[u8] = b"dsig-slab/blinded-port/v2";

/// Words of the Lean `emitTurboShake12Commit` gadget: 13 Keccak states and the digest tail word.
pub const TURBOSHAKE12_COMMIT_WORDS: usize = 25 * (TURBOSHAKE_ROUNDS + 1) + 1;
/// Words a blinded-port leg adds after its inner circuit: 4 salt words, then the commit gadget.
pub const BLIND_PORT_LEG_EXTRA_WORDS: usize = BLIND_PORT_SALT_BYTES / 8 + TURBOSHAKE12_COMMIT_WORDS;

/// Lean-emitted leg `Dsig.Category.BlindedPortSlabEmit`: buyer relation `Rel_A(x_A, y_port)` with
/// port words `[3, 4, 5]` of its 7 inner words.
pub const BUYER_LEG_SLBC: &[u8] = include_bytes!("../descriptors/blinded_port_buyer_leg.slbc");
/// Lean-emitted leg: seller relation `Rel_B(y_port, z_B)` with port words `[0, 1, 2]` of its 6
/// inner words.
pub const SELLER_LEG_SLBC: &[u8] = include_bytes!("../descriptors/blinded_port_seller_leg.slbc");

/// Full-width 50-byte (400-bit) `TurboShake12` salted port anchor `C_port`.
pub type BlindedPortAnchor = [u8; BLIND_PORT_ANCHOR_BYTES];
/// Uniform 256-bit port blinding salt `r_port`.
pub type PortSalt256 = [u8; BLIND_PORT_SALT_BYTES];

/// Sample a fresh uniform 256-bit salt for port blinding.
pub fn sample_port_salt(rng: &mut XofRng) -> PortSalt256 {
    let mut salt = [0u8; BLIND_PORT_SALT_BYTES];
    for chunk in salt.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    salt
}

/// Canonical byte preimage `"BLIND_PORT_V1" || y_port_words (LE) || r_port_256`.
pub fn encode_blinded_port_preimage(y_port_words: &[u64], r_port_256: &PortSalt256) -> Vec<u8> {
    let mut out = Vec::with_capacity(
        BLIND_PORT_DOMAIN_TAG.len() + 8 * y_port_words.len() + BLIND_PORT_SALT_BYTES,
    );
    out.extend_from_slice(BLIND_PORT_DOMAIN_TAG);
    for &w in y_port_words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(r_port_256);
    out
}

/// Compute the 50-byte `TurboShake12` salted port anchor
/// `C_port = TurboSHAKE256("BLIND_PORT_V1" || y_port_words || r_port_256, 0x1F)[..50]`.
pub fn compute_blinded_port_anchor(
    y_port_words: &[u64],
    r_port_256: &PortSalt256,
) -> BlindedPortAnchor {
    let preimage = encode_blinded_port_preimage(y_port_words, r_port_256);
    let mut out = [0u8; BLIND_PORT_ANCHOR_BYTES];
    turboshake256(&preimage, BLIND_PORT_DOMAIN_BYTE, &mut out);
    out
}

/// Public commitment ticket handed between provers and verifier without revealing `y_port` or `r_port`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortAnchorTicket {
    pub anchor: BlindedPortAnchor,
    pub port_words: usize,
}

impl PortAnchorTicket {
    /// Construct a public ticket from private `(y_port_words, r_port_256)`.
    pub fn seal(y_port_words: &[u64], r_port_256: &PortSalt256) -> Option<Self> {
        if y_port_words.is_empty() || y_port_words.len() > MAX_BLIND_PORT_WORDS {
            return None;
        }
        Some(Self {
            anchor: compute_blinded_port_anchor(y_port_words, r_port_256),
            port_words: y_port_words.len(),
        })
    }
}

/// Explicit side role bound into the Fiat–Shamir transcript before round-0 challenges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PortSide {
    /// Prover A (`Rel_A(x_A, y_port)`).
    Left,
    /// Prover B (`Rel_B(y_port, z_B)`).
    Right,
}

impl PortSide {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Left => 0x01,
            Self::Right => 0x02,
        }
    }
}

/// Witness words of the Lean `emitTurboShake12Commit` gadget for a one-block message `msg`
/// (`msg.len() < 136`) under RFC 9861 padding with `domain`: the padded state, the state after
/// each of the 12 rounds of `Keccak-p[1600, 12]`, and the tail word (low 16 bits of limb 6 of the
/// last state). Limbs `0..6` of the last state and the tail word are the 50-byte digest
/// ([`digest50_pub_words`]). This only fills a witness; the constraints are the Lean circuit's.
pub fn turboshake12_commit_trace(msg: &[u8], domain: u8) -> Option<Vec<u64>> {
    if msg.len() >= RATE || !(0x01..=0x7F).contains(&domain) {
        return None;
    }
    let mut block = [0u8; 200];
    block[..msg.len()].copy_from_slice(msg);
    block[msg.len()] ^= domain;
    block[RATE - 1] ^= 0x80;
    let mut st = [0u64; 25];
    for (limb, chunk) in st.iter_mut().zip(block.chunks_exact(8)) {
        *limb = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    let mut words = Vec::with_capacity(TURBOSHAKE12_COMMIT_WORDS);
    words.extend_from_slice(&st);
    for rc in &RC[RC.len() - TURBOSHAKE_ROUNDS..] {
        round(&mut st, *rc);
        words.extend_from_slice(&st);
    }
    words.push(st[6] & 0xFFFF);
    Some(words)
}

/// The 7 public words of a 50-byte digest: 6 little-endian words and the 16-bit tail.
pub use dsig_field::keccak::digest50_to_words as digest50_pub_words;

/// Little-endian words of a 256-bit salt, as the leg circuit's 4 salt words.
pub fn salt_words(salt: &PortSalt256) -> [u64; 4] {
    core::array::from_fn(|j| u64::from_le_bytes(salt[8 * j..8 * j + 8].try_into().unwrap()))
}

/// The buyer leg ([`BUYER_LEG_SLBC`]) on fixed values: its public words (the anchor's seven words)
/// and a satisfying witness (inner words `[900000, 887500, 37500, 0xA55E0042, 12500, 4200, 50000]`,
/// port words 3 to 5, salt `0x5a` bytes). A small word-only circuit with a touched wiring block,
/// which `examples/wiring_statement.rs` and dsig-sheetpan's verified cycle leaf test prove.
pub fn buyer_leg_fixture() -> (Vec<u64>, Vec<u64>) {
    let y = [0xA55E_0042u64, 12_500, 4200];
    let inner = [900_000, 900_000 - y[1], 50_000 - y[1], y[0], y[1], y[2], 50_000];
    let salt = [0x5au8; BLIND_PORT_SALT_BYTES];
    let port: Vec<u64> = [3, 4, 5].iter().map(|&i| inner[i]).collect();
    let anchor = compute_blinded_port_anchor(&port, &salt);
    let trace = turboshake12_commit_trace(&encode_blinded_port_preimage(&port, &salt), BLIND_PORT_DOMAIN_BYTE)
        .expect("a port of three words hashes in one block");
    (digest50_pub_words(&anchor).to_vec(), [inner.as_slice(), &salt_words(&salt), &trace].concat())
}

/// Errors produced by blinded-port proving or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlindedPortError {
    /// Port width must lie in `1..=MAX_BLIND_PORT_WORDS`.
    InvalidPortWidth,
    /// A port word index is outside the leg's inner words.
    InvalidPortWordIndex,
    /// The circuit is not an inner circuit followed by the salt words and the commit gadget.
    NotALegCircuit,
    /// Prover witness length does not equal the leg's inner word count.
    WitnessLengthMismatch,
    /// Private `(y_port, r_port)` does not open the caller-supplied `C_port`.
    AnchorMismatch,
    /// Composed verification expects `Left` for Prover A and `Right` for Prover B.
    CompositionSpecMismatch,
    Circuit(SlabCircuitError),
    LeftLeg(Box<BlindedPortError>),
    RightLeg(Box<BlindedPortError>),
}

/// Public specification of one prover's leg in a two-prover blinded-port composition.
///
/// `circuit` is a Lean `blindedPortLeg inner portWords`: the inner relation, 4 salt words, and the
/// commit gadget hashing `"BLIND_PORT_V1" || port words || salt`, with public words
/// `inner public words ++ the 7 anchor words`. Which inner words are the port is fixed by the
/// circuit, whose digest is bound into the proof's statement.
#[derive(Clone, Copy, Debug)]
pub struct BlindedPortLegSpec<'a> {
    pub side: PortSide,
    pub circuit: &'a LoadedSlabCircuit,
    /// Public words of the inner circuit (empty for a fully private relation).
    pub inner_pub_io: &'a [u64],
    /// Additional public context bound into this leg's pre-challenge statement.
    pub public_statement: &'a [u8],
    pub profile: BinZkProfile,
    /// Where the enclosing proof goes ([`dsig_binfield::Destination`]): a leg is a piece of it and
    /// takes its rows, on both sides.
    pub dest: dsig_binfield::Destination,
}

/// Hiding proof for one leg. It contains no plaintext `x_A`, `z_B`, `y_port` or `r_port` and does
/// not carry `C_port`: the verifier always supplies it.
pub type BlindedPortLegProof = SlabCircuitProof;

impl BlindedPortLegSpec<'_> {
    fn inner_words(&self) -> Result<usize, BlindedPortError> {
        let inner = self.circuit.num_words().checked_sub(BLIND_PORT_LEG_EXTRA_WORDS);
        inner.filter(|_| self.circuit.pub_io_len() == self.inner_pub_io.len() + 7).ok_or(BlindedPortError::NotALegCircuit)
    }

    fn pub_io(&self, c_port: &BlindedPortAnchor) -> Vec<u64> {
        [self.inner_pub_io, &digest50_pub_words(c_port)].concat()
    }

    /// Side role and caller context, bound with the circuit digest and `C_port` (the public
    /// words) before the first challenge.
    fn context(&self) -> Vec<u8> {
        let mut ctx = STATEMENT_DOMAIN_TAG.to_vec();
        ctx.push(self.side.tag());
        ctx.extend_from_slice(&(self.public_statement.len() as u32).to_le_bytes());
        ctx.extend_from_slice(self.public_statement);
        ctx
    }
}

/// Generate one independent hiding leg proof against public `c_port`.
///
/// Prover A calls this with `(x_A, y_port, r_port)` and [`PortSide::Left`]; Prover B calls this
/// independently with `(y_port, r_port, z_B)` and [`PortSide::Right`]. `port_words` names the
/// inner words holding `y_port` in the order the circuit hashes them; it only fills the witness,
/// so a wrong list yields a witness the circuit refuses.
pub fn prove_blinded_port_leg(
    spec: &BlindedPortLegSpec<'_>,
    port_words: &[usize],
    inner_witness: &[u64],
    r_port_256: &PortSalt256,
    c_port: &BlindedPortAnchor,
    rng: &mut XofRng,
) -> Result<BlindedPortLegProof, BlindedPortError> {
    let inner = spec.inner_words()?;
    if port_words.is_empty() || port_words.len() > MAX_BLIND_PORT_WORDS {
        return Err(BlindedPortError::InvalidPortWidth);
    }
    if port_words.iter().any(|&idx| idx >= inner) {
        return Err(BlindedPortError::InvalidPortWordIndex);
    }
    if inner_witness.len() != inner {
        return Err(BlindedPortError::WitnessLengthMismatch);
    }
    let y_port: Vec<u64> = port_words.iter().map(|&idx| inner_witness[idx]).collect();
    if &compute_blinded_port_anchor(&y_port, r_port_256) != c_port {
        return Err(BlindedPortError::AnchorMismatch);
    }
    let preimage = encode_blinded_port_preimage(&y_port, r_port_256);
    let trace =
        turboshake12_commit_trace(&preimage, BLIND_PORT_DOMAIN_BYTE).ok_or(BlindedPortError::InvalidPortWidth)?;
    let witness = [inner_witness, &salt_words(r_port_256), &trace].concat();
    prove_slab_circuit(spec.circuit, &spec.pub_io(c_port), &witness, &spec.context(), spec.profile, spec.dest, rng)
        .map_err(BlindedPortError::Circuit)
}

/// Verify one hiding leg proof against caller-supplied public `c_port` without ever seeing the
/// private interior witness, `y_port`, or `r_port`.
pub fn verify_blinded_port_leg(
    spec: &BlindedPortLegSpec<'_>,
    c_port: &BlindedPortAnchor,
    proof: &BlindedPortLegProof,
) -> Result<(), BlindedPortError> {
    spec.inner_words()?;
    verify_slab_circuit(spec.circuit, &spec.pub_io(c_port), &spec.context(), spec.profile, spec.dest, proof)
        .map_err(BlindedPortError::Circuit)
}

/// Single verifier for true two-prover blinded cospan port composition `(C_port, pi_A, pi_B)`.
///
/// Checks that `spec_a` is [`PortSide::Left`], `spec_b` is [`PortSide::Right`], and both hiding
/// proofs open the SAME caller-supplied 50-byte `c_port` bound before round-0 challenges, without
/// ever learning `x_A`, `z_B`, `y_port`, or `r_port`. Two legs that hash port words of different
/// widths to one anchor would be a `TurboSHAKE256` collision.
pub fn verify_blinded_port_composition(
    c_port: &BlindedPortAnchor,
    spec_a: &BlindedPortLegSpec<'_>,
    proof_a: &BlindedPortLegProof,
    spec_b: &BlindedPortLegSpec<'_>,
    proof_b: &BlindedPortLegProof,
) -> Result<(), BlindedPortError> {
    if spec_a.side != PortSide::Left || spec_b.side != PortSide::Right {
        return Err(BlindedPortError::CompositionSpecMismatch);
    }
    verify_blinded_port_leg(spec_a, c_port, proof_a).map_err(|e| BlindedPortError::LeftLeg(Box::new(e)))?;
    verify_blinded_port_leg(spec_b, c_port, proof_b).map_err(|e| BlindedPortError::RightLeg(Box::new(e)))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The buyer leg without its `post_bal_a + port_amount == init_bal_a` rows, emitted by Lean
    /// as a fixture for the forged-circuit test.
    const RELAXED_BUYER_LEG_SLBC: &[u8] = include_bytes!("../tests/descriptors/blinded_port_buyer_leg_relaxed.slbc");
    const BUYER_PORT: [usize; 3] = [3, 4, 5];
    const SELLER_PORT: [usize; 3] = [0, 1, 2];

    fn legs() -> (LoadedSlabCircuit, LoadedSlabCircuit) {
        let buyer = LoadedSlabCircuit::from_slbc_bytes(BUYER_LEG_SLBC).expect("pinned buyer leg loads");
        let seller = LoadedSlabCircuit::from_slbc_bytes(SELLER_LEG_SLBC).expect("pinned seller leg loads");
        assert_eq!((buyer.num_words(), buyer.pub_io_len()), (7 + BLIND_PORT_LEG_EXTRA_WORDS, 7));
        assert_eq!((seller.num_words(), seller.pub_io_len()), (6 + BLIND_PORT_LEG_EXTRA_WORDS, 7));
        (buyer, seller)
    }

    fn spec<'a>(
        side: PortSide,
        circuit: &'a LoadedSlabCircuit,
        public_statement: &'a [u8],
        profile: BinZkProfile,
    ) -> BlindedPortLegSpec<'a> {
        BlindedPortLegSpec { side, circuit, inner_pub_io: &[], public_statement, profile, dest: dsig_binfield::Destination::Offchain }
    }

    /// Buyer inner words: `[init_bal_a, post_bal_a, limit_slack_a, port_asset, port_amount,
    /// port_price, 50_000]`.
    fn buyer_witness(init_bal: u64, y: &[u64; 3]) -> Vec<u64> {
        vec![init_bal, init_bal - y[1], 50_000 - y[1], y[0], y[1], y[2], 50_000]
    }

    /// Seller inner words: `[port_asset, port_amount, port_price, init_bal_b, post_bal_b, slack]`.
    fn seller_witness(init_bal: u64, y: &[u64; 3]) -> Vec<u64> {
        vec![y[0], y[1], y[2], init_bal, init_bal + y[1], 0]
    }

    #[test]
    fn turboshake12_commit_trace_matches_rfc9861_for_all_port_widths() {
        let mut rng = XofRng::from_seed([0x19; 32]);
        for width in 1..=MAX_BLIND_PORT_WORDS {
            let y_port: Vec<u64> = (0..width).map(|_| rng.next_u64()).collect();
            let salt = sample_port_salt(&mut rng);
            let preimage = encode_blinded_port_preimage(&y_port, &salt);
            let anchor = compute_blinded_port_anchor(&y_port, &salt);
            let trace = turboshake12_commit_trace(&preimage, BLIND_PORT_DOMAIN_BYTE).expect("one block");
            assert_eq!(trace.len(), TURBOSHAKE12_COMMIT_WORDS);
            let out = [&trace[300..306], &trace[325..]].concat();
            assert_eq!(out, digest50_pub_words(&anchor), "50-byte anchor parity at width={width}");
        }
        assert!(turboshake12_commit_trace(&[0; 136], BLIND_PORT_DOMAIN_BYTE).is_none());
    }

    #[test]
    fn two_prover_blinded_port_composition_ligero_and_coset_basefold() {
        let (buyer, seller) = legs();
        // Shared secret port `(asset_id, fill_amount, price)`, never passed to the verifier.
        let y_port: [u64; 3] = [0xA55E_0042, 12_500, 4200];
        let mut setup_rng = XofRng::from_seed([0xA1; 32]);
        let r_port = sample_port_salt(&mut setup_rng);
        let c_port = PortAnchorTicket::seal(&y_port, &r_port).unwrap().anchor;
        // Prover A holds only `(x_A, y_port, r_port)`; Prover B only `(y_port, r_port, z_B)`.
        let wit_a = buyer_witness(900_000, &y_port);
        let wit_b = seller_witness(3_000_000, &y_port);

        for profile in [
            BinZkProfile::Everyday80,
            BinZkProfile::Standard128,
        ] {
            let spec_a = spec(PortSide::Left, &buyer, b"buyer-leg-v1", profile);
            let spec_b = spec(PortSide::Right, &seller, b"seller-leg-v1", profile);
            let mut rng_a = XofRng::from_seed([0x11 ^ profile.id(); 32]);
            let mut rng_b = XofRng::from_seed([0x22 ^ profile.id(); 32]);
            let proof_a = prove_blinded_port_leg(&spec_a, &BUYER_PORT, &wit_a, &r_port, &c_port, &mut rng_a)
                .expect("Prover A succeeds");
            let proof_b = prove_blinded_port_leg(&spec_b, &SELLER_PORT, &wit_b, &r_port, &c_port, &mut rng_b)
                .expect("Prover B succeeds");
            verify_blinded_port_composition(&c_port, &spec_a, &proof_a, &spec_b, &proof_b)
                .expect("composed blinded-port verification accepts");
        }
    }

    #[test]
    fn blinded_port_fresh_salt_unlinkability() {
        let (buyer, seller) = legs();
        let y_port: [u64; 3] = [0xA55E_0007, 7_000, 100];
        let mut rng = XofRng::from_seed([0x55; 32]);
        let r1 = sample_port_salt(&mut rng);
        let r2 = sample_port_salt(&mut rng);
        assert_ne!(r1, r2);
        let c1 = compute_blinded_port_anchor(&y_port, &r1);
        let c2 = compute_blinded_port_anchor(&y_port, &r2);
        assert_ne!(c1, c2, "distinct 256-bit salts must yield distinct 50-byte anchors");

        let wit_a = buyer_witness(100_000, &y_port);
        let wit_b = seller_witness(500_000, &y_port);
        let profile = BinZkProfile::Everyday80;
        let spec_a = spec(PortSide::Left, &buyer, b"unlink-a", profile);
        let spec_b = spec(PortSide::Right, &seller, b"unlink-b", profile);

        let pa1 = prove_blinded_port_leg(&spec_a, &BUYER_PORT, &wit_a, &r1, &c1, &mut rng).unwrap();
        let pb1 = prove_blinded_port_leg(&spec_b, &SELLER_PORT, &wit_b, &r1, &c1, &mut rng).unwrap();
        let pa2 = prove_blinded_port_leg(&spec_a, &BUYER_PORT, &wit_a, &r2, &c2, &mut rng).unwrap();
        let pb2 = prove_blinded_port_leg(&spec_b, &SELLER_PORT, &wit_b, &r2, &c2, &mut rng).unwrap();

        verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb1).unwrap();
        verify_blinded_port_composition(&c2, &spec_a, &pa2, &spec_b, &pb2).unwrap();
        // Cross-session splicing `(pa1, pb2)` is rejected under both anchors.
        assert!(verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb2).is_err());
        assert!(verify_blinded_port_composition(&c2, &spec_a, &pa1, &spec_b, &pb2).is_err());
    }

    #[test]
    fn blinded_port_rejects_mismatched_splice_cross_side_replay_and_last_byte_flip() {
        let (buyer, seller) = legs();
        let y1: [u64; 3] = [0xA55E_0001, 4_000, 200];
        let y2: [u64; 3] = [0xA55E_0001, 4_001, 200];
        let mut rng = XofRng::from_seed([0x77; 32]);
        let r1 = sample_port_salt(&mut rng);
        let r2 = sample_port_salt(&mut rng);
        let c1 = compute_blinded_port_anchor(&y1, &r1);
        let c2 = compute_blinded_port_anchor(&y2, &r2);
        assert_ne!(c1, c2);

        let wit_a1 = buyer_witness(80_000, &y1);
        let wit_b1 = seller_witness(10_000, &y1);
        let wit_b2 = seller_witness(10_000, &y2);
        let profile = BinZkProfile::Everyday80;
        let spec_a = spec(PortSide::Left, &buyer, b"splice-a", profile);
        let spec_b = spec(PortSide::Right, &seller, b"splice-b", profile);

        let pa1 = prove_blinded_port_leg(&spec_a, &BUYER_PORT, &wit_a1, &r1, &c1, &mut rng).unwrap();
        let pb1 = prove_blinded_port_leg(&spec_b, &SELLER_PORT, &wit_b1, &r1, &c1, &mut rng).unwrap();
        let pb2 = prove_blinded_port_leg(&spec_b, &SELLER_PORT, &wit_b2, &r2, &c2, &mut rng).unwrap();

        // 1. Mismatched port values `(y1 vs y2)` cannot splice under either anchor.
        assert!(verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb2).is_err());
        assert!(verify_blinded_port_composition(&c2, &spec_a, &pa1, &spec_b, &pb2).is_err());

        // 2. Full 400-bit binding: flipping one bit of the 50th byte rejects.
        let mut c1_flipped = c1;
        c1_flipped[49] ^= 0x01;
        assert!(verify_blinded_port_composition(&c1_flipped, &spec_a, &pa1, &spec_b, &pb1).is_err());

        // 3. Cross-side replay: a `Left` proof does not verify as `Right`, and a changed public
        //    statement does not verify either.
        let spec_a_as_right = BlindedPortLegSpec { side: PortSide::Right, ..spec_a };
        assert!(verify_blinded_port_leg(&spec_a_as_right, &c1, &pa1).is_err());
        let spec_a_other_stmt = BlindedPortLegSpec { public_statement: b"splice-x", ..spec_a };
        assert!(verify_blinded_port_leg(&spec_a_other_stmt, &c1, &pa1).is_err());

        // 4. An invalid interior witness is refused by the prover, the wrong port word list is
        //    refused, and a proof made under the relaxed circuit is rejected by the real verifier.
        let mut bad_wit_a = wit_a1.clone();
        bad_wit_a[1] += 1; // breaks `post_bal_a + fill_amount == init_bal_a`
        assert!(matches!(
            prove_blinded_port_leg(&spec_a, &BUYER_PORT, &bad_wit_a, &r1, &c1, &mut rng).unwrap_err(),
            BlindedPortError::Circuit(SlabCircuitError::Unsatisfied { at: Some(crate::slab_circuit::Location::AndRow(_)) })
        ));
        assert_eq!(
            prove_blinded_port_leg(&spec_a, &[3, 5, 4], &wit_a1, &r1, &c1, &mut rng).unwrap_err(),
            BlindedPortError::AnchorMismatch
        );
        let relaxed = LoadedSlabCircuit::from_slbc_bytes(RELAXED_BUYER_LEG_SLBC).expect("relaxed fixture loads");
        let forged_spec_a = BlindedPortLegSpec { circuit: &relaxed, ..spec_a };
        let forged_pa = prove_blinded_port_leg(&forged_spec_a, &BUYER_PORT, &bad_wit_a, &r1, &c1, &mut rng)
            .expect("prover accepts under the relaxed circuit");
        verify_blinded_port_leg(&forged_spec_a, &c1, &forged_pa).expect("and it verifies against the relaxed circuit");
        assert!(
            verify_blinded_port_composition(&c1, &spec_a, &forged_pa, &spec_b, &pb1).is_err(),
            "the real verifier rejects a proof generated under a different circuit"
        );

        // 5. Tampering with a proof field element is rejected.
        let mut tampered_pa = pa1.clone();
        tampered_pa
            .wiring_proof
            .tamper_for_test(|inner, _, _, _| inner.parts[0].value ^= dsig_binfield::BinExt::ONE);
        assert!(verify_blinded_port_composition(&c1, &spec_a, &tampered_pa, &spec_b, &pb1).is_err());
    }
}

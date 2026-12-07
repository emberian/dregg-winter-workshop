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
//! * **Pre-challenge transcript binding:** Each leg absorbs the full 50-byte `C_port`, its
//!   explicit side role ([`PortSide::Left`] vs [`PortSide::Right`]), port word indices, and a
//!   50-byte circuit program digest into the `ZkSlab` statement *before* round-0 challenges are
//!   derived, preventing adaptive post-challenge splicing and cross-side proof replay.
//! * **In-circuit 400-bit sponge enforcement:** Inside each leg's `ZkSlab`, a 12-round
//!   `TurboSHAKE12` sponge (`WordAndZkCo`) proves exact RFC 9861 absorption of
//!   `"BLIND_PORT_V1" || y_port_words || r_port_256` with pinned padding and zero capacity,
//!   [`WiringZk`] equates the circuit segment's private port words bit-for-bit to the sponge input
//!   and pins all 400 output bits (`50` bytes) to the verifier's caller-supplied `C_port`.
//! * **Full witness privacy:** Prover A never sees `z_B`, Prover B never sees `x_A`, and the
//!   single composed verifier checks `(C_port, pi_A, pi_B)` without ever learning `x_A`, `z_B`,
//!   `y_port`, or `r_port`.
//!
//! Formally paired with Lean 4 module `Dsig.Category.BlindedPortZk`.

use dsig_binfield::BinTranscript;
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::wiring::{Wiring, WiringError, WiringZk, WiringZkProof};
use crate::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordOpsError, WordSystem};
use crate::zk::{
    ZkCoProver, ZkPcsMode, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier,
};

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

const KECCAK_RATE_BYTES: usize = 136;
const TURBOSHAKE_ROUNDS: usize = 12;
const STATEMENT_DOMAIN_TAG: &[u8] = b"dsig-slab/blinded-port/v1";
const TRANSCRIPT_DOMAIN_TAG: &[u8] = b"dsig-slab/blinded-port-transcript/v1";

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

const KECCAK_RHO: [u8; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

const KECCAK_PI_SRC: [usize; 25] = [
    0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21,
];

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

/// Reusable 1-block 12-round `TurboSHAKE12` (`Keccak-p[1600, 12]`, rate `136 B`) ZK sponge
/// [`WordSystem`] with pinned public prefix, pinned RFC 9861 padding, and pinned zero capacity.
///
/// The witness layout holds `13` consecutive 25-word Keccak states (`325` words total):
/// words `0..25` hold the padded round-0 input state and words `300..325` hold the round-12
/// output state whose first `50` bytes (`6` full `u64` words + low `16` bits of word `306`) equal
/// `TurboSHAKE256(msg, domain_byte)[..50]`.
#[derive(Clone, Debug)]
pub struct TurboShake12OneBlock {
    pub system: WordSystem,
    pub msg_bytes: usize,
    pub domain_byte: u8,
    pub fixed_prefix: Vec<u8>,
}

fn rotl_lin(lin: &WordLin, shift: u8) -> WordLin {
    let s = shift & 63;
    if s == 0 {
        return lin.clone();
    }
    WordLin {
        terms: lin
            .terms
            .iter()
            .map(|&(w, old_op)| {
                let cur_r = match old_op {
                    ShiftOp::Id => 0u8,
                    ShiftOp::Rotr64(r) => r & 63,
                    _ => unreachable!("Keccak theta terms only use Id or Rotr64"),
                };
                let next_r = (cur_r + 64 - s) & 63;
                let next_op = if next_r == 0 {
                    ShiftOp::Id
                } else {
                    ShiftOp::Rotr64(next_r)
                };
                (w, next_op)
            })
            .collect(),
        constant: lin.constant.rotate_left(u32::from(s)),
    }
}

impl TurboShake12OneBlock {
    /// Word offset of the round-12 output state (`300`).
    pub const OUTPUT_WORD_BASE: usize = 25 * TURBOSHAKE_ROUNDS;

    /// Build a 1-block 12-round `TurboSHAKE12` [`WordSystem`] absorbing a message of exact length
    /// `msg_bytes` (`fixed_prefix.len() <= msg_bytes < 136`) whose initial bytes match
    /// `fixed_prefix`, padded with `domain_byte` (`0x01..=0x7F`) and final `0x80` at byte `135`.
    pub fn build(fixed_prefix: &[u8], msg_bytes: usize, domain_byte: u8) -> Option<Self> {
        if msg_bytes >= KECCAK_RATE_BYTES
            || fixed_prefix.len() > msg_bytes
            || !(0x01..=0x7F).contains(&domain_byte)
        {
            return None;
        }
        let mut sys = WordSystem::new(25 * (TURBOSHAKE_ROUNDS + 1));

        // Pin every fixed byte of the 200-byte initial state (`fixed_prefix`, RFC 9861 pad, and
        // zero capacity `136..200`) while leaving private witness bytes `fixed_prefix.len()..msg_bytes`
        // completely unconstrained by this pass.
        for word_idx in 0..25usize {
            let mut mask = 0u64;
            let mut expected = 0u64;
            for byte_in_word in 0..8usize {
                let b = word_idx * 8 + byte_in_word;
                let fixed_byte: Option<u8> = if b < fixed_prefix.len() {
                    Some(fixed_prefix[b])
                } else if b < msg_bytes {
                    None
                } else if b < KECCAK_RATE_BYTES {
                    let mut v = 0u8;
                    if b == msg_bytes {
                        v ^= domain_byte;
                    }
                    if b == KECCAK_RATE_BYTES - 1 {
                        v ^= 0x80;
                    }
                    Some(v)
                } else {
                    Some(0u8)
                };
                if let Some(val) = fixed_byte {
                    mask |= 0xFFu64 << (8 * byte_in_word);
                    expected |= (val as u64) << (8 * byte_in_word);
                }
            }
            if mask == !0u64 {
                sys.push_lin(
                    &WordLin::zero(),
                    &WordLin::zero(),
                    &WordLin::word(word_idx).xor_with(&WordLin::from_const(expected)),
                );
            } else if mask != 0 {
                sys.push_lin(
                    &WordLin::word(word_idx).xor_with(&WordLin::from_const(expected)),
                    &WordLin::from_const(mask),
                    &WordLin::zero(),
                );
            }
        }

        // Enforce 12 rounds of `Keccak-p[1600, 12]` (`RC[12..24]`).
        let mut cur: [usize; 25] = core::array::from_fn(|k| k);
        for r_idx in 0..TURBOSHAKE_ROUNDS {
            let rc = KECCAK_RC[24 - TURBOSHAKE_ROUNDS + r_idx];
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
            let d: [WordLin; 5] =
                core::array::from_fn(|x| c[(x + 4) % 5].xor_with(&c_rot1[(x + 1) % 5]));
            let theta: [WordLin; 25] =
                core::array::from_fn(|i| WordLin::word(cur[i]).xor_with(&d[i % 5]));
            let b_arr: [WordLin; 25] = core::array::from_fn(|i| {
                let src = KECCAK_PI_SRC[i];
                rotl_lin(&theta[src], KECCAK_RHO[src])
            });
            let next: [usize; 25] = core::array::from_fn(|k| (r_idx + 1) * 25 + k);
            for y in 0..5usize {
                for x in 0..5usize {
                    let i = x + 5 * y;
                    let i1 = ((x + 1) % 5) + 5 * y;
                    let i2 = ((x + 2) % 5) + 5 * y;
                    let iota = if i == 0 { rc } else { 0 };
                    sys.push_lin(
                        &b_arr[i1].xor_with(&WordLin::from_const(!0u64)),
                        &b_arr[i2],
                        &WordLin::word(next[i])
                            .xor_with(&b_arr[i])
                            .xor_with(&WordLin::from_const(iota)),
                    );
                }
            }
            cur = next;
        }

        Some(Self {
            system: sys,
            msg_bytes,
            domain_byte,
            fixed_prefix: fixed_prefix.to_vec(),
        })
    }

    /// Generate the full 325-word witness for `msg` (`msg.len() == self.msg_bytes` and
    /// `msg.starts_with(&self.fixed_prefix)`), returning `(witness_words, digest_50)`.
    pub fn witness(&self, msg: &[u8]) -> Option<(Vec<u64>, [u8; DIGEST_BYTES])> {
        if msg.len() != self.msg_bytes || !msg.starts_with(&self.fixed_prefix) {
            return None;
        }
        let mut block = [0u8; 200];
        block[..msg.len()].copy_from_slice(msg);
        block[msg.len()] ^= self.domain_byte;
        block[KECCAK_RATE_BYTES - 1] ^= 0x80;

        let mut st = [0u64; 25];
        for (slot, chunk) in st.iter_mut().zip(block.chunks_exact(8)) {
            *slot = u64::from_le_bytes(chunk.try_into().unwrap());
        }

        let mut wit = vec![0u64; 25 * (TURBOSHAKE_ROUNDS + 1)];
        wit[..25].copy_from_slice(&st);
        for r_idx in 0..TURBOSHAKE_ROUNDS {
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
            let mut b_arr = [0u64; 25];
            for i in 0..25 {
                let src = KECCAK_PI_SRC[i];
                b_arr[i] = st[src].rotate_left(u32::from(KECCAK_RHO[src]));
            }
            for y in 0..5 {
                for x in 0..5 {
                    let i = x + 5 * y;
                    st[i] = b_arr[i]
                        ^ ((!b_arr[((x + 1) % 5) + 5 * y]) & b_arr[((x + 2) % 5) + 5 * y]);
                }
            }
            st[0] ^= KECCAK_RC[24 - TURBOSHAKE_ROUNDS + r_idx];
            wit[(r_idx + 1) * 25..(r_idx + 2) * 25].copy_from_slice(&st);
        }

        let mut digest = [0u8; DIGEST_BYTES];
        for j in 0..6usize {
            digest[8 * j..8 * j + 8].copy_from_slice(&st[j].to_le_bytes());
        }
        let tail = st[6].to_le_bytes();
        digest[48] = tail[0];
        digest[49] = tail[1];
        Some((wit, digest))
    }

    /// Add `Wiring` equality constraints equating all 64 bits of `src_word` inside `src_co` to
    /// the 8 consecutive input bytes starting at `byte_offset` in the sponge's round-0 state.
    pub fn wire_input_word(
        wiring: &mut Wiring,
        layout: &Layout,
        src_co: &WordAndZkCo<'_>,
        src_word: usize,
        sponge_co: &WordAndZkCo<'_>,
        byte_offset: usize,
    ) {
        assert!(byte_offset + 8 <= KECCAK_RATE_BYTES);
        let word_idx = byte_offset / 8;
        let bit_off = (byte_offset % 8) * 8;
        if bit_off == 0 {
            wiring.equal_run(
                src_co.bit_position(layout, src_word, 0),
                sponge_co.bit_position(layout, word_idx, 0),
                64,
            );
        } else {
            let lo_bits = 64 - bit_off;
            wiring.equal_run(
                src_co.bit_position(layout, src_word, 0),
                sponge_co.bit_position(layout, word_idx, bit_off),
                lo_bits,
            );
            wiring.equal_run(
                src_co.bit_position(layout, src_word, lo_bits),
                sponge_co.bit_position(layout, word_idx + 1, 0),
                bit_off,
            );
        }
    }

    /// Pin all 400 bits (`50` bytes) of the round-12 sponge output to `expected_digest`.
    pub fn pin_digest50(
        wiring: &mut Wiring,
        layout: &Layout,
        sponge_co: &WordAndZkCo<'_>,
        expected_digest: &[u8; DIGEST_BYTES],
    ) {
        for j in 0..6usize {
            let w = u64::from_le_bytes(expected_digest[8 * j..8 * j + 8].try_into().unwrap());
            wiring.fix_word(
                sponge_co.bit_position(layout, Self::OUTPUT_WORD_BASE + j, 0),
                w,
                64,
            );
        }
        let tail = u16::from_le_bytes([expected_digest[48], expected_digest[49]]) as u64;
        wiring.fix_word(
            sponge_co.bit_position(layout, Self::OUTPUT_WORD_BASE + 6, 0),
            tail,
            16,
        );
    }
}

/// Errors produced by blinded-port proving or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlindedPortError {
    /// Port width must lie in `1..=MAX_BLIND_PORT_WORDS`.
    InvalidPortWidth,
    /// A declared port word index is out of bounds for the leg's `WordSystem`.
    InvalidPortWordIndex,
    /// Prover witness length does not equal `system.word_count`.
    WitnessLengthMismatch,
    /// Prover witness does not satisfy the leg's `WordSystem` constraints.
    WitnessUnsatisfied,
    /// Private `(y_port, r_port)` does not open the caller-supplied `C_port`.
    AnchorMismatch,
    /// Composed verification expects `Left` for Prover A, `Right` for Prover B, and matching port widths.
    CompositionSpecMismatch,
    WordOps(WordOpsError),
    Wiring(WiringError),
    Slab(ZkSlabError<core::convert::Infallible>),
    LeftLeg(Box<BlindedPortError>),
    RightLeg(Box<BlindedPortError>),
}

/// Public specification of one prover's leg in a two-prover blinded-port composition.
#[derive(Clone, Copy, Debug)]
pub struct BlindedPortLegSpec<'a> {
    pub side: PortSide,
    pub system: &'a WordSystem,
    /// Word indices inside `system` holding `y_port_words` (`1 <= len <= 11`).
    pub port_words: &'a [usize],
    /// Additional public context bound into this leg's pre-challenge statement.
    pub public_statement: &'a [u8],
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
}

/// Hiding `ZkSlab` proof for one leg of a blinded-port composition.
///
/// Contains NO plaintext `x_A`, `z_B`, `y_port`, or `r_port`, and does NOT self-anchor `C_port`:
/// the verifier always supplies `C_port` externally.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindedPortLegProof {
    pub circuit_proof: WordAndZkProof,
    pub sponge_proof: WordAndZkProof,
    pub wiring_proof: WiringZkProof,
    pub opening: ZkSlabOpening,
}

impl BlindedPortLegProof {
    pub fn byte_len(&self) -> usize {
        self.circuit_proof.byte_len()
            + self.sponge_proof.byte_len()
            + self.wiring_proof.byte_len()
            + self.opening.byte_len()
    }
}

/// Check that every `(A & B) ^ C == 0` row of `sys` holds on `witness`.
pub fn word_system_satisfied(sys: &WordSystem, witness: &[u64]) -> bool {
    witness.len() == sys.word_count
        && (0..sys.num_rows()).all(|row| {
            let [a, b, c] = sys.eval_row(row, witness);
            ((a & b) ^ c) == 0
        })
}

fn validate_leg_spec(spec: &BlindedPortLegSpec<'_>) -> Result<(), BlindedPortError> {
    if spec.port_words.is_empty() || spec.port_words.len() > MAX_BLIND_PORT_WORDS {
        return Err(BlindedPortError::InvalidPortWidth);
    }
    spec.system.validate().map_err(BlindedPortError::WordOps)?;
    if spec.port_words.iter().any(|&idx| idx >= spec.system.word_count) {
        return Err(BlindedPortError::InvalidPortWordIndex);
    }
    Ok(())
}

/// Build the canonical pre-challenge statement bytes binding `C_port` (all 50 bytes), `side`,
/// `port_words`, the 50-byte `TurboSHAKE256` circuit program digest, and `public_statement`
/// *before* round-0 Fiat–Shamir challenges.
fn build_pre_challenge_statement(
    spec: &BlindedPortLegSpec<'_>,
    c_port: &BlindedPortAnchor,
) -> Vec<u8> {
    let sys_bytes = spec.system.to_bytes();
    let mut sys_digest = [0u8; DIGEST_BYTES];
    turboshake256(&sys_bytes, BLIND_PORT_DOMAIN_BYTE, &mut sys_digest);

    let mut stmt = Vec::with_capacity(
        STATEMENT_DOMAIN_TAG.len()
            + 1
            + BLIND_PORT_ANCHOR_BYTES
            + 4
            + 4 * spec.port_words.len()
            + DIGEST_BYTES
            + 4
            + spec.public_statement.len(),
    );
    stmt.extend_from_slice(STATEMENT_DOMAIN_TAG);
    stmt.push(spec.side.tag());
    stmt.extend_from_slice(c_port);
    stmt.extend_from_slice(&(spec.port_words.len() as u32).to_le_bytes());
    for &idx in spec.port_words {
        stmt.extend_from_slice(&(idx as u32).to_le_bytes());
    }
    stmt.extend_from_slice(&sys_digest);
    stmt.extend_from_slice(&(spec.public_statement.len() as u32).to_le_bytes());
    stmt.extend_from_slice(spec.public_statement);
    stmt
}

fn build_leg_layout_and_wiring(
    spec: &BlindedPortLegSpec<'_>,
    c_port: &BlindedPortAnchor,
) -> Result<(Layout, TurboShake12OneBlock, Wiring), BlindedPortError> {
    validate_leg_spec(spec)?;
    let msg_bytes =
        BLIND_PORT_DOMAIN_TAG.len() + 8 * spec.port_words.len() + BLIND_PORT_SALT_BYTES;
    let sponge =
        TurboShake12OneBlock::build(BLIND_PORT_DOMAIN_TAG, msg_bytes, BLIND_PORT_DOMAIN_BYTE)
            .ok_or(BlindedPortError::InvalidPortWidth)?;

    let layout = Layout::new(&[
        ("circuit", spec.system.segment_vars()),
        ("port_sponge", sponge.system.segment_vars()),
    ])
    .expect("two valid WordAndZkCo segments always fit in a slab layout");

    let circuit_co =
        WordAndZkCo::new(&layout, "circuit", spec.system).map_err(BlindedPortError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "port_sponge", &sponge.system)
        .map_err(BlindedPortError::WordOps)?;

    let mut wiring = Wiring::default();
    for (j, &word_idx) in spec.port_words.iter().enumerate() {
        let byte_off = BLIND_PORT_DOMAIN_TAG.len() + 8 * j;
        TurboShake12OneBlock::wire_input_word(
            &mut wiring,
            &layout,
            &circuit_co,
            word_idx,
            &sponge_co,
            byte_off,
        );
    }
    TurboShake12OneBlock::pin_digest50(&mut wiring, &layout, &sponge_co, c_port);
    Ok((layout, sponge, wiring))
}

/// Generate one independent hiding `ZkSlab` leg proof against public `c_port`.
///
/// Prover A calls this with `(x_A, y_port, r_port)` and [`PortSide::Left`]; Prover B calls this
/// independently with `(y_port, r_port, z_B)` and [`PortSide::Right`]. Neither ever sees the
/// other's private interior witness.
pub fn prove_blinded_port_leg(
    spec: &BlindedPortLegSpec<'_>,
    witness_words: &[u64],
    r_port_256: &PortSalt256,
    c_port: &BlindedPortAnchor,
    rng: &mut XofRng,
) -> Result<BlindedPortLegProof, BlindedPortError> {
    let (layout, sponge, wiring) = build_leg_layout_and_wiring(spec, c_port)?;
    if witness_words.len() != spec.system.word_count {
        return Err(BlindedPortError::WitnessLengthMismatch);
    }
    if !word_system_satisfied(spec.system, witness_words) {
        return Err(BlindedPortError::WitnessUnsatisfied);
    }

    let y_port: Vec<u64> = spec.port_words.iter().map(|&idx| witness_words[idx]).collect();
    let preimage = encode_blinded_port_preimage(&y_port, r_port_256);
    let (sponge_wit, computed_anchor) =
        sponge.witness(&preimage).ok_or(BlindedPortError::InvalidPortWidth)?;
    if &computed_anchor != c_port {
        return Err(BlindedPortError::AnchorMismatch);
    }

    let circuit_co =
        WordAndZkCo::new(&layout, "circuit", spec.system).map_err(BlindedPortError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "port_sponge", &sponge.system)
        .map_err(BlindedPortError::WordOps)?;
    let wz = WiringZk(&wiring);

    let mut data = vec![0u64; layout.words()];
    circuit_co.fill(&layout, witness_words, &mut data, rng);
    sponge_co.fill(&layout, &sponge_wit, &mut data, rng);

    let shapes = vec![
        circuit_co.mask_degrees(&layout),
        sponge_co.mask_degrees(&layout),
        wz.mask_degrees(&layout),
    ];
    let stmt = build_pre_challenge_statement(spec, c_port);
    let mut t = BinTranscript::new(TRANSCRIPT_DOMAIN_TAG);
    let mut prover = ZkSlabProver::commit_with_mode(
        layout,
        &data,
        &shapes,
        &stmt,
        spec.profile,
        spec.mode,
        rng,
        &mut t,
    )
    .map_err(BlindedPortError::Slab)?;

    let circuit_proof = prover
        .run(&circuit_co, rng, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => BlindedPortError::WordOps(we),
            other => BlindedPortError::Slab(map_slab_err_infallible(other)),
        })?;
    let sponge_proof = prover
        .run(&sponge_co, rng, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => BlindedPortError::WordOps(we),
            other => BlindedPortError::Slab(map_slab_err_infallible(other)),
        })?;
    let wiring_proof = prover.run(&wz, rng, &mut t).map_err(|e| match e {
        ZkSlabError::Coprocessor(we) => BlindedPortError::Wiring(we),
        other => BlindedPortError::Slab(map_slab_err_infallible(other)),
    })?;
    let opening = prover.open_slab(&mut t).map_err(BlindedPortError::Slab)?;

    Ok(BlindedPortLegProof {
        circuit_proof,
        sponge_proof,
        wiring_proof,
        opening,
    })
}

fn map_slab_err_infallible<E>(err: ZkSlabError<E>) -> ZkSlabError<core::convert::Infallible> {
    match err {
        ZkSlabError::TableSize => ZkSlabError::TableSize,
        ZkSlabError::ClaimShape => ZkSlabError::ClaimShape,
        ZkSlabError::Commitment => ZkSlabError::Commitment,
        ZkSlabError::ProfileMismatch => ZkSlabError::ProfileMismatch,
        ZkSlabError::PcsModeMismatch => ZkSlabError::PcsModeMismatch,
        ZkSlabError::BlindingReused => ZkSlabError::BlindingReused,
        ZkSlabError::Blinding => ZkSlabError::Blinding,
        ZkSlabError::Masks => ZkSlabError::Masks,
        ZkSlabError::Batch => ZkSlabError::Batch,
        ZkSlabError::Bit(e) => ZkSlabError::Bit(e),
        ZkSlabError::Pcs(e) => ZkSlabError::Pcs(e),
        ZkSlabError::Ligero(e) => ZkSlabError::Ligero(e),
        ZkSlabError::BaseFold(e) => ZkSlabError::BaseFold(e),
        ZkSlabError::Coprocessor(_) => unreachable!("handled before map_slab_err_infallible"),
    }
}

/// Verify one hiding `ZkSlab` leg proof against caller-supplied public `c_port` without ever
/// seeing the private interior witness, `y_port`, or `r_port`.
pub fn verify_blinded_port_leg(
    spec: &BlindedPortLegSpec<'_>,
    c_port: &BlindedPortAnchor,
    proof: &BlindedPortLegProof,
) -> Result<(), BlindedPortError> {
    let (layout, sponge, wiring) = build_leg_layout_and_wiring(spec, c_port)?;
    let circuit_co =
        WordAndZkCo::new(&layout, "circuit", spec.system).map_err(BlindedPortError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "port_sponge", &sponge.system)
        .map_err(BlindedPortError::WordOps)?;
    let wz = WiringZk(&wiring);

    let shapes = vec![
        circuit_co.mask_degrees(&layout),
        sponge_co.mask_degrees(&layout),
        wz.mask_degrees(&layout),
    ];
    let stmt = build_pre_challenge_statement(spec, c_port);
    let mut t = BinTranscript::new(TRANSCRIPT_DOMAIN_TAG);
    let mut verifier = ZkSlabVerifier::new_with_mode(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        spec.profile,
        spec.mode,
        &mut t,
    )
    .map_err(BlindedPortError::Slab)?;

    verifier
        .run(&circuit_co, &proof.circuit_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => BlindedPortError::WordOps(we),
            other => BlindedPortError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .run(&sponge_co, &proof.sponge_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => BlindedPortError::WordOps(we),
            other => BlindedPortError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .run(&wz, &proof.wiring_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => BlindedPortError::Wiring(we),
            other => BlindedPortError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .finish_slab(&proof.opening, &mut t)
        .map_err(BlindedPortError::Slab)
}

/// Single verifier for true two-prover blinded cospan port composition `(C_port, pi_A, pi_B)`.
///
/// Checks that `spec_a` is [`PortSide::Left`], `spec_b` is [`PortSide::Right`], both declare the
/// same port width, and both hiding proofs open the SAME caller-supplied 50-byte `c_port` bound
/// before round-0 challenges—without ever learning `x_A`, `z_B`, `y_port`, or `r_port`.
pub fn verify_blinded_port_composition(
    c_port: &BlindedPortAnchor,
    spec_a: &BlindedPortLegSpec<'_>,
    proof_a: &BlindedPortLegProof,
    spec_b: &BlindedPortLegSpec<'_>,
    proof_b: &BlindedPortLegProof,
) -> Result<(), BlindedPortError> {
    if spec_a.side != PortSide::Left
        || spec_b.side != PortSide::Right
        || spec_a.port_words.len() != spec_b.port_words.len()
    {
        return Err(BlindedPortError::CompositionSpecMismatch);
    }
    verify_blinded_port_leg(spec_a, c_port, proof_a)
        .map_err(|e| BlindedPortError::LeftLeg(Box::new(e)))?;
    verify_blinded_port_leg(spec_b, c_port, proof_b)
        .map_err(|e| BlindedPortError::RightLeg(Box::new(e)))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: append exact overflow-free 64-bit addition `a + b == sum` (`a + b < 2^64`)
    /// to `sys` in two `(A & B) ^ C == 0` rows without an extra carry word.
    fn push_u64_add_no_overflow(sys: &mut WordSystem, a: usize, b: usize, sum: usize) {
        let wa = WordLin::word(a);
        let wb = WordLin::word(b);
        let ws = WordLin::word(sum);
        let a_xor_s = wa.xor_with(&ws);
        let b_xor_s = wb.xor_with(&ws);
        let cin = wa.xor_with(&wb).xor_with(&ws);

        let sll1 = |lin: &WordLin| WordLin {
            terms: lin.terms.iter().map(|&(w, _)| (w, ShiftOp::Sll(1))).collect(),
            constant: lin.constant << 1,
        };
        let srl63 = |lin: &WordLin| WordLin {
            terms: lin.terms.iter().map(|&(w, _)| (w, ShiftOp::Srl(63))).collect(),
            constant: lin.constant >> 63,
        };

        // Row 1: `cin == (cout << 1)` enforces `cin_0 = 0` and exact ripple carries `1..64`.
        sys.push_lin(
            &sll1(&b_xor_s),
            &sll1(&a_xor_s),
            &sll1(&cin).xor_with(&cin),
        );
        // Row 2: `(cout >> 63) == 0` forbids 64-bit wraparound.
        sys.push_lin(&srl63(&b_xor_s), &srl63(&a_xor_s), &srl63(&cin));
    }

    /// Build Prover A's circuit (`Rel_A(x_A, y_port)`):
    /// words: `[0: init_bal_a, 1: post_bal_a, 2: limit_slack_a, 3: port_asset, 4: port_amount, 5: port_price]`
    /// enforces `post_bal_a + port_amount == init_bal_a` (no overflow), `port_amount + limit_slack_a == 50_000`
    /// (private spend cap), and `(port_price & 1) == 0` (even tick).
    fn build_buyer_system() -> WordSystem {
        let mut sys = WordSystem::new(7);
        // Word 6 holds public cap constant 50_000 pinned via WordSystem linear eq.
        sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(6).xor_with(&WordLin::from_const(50_000)),
        );
        push_u64_add_no_overflow(&mut sys, 1, 4, 0);
        push_u64_add_no_overflow(&mut sys, 4, 2, 6);
        sys.push_lin(&WordLin::word(5), &WordLin::from_const(1), &WordLin::zero());
        sys
    }

    /// Build Prover B's circuit (`Rel_B(y_port, z_B)`):
    /// words: `[0: port_asset, 1: port_amount, 2: port_price, 3: init_bal_b, 4: post_bal_b, 5: min_notional_slack]`
    /// enforces `init_bal_b + port_amount == post_bal_b` (no overflow) and `port_asset == (0xA55E_0000 | low16)`.
    fn build_seller_system() -> WordSystem {
        let mut sys = WordSystem::new(6);
        push_u64_add_no_overflow(&mut sys, 3, 1, 4);
        sys.push_lin(
            &WordLin::word(0).xor_with(&WordLin::from_const(0xA55E_0000u64)),
            &WordLin::from_const(!0xFFFFu64),
            &WordLin::zero(),
        );
        sys
    }

    #[test]
    fn turboshake12_one_block_matches_rfc9861_for_all_port_widths() {
        let mut rng = XofRng::from_seed([0x19; 32]);
        for width in 1..=MAX_BLIND_PORT_WORDS {
            let y_port: Vec<u64> = (0..width).map(|_| rng.next_u64()).collect();
            let salt = sample_port_salt(&mut rng);
            let preimage = encode_blinded_port_preimage(&y_port, &salt);
            let ref_anchor = compute_blinded_port_anchor(&y_port, &salt);

            let sponge = TurboShake12OneBlock::build(
                BLIND_PORT_DOMAIN_TAG,
                preimage.len(),
                BLIND_PORT_DOMAIN_BYTE,
            )
            .expect("valid width builds 1-block sponge");
            let (wit, circuit_anchor) = sponge.witness(&preimage).expect("valid witness");
            assert_eq!(circuit_anchor, ref_anchor, "50-byte anchor parity at width={width}");
            assert!(
                word_system_satisfied(&sponge.system, &wit),
                "WordSystem satisfied at width={width}"
            );
        }
    }

    #[test]
    fn two_prover_blinded_port_composition_ligero_and_coset_basefold() {
        let sys_a = build_buyer_system();
        let sys_b = build_seller_system();

        // Shared secret port: `(asset_id, fill_amount, price)` — NEVER passed to verifier!
        let y_port: [u64; 3] = [0xA55E_0042, 12_500, 4200];
        let mut setup_rng = XofRng::from_seed([0xA1; 32]);
        let r_port = sample_port_salt(&mut setup_rng);
        let ticket = PortAnchorTicket::seal(&y_port, &r_port).unwrap();
        let c_port = ticket.anchor;

        // Prover A holds ONLY `(x_A, y_port, r_port)` — never sees Prover B's balances!
        let wit_a = vec![
            900_000,         // init_bal_a (private x_A)
            900_000 - 12_500, // post_bal_a (private x_A)
            50_000 - 12_500,  // limit_slack_a
            y_port[0],
            y_port[1],
            y_port[2],
            50_000,
        ];
        // Prover B holds ONLY `(y_port, r_port, z_B)` — never sees Prover A's balances!
        let wit_b = vec![
            y_port[0],
            y_port[1],
            y_port[2],
            3_000_000,          // init_bal_b (private z_B)
            3_000_000 + 12_500, // post_bal_b (private z_B)
            0,
        ];

        for (profile, mode) in [
            (BinZkProfile::Everyday80, ZkPcsMode::Ligero),
            (BinZkProfile::Everyday80, ZkPcsMode::CosetBaseFold),
            (BinZkProfile::Standard128, ZkPcsMode::CosetBaseFold),
        ] {
            let spec_a = BlindedPortLegSpec {
                side: PortSide::Left,
                system: &sys_a,
                port_words: &[3, 4, 5],
                public_statement: b"buyer-leg-v1",
                profile,
                mode,
            };
            let spec_b = BlindedPortLegSpec {
                side: PortSide::Right,
                system: &sys_b,
                port_words: &[0, 1, 2],
                public_statement: b"seller-leg-v1",
                profile,
                mode,
            };

            let mut rng_a = XofRng::from_seed([0x11 ^ profile.id(); 32]);
            let mut rng_b = XofRng::from_seed([0x22 ^ profile.id(); 32]);
            let proof_a = prove_blinded_port_leg(&spec_a, &wit_a, &r_port, &c_port, &mut rng_a)
                .expect("Prover A succeeds");
            let proof_b = prove_blinded_port_leg(&spec_b, &wit_b, &r_port, &c_port, &mut rng_b)
                .expect("Prover B succeeds");

            // One verifier checks `(c_port, proof_a, proof_b)` without x_A, z_B, y_port, or r_port.
            verify_blinded_port_composition(&c_port, &spec_a, &proof_a, &spec_b, &proof_b)
                .expect("composed blinded-port verification accepts");
        }
    }

    #[test]
    fn blinded_port_fresh_salt_unlinkability() {
        let sys_a = build_buyer_system();
        let sys_b = build_seller_system();
        let y_port: [u64; 3] = [0xA55E_0007, 7_000, 100];

        let mut rng = XofRng::from_seed([0x55; 32]);
        let r1 = sample_port_salt(&mut rng);
        let r2 = sample_port_salt(&mut rng);
        assert_ne!(r1, r2);
        let c1 = compute_blinded_port_anchor(&y_port, &r1);
        let c2 = compute_blinded_port_anchor(&y_port, &r2);
        assert_ne!(c1, c2, "distinct 256-bit salts must yield distinct 50-byte anchors");

        let wit_a = vec![100_000, 93_000, 43_000, y_port[0], y_port[1], y_port[2], 50_000];
        let wit_b = vec![y_port[0], y_port[1], y_port[2], 500_000, 507_000, 0];
        let spec_a = BlindedPortLegSpec {
            side: PortSide::Left,
            system: &sys_a,
            port_words: &[3, 4, 5],
            public_statement: b"unlink-a",
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::CosetBaseFold,
        };
        let spec_b = BlindedPortLegSpec {
            side: PortSide::Right,
            system: &sys_b,
            port_words: &[0, 1, 2],
            public_statement: b"unlink-b",
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::CosetBaseFold,
        };

        let pa1 = prove_blinded_port_leg(&spec_a, &wit_a, &r1, &c1, &mut rng).unwrap();
        let pb1 = prove_blinded_port_leg(&spec_b, &wit_b, &r1, &c1, &mut rng).unwrap();
        let pa2 = prove_blinded_port_leg(&spec_a, &wit_a, &r2, &c2, &mut rng).unwrap();
        let pb2 = prove_blinded_port_leg(&spec_b, &wit_b, &r2, &c2, &mut rng).unwrap();

        verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb1).unwrap();
        verify_blinded_port_composition(&c2, &spec_a, &pa2, &spec_b, &pb2).unwrap();
        // Cross-session splicing `(pa1, pb2)` is rejected under BOTH `c1` and `c2`!
        assert!(verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb2).is_err());
        assert!(verify_blinded_port_composition(&c2, &spec_a, &pa1, &spec_b, &pb2).is_err());
    }

    #[test]
    fn blinded_port_rejects_mismatched_splice_cross_side_replay_and_last_byte_flip() {
        let sys_a = build_buyer_system();
        let sys_b = build_seller_system();

        let y1: [u64; 3] = [0xA55E_0001, 4_000, 200];
        let y2: [u64; 3] = [0xA55E_0001, 4_001, 200];
        let mut rng = XofRng::from_seed([0x77; 32]);
        let r1 = sample_port_salt(&mut rng);
        let r2 = sample_port_salt(&mut rng);
        let c1 = compute_blinded_port_anchor(&y1, &r1);
        let c2 = compute_blinded_port_anchor(&y2, &r2);
        assert_ne!(c1, c2);

        let wit_a1 = vec![80_000, 76_000, 46_000, y1[0], y1[1], y1[2], 50_000];
        let wit_b1 = vec![y1[0], y1[1], y1[2], 10_000, 14_000, 0];
        let wit_b2 = vec![y2[0], y2[1], y2[2], 10_000, 14_001, 0];

        let spec_a = BlindedPortLegSpec {
            side: PortSide::Left,
            system: &sys_a,
            port_words: &[3, 4, 5],
            public_statement: b"splice-a",
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::Ligero,
        };
        let spec_b = BlindedPortLegSpec {
            side: PortSide::Right,
            system: &sys_b,
            port_words: &[0, 1, 2],
            public_statement: b"splice-b",
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::Ligero,
        };

        let pa1 = prove_blinded_port_leg(&spec_a, &wit_a1, &r1, &c1, &mut rng).unwrap();
        let pb1 = prove_blinded_port_leg(&spec_b, &wit_b1, &r1, &c1, &mut rng).unwrap();
        let pb2 = prove_blinded_port_leg(&spec_b, &wit_b2, &r2, &c2, &mut rng).unwrap();

        // 1. Mismatched port values `(y1 vs y2)` cannot splice under either anchor.
        assert!(verify_blinded_port_composition(&c1, &spec_a, &pa1, &spec_b, &pb2).is_err());
        assert!(verify_blinded_port_composition(&c2, &spec_a, &pa1, &spec_b, &pb2).is_err());

        // 2. Full 400-bit binding: flipping 1 bit in the 50th byte rejects!
        let mut c1_flipped = c1;
        c1_flipped[49] ^= 0x01;
        assert!(verify_blinded_port_composition(&c1_flipped, &spec_a, &pa1, &spec_b, &pb1).is_err());

        // 3. Cross-side replay: even on identical circuits, `Left` proof cannot verify as `Right`!
        let spec_a_as_right = BlindedPortLegSpec {
            side: PortSide::Right,
            ..spec_a
        };
        assert!(verify_blinded_port_leg(&spec_a_as_right, &c1, &pa1).is_err());

        // 4. Invalid interior witness is refused by prover AND a proof generated for a relaxed
        //    forged circuit (omitting balance conservation) is cryptographically rejected by the
        //    real verifier!
        let mut bad_wit_a = wit_a1.clone();
        bad_wit_a[1] += 1; // breaks `post_bal_a + fill_amount == init_bal_a`
        assert_eq!(
            prove_blinded_port_leg(&spec_a, &bad_wit_a, &r1, &c1, &mut rng).unwrap_err(),
            BlindedPortError::WitnessUnsatisfied
        );
        // Build a relaxed system that drops the `post_bal_a + fill_amount == init_bal_a` check.
        let mut relaxed_sys_a = WordSystem::new(7);
        relaxed_sys_a.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(6).xor_with(&WordLin::from_const(50_000)),
        );
        push_u64_add_no_overflow(&mut relaxed_sys_a, 4, 2, 6);
        relaxed_sys_a.push_lin(&WordLin::word(5), &WordLin::from_const(1), &WordLin::zero());
        let forged_spec_a = BlindedPortLegSpec {
            system: &relaxed_sys_a,
            ..spec_a
        };
        let forged_pa = prove_blinded_port_leg(&forged_spec_a, &bad_wit_a, &r1, &c1, &mut rng)
            .expect("prover accepts under forged relaxed circuit");
        assert!(
            verify_blinded_port_composition(&c1, &spec_a, &forged_pa, &spec_b, &pb1).is_err(),
            "real verifier must cryptographically reject proof generated under forged circuit"
        );

        // 5. Tampering with proof field elements (`finals` or `wiring_proof.value`) is rejected.
        let mut tampered_pa = pa1.clone();
        tampered_pa.wiring_proof.value ^= dsig_binfield::BinExt::ONE;
        assert!(verify_blinded_port_composition(&c1, &spec_a, &tampered_pa, &spec_b, &pb1).is_err());
    }
}
